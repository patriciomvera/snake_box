import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s1279496 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1532077) (lf 101553901283135817486237712) (lf 3408153)) (node (lf 95118293082253) (lf 3959873587) (lf 6510338079) (lf 3260747)) (node (lf 18143619768329) (lf 35738356211743) (lf 7047028777) (lf 3506559)) (node (lf 88521357631633) (lf 57729796874311) (lf 974903) (lf 88521357631633))) (node (node (lf 11074183301) (lf 15906349229) (lf 1531274456746983444) (lf 3211559)) (node (lf 1204243) (lf 93696104730989123407855654) (lf 1843297) (lf 3539287)) (node (lf 50029859676187) (lf 140200686117023) (lf 15906472108) (lf 1294366)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 115457138711701987074490430) (lf 123708011454617))) (node (node (lf 11208417415) (lf 16040452239) (lf 6510288921) (lf 3211569)) (node (lf 1677893637) (lf 35737953558569) (lf 9445746397715736690848) (lf 3408231)) (node (lf 1302559) (lf 96718788228421268019740704) (lf 1080995317645164718) (lf 1966192)) (node (lf 56627600613383) (lf 14832738501) (lf 17249067201) (lf 56627600613383))) (node (node (lf 84122371432583) (lf 91882494582086001678942224) (lf 122060556427418) (lf 3440961)) (node (lf 3691241495) (lf 12416524441) (lf 131407143297191) (lf 3506545)) (node (lf 53328528793625) (lf 112713432342661) (lf 9445818464107210014928) (lf 53328528793625)) (node (lf 26940786663433) (lf 16040730831) (lf 3416479) (lf 26940786663433)))) (node (node (node (lf 9798992004) (lf 3288703013) (lf 123709085573265) (lf 3522841)) (node (lf 17043571204103) (lf 4094107685) (lf 8523604047) (lf 3178833)) (node (lf 84628054252196339615170568) (lf 69823216705591) (lf 15638257833) (lf 126453501706256)) (node (lf 106113677910169) (lf 99135754527527676485877828) (lf 17248887001) (lf 106113677910169))) (node (node (lf 1543577607) (lf 4228243495) (lf 7986733127) (lf 3375401)) (node (lf 10134659219) (lf 93696104730988573316399126) (lf 106389051217826615441096736) (lf 3408225)) (node (lf 102815008792731) (lf 140200551833775) (lf 62129856897071) (lf 1490998)) (node (lf 2751766533) (lf 1794253) (lf 140754603065566) (lf 2751766533))) (node (node (lf 1122313) (lf 62125695688745) (lf 5973286937) (lf 3473717)) (node (lf 172037) (lf 4362543129) (lf 7046996005) (lf 3539303)) (node (lf 88521357615255) (lf 141300197728433) (lf 70926084202605) (lf 88521357615255)) (node (lf 10847144912193109417990) (lf 1695823) (lf 17248952513) (lf 10847144912193109417990))) (node (node (lf 84122371432581) (lf 106114751766697) (lf 6510321741) (lf 3547567)) (node (lf 100615582834835) (lf 104466222637210) (lf 127558852591782) (lf 3539315)) (node (lf 35736342732825) (lf 6912811079) (lf 9445818463007429755056) (lf 35736342732825)) (node (lf 89464347826477860678582308) (lf 16040845519) (lf 3383707) (lf 89464347826477860678582308)))) (node (node (node (lf 2483200005) (lf 7315234853) (lf 123709085556881) (lf 3326235)) (node (lf 87420906365063) (lf 1387141674337452068) (lf 140202833862863) (lf 3473749)) (node (lf 6789122479188201341064) (lf 106115691405495) (lf 132506789159081) (lf 109961363914776)) (node (lf 123708011454623) (lf 99135754527527676485861384) (lf 8523833403) (lf 123708011454623))) (node (node (lf 2617434119) (lf 11879702695) (lf 1540295950055702550) (lf 3506473)) (node (lf 1220629) (lf 104465954168998) (lf 106390194929469984315408416) (lf 3514795)) (node (lf 981886983952621714) (lf 1581121) (lf 69826438291535) (lf 123158724870216)) (node (lf 303109) (lf 5436448837) (lf 140203706269886) (lf 303109))) (node (node (lf 40133315338245) (lf 26941055115281) (lf 15101272217) (lf 3408183)) (node (lf 1237015) (lf 106115288719513) (lf 1603338648525766692) (lf 3244399)) (node (lf 8191210140627843104918) (lf 9445602264933327044768) (lf 70926084186193) (lf 8191210140627843104918)) (node (lf 127005875314855) (lf 6375989319) (lf 3162371) (lf 127005875314855))) (node (node (lf 110511187370117) (lf 132503030833297) (lf 123709890863261) (lf 3408201)) (node (lf 100615985488019) (lf 4362575901) (lf 7584161895) (lf 3219847)) (node (lf 53330676293661) (lf 12027736546106405347334) (lf 1007667) (lf 53330676293661)) (node (lf 6789194545579406164104) (lf 62128917192783) (lf 3227913) (lf 6789194545579406164104)))) (node (node (node (lf 11074084997) (lf 11879686285) (lf 132506252353681) (lf 3490079)) (node (lf 114908697059465) (lf 1387141674337337364) (lf 140202699514015) (lf 3408215)) (node (lf 7969822190145161576584) (lf 106115691372703) (lf 7584194637) (lf 1245208)) (node (lf 106113677893777) (lf 8560262142083443769540) (lf 115457138711704186634747998) (lf 106113677893777))) (node (node (lf 9597689991) (lf 11745419407) (lf 794713) (lf 3244331)) (node (lf 172051) (lf 1515577) (lf 9445746397716005191888) (lf 3457381)) (node (lf 8117288054694580748428) (lf 96716463925156082222497824) (lf 132507192058063) (lf 1835104)) (node (lf 30239724216359) (lf 7315628109) (lf 70927023611969) (lf 30239724216359))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 8255152219) (lf 3277119)) (node (lf 1677910023) (lf 12416639129) (lf 108203214782563847118798886) (lf 3408241)) (node (lf 18144022470673) (lf 598085) (lf 111225898279995991730552880) (lf 18144022470673)) (node (lf 819750800968704134) (lf 7449731087) (lf 3252619) (lf 819750800968704134))) (node (node (lf 110512261177481) (lf 8855234388183685070992) (lf 69825498701915) (lf 3539273)) (node (lf 819738705199775878) (lf 1564735) (lf 62129454243881) (lf 3383707)) (node (lf 53330676293649) (lf 126457663250566) (lf 1040503) (lf 53330676293649)) (node (lf 8560118009301034107016) (lf 62128917192777) (lf 3358995) (lf 8560118009301034107016))))) (node (node (node (node (lf 1106053) (lf 1532079) (lf 123709085573321) (lf 3424537)) (node (lf 112710479126669) (lf 3691405331) (lf 69825498701903) (lf 3293515)) (node (lf 84626873552489231146975240) (lf 69823350956087) (lf 62129453998121) (lf 3539327)) (node (lf 106113677910173) (lf 44535120453641) (lf 2105561) (lf 106113677910173))) (node (node (lf 13221666949) (lf 3288719399) (lf 186923151458324) (lf 3227943)) (node (lf 1543675923) (lf 93696104730989123407855638) (lf 70925010329693) (lf 3277149)) (node (lf 10404369013426501156891) (lf 105015911309471) (lf 1957999) (lf 139648580960286)) (node (lf 123708011454609) (lf 8560262142083443753096) (lf 115457101795695841518534718) (lf 123708011454609))) (node (node (lf 13355901063) (lf 1450033) (lf 5973286937) (lf 3375413)) (node (lf 204821) (lf 35737953558553) (lf 9445746396616225063072) (lf 3424615)) (node (lf 86441664369572614550798358) (lf 96718788228420168508112928) (lf 1144046262788145326) (lf 2080894)) (node (lf 56628540137479) (lf 15906480325) (lf 141304358904033) (lf 56628540137479))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 1810525) (lf 3473729)) (node (lf 3691175943) (lf 4228358203) (lf 130857454854342) (lf 3539313)) (node (lf 35736342749201) (lf 13691822212) (lf 9445818464107210014896) (lf 35736342749201)) (node (lf 31338833174537) (lf 14027448463) (lf 3449251) (lf 31338833174537)))) (node (node (node (lf 1089541) (lf 4094042157) (lf 123709085556937) (lf 3244315)) (node (lf 25840603766799) (lf 4094107669) (lf 8523603999) (lf 3211601)) (node (lf 84628054252200188107194376) (lf 69823216672815) (lf 128108608430249) (lf 1179664)) (node (lf 123705863954585) (lf 99135164195684672269221896) (lf 17248755897) (lf 123705863954585))) (node (node (lf 2617319431) (lf 7449468967) (lf 6375923735) (lf 3408169)) (node (lf 10403094675) (lf 105015777091751) (lf 106390194929471084095537184) (lf 3440993)) (node (lf 120407194837147) (lf 140200551833759) (lf 69826572574799) (lf 139650191573046)) (node (lf 335909) (lf 1794255) (lf 140754603065534) (lf 335909))) (node (node (lf 22541666164743) (lf 35737416622097) (lf 53332287234073) (lf 3506485)) (node (lf 86321931657363) (lf 3825541145) (lf 7315431461) (lf 3178861)) (node (lf 105014032031895) (lf 7121298999747529801888) (lf 62129856946257) (lf 105014032031895)) (node (lf 100617059377319) (lf 5436465223) (lf 17248821441) (lf 100617059377319))) (node (node (lf 92918464454789) (lf 132503030833321) (lf 6510321693) (lf 3227975)) (node (lf 87421443301511) (lf 1548349) (lf 1071984270166769830) (lf 3252619)) (node (lf 53328528777241) (lf 4899528711) (lf 1007735) (lf 53328528777241)) (node (lf 89464347826474012186542088) (lf 1712209) (lf 3457287) (lf 89464347826474012186542088)))) (node (node (node (lf 4630683653) (lf 7315365933) (lf 132506252353737) (lf 3359007)) (node (lf 96217938911367) (lf 1387141674337452052) (lf 123710025097375) (lf 3490133)) (node (lf 7969714099905612644488) (lf 106115691405471) (lf 15638012073) (lf 123155503644696)) (node (lf 88521223381137) (lf 119310502125705) (lf 8255135803) (lf 88521223381137))) (node (node (lf 4764917767) (lf 12819243183) (lf 1540295949652901910) (lf 3522857)) (node (lf 1677893651) (lf 104465954168982) (lf 141302345490641) (lf 3539297)) (node (lf 51129237069845) (lf 35738356260897) (lf 69826438291503) (lf 126457259802696)) (node (lf 95119098552453) (lf 6241787981) (lf 2105473) (lf 95119098552453))) (node (node (lf 22541666164741) (lf 62125695672361) (lf 14564270233) (lf 3473719)) (node (lf 1677910035) (lf 12953526455) (lf 1603340847951675428) (lf 3285391)) (node (lf 8191210140627843072142) (lf 9445602263833815416992) (lf 62129722499121) (lf 8191210140627843072142)) (node (lf 127004935774343) (lf 7449731143) (lf 3187075) (lf 127004935774343))) (node (node (lf 110512261111941) (lf 106114751733905) (lf 121510666272924) (lf 3424585)) (node (lf 100615985488007) (lf 106115557187741) (lf 7047274569) (lf 3309947)) (node (lf 35736342700049) (lf 127007486189767) (lf 811059) (lf 35736342700049)) (node (lf 8560118009301034123428) (lf 53331750412305) (lf 3326217) (lf 8560118009301034123428)))) (node (node (node (lf 13221568645) (lf 15906250925) (lf 8855446076609906966728) (lf 3522847)) (node (lf 6493974569610265067656) (lf 1499191) (lf 1144037465621479630) (lf 3424599)) (node (lf 7969822190145161560200) (lf 140200686117047) (lf 7584194605) (lf 1277980)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 115457138711704186634747966) (lf 123708011454621))) (node (node (lf 11208302727) (lf 16040452263) (lf 729161) (lf 3260715)) (node (lf 1946361877) (lf 4362543159) (lf 8302034753247350751392) (lf 3506533)) (node (lf 8117414157133615939732) (lf 96718788228421268288241712) (lf 132507192058031) (lf 131956831289446)) (node (lf 56628003282983) (lf 14027432133) (lf 70926084087873) (lf 56628003282983))) (node (node (lf 79790579942186610048679940) (lf 62126769446953) (lf 14967087323) (lf 3350935)) (node (lf 3691192343) (lf 106115288604825) (lf 108203214755541699262988326) (lf 3441009)) (node (lf 35736342749213) (lf 4899512325) (lf 111225898279994892218925104) (lf 35736342749213)) (node (lf 1035923583082487942) (lf 100949364644900102929432590) (lf 3293443) (lf 1035923583082487942))) (node (node (lf 110512261243017) (lf 450611) (lf 53332690034719) (lf 3162443)) (node (lf 819742003801809030) (lf 35738356244535) (lf 57731273269289) (lf 3408255)) (node (lf 87045020344130017658339344) (lf 1646665) (lf 8523800631) (lf 87045020344130017658339344)) (node (lf 385069) (lf 53331750363153) (lf 3391763) (lf 385069))))) (node (node (node (node (lf 1204357) (lf 12483674284) (lf 132505178595529) (lf 3473689)) (node (lf 918828891648401540) (lf 4094058533) (lf 69825498701855) (lf 3342667)) (node (lf 84628054144109948558278664) (lf 69823350956079) (lf 16175145191) (lf 100065222246416)) (node (lf 123705863954589) (lf 57729796874309) (lf 2105529) (lf 123705863954589))) (node (node (lf 13221798021) (lf 4228259887) (lf 186922882859028) (lf 3309863)) (node (lf 1812127763) (lf 93696104703966975552176150) (lf 70925010313297) (lf 3318163)) (node (lf 10404369013426366930962) (lf 140200551866551) (lf 69826572574823) (lf 1376296)) (node (lf 1351717) (lf 181425459019852) (lf 141304358887615) (lf 1351717))) (node (node (lf 13356032135) (lf 35737416622121) (lf 6510288969) (lf 3391797)) (node (lf 1946329093) (lf 31339772715033) (lf 843875) (lf 3457383)) (node (lf 86441664369572614550798350) (lf 106115691421873) (lf 1144045712428351662) (lf 86441664369572614550798350)) (node (lf 10846928735012546469894) (lf 15906480269) (lf 141304358772929) (lf 10846928735012546469894))) (node (node (lf 110511187370119) (lf 106114751783057) (lf 6510321755) (lf 3506497)) (node (lf 84022336846697872777953286) (lf 12819341499) (lf 130857454854310) (lf 3359091)) (node (lf 53328528793617) (lf 1630279) (lf 8892402629997261095088) (lf 53328528793617)) (node (lf 31339370061861) (lf 14966972615) (lf 3514795) (lf 31339370061861)))) (node (node (node (lf 1409359877) (lf 7315267629) (lf 132505178579145) (lf 3277083)) (node (lf 43432789811215) (lf 3825508373) (lf 140202833862875) (lf 3375445)) (node (lf 84122774184073) (lf 69823216672799) (lf 16175145161) (lf 85772107743256)) (node (lf 106113677910161) (lf 99135754527523827993837576) (lf 140753059381432) (lf 106113677910161))) (node (node (lf 4764803079) (lf 7449600047) (lf 1540295950055702598) (lf 3424553)) (node (lf 10403111059) (lf 105015777091735) (lf 106390194929471084095471648) (lf 3473761)) (node (lf 120407060603027) (lf 140200551768223) (lf 69826572574767) (lf 1572928)) (node (lf 368677) (lf 14631420108) (lf 140754602934462) (lf 368677))) (node (node (lf 40133852209159) (lf 62126769446959) (lf 15101272265) (lf 3522869)) (node (lf 86321931657349) (lf 35737953443865) (lf 1603340847951921220) (lf 3342701)) (node (lf 7010483411371519295630) (lf 9445602264933595545776) (lf 62129856946225) (lf 7010483411371519295630)) (node (lf 127005338443943) (lf 6376005711) (lf 141303419248833) (lf 127005338443943))) (node (node (lf 110510650499205) (lf 106114751766673) (lf 12839366271999406604316) (lf 3342663)) (node (lf 100615985504407) (lf 4362575931) (lf 130857387475110) (lf 3449251)) (node (lf 35736342732817) (lf 6912860231) (lf 974899) (lf 35736342732817)) (node (lf 89464347826477860678582280) (lf 53331750412361) (lf 3178761) (lf 89464347826477860678582280)))) (node (node (node (lf 9463472261) (lf 11879686309) (lf 123709085524113) (lf 3408159)) (node (lf 927837190414786694) (lf 1387139474911428628) (lf 140202833862815) (lf 3539285)) (node (lf 7969822190145161576596) (lf 140200686117051) (lf 1080992019110232232) (lf 126454038577176)) (node (lf 106113677893785) (lf 119311039013001) (lf 1702429936633724986) (lf 106113677893785))) (node (node (lf 4765048839) (lf 16040468655) (lf 1540295950055555094) (lf 3162411)) (node (lf 1677893651) (lf 101167352037526) (lf 141302345474257) (lf 3375461)) (node (lf 121508719730837) (lf 35738221944865) (lf 13503521126143398363182) (lf 131954818023496)) (node (lf 11544076420) (lf 6241755205) (lf 70927023743073) (lf 11544076420))) (node (node (lf 22541666230281) (lf 35737416605713) (lf 123159866572952) (lf 3506487)) (node (lf 30238650343447) (lf 101717107875993) (lf 1892455) (lf 3342703)) (node (lf 1318945) (lf 1613893) (lf 62129454063665) (lf 1318945)) (node (lf 127005875364007) (lf 5302181903) (lf 3195139) (lf 127005875364007))) (node (node (lf 92919001391241) (lf 132504104607913) (lf 1826911) (lf 3457353)) (node (lf 711652314142883974) (lf 106115557073053) (lf 7047274537) (lf 3416479)) (node (lf 53328528744465) (lf 127007083520135) (lf 1666398940256026674) (lf 53328528744465)) (node (lf 8560118005452542083208) (lf 53331750395977) (lf 3244303) (lf 8560118005452542083208)))) (node (node (node (lf 10000375941) (lf 12684992677) (lf 6241689621) (lf 3244321)) (node (lf 7674638256168252850312) (lf 34638307581975) (lf 1144037465621381278) (lf 3473751)) (node (lf 17044376608787) (lf 106115691307167) (lf 1639371844329504812) (lf 100066161770526)) (node (lf 106113677861009) (lf 8560226109437932765320) (lf 115457138711704186634616894) (lf 106113677861009))) (node (node (lf 13355786375) (lf 12819226767) (lf 729113) (lf 3309867)) (node (lf 1946361877) (lf 3825655849) (lf 9445746397716005191840) (lf 3539301)) (node (lf 8117414157133615939724) (lf 96718788228421268288241696) (lf 140203907735759) (lf 1884262)) (node (lf 30239321546759) (lf 14832771277) (lf 17249067249) (lf 30239321546759))) (node (node (lf 79791760533807327459983364) (lf 62125695639569) (lf 14832853147) (lf 3375425)) (node (lf 3691175955) (lf 12953526441) (lf 131407277777063) (lf 3457393)) (node (lf 53328528793629) (lf 630853) (lf 132507192074449) (lf 53328528793629)) (node (lf 1384489) (lf 14027448519) (lf 3326211) (lf 1384489))) (node (node (lf 7379454313395251101828) (lf 483379) (lf 6510338127) (lf 3195211)) (node (lf 819742003734659206) (lf 69823350956091) (lf 7584161865) (lf 3441023)) (node (lf 87046200935750735069642768) (lf 57729259987013) (lf 974951) (lf 87046200935750735069642768)) (node (lf 163831125229612) (lf 62127843385361) (lf 3211543) (lf 163831125229612))))) (node (node (node (node (lf 1204359) (lf 1417261) (lf 132506252353743) (lf 3490073)) (node (lf 1171471) (lf 3422855189) (lf 8523604059) (lf 3359055)) (node (lf 84628054252200188107210772) (lf 69823350956063) (lf 15638257865) (lf 109960827043856)) (node (lf 88521357598865) (lf 57729796874249) (lf 1908921) (lf 88521357598865))) (node (node (lf 1105927) (lf 7449485359) (lf 186923151294484) (lf 3326247)) (node (lf 10109040946669330530323) (lf 93696104730989123407757334) (lf 106390194929471084095537232) (lf 3375457)) (node (lf 87421711769747) (lf 105015642808479) (lf 62129856897103) (lf 105565330604086)) (node (lf 3020234789) (lf 1695949) (lf 141304358756543) (lf 3020234789))) (node (node (lf 7305658333200028598407) (lf 26941189333009) (lf 6510288921) (lf 3424565)) (node (lf 237589) (lf 4362543145) (lf 7315677221) (lf 3506535)) (node (lf 86441664369572614550765582) (lf 141300197744801) (lf 1974385) (lf 86441664369572614550765582)) (node (lf 10847144907794660253702) (lf 8707854109071898083468) (lf 17248952545) (lf 10847144907794660253702))) (node (node (lf 110512261111943) (lf 132504104607919) (lf 6241869853) (lf 3522881)) (node (lf 87421443301523) (lf 12685107355) (lf 1071984270166769830) (lf 3391859)) (node (lf 53330676293663) (lf 5302198343) (lf 9445818464106941382832) (lf 53330676293663)) (node (lf 31339370061833) (lf 16040714439) (lf 3547567) (lf 31339370061833)))) (node (node (node (lf 4630585349) (lf 4094009381) (lf 132506252353741) (lf 3293467)) (node (lf 9961593105863934074886) (lf 4093943829) (lf 123710025195679) (lf 3391829)) (node (lf 101715631349911) (lf 96114251527134608856825886) (lf 16175145129) (lf 100065759117336)) (node (lf 123705863954577) (lf 99135754527527676485877768) (lf 8523833435) (lf 123705863954577))) (node (node (lf 1543626759) (lf 7449468943) (lf 1540282755513368598) (lf 3457321)) (node (lf 84672462880915) (lf 855785096552431766) (lf 106390194929471083827036192) (lf 3490145)) (node (lf 120407194820755) (lf 9371810785588751548590) (lf 62129856700463) (lf 139650862661696)) (node (lf 3020201989) (lf 1679437) (lf 1153061708313116862) (lf 3020201989))) (node (node (lf 40134925950983) (lf 35737416605737) (lf 123709622395033) (lf 3359031)) (node (lf 85771907383428) (lf 106115288719529) (lf 1603340847951921188) (lf 3211631)) (node (lf 8191075032088930599054) (lf 9445602264933595545760) (lf 62129856716849) (lf 8191075032088930599054)) (node (lf 100616656707719) (lf 7449747535) (lf 1157564758318907584) (lf 100616656707719))) (node (node (lf 92919001325701) (lf 132504104607917) (lf 123709890977949) (lf 3375433)) (node (lf 100615582834823) (lf 4362575917) (lf 1908841) (lf 3187075)) (node (lf 53328528777233) (lf 6912794631) (lf 1007715) (lf 53328528777233)) (node (lf 89464347826477860678565896) (lf 62127843434569) (lf 3211529) (lf 89464347826477860678565896)))) (node (node (node (lf 10000343173) (lf 12685025453) (lf 132505178546321) (lf 3440927)) (node (lf 82209907429036952849072136) (lf 1387141673934684180) (lf 140202699612319) (lf 3359063)) (node (lf 7969822186296669536392) (lf 106115691372719) (lf 1941613) (lf 131951596797976)) (node (lf 123705863938201) (lf 128107132035209) (lf 2089087) (lf 123705863938201))) (node (node (lf 79187223900077411688054791) (lf 12819226791) (lf 1777753) (lf 3195179)) (node (lf 1946329107) (lf 104465886920854) (lf 141302345375905) (lf 3391845)) (node (lf 6936696433977169445004) (lf 70922862567457) (lf 140203907735783) (lf 1638472)) (node (lf 1368103) (lf 7315497029) (lf 70927023743041) (lf 1368103))) (node (node (lf 40134926016521) (lf 62126769446957) (lf 6376104027) (lf 3522871)) (node (lf 2080579607) (lf 12416639145) (lf 108203214782563847118798918) (lf 3375473)) (node (lf 18144022470681) (lf 5167980613) (lf 111225898279995991999184944) (lf 18144022470681)) (node (lf 127005875298439) (lf 7449862223) (lf 3227907) (lf 127005875298439))) (node (node (lf 110511187435657) (lf 132503030800529) (lf 6510338139) (lf 3490121)) (node (lf 819742003801809042) (lf 103916332482716) (lf 62129454243913) (lf 3359103)) (node (lf 53330676293657) (lf 113263121064070) (lf 8523800679) (lf 53330676293657)) (node (lf 8560118009301034123400) (lf 62128917192781) (lf 3375377) (lf 8560118009301034123400)))) (node (node (node (lf 11074117765) (lf 15906218149) (lf 186923151458372) (lf 3326241)) (node (lf 7674638256168252833928) (lf 93694038668630720082395158) (lf 1144036915530023070) (lf 3490135)) (node (lf 32437673631771) (lf 140200686117039) (lf 132507057627309) (lf 105563719991326)) (node (lf 123705863905425) (lf 8560262138234951729288) (lf 115457138711704186097745982) (lf 123705863905425))) (node (node (lf 11208351879) (lf 16040583343) (lf 6510288969) (lf 3326251)) (node (lf 1677893637) (lf 3825655833) (lf 9445746397716005126304) (lf 3359079)) (node (lf 8117414157133615890572) (lf 96718788228421268288176160) (lf 140203907735727) (lf 139653412798566)) (node (lf 56628540153895) (lf 15906513101) (lf 17249067233) (lf 56628540153895))) (node (node (lf 79791760605864921497911300) (lf 62126769446929) (lf 14967070875) (lf 3408193)) (node (lf 2080563207) (lf 12953526425) (lf 128108608413863) (lf 3482023)) (node (lf 35736342749209) (lf 565253) (lf 141303419363537) (lf 35736342749209)) (node (lf 22542605918217) (lf 14966989007) (lf 3350935) (lf 22542605918217))) (node (node (lf 86321394720901) (lf 417811) (lf 8523620447) (lf 3244363)) (node (lf 1253401) (lf 35738356211759) (lf 7584161833) (lf 3473791)) (node (lf 88521357631641) (lf 40136939708425) (lf 7986798647) (lf 88521357631641)) (node (lf 1433773) (lf 62128917192721) (lf 3375385) (lf 1433773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d160ad83010679 0x1d1e1b4843f0859 0x1d261b6847d0859 0x1d2e06e80e30001) (w 0x1d3603080690011 0x180c3a7c6ed0d55 0xc5418f82048ea3 0x1d4e285839c862b)) (q (w 0x1d5603280710011 0x10ba3abc6f50d6d 0x1d662ff85e90d2e 0x11062408441085d) (w 0x1d6e13d80c30525 0x19bc3aec6f90d2d 0x1d8637c864e8ebf 0x9ec08382a30bfe))) (q (q (w 0x10f408347638186 0x14942cd476581b6 0xb9c09847678b6e 0x17fa09cc139027e) (w 0x1da621882e78eba 0x19542ce85710545 0x1a7c2f185e50dfa 0x15b421845e58d36)) (q (w 0x38413d82a28ed7 0x1dbe21d84228edb 0x223b8c6f90ded 0x10ca3b9c0e701d6) (w 0x1dd62c0843b01c2 0x122c3bbc5e50861 0x2f4081477981c2 0x35c220410382d2)))) (q (q (q (w 0x1ce42e5872c8883 0x1cb40c887208ef7 0x62c08c41918e72 0xc4c18e82048efb) (w 0xc760c481188627 0x1cc622984510e61 0x1cc4388844d0e25 0x1a5c37c868c8e27)) (q (w 0x197a3bfc42d0e63 0x170439647818dea 0x1a9a3c2c7430f07 0x1e2637b87878df2) (w 0x1cc4212478b895e 0x17a437285748f1b 0x191e37686468dcb 0x1e3e36286df0d39))) (q (q (w 0x16323c8c7610c85 0xcac15947938a26 0x1e5e37a868e8f2b 0x12a421087998d52) (w 0x1e1c34b44218872 0x1aba3cdc4a90f0f 0x12bc33286af8d62 0x1e04322479d867e)) (q (w 0x1cbc3ca87268f03 0x1cbe181859c8e4f 0x1972023c1d3008d 0x17f4072479f8df2) (w 0x17f63b0865c81cb 0xce433086470531 0x1e86286858c8c8f 0x53a3d1c2690409))))) (q (q (q (q (w 0x193c15047a582fe 0x1ea637c86d68f4f 0xe9431e86a50d05 0xf5421647ab83fa) (w 0x624190835087ab 0x7f42ef863e8f5b 0xc640e782ae8c7f 0x1ec62b984d08f5f)) (q (w 0xeee1cf83bb0741 0x19123d9c2150409 0x1ac432547b58dea 0x109414a87b78d26) (w 0x1eee13d82bb0f73 0x1ef635c86df0d21 0x12c23dfc4d1084a 0xc9410247c18f32))) (q (q (w 0x1e7e3cf86f68f87 0x1a4a3e2c7810685 0x1be435f47c78d62 0x1f2e2c7859c8f93) (w 0x7f23e6c1890221 0x118c26147cf8c7a 0x62c24a84c08fa3 0x1bde3d486f68fa7)) (q (w 0x7da22ec45d0979 0x15123d4c50b03a6 0x4b423047d587ce 0x118613a8350825b) (w 0x191415185e10ca1 0x7e410f85628faf 0x3a400447d98a22 0x1f1414c47db81de)))) (q (q (q (w 0x44a3e2c1ab04b6 0x12408d47dd80ee 0xc0c15047df82aa 0x33406580088fc3) (w 0x1f9637a862a8fc7 0x33408d47e78c8a 0x3a43ed87550fd3 0x45406587548fd7)) (q (w 0x6543aac7eb0232 0x18b437686608fdb 0xf9422f849a8fdf 0x1a6a0a6c153029a) (w 0x1fc637e849b8dda 0xc1c1a047f3885a 0x1aac37686728feb 0x1fe6257838f0fef))) (q (q (w 0x18e43fdc6eb0bad 0x1fec33f47fd8002 0xa423fdc3a50002 0x11fc21647ff84f6) (w 0x19c2401c5791003 0xe24402c68f0dea 0x1ae03581f8900f 0xaec404c27b0541)) (q (w 0x177c2ee480b8af6 0x1784347841e8bbb 0x2036358869e8bbf 0x6ac0f4480f8caa) (w 0x202a409c4ff1023 0x31c211480b8606 0x1404268481588d6 0xc441a748178356)))))) (q (q (q (q (q (w 0x206e3cc84aa9033 0xcf240ec5810859 0x2086149881f8f02 0x86e2b3821b0ac1) (w 0x1db2411c7870955 0x203c152476d8b02 0x36c13d842f104b 0x20a63588676904f)) (q (w 0x7b41c7882b8c62 0x20b612d850307f2 0xc4a304c5e70c11 0x60c1a9835105ea) (w 0xc4c179834e905f 0x12ba418c269040a 0x60c418483387fe 0x20d61ac841e9063))) (q (q (w 0x17662ec85d70001 0x20023d3c5e90f4d 0x20de2bc84230e62 0xd323f2c7e50d1d) (w 0x108a41cc2370462 0xfac2b0483b8d1e 0x159c1df8520907b 0x1d3c31643bf8ac6)) (q (w 0x18ce2f386328e9f 0xe3a32bc5e70cad 0xe3e02c83f90a06 0xa5241fc1290279) (w 0x210606182bf04f6 0x7f22f3c5e70c99 0x18e40fe464d8ffa 0x1ff633f83a48c73)))) (q (q (q (w 0x1ab436ec6df0db9 0x2116258855b1087 0x211e1ac84fd0711 0x1d0c424c5bd0e81) (w 0x191437a86009097 0x213e12d8812909b 0xa52428c68f0849 0x1b7c33a48538186)) (q (w 0x215640284248ceb 0x27a42bc07f027d 0x15c42ce441b8836 0x216e3cb860090b3) (w 0x11a420f485d884a 0x174c2e8800090bf 0x1ca40e887248ba3 0x20ea2e9c2bf0596))) (q (q (w 0x1d7432148618bc2 0x36c420843310c7 0x1b7c31748658b02 0x1d0a434c60510cf) (w 0x10b440084750b62 0x200621c84e106ca 0x18ac42788490b55 0x214c3a186450bc2)) (q (w 0x20fa435c56d0af2 0x15841028521078a 0x105c1d1858b0436 0x1c840c0884f0e82) (w 0xbac38d87370e16 0x12402c805501ae 0xa6440a846306aa 0x20ec428810b020e))))) (q (q (q (q (w 0x17fc31486430d1a 0x1a5c34c85e90bc2 0x1cb40bb886b1002 0x75416982ab0e4a) (w 0xd94432872903a2 0x10e427084df036e 0xb9c219421b8186 0xf162c080db0eca)) (q (w 0x1d0c195886b1001 0x6dc22087211006 0x1ca40e8872509c2 0x10e40618177078a) (w 0x2094219444186ca 0x160406d827b0b17 0x90c40987408bc3 0xc641a7834b0b92))) (q (q (w 0x5dc0b0872d0e42 0x16e42ce480182aa 0xc643a1872d08fe 0xacc39082f90656) (w 0x200408380d101ae 0xa642b6857105d6 0x18a432186fd10a6 0x1a6c2f485e30bfe)) (q (w 0x16aa2f1c0c30d2e 0x1e1439685e98636 0x178c40184410e86 0x74439281ab0436) (w 0xd942e985e10e52 0x1c6421c84e1036e 0x11062f388528437 0x174e211885b020d)))) (q (q (q (w 0x180a2f0c18d0695 0x200a2f1c6610dda 0xa7a301c47f1046 0x209a14fc2a70ada) (w 0x161415942a78b02 0x2fe05f810a9003 0x208e0d5850103d5 0x12ba413c1270275)) (q (w 0x120441dc42f0f0e 0x21962358836907f 0xfe428b85610e81 0x19bc35a838909a6) (w 0x140440186970df2 0x1c943a181ab06b2 0x15862c185a90e6e 0x1be41fc866f108d))) (q (q (w 0x200c2e486970e82 0x1c9416387850e5a 0xf742b0858d0e6e 0x1141b2837707ca) (w 0x2c43ef486b85b2 0x18c442884af1046 0x1bb435886f50d56 0xe2433986770ce2)) (q (w 0x212a339c50106b2 0x1a641c4880307f2 0x11fc3c246ab8ce2 0xfe40278673105a) (w 0x1b2c2eb851d0002 0x19fc10986ef0dd6 0x15cc1d282910cf6 0x2e4064846508d2))))))) (q (q (q (q (q (q (w 0x214420f881709a6 0x1bd4322868f0d6e 0x6ac1ac85010d56 0x16cc2c187370e4a) (w 0x19ce06388648c8b 0x1141bb83c90c89 0x10e40e884e110d6 0xb6426f81b706ca)) (q (w 0xf742b046458436 0x19142c6837707ca 0x138426f804506ca 0x86c16c81d10872) (w 0xd040b387208ac3 0x1bb417c832b0cc2 0x213c2e7862d0b62 0x16cc250833104b6))) (q (q (w 0x64c3aa462d8a8e 0x205412e871b0e16 0x1be4314868d1026 0x18b43c288030d2e) (w 0x18b622982d9036e 0x1c2c39082590fe9 0x1d540aa819302fe 0x197434688150e36)) (q (w 0x200c39686970df2 0x18b43a0884b0b92 0x18b62d9845305b2 0x1a3440a87ed0e35) (w 0x1cb440186970df2 0x114c16c83650f0a 0x11ac0bf871a8c8b 0x12842cb8603093a)))) (q (q (q (w 0x1a74217449d82aa 0xacc31780d10dbe 0x1d0c42585a7109e 0x20522d3c475058e) (w 0x1d5437c871b0d1a 0x169c401849d0d2e 0x1c9432282c70c5a 0xdcc229858d0b66)) (q (w 0x10e42708365036e 0x137c10d82d903a2 0x1be4314449d8ac2 0x2722d3c64f0ac3) (w 0x16042c5409d80ea 0x11ac3e088148b17 0x3840a687208c07 0xaf42d5858b01a2))) (q (q (w 0x7643928239046e 0x9ec0228365036e 0x20c4390414d8e52 0xaa417c830d06a2) (w 0x19fc37585d70e96 0x11a4064872d074a 0x1094405871b08ca 0x1a3432a8815083e)) (q (w 0x1a5c34f86f90d62 0xf942d487431006 0x1cdc1bb83590792 0xb840e6858d08a6) (w 0x1141b281b7029a 0x10e425084e109be 0x1ca42c0827b0436 0x654396414d893a))))) (q (q (q (q (w 0x195440a880b0e36 0x1a7c37c86b10d1a 0x16320e6c8030d2e 0xddc0ec845305c2) (w 0x16a42d583e5046e 0x6dc0a681cd0e86 0x138426f804506ca 0x1274394821b0872)) (q (w 0x1ac432a82a0829b 0xe242d8867705f2 0xd6427e83f907ca 0x16041b2873706ee) (w 0x1ec3f1811a8793 0x12bc392871b02aa 0x1a34353884f102a 0x207434b86f90c52))) (q (q (w 0xaec0228365036e 0x1f8c40a871a8c5b 0x1ec37c81170d1a 0x8dc15081d90c9e) (w 0x9ec02281b705f2 0x61c08c462f8e52 0x18b41ff870b00ee 0xf2431785b108ea)) (q (w 0x162c06880e10e42 0x6dc3c188490576 0x16cc13d804506ca 0x1dca1e4c7290b02) (w 0xc34392872100de 0x34415282a9057a 0x1c6c3f181150236 0x1ac43468655102a)))) (q (q (q (w 0x73434b869f0df2 0x16041e487431006 0x9ec0a685850b06 0xd940db849d0e52) (w 0x86c21c84e1008a 0x7360588114829b 0xa4210dc0ab029d 0x1e1c25342a9903e)) (q (w 0x127616c87548793 0xb842d8c07b0235 0x114c24e462d88a6 0x18be12c8342893b) (w 0xdda04ec2770139 0x163422985a907ca 0xb6417081d88c8b 0x1d0c2d582370c8a))) (q (q (w 0x113439c4645808a 0xa9c394464f86ee 0x1e4414942a78e32 0xa9c21e87188cc3) (w 0x16a423a8365036e 0x16aa153c4e10572 0xa9e27082a70556 0x16342d483e50c9d)) (q (w 0x138426f8045054e 0x13843228743029a 0x18cc0f442a789be 0x137e37c86b48557) (w 0x1ce2322c17f0c59 0x53415387430b7e 0x122c183859c854f 0xb6407682b28c9f)))))) (q (q (q (q (q (w 0xa542b984ce8cef 0xf1621e83c48d3f 0x1aae26b856f0b45 0x110c1b4848b085d) (w 0x1d5629285988e97 0x48608f81210f55 0x1bf237bc6f70ab1 0xc07a47918dda)) (q (w 0x85c13c47df800a 0x85e1a8834f046a 0x108a13cc8050721 0x1c823f1c4310e62) (w 0xbd410247ed81ae 0x12542d647f585e6 0x4fc2378130900b 0x66c1a98219026e))) (q (q (w 0x35c393871e8263 0x11415a413781a2 0x14cc3d5471f8086 0x1d7c1c647278a62) (w 0x155c37686da903f 0x46236dc4d90d86 0x65c067482d8076 0xc01d8119022e)) (q (w 0xacc11b81db000e 0x14942d14831856a 0xe340f184da90a3 0x1adc37a86710d82) (w 0x13141ac86b7902e 0x1c4c27d83690afa 0xae4250858d086e 0x10ec35b47138b96)))) (q (q (q (w 0x1ade2be84c506b2 0xd441a983170fe9 0x8143fa881890cb 0x99e432826f04ce) (w 0x13321c1c3830ab1 0x1e4436147bd8f7a 0x206623a84c08f23 0xd3c1a9826f0625)) (q (w 0x1b1636f86c490d7 0x13bc35bc3690d6d 0x184c37c85f690db 0x47c0468143012e) (w 0x18f433f81fd074a 0x176c2eb86a50dd6 0x5640dd81c10002 0x25e2b086be811b))) (q (q (w 0xb2c396886d0e25 0x1d0428687368ac3 0x8c407781da8baf 0xe6a2fbc2b10566) (w 0xe9c1b0800306f2 0x2a409a8473019e 0x130c08c811b08b6 0x4d620a80770982)) (q (w 0x1ca231ec0710fd1 0xd442fb867f857a 0xae42e581a103ba 0x224045864c8bef) (w 0x50c0a3811f023a 0x484053408982b2 0x185437a85fb011a 0x78c28c81bb0112))))) (q (q (q (q (w 0x16842a8858f06da 0x168c35584d90ae2 0x1ad438086c7099e 0x184c30c86f90d62) (w 0x2c38580c70112 0x1f6c103826d0e36 0x15f4245852501a2 0x20c4102849d098a)) (q (w 0xc440d587210e86 0x8cc33f83190636 0xae422881a103ba 0x168a046c5f705f2) (w 0x190c38082970ae2 0x184c30c86f90d62 0x31c24585250112 0x1d0c2be800b040e))) (q (q (w 0x1f6c17b871b0e42 0x219418c831b01a2 0x6ac33f870b1062 0xbac17c845103ba) (w 0x172c15c835305ca 0x2341a981350342 0xae422885cb0342 0x175c2a385150bee)) (q (w 0x1c4c27787190ac2 0x1cf439682cb03ba 0x148c1b284ec811b 0x1374158411d836e) (w 0x1e3208fc31b0b56 0x15e438d8431018e 0x1d0c3fa83590876 0x122c39041218e6e)))) (q (q (q (w 0x34409081598e86 0x19dc15882b303aa 0x47c28381a1069e 0x172c228858d0cfe) (w 0x34415a41218572 0x1fd409841e3836e 0x185c0444131840a 0x1a6c385871b0dda)) (q (w 0x10c43a681310016 0x45406880e90fb6 0x81c39081a10236 0x15242d14131840a) (w 0x134c40b856f0b3a 0x1bd435886fb0d76 0x2c4212868f0d26 0xd6421d85790262))) (q (q (w 0x1d0439b874302b2 0x141c28284ef0356 0xc4418c82f9023e 0x163433f8121062e) (w 0x48615c84510b96 0x452098c6df0d71 0x1cb200bc119002e 0x1632046c08d0242)) (q (w 0xd42090c5c70a0a 0x9b418942318462 0x81224ec34f06a6 0xd4c188831704de) (w 0xd94274426f869e 0xac2276c1b709bb 0xc4410241d583aa 0x15463f884308a93)))))))) (q (q (q (q (q (q (q (w 0x1a5a2b0c31b0561 0xd6421984d109be 0x1eca26fc4c506d2 0xf427442338466) (w 0xff61fe8390807b 0xe422ebc5dd0001 0xbe41a745dd80ae 0x8c415845f785d6)) (q (w 0x75c15a45fb862e 0x18662bc864e8c2f 0xac2194c3290f85 0x1e7c2d0464f8476) (w 0x1a5e2db8525067e 0x3f234dc4c509b1 0xe3207ec0050006 0xbe415746b990aa))) (q (q (w 0x19a433346bf836e 0xabc11c81528ccf 0x131426d4239864e 0x1d02389c57d06d2) (w 0x26a3a6c70b04ba 0x3da01fc03b007e 0x10c204dc0fb000e 0x1bb436140f78876)) (q (w 0x7fc10182f681f7 0xbde1b4842c8407 0x684361c2c70e59 0x1cdc35b873c8ddb) (w 0x114415c81210a1a 0x4d43a646b789de 0xd4c228858d0a0e 0xae4198808d0486)))) (q (q (q (w 0xe442a984d2826b 0x1bd435886710d76 0x31c212868f0d26 0x219421d83590e36) (w 0x4d412187410e6e 0x11442c684ef0d6e 0xcc404681e503ce 0x23637686c30572)) (q (w 0x1b0a09ac6690c35 0x23633f808d0b96 0x1c620f2c44d0f41 0xe6a046c08d0596) (w 0x1ca20f3c43306ca 0x1cda30dc72101c2 0x171c0f2466986b2 0x19fe15f875a83cb))) (q (q (w 0x1ea2347c0f30f5d 0x10e4401469380ce 0x1aee27987128d6f 0x1d9a361c57d0e8d) (w 0x15f43a446ed8aee 0x1cbe2bd872e8e27 0x213a3a3c57b0fc1 0x112c1c74749858e)) (q (w 0x1d2e06b874a871f 0x1f622f2c57b0bc9 0x10e441b475b84d6 0x4de06d81368ecf) (w 0x1272301c4390c05 0xafc3b1449d831a 0xf5624483d48ec7 0x1aaa3d0c2c70f89))))) (q (q (q (q (w 0x15dc34b46ab8aee 0x137e2be84de8d2f 0x22edc5db0001 0x17ac01b40018baa) (w 0x29e2fc80a6806f 0x7f22eac63503f9 0x18ec0fe45eb8c6e 0x17e633d83a483fb)) (q (w 0xe9231ac67d0749 0x1a0c1d246378d02 0xe9634283a48c77 0x15d21edc68707b5) (w 0x1ba42ba467b8dce 0x165637985948aeb 0x29a309c6f90c25 0x1be41ed40a78df2))) (q (q (w 0x19ee37a867a87b7 0x181a01bc6df006d 0x1bbc2ea46078d62 0x17e637785f88bab) (w 0x17aa000c6f10001 0x1bc431a45eb8de2 0x17c637585f08c6b 0x19aa311c6eb0c45)) (q (w 0x1b4c0fe466b8dd6 0x18de369863683fb 0x176a307c6a50c1d 0x1a9431d45db8d4a) (w 0x184632d86108c77 0x17ca313c65b0c4d 0x196c30f45f38cb6 0x196e167868e8c3f)))) (q (q (q (w 0xf52339c4390ce5 0x13cc26f43d58af2 0x19f60d5869e89bf 0xc043b685fd0671) (w 0x1a060d584d28673 0x1a0e0d587b10521 0x1932342c2f10e35 0x1a0a343c27f04fa)) (q (w 0x7ba341c7b50eae 0x1a3e0d5873700ae 0x1a7e18080e10545 0xa8a352c1d109d1) (w 0x8540da46b18cae 0x74c285869303ea 0x1b4e19482b28d27 0xce617882bb0671))) (q (q (w 0xaec13d86610ed9 0x97c38346618602 0xc7c1a846df8e6a 0x99413685488dcf) (w 0xe422a4c353069e 0xfdc42246e987f2 0x1bbe3cb84248dd7 0x1bc60dd81c10c99)) (q (w 0x812379c1b703d1 0x136237ac26d04ca 0x1be62628525037e 0xe92383c4790f95) (w 0x1a6a3d4c3f107ee 0x11ec25547af837e 0x148c23a85a888f7 0x1c1c3c484aa8f63)))))) (q (q (q (q (q (w 0xa8a3c4c46508f2 0xc6415947b38506 0x1cac190871c8f87 0xc6418d87228e3b) (w 0x119423d471d8e3a 0x1c8e43086a888f7 0x148c2ac472b8956 0x1be62bd86f88f8b)) (q (w 0x1f2e02c83590721 0x27a3ecc1bd0549 0x135a036c07f00da 0x12c23f0c4c50a4a) (w 0x7f432c43f787ee 0x166a187c2e3061e 0x1472258c225044e 0x83432cc5f90d96))) (q (q (w 0x10042fc86888fe3 0x1a2618482a08bf3 0x1a2241bc20d0a39 0x15cc26d46898502) (w 0x213e01984da908b 0x215611382230d35 0x135a436c053017d 0x213a437c3d107ae)) (q (w 0x1314266484f8062 0xed41dc84d290e3 0x21ce1dc84cc89a7 0x166243ac32b0e41) (w 0x21de24184af079e 0x7ba43cc0250011 0x177a434c10b10d2 0x93c3e743b18762)))) (q (q (q (w 0x1fdc1c84245848a 0x15dc29a45df895e 0x7b23fbc59d0b3e 0x1fbe1a081ed8fde) (w 0x1b3c17e85910fed 0x42a3fbc6350f56 0x15ac2cf45e38bc6 0xd043cf856b8b42)) (q (w 0x1686304886c8b3f 0x1cba436c7910ad5 0x1d843b882a30ae2 0x21ee2bf87ae8e5f) (w 0x13d43d783d309b5 0x1ebe0df857f098a 0x16a22f1c5e30681 0x1b2243ec5bd0a6e))) (q (q (w 0x11e43fe46c98cae 0x1e9c31444798906 0x21fe0db82b48f4f 0x1d460858751095d) (w 0x1482440c6a90951 0x1d841514883843e 0x15ec39748858cba 0xeec1b1839e8e5f)) (q (w 0x1cbe181872e8777 0x13a4271823b03b1 0xe8400d839883b3 0x22261b18398910f) (w 0x1cb4445c5bb0e81 0x223e11f8540911b 0x752448c6c9053d 0x21bc25741d5864e))))) (q (q (q (q (w 0xf3c1e584d690df 0x6dc0fb486f90de 0xa9c272489380f2 0x163244ac59709c6) (w 0x100c26048978b92 0x8f404a48998926 0x123c11ec151029e 0xf941bc489b8756)) (q (w 0x227e23a842c913b 0x1f2450c4510229 0xeb2451c0cf000e 0xec01e48a5881e) (w 0xad401d8116807b 0x22a63c38430914f 0x13840ed48ab8956 0x156a022c0450476))) (q (q (w 0x3ac08c44e187fe 0x15aa030c061030e 0xc1c24288ad8a4a 0x14b42c887aa915f) (w 0x10b42b5859d07a6 0xd2a458c75d0ee2 0xc841a748b385ea 0x109414684d0916b)) (q (w 0x138c0a684e4851b 0x1e5c3ab828c916f 0x59c24084ae851b 0x22ee19386769173) (w 0x20d245ec3650d6d 0x442398c6c30e62 0x193a45fc0cd00d2 0x15f4218464f847e)))) (q (q (q (w 0x15e445484ae9183 0xfa61f485409153 0x20ba461c04103b5 0x196237ac2f30dea) (w 0xf541ed42118422 0xf563ae852b06ce 0x135a1edc4550b19 0x231e21788c58f1e)) (q (w 0x136a3aac5770ea9 0x1bd424e48c98f1e 0x232e2e085ac8deb 0x1302466c7bd0849) (w 0x36c21948cf8826 0x1fa603787e891a3 0x12aa469c0bb020d 0x11fc2dc846b02e2))) (q (q (w 0x1edc14948d58872 0x16bc120815291af 0x236620c84be8483 0xa4a46dc3e302a5) (w 0x12642d748dd818e 0x221c44444998a7a 0x1ac635886a08a7b 0x1af2155c2ab0d79)) (q (w 0x68408a48898bce 0x1f7246fc2df08a2 0xafc15147dd830e 0x61c03a811091c3) (w 0xb7c0ca811491c7 0x239e12c834091cb 0x114416f85cb0b19 0x23ae0c784c091d3))))))) (q (q (q (q (q (q (w 0xeea476c1970979 0xc2838375007a 0x23c60c284bc91df 0x117244fc89f0979) (w 0x8dc1a8445d88be 0x124c25d445f83e6 0x235e46b842491e7 0x16be1ef83e10b5d)) (q (w 0xe41f180990479 0xa8a01cc14f0226 0x1254475423d8606 0x23ae12d855887c7) (w 0x17923c5c78b0ad5 0x179623f83030b72 0x12aa47ac0650225 0x7440fa48f78902))) (q (q (w 0x3bc032811891f3 0x229e07788a691f7 0xe8a143c2870cf5 0x74415a48fd80f6) (w 0x6c011811691ff 0x240603d81188037 0x10ec39b4903889e 0x241e0618764920b)) (q (w 0x11a484c76b0549 0x8d42a140478122 0x8d61b686b68123 0xd8a3d1c2630f45) (w 0x57440d490b8046 0x13aa486c46b102a 0x16d441944eb8a6e 0x136c11581c49067)))) (q (q (q (w 0xb5c3c9490f89ae 0xb2415d870e9223 0x2e406485d68e1f 0x86e054821a9227) (w 0x2456201840b0759 0xa4a0abc15711a5 0x59425746878d0e 0x203407b48d387f6)) (q (w 0x16043b680e10caa 0x165631d8594922f 0xb3402a82590bc5 0x24661ac84d08bc7) (w 0x246e0e780ef0569 0x3d248ec04903f1 0x42a056c1cf015a 0x6241a740f580aa))) (q (q (w 0x21b643684d8923f 0xdda230c31b08c1 0x22521f3c4e507ce 0x11442c648958a6e) (w 0x248e0ca834e9243 0x16c2492c2eb052d 0x11a41fb45b1889e 0x247e16d891e87ef)) (q (w 0x200a1efc3df0985 0x141444a49278796 0x24a61b2839e912b 0x1512495c06f0235) (w 0x158e2b1856907c2 0x1be2485c3c11215 0x13c43f044f989f2 0x1a7e2c0869e8df3))))) (q (q (q (q (w 0x22ba0adc15b0671 0x160446843398b6e 0x22be15f89068fc3 0x1a4a26fc43b09bd) (w 0x14043e546938006 0x101e20388a48f97 0x178a22fc26308bd 0x12241ea45e382e6)) (q (w 0x22962c0890887ab 0x22a2468c5790861 0x13d443d490788fe 0x1be62bb86f890f7) (w 0x1f2a349c0670d25 0xecc1d847cb8892 0xf561f783d48763 0xeea1f7c5b9120d))) (q (q (w 0x21b2484c39f0046 0x11a41d2486d8aee 0x6ac268492d88ca 0xa1c212492f898a) (w 0x135c3d8842c850f 0x1ec6360869906d2 0xb8c051884f0c99 0x7a414a8291044a)) (q (w 0x18cc2f38809054a 0x6fc2bf827b0cae 0x7a41058290844b 0x9ec31985e7044a) (w 0x1e9c0f4420b837e 0x15fc27a8855045a 0x176a112c87b037e 0xa94009884f0146)))) (q (q (q (w 0x1d5c3b0829509a2 0x9ec31586290f6a 0x13d40d5857f098a 0x3414a4013837e) (w 0x82e13d85e70416 0x133c1db854d106d 0x7a410586bd09a2 0x1754365801303d6)) (q (w 0x13140df84f50f9e 0x21ec0d5827b044a 0x8961db86588027 0x4c11285930ae9) (w 0x1344267854d041a 0x21ec3d7820b0d7a 0x6fc27a81eb03d2 0xa52105c4c50afe))) (q (q (w 0x9e420f420d8362 0x9e621d8359044b 0xa62171c5c311b1 0x6fc152454d8f6e) (w 0x1d843ae88a48aeb 0x170e489892c8b27 0x13422eac835084a 0x41a365c2951112)) (q (w 0xda426b47698ed2 0x36c08444d7898a 0x1c00180ce8f4f 0x34c1b687fa8f5f) (w 0x10ca41bc8c1085a 0xa9242ac57d06d2 0x23fa141c0dd0506 0xf7c25e487b85aa)))))) (q (q (q (q (q (w 0x88c115855887bf 0xb3c0e885609113 0x19f63ab867c914b 0x15ec13d88850675) (w 0x1bdc2b548858606 0x163c24385988def 0x19b6336837091b3 0x24c625783b30955)) (q (w 0x2162499c3eb0ad1 0x1b0c29a48598ada 0x1a2c36782550802 0x153c1e786350f56) (w 0x100611384af1262 0x14ac31f892d0959 0x89c2dc82570a9e 0x1a2e45b873c8c6b))) (q (q (w 0x197c19f84390801 0x192c3da875d0d5e 0x1c1c2b581670c86 0x16e4242859d0b22) (w 0x1d43844401860e 0x1d438247098e2a 0xce438481d10e1e 0x1c9416482bb04be)) (q (w 0x2054092425f858e 0x1e5c0a38145014a 0x12bc35986a9026a 0x15ac29a83f307b2) (w 0x12142ce85910e0e 0xce6496872a814b 0x97c13080a50a62 0xae40b381f903e6)))) (q (q (q (w 0x18fc12182c70e4a 0x18342f586cf0c82 0x16442b5822703fa 0xc1c2dc84850b3a) (w 0x14ac298873a814b 0x29428785090672 0x89c104863f0872 0xa5c0d285910ad6)) (q (w 0x208416387250802 0x12142ce885902ce 0x109a052c3070b72 0x18fc3d5892d06ba) (w 0x1a2c2988533035a 0x1644383856b0a46 0xcfc32f87970b3a 0xfe439941fd8b72))) (q (q (w 0x6b439342098d2e 0x1e7449882090e76 0x16e419f86650d5e 0x1cd434b87328413) (w 0x14242898209088a 0x15ac05281fd0a1e 0x100414b85910e0e 0x59c41082c70e4a)) (q (w 0x16e4242859d10b2 0x18940e340a5860e 0xb5439441c78bb6 0xbc2eb41fd8e32) (w 0x4cc05b8143028a 0xbc0a240b7818a 0x244c017c1250286 0x184405b80b9018b))))) (q (q (q (q (w 0x12bc49883cf074a 0x1abc32e86130956 0xb1c39240b78cca 0xe9430880c48267) (w 0x1a9c2578931079e 0x31c350875d026a 0x176436840c58172 0x200c1e9836b0a6a)) (q (w 0x32405c82270d86 0x50e242856b018a 0x8262fc82550f55 0x51212fc4af1262) (w 0x4d40928255011e 0x1acc2fa860b0c72 0xf4c019825f0bb2 0x89c0a188030862))) (q (q (w 0x31406480b9018e 0x15ac383859d0b22 0xc1c2dc848502ce 0x183c01785da811f) (w 0x95c35987cf026a 0x2e4064808f0c6a 0x16443838167018e 0xc1c2b582270b3a)) (q (w 0x2dc19f85b9090a 0x1644383856b02ce 0xc1c2dc84850b3a 0xbe2bc8439014a) (w 0x23e289807b03f1 0x199c19e82bb0e51 0x59c183802f0e06 0x1fc426640a58b72)))) (q (q (q (w 0x2de262847b06b2 0x24c41f683f90e76 0x1d5c2428445095e 0xcfc38086af0df6) (w 0x4cc284850f09de 0xbc3818667067a 0x3162dc8167060e 0x9f4256841d052d)) (q (w 0x133c26885eb0aa6 0x7c40e281a50c42 0x1d434d81b7006a 0x1be412682570a4a) (w 0x1cd436f8577098a 0x179c24280c50e66 0x1bf407d86fb0eae 0xcfc12187010d5e))) (q (q (w 0x13bc16382bb0572 0x4cc28985090a1e 0xbc3818667067a 0x3162dc8167060e) (w 0x1c4438b83690df1 0x142428980c50e2a 0xb2437e80fb0a1e 0x1c0c333833d0266)) (q (w 0x16e40b38307005e 0xcf41648718818b 0xc1c01787030cce 0x1592092c5b902ce) (w 0x941b187d50786 0xe842e781d10396 0x23c2c681f70746 0x21b2012c45300f6))))))))) (q (q (q (q (q (q (q (q (w 0x153c2aa8733098a 0x13cc05b408f87f2 0x23c39b873d07da 0x1d5c0fb81b703a2) (w 0xfac01289310df6 0x121438086af095e 0x4cc05280c5024a 0xcfc121833d0572)) (q (w 0xc1c01787030cce 0x165c25085b902ce 0xfec385408f8662 0x23c03a80b78e6e) (w 0x1abc25783eb004a 0x31409284850e02 0xcf415c8133014a 0x1c0c333833f0486))) (q (q (w 0x16e40b38307005e 0x10e419885970942 0x109448983a4804b 0x1494278886c805f) (w 0x17442f6408f898a 0x46202fc05f014b 0x1bda062c19300ea 0xfe42ac412587f2)) (q (w 0xd6414686c08287 0x5162be84c509ae 0x19ec21184590b29 0x119439541c58f2e) (w 0x11fc2b541f188ee 0x160406d8768844f 0x97e17d824484ab 0x9861f683670711)))) (q (q (q (w 0x7ca19cc1ab0529 0x10c200cc1f70032 0x4072433f887a 0x57c06b876881cb) (w 0x11f423b87fc8787 0x10062bc870687b3 0x1d12213c2d70565 0x116618082a30bfa)) (q (w 0x1fea23dc2f111b9 0x36c15144ad86ae 0x133613d8581057e 0xdc2299c1ab03dd) (w 0x46a1b8c7fd0cd6 0x20222a7c1190152 0x30c0844553837e 0x15962e085aa8aab))) (q (q (w 0xa4418482130025 0x1ed42bb827b0aa6 0x133c31487c90ec2 0x13140d5862b0eae) (w 0x230c159401389ea 0xaac26742138562 0x165600981e88557 0xe222e8c4570f55)) (q (w 0x1f9c14845eb86d2 0x17b60d5827b03de 0x19b22c9c0db0b25 0x33408845f58bae) (w 0x182e06e84308bfb 0x1df2306c0411059 0x183e03d844f01da 0x1eaa309c04306f1))))) (q (q (q (q (w 0x1bbc360462185fe 0x18d63c0833a8c4b 0x13d40df81ab0b29 0x18fe03b83a08b2b) (w 0x190613e827f0de1 0x172335c359125d 0x39c47140a5814a 0xcac402466d8196)) (q (w 0x1a2e42282a08cf7 0x1b0a34bc6f103d1 0x14a43d546cf8eba 0x204404b869a8dbf) (w 0x10941af88368de3 0x1c1e0d281f88e0b 0x10fc384c47f094d 0x14643d5470f87f2))) (q (q (w 0x1fcc3aa47118a36 0x1c5e1b487158aee 0x1332399c1ab0521 0x124383473585f2) (w 0x1bba1c8c39109a2 0x7ba39dc0c306b2 0xe92127c1a7049e 0x6f42ec47458912)) (q (w 0x3642eb47818c72 0x14c2ec479d81a6 0x17c62f886388fab 0x156a3f8c2cf06a1) (w 0xbf43e747f38766 0xc643f842fd860a 0x209e06588268fe3 0x14943aa856f09b1)))) (q (q (q (w 0x17f603785fc8eab 0x176a416c0e30bb1 0x5e44734845837a 0xf5c1e685589187) (w 0xf5e07185d6879b 0x175c46ec36f0865 0x21cc20f492f8f3a 0x1a8c236487386ba)) (q (w 0xd7420f446d8c6e 0x72231bc92d074a 0x7260f581ef0446 0x24b2351c05503dd) (w 0xd40f549318f3a 0x6ac1788298926b 0xbbc0d68298926f 0xd6c1b387fa9273))) (q (q (w 0xb4418d82b28ff7 0x1d5435f88ac85a3 0xc4418b82048d7f 0x7ba49dc2b3062f) (w 0x18e2006c00d0022 0x163c1d24011848e 0x15ac2ce83d3048f 0x24fe1e584ae927b)) (q (w 0x92612982490c71 0x1a5a008c2510021 0xcea128c2ef05da 0xdac3fd4253853a) (w 0xb449a469786ae 0xc401481ea926b 0x1c8249ac9350866 0xedc2ad49418902)))))) (q (q (q (q (q (w 0x11b41dc87f29287 0xe921dcc3cd08ae 0x1b921e6c7a91286 0x3742194285850a) (w 0x1fce12e817a8dcb 0xe324a1c31b0b59 0x224a2c36b009e 0x3743d9494781de)) (q (w 0x78434480108f67 0x392008c5d9014a 0x39c00440a38146 0x96c2ad40e5822a) (w 0x156e17f87ce83c3 0xc52344c2750fe1 0x1fc61a7835304d2 0x252618987a30695))) (q (q (w 0x252e18a87a306a1 0xd4c1a783110f45 0x133e26284ce929b 0xba415881490159) (w 0x1f3a056c6d3040a 0x10ca0a4c2ed05de 0x131426842e986d6 0x253e20a84c08da7)) (q (w 0x1c32120c32d0481 0xba2196c0c3018e 0x90c3e242e981c6 0x1d4c00c84e707d6) (w 0x7da386c1d10a16 0x45a3a9c2770a22 0x252a3e2c07b089e 0x17143f882f305ea)))) (q (q (q (w 0x252e3cb87b085e7 0x9fc14982ed0389 0x10941af84c50bb2 0x244c21241c58f2e) (w 0x1cb42e2894292a3 0xc9c19182048b8b 0xc9e4038424840b 0x22ca2a0c8a50a81)) (q (w 0x9a4056480784d2 0x2b618d834d04c6 0x1df2051c0c90145 0x251c39448b3889e) (w 0xbbc0d68290928f 0x4dc38e82b292a7 0x16aa09bc0d701a2 0x171410184910a82))) (q (q (w 0x1ca43f8831b08c2 0x7f448187368407 0x74415841fd81fe 0x4a609489488a83) (w 0x17161a582690276 0x1c7603180eb0221 0x247c1a982690625 0x252622788fa923f)) (q (w 0x12b247ac44f11e9 0xd6421244ad86b6 0x1ce40c581fc92ab 0x22ce03d88b283fb) (w 0x21ca0fec1fd0e41 0x255e3ab8797098a 0x1cb24acc0810369 0x12c419d45cd8b9a))))) (q (q (q (q (w 0x155e29685568963 0x256e1b4881f0859 0x1c840c885cd0d11 0x1fd20c8c4a10e82) (w 0x253443285cd84c6 0x4524a6c1950d13 0x1aea4aec0ed0316 0x13a24afc8550f1e)) (q (w 0x1e4a1f3c50907ce 0x65c4504961889a 0x210e42185589143 0x1c8a4a5c94b1069) (w 0x2582391c8d508d6 0x114c48048d58b7e 0x258e23587e29203 0x1a6a3a9c0790ea5))) (q (q (w 0x1241c649658f22 0x109442d876492cf 0x232646487e092d3 0x25ae24081671155) (w 0x1064261496d81c2 0x4be097889a92df 0x1f0641a83f90f81 0x25c623f85e50861)) (q (w 0x12b22a8c5510c31 0x171c2c644ad81ba 0x1c7407249738a1e 0x18c00440e58316) (w 0x17641ec406f80de 0xf741b183a28e3b 0xf9a1b1c3bb074e 0x152c1c4406380c6)))) (q (q (q (w 0xe2423b84ac8a97 0xda4361871310aa 0x20d2256c58105d2 0x6dc0fa47998f32) (w 0x135a4bbc04912eb 0x148c41e49798f1e 0x20f61b484d70712 0x25a201ac0350be9)) (q (w 0x17d605e82c302d2 0x243a4bdc75d0fc1 0x24b41ce862706ca 0x12bc437835507d6) (w 0x1e5c36286a7084a 0x189e34c869d0eba 0x6bc32c82fd1161 0x10943df88cd0d1a))) (q (q (w 0x8d441b863b06be 0x11fc2bc84690c4e 0x6be262817703e2 0x8541f380030369) (w 0x257c0d28974846b 0x8d40fb462789be 0x11c41d6423583ea 0x107a41bc46f0cb3)) (q (w 0x98449647bd8f7a 0x22c6337826090df 0xcd41dc490f87aa 0xba41b5881e866b) (w 0x207c3f0495f8b02 0x1b1438086aa903f 0x14c4216869d101a 0x252a298c36d0912))))))) (q (q (q (q (q (q (w 0x11444b946ab898a 0x20f428b87bc9297 0x1a343e48359098a 0x1ef641a86910cea) (w 0xda433489670c4d 0x1cdc42a869d0cea 0x259e22987928c4f 0x137c34c8797050d)) (q (w 0x13141ac843b10aa 0x12240168370850f 0x1a64084833f0866 0xc1425849738c02) (w 0xa6449c81b10d0e 0x197c37d86950bce 0x155a182c4250dde 0x13408444b1849a))) (q (q (w 0x1cec182860101b2 0x1d12026c2c906b2 0x155e4b9833f125e 0x65c3f487db1141) (w 0x114405880c70e36 0x18e03182348df7 0xa1c39e850903a2 0x5642a8473b86f6)) (q (w 0x1cec39b860f0e42 0x1c522a8c7430af2 0x1f14245890906ca 0x1cdc0fe851300f6) (w 0x1cf429281450e77 0x1ca42a880d110f6 0x11443a184a10576 0xd6431284d68e8b)))) (q (q (q (w 0x21ec39e85250e76 0x1ca437d855101a2 0x11443a185790942 0x62c49580e48aa3) (w 0x88c1af81c681cb 0x1bb4212833b0062 0x197c3a382a30f66 0x1ed43b087710f8e)) (q (w 0x2c414986430c96 0xc0c3bc872101ca 0x7743a2855104f6 0x71e22887430af2) (w 0x56439e80ed10f5 0xa3434c843110aa 0x15463a1857906b2 0x22b40d288f90e79))) (q (q (w 0x20342f38701052e 0x56418384310d42 0x144c307807b0e42 0x1d0c2bc85510e6e) (w 0x154615d87290df6 0x122c183887f011d 0x1cf4292814503fa 0x1ca42a880d110f6)) (q (w 0x5163a184a10576 0x5641cf83650859 0x19a4289860f00f6 0x1d743e3842506aa) (w 0x1bec14986430c96 0x7f622887430af2 0x88c1af82570c99 0x1ecc212833b0062))))) (q (q (q (q (w 0x1f1c32f87470546 0x190c32587b50ec2 0x1c8407280b10526 0x7f439483030ef2) (w 0x15c42b78591028a 0x11443a18579038e 0x1efc48186688063 0x1d14394856f0fb6)) (q (w 0x1fa415d82890516 0x516342819708a2 0x46445080cb00dd 0x1c820e3c19708a2) (w 0x1ca418187790ee6 0x1fa40a281c70fb6 0x11440188685032e 0x150a018c7430af2))) (q (q (w 0x1a940ea84e506e6 0x1a6446e414583a2 0x30c2bc86ef060a 0xf741bc41d58592) (w 0xd540fec39f0746 0x51439e81d50447 0x3c4079800900e6 0x15e4061804d0e6e)) (q (w 0x5641e141d58e86 0xa263a185790e42 0xbe40db89650dd9 0xc162928801056a) (w 0x1cf418280d103a9 0x1cdc289844d028a 0x171c3a085b3009a 0xb2414487430af2)))) (q (q (q (w 0x40a026c5bf0186 0xe9423680490f3a 0x1be41b2836d073e 0x144c22681450e7a) (w 0x21cc1aa866906be 0x181c3e38423084a 0x192432587c90262 0x15bc2c782930c86)) (q (w 0x1d0c250804d0ae2 0x1c6406182c90512 0x16cc2e387410062 0x148c273404d8b7e) (w 0xccc39e859b03a2 0x10cc083862706ca 0x18243ae87710af2 0x1cf434a868d0a12))) (q (q (w 0x1cdc3348287084a 0x40e16480c30af2 0x10943df82850d19 0x24039822303ab) (w 0x131418280f101e6 0x1d0428981450e7a 0x16fc3a185790b8e 0x176425886388447)) (q (w 0x1b7414a820d098e 0x1a5434885730bce 0x10940ea80d301b2 0x160c11186690206) (w 0xb2414487430af2 0x1d0401887190186 0xbbc2df85b30b8e 0xe0a081c04d05da)))))) (q (q (q (q (q (w 0x424219824d0a5a 0x1d741ea86dd0f56 0x1a3434885190c12 0x19a421288cd0d2a) (w 0x1a6a0eac5790e6e 0x18243e4810912ee 0x1b2c34a868d034a 0x15bc2b880c3084a)) (q (w 0x12241b688c6841b 0x1d742ab42238af2 0x48c3468797014e 0xe9423686110846) (w 0x8341af835d0446 0x144c0a2873d0a4a 0x15e425081d506f6 0x30c16482890282))) (q (q (w 0x15c43a080310e32 0x29e3a1858f0ade 0x108a091c79d0749 0x1b043cb895708da) (w 0x14940db85310d36 0x200439e82b505f2 0x163c05380d111fe 0xbc417782ed0206)) (q (w 0x1d0c2bc84a1009a 0x1d0401887190186 0x1362d985bf0b8e 0x1b7433f83350845) (w 0x194c0b487b50f2e 0x13343b187770ca2 0x1ca418180db014f 0x1c6406182c9009a)))) (q (q (q (w 0x1d0425085b30062 0x16fc3a185790b8e 0x36c06180a68063 0xb8439487190606) (w 0x15e401882b905ae 0x12842d987430e82 0x7da018c5c70b7e 0x7441b984e50122)) (q (w 0x21e4494404d8d4a 0x7d437c80ef01d2 0x1bf40db80fb056a 0x131429288ad10da) (w 0x13439e409180f6 0x1c840ac83070122 0x144c3a087430c1e 0x1f5c149404d80f6))) (q (q (w 0x39445980b101a2 0x65c316409184f6 0x198422c80b10e36 0xaec04887210c36) (w 0x22048c72904f6 0x153c1dd80a78086 0x1a140e381970fd2 0x13439483030122)) (q (w 0x1c642bc851300f6 0x16fc2d98743120a 0x13621e84370b8e 0x134048c2e10e31) (w 0xf9a018c031087a 0x814213404d83a2 0x40e3f4800881f7 0xb8422880eb01ce))))) (q (q (q (q (w 0xf4401a4145830a 0xd62198431054a 0x41a0eac1930c59 0x8bc3d541f5909a) (w 0xfbc0a3856b079e 0xbbc176846908ca 0x59c18381350e02 0x1a84406802512d6)) (q (w 0x34407684310e42 0x28c377420d88fe 0x189c4ad86990052 0xa61bd83590d86) (w 0xa4111c9010e6d 0x3fc012872102fe 0x1b0a014c47f05c2 0x1c7c004422f92f2))) (q (q (w 0x45c48480cd0196 0x8bc39b845300f6 0xa417782ed0e4e 0x11ac23484650e36) (w 0xa623f829b05c2 0x1d9a117c0c70e45 0x45c058890906ca 0x1cc439b845300f6)) (q (w 0x83447f873d0052 0x173c3a1850f08fe 0xc439c83310b66 0x754385428585c2) (w 0x12bc1fc83ff0e6e 0x1c6c3ae80cd0d4e 0x12040b3890d0862 0x3b40748721128e)))) (q (q (q (w 0x28a0eac29b01a2 0x1094219884f1172 0x1e5c3ae87c90d5a 0x211c338866f0cea) (w 0x13141ac83f906d2 0xf7400d83a2850f 0x242438f837906c6 0x144c229807b022e)) (q (w 0x23fc39e82870e6e 0xa6c142884903aa 0x3fc01887390b66 0x5e43fc401b85c2) (w 0x2dc385804906ce 0x244c4718111125a 0x1ada0eac37b0162 0x1d74142c5d7127a))) (q (q (w 0x1f1c34681b10e02 0x11a40ea84250f76 0x374068830308fe 0x5fc15d897101c6) (w 0xc161ac822f0e36 0x129c11583f50fed 0x254c2b5840104c2 0x1dc433a86a90e8e)) (q (w 0x1a443cb86570bce 0xc1441a86950d1a 0x11fc13d82bb06b2 0x5fc11183058606) (w 0x8bc068861b0e36 0x173c3a1854712e2 0xc439c83310b66 0x6c39482bb05c2)))))))) (q (q (q (q (q (q (q (w 0x257c015858a8447 0x1d7c218402b86d6 0x176449683d904c2 0x11a405c80c91226) (w 0x98417d8620845f 0x6b432b86750546 0x10943dd86950d22 0xac2348465045e)) (q (w 0x6b615d827b06b2 0xbec17f85f100b5 0x2415189530016 0x3ac07386570bce) (w 0x894390869502f2 0x6b44b588350f82 0x7741ac83f90056 0x34413d82bb01fe))) (q (q (w 0xd941ff883a8057 0x64c1dd84810e16 0x18b407e872102aa 0x114c28980d10c8a) (w 0x334053405b80f6 0x144c02d80a91212 0x11ea02dc07b08a6 0x9ec15d88150f6e)) (q (w 0x16e02d873681fb 0x1ca407e871b0056 0x32438e81d4845f 0x175c43741d588d2) (w 0x1eec34881b10cea 0x38c0bf81d5084a 0x1c6c0d6861b01ba 0x6b61ac872901fa)))) (q (q (q (w 0xd9439e80470011 0x1c2c1c484ad0cda 0x1243ae86750bfa 0x1a440aa81790e42) (w 0x1f044b682250d1a 0xd641fc81ad106a 0x11e39480fd0e36 0xffc390861b107d)) (q (w 0x1c2c0aa817f06ca 0x45c06281191212 0x1cdc289845300f6 0x3f438d822f008e) (w 0x6c39482231092 0xb8401887390b66 0x6cc19482b08037 0x3a4037894711f2))) (q (q (w 0x1ca428481d111fe 0x15f42c087430e7a 0x6e170801b0af2 0x1c3439e836f0389) (w 0x19a41b2800900e6 0x10cc07880f306aa 0x1b74390884b084a 0x1ff43da87970eba)) (q (w 0x1814240847f08fa 0x1da423486010bfe 0xb2406885d3020e 0x5dc2d980c303e2) (w 0xc439c801b0e32 0x1e3436140c585ae 0x1d7438240fd86b2 0x42c30085ff0f2e))))) (q (q (q (q (w 0x77423481af0092 0x11fc3b480d903e2 0x1cac0bb80c30592 0x1cf407e8737035f) (w 0x1d0c47f850f08fe 0x30c19885b30b9e 0x1ce400d871902ee 0x31416b829b0062)) (q (w 0xfe41b48326838b 0x1e5439041d586b2 0x88a112c4810447 0x30c16482250786) (w 0x1c6416b80c5038a 0x31601887390036 0xbfc3da89390f55 0xed41e881c585f6))) (q (q (w 0x9543b185d30c02 0x36c4578969078a 0x7c416480c50e52 0x1c640bb85b30186) (w 0x31601887390036 0x1e412184e10e15 0x132c33488f903e6 0x1b744298425034a)) (q (w 0x180430287b50f2e 0xb5c47f80d1020e 0x1cf4394850903a2 0x15e42be85811096) (w 0xb240bb80c50ada 0x1ce400d87190186 0xe2200dc0310b66 0x5fc2fe40c58ebe)))) (q (q (q (w 0xc9e0db82a4845f 0xcd607880f30011 0x12041b6c301122d 0x10e439c43838576) (w 0x4ea00dc0310036 0x4f2018c5c50296 0x4a613483490252 0x620a5c6570999)) (q (w 0xed61a487f50396 0xc41a5801d0251 0x201c07d401d876a 0x1dea018c2dd0632) (w 0xf2436141298036 0x6c396434b87f2 0x118c42b870a8793 0xed439b870f11a6))) (q (q (w 0x1fa4066858908a6 0x3a407689470e42 0x1d0416e85b30536 0xed60ca847f0b92) (w 0x1ba41c4802d0ba9 0x1a643cb8669121e 0xfe41bd869d0cea 0xed402d8741005b)) (q (w 0x1e5c35388150e36 0x34421886990eba 0xf242e487410b66 0x6c3c2847f0e32) (w 0x15bc462405b8252 0x1c5c1b486c3076b 0x20021e7c52508fe 0xf3c39b8901068e)))))) (q (q (q (q (q (w 0xb742d988ff0e7a 0x5ea1a3c5c90e82 0x1aa437484af00a2 0x109434887970cea) (w 0x1fec30f89130bae 0x11ac2348465125a 0x20d2028c36707f2 0x1e6425343dd8f2e)) (q (w 0x374070805107cf 0xb4218842d05d2 0x1c6a028c47f07f2 0xc740ca8721121a) (w 0x1cdc229807b1202 0x16c1a3872900a2 0x1e143a0871908fe 0xb74094801b0b66))) (q (q (w 0x2202dc3c90b92 0xc640788183003a 0x25640fc401d8cb6 0x1c2c1398199013e) (w 0x12bc419804907d6 0x1c843ef8161020a 0x1cdc38d8513003a 0x118c23586090d4e)) (q (w 0x1f8c350875d005a 0x3fc16e80d1067e 0x1e1423f87410186 0x16cc1e485c900b6) (w 0xc200ec1290036 0x1c0435f40318306 0xba634e880d0d8a 0x2054235816b1035)))) (q (q (q (w 0xba406b8430863b 0x23fc018873d0e42 0x1c6c3a082dd003a 0x16c3c2847f063a) (w 0x6c09483c90b92 0x9cc449401d8b66 0x1cdc38582a50a26 0x1a8401681750cae)) (q (w 0x36c15f833f04aa 0x11fc00e872904f6 0x16c06187850e82 0x6c1e482dd0b92) (w 0x15e43c2401d8252 0x1dea00ec01b003a 0x6e00d801d0872 0x180a00ec3450b59))) (q (q (w 0x10342b4402d82de 0x23fc079804c8063 0x4a6170894a80b7 0x235a174c80d067d) (w 0x1134467434586b2 0x9ec0618344868f 0xf260af8106868b 0x16a1fac4750ed5)) (q (w 0x145c466405b85ae 0x16c39e84c5107a 0x1a3434887c90cea 0x258439b8669084a) (w 0x1d0c2bc850f05ae 0x1241b2839c80b7 0x1f8420c83550cd2 0x203438584250212))))) (q (q (q (q (w 0x19540b987970c0e 0xc0c26687630ca2 0x15e402d872901b6 0x143c00d87430512) (w 0x4a438c80c30592 0x1944231886080b7 0xccc38584cd05c6 0x1742171c0c302e6)) (q (w 0x174c17f835706ce 0x1d8c4b483c504aa 0xd1417782ed05c6 0x30c16483470e6e) (w 0x11ea171c0db0b02 0x41c38d86010f6a 0x36c1718155030a 0x125433d872904f6))) (q (q (w 0x4a438c80c30592 0xb5c4b0866885c7 0x1ca413d869e8803 0x1e5c3b084250802) (w 0x57c08386010bfe 0x16c171872101ae 0x1cb438c82c90186 0x163202dc01b0252)) (q (w 0x1be43a142e38a12 0x1a343cb87c90f62 0x15f433486fb084a 0x13144b0873706d2) (w 0x11442c685090e7a 0x203c34f440185c2 0x5140e344198eea 0x39405888d70d0a)))) (q (q (q (w 0xaec13d84190e42 0x19a41b484010e52 0x163439b85090e7a 0x1c64170845112c2) (w 0x16c00d872d0e82 0x13401e823481cb 0xf628482d703a2 0x5163b087351009)) (q (w 0x1f820e3c49511e1 0x8d63ae82a509da 0x10062bc852509ad 0xda426b854b1199) (w 0xf439e857d098a 0x1a3434887c90cea 0x25843348737084a 0xccc0a5441985ae))) (q (q (w 0xd1421289690d2a 0x52e16480c306b2 0x5cc23a894f0e15 0xc0c3b1877702aa) (w 0x36c2c082c90b6e 0x190c0a28720868b 0x516061867f0cc2 0x109e0af83010ec5)) (q (w 0x71c260846f1229 0x5143428495030a 0x1c8422683450e86 0x5162c080db084e) (w 0x1ca40a2814b0e6d 0x30c39687410832 0x16e00d805b01ca 0x1a6a072c32b0ced))))))) (q (q (q (q (q (w 0x148c0db88c10f1e 0x16ac15880d108ea 0x15f419587950b5a 0x71e1708966828b) (w 0x1cc43a0850f0051 0x11fc2dc83cf041a 0x1cdc396805b0e72 0x71c01e873d0afa)) (q (w 0x1b3c45840298036 0x1e5c24080df0baa 0x189c0a287b10e42 0xb8402d87390a1e) (w 0x13142be86690e6e 0x6c0e3803d0e7a 0x1d02014c0290e86 0x15f4014888b050e))) (q (q (w 0x1ce414d803d0e7a 0x71c39b872d00b6 0x6b2014c01b0e32 0x143c31387bd01a2) (w 0xb84396805b0e72 0x6c38c81c70e6e 0x6b601487290b02 0xae3a0802b008d)) (q (w 0x1cb402d8739035a 0x1c640e3873705c2 0xa439485810036 0x129406286c2835b) (w 0x16e43a186ab0946 0x16c39c8369035a 0xa439485810e5a 0x1c640e3873706b2)))) (q (q (q (w 0x34402340c58036 0x16041708971060a 0x1ca41c187210576 0x1cdc02d87390052) (w 0x1cb400d8719038e 0x1d0c44a802a808f 0x1cb402d8739008e 0x1c640e3873705c2)) (q (w 0xa439485810036 0x1d0a014c0c50e7a 0xa42dc888b112a 0x16c39c80c50e7a) (w 0x7543a040298e5a 0xf41ed873d0a1e 0xdec0a5872905ae 0x1cb402d87390036))) (q (q (w 0xae01480c301fe 0x5dc061847f035d 0x12041e140478afa 0x1d0c2dc8046818b) (w 0x15f40628721028a 0xb24061805b0e72 0xb5c14d872d0052 0xac39b85130036)) (q (w 0xc941918288808f 0xe4c47c81f70466 0x1cf40e886a50562 0x6c16b8911008e) (w 0x1cb401482c90186 0xae01587370a26 0xd741e884770389 0xf1412a87630c02))))) (q (q (q (q (w 0x160406d88af12d2 0x30c0158729008f 0x1cb401481770592 0x20ba014c05b0e72) (w 0x66c179402b8b9a 0x3163fa87f080b7 0x46405880490d71 0x51622881a111be)) (q (w 0x52e0ca87f506a5 0xd42062c1950189 0x316062831f04c6 0x159c1df83950eb5) (w 0x34419687e28337 0x2b415984750fea 0x6b6230831b1286 0x250c2f481cb07d1))) (q (q (w 0xfa446541af8ac2 0x9a413183150aca 0x8364998390838b 0x744352839303ed) (w 0x6be45281ae8467 0x6dc2b4888303e5 0x131426c83a7080a 0x9d40d6873f0a8a)) (q (w 0xa5a0d6c64f0a46 0x41417580490e0e 0x118409b8155015a 0x6b42b6857d0e7e) (w 0x182407f83310466 0x1a343e486950bce 0x9d40cd80c30846 0x4de16e81ae815b)))) (q (w 0xbac17c8155069d 0x3444068854835b 0xda420081450d8e 0x1d04284873d0cd2) (w 0x1cdc16e812911d2 0x28b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(6,89464347826477860678443013),(8,28318010481231592109362026169226212608950256320516),(9,10957937993564757090345),(11,7969822190145161576581),(12,8560118009301034123397),(13,17248362600),(14,9445881505703014146225),(18,572010483352567839),(20,105564458516568),(21,77378373749830215053598877),(22,576514083986317329),(23,102762015477536400832233478),(24,77380144848956864352297136),(26,3813849398691900482403593650113535400504082436),(27,128450951049373550557331463),(28,4503229785279919867520021058207892),(30,127007016280233),(31,6494006103054195196039),(34,131404995559591),(35,240186966387724256572365545492),(38,1040441477367668870),(40,174245675751557717948156127597612002369560),(45,9408852893623251181725),(47,21762140573662811898560516),(48,7969822189595405721735),(49,70126220834231637832417433),(53,70124486732194071404748933),(54,62871559003799854209179781),(55,92919001399433),(68,5801001898111737049873366395265028),(70,15099961385),(71,38690312209626244867145766),(72,12416524312),(75,2941225),(77,100066162573463),(78,72845455238512379174199438),(81,1992383481145135898630),(82,21761550277852453192908804),(83,109411541598340),(86,1569455792650897371503057593694421759476358935159119462425),(91,109960827248721),(95,84628054252200188107096069),(98,633902376256387101061033468057),(114,140200014766233),(122,693273020434064477219409002513),(123,1540295950055579670),(125,824253301151490198),(126,3800466180030975254548),(129,534845713794706710874597507206),(142,127001042673703),(143,77380661344279578776371383),(144,1085494518890561720),(145,3320765255821773955076),(146,21270224078386015904499766872292966448),(148,132506252026009),(150,999920078253432979),(151,557139212270719283052967755910),(152,3481957),(153,11274821689),(154,3547423),(155,9445881515598618747049),(156,544759509646406076895413289100),(161,911162558709727164257830248496),(162,557133471090606260073416949848),(164,222105711386670),(165,77378373727307819205763225),(166,127006949040225),(171,84628054252199638619856918),(172,17046945887),(173,292764215570325533),(200,68009198620786991022211102),(205,5192893617573409715535267241525417),(214,9445602261626671046689),(226,9408920467959230898345),(227,140750978621593),(228,49187399129987718734583325122975825926),(230,7969822190145161576469),(234,34155991790804699611471892),(236,8560329690579020873862),(240,911162558709718157057434591273),(241,101167350997015),(242,132506252288184),(243,6937118937417401663127366360825878),(246,97020134199069293020495880),(248,4722803382067185057812),(250,93392766444406249623830548),(254,70126184012810432111771782),(257,42540468436697594247260477473874772022),(258,105015642783903),(260,18611017558423014092934938014148599854),(261,886454532439265270389927125028),(262,266420790077967077047208614461482521132757624596013124),(264,4132561614353581309989),(265,8486358059002946240680),(267,5192891141994123632034088530215056),(269,8191075032088595030158),(273,1148519072331382814),(274,9408668240538688561247),(275,14093889002892771991614),(279,55616823417928518548504709),(280,77378373754333815083688096),(281,574474001701291445070431912105),(282,562197982444317999143465815863985235501078),(284,67102172214685994126139542),(286,767561212105432901075004178454),(288,77380661294709194334920854),(290,1819489987478298665),(291,1837538475210555468),(292,1783487578738401321),(295,89464347867014655639887880),(296,402911604487585484466397438447975877722116),(297,6490688005465850023271882746552343),(298,28413003640132576336879636),(303,14905261980171404451881),(304,99135754568064471581401156),(307,77380144655275690619568285),(311,77380144655277889710121120),(316,468424944150716424),(321,11437512781245968597011),(322,4259907860467520954612827005949151120778641412),(326,15385052985716988477497),(335,11437260579666835849238),(339,127006949040254),(340,316932297389292600005572722720),(341,267426484172766186153988898852),(360,1148524020133732502),(369,1153048512696877225),(371,2810137),(372,1932109117636419606),(379,12618104427804520808521),(382,1819524072808636460),(391,38083524784862568542208030),(393,106115691282591),(395,106115691372716),(398,4722803383716452474905),(403,93697912764109926076661782),(404,140200551833772),(406,10470227989),(410,100615985488004),(412,1387139474911469588),(415,1540295950055186454),(419,9445818456959444656288),(421,316946806011927643679605063753),(433,8560262141533687447684),(438,3468316684368080199711),(440,30830929165428868883472390),(455,99136086609449551411879961),(466,224306412503116),(472,229254080634957),(474,103669927462481820430164038),(476,7464243680949863532641365692645404),(477,8560262138234951237764),(482,2582796402137187426324),(484,693273020766173423990835691540),(486,67798092028711659381631302289832058928),(490,15237582624165078884425),(491,1842002485707948036),(492,217709812637772),(494,229254349127753),(495,9445746396616225054880),(497,77380661308242536426627217),(499,38689205319407381657550921),(503,38386973837475527985987606),(506,1540353674013204502),(507,106390195001530327132381216),(510,812122821762932697843544236040),(515,132506252427473),(524,633893308943737525083537342484),(525,39881383643391652943156546327947608200),(528,29319919527915765629190164),(531,35666558598352747964342294),(544,1950089428332740633),(558,9445746396066468855963),(559,633895424932924320242417828000),(566,3542193746400837730332),(572,1783495277937418316),(573,1387144423116521501),(588,9445881516149314142367),(589,3449175),(590,9445602263833815277713),(614,170428463505433),(615,1603340847951962148),(617,1603338648190296100),(622,127558852329543),(623,56629748072470),(629,9408924972660920205478),(630,127558851551271),(636,13208440776058034642985),(664,38387748672796863752691774),(665,10920940896786848227336),(670,8560262142083645120710),(672,1040435979876753577),(676,77378373745326616365760657),(678,1535760462040563732),(679,7969822190145161552008),(681,93696104915640006732079145),(682,10330573028832560988168),(685,14905261980171605827628),(688,1148524020201087142),(689,633902075796053850299794063534),(693,14093889002892771967038),(698,767558491468895913001336774678),(709,26598950827923980239028246),(713,124825059259443876909596697),(714,4685936896273862230057),(719,2596462899286320620911296640319520),(720,130869466852464702311833605),(723,2548009),(727,1153061706366836926),(728,68009493773195773224362132),(737,436900296380293126),(745,27808540730312616896020500),(747,224851335888900),(748,218254266122244),(749,222652312633348),(750,812120101089506725772176728081),(751,21269757543346214365297005674463756296),(752,58337681405931764137058449),(753,316939248823444847516824272913),(754,103670074941834075698552854),(755,3547445),(756,1153061708312879287),(757,99135754595086069412732996),(758,31434285171501022612627464),(761,3350793),(762,3246933237485361405977),(763,9445602261633180622909),(764,33853243727977340482420752),(765,9445602261634725044384),(766,55616823422432118175875205),(769,576514083986341917),(771,3514649),(772,3547417),(773,12618104422856315559955),(774,7969822193993922060423),(777,126457663250583),(779,1040432681274491015),(780,14093889002893577035807),(781,12215107607),(785,3252519),(787,574464631308560163655587135510),(790,905316444572688532),(791,792320313167218020417991344145),(793,3547433),(794,93394242224481038057799728),(795,15054074441352654553166),(797,222657145061452),(798,65289410679057909577621637),(799,70125667467947571359719569),(800,3800258986957171122180),(803,160950945671164979304068284436),(807,131403989049519),(811,3547447),(812,1013431426824650909),(816,292766964819157012),(819,3547457),(820,1638469),(821,1603338648861351977),(822,55616823417928518548480145),(825,69825498497053),(826,3481929),(827,104465886863513),(829,1153061707440382111),(830,126041880375620434666004500),(831,169328817659929),(832,1603340847951675433),(833,15385052969222434914345),(834,10469515325),(835,762589200153330994804407975940),(836,77378373727311667160940701),(837,59489240650537402473281080076882337830),(839,89467889817517193542574097),(841,1040442027190591623),(843,405364103403053074),(845,13208400242012188368934),(849,732891937394506634678811959313),(850,1044962120432017577),(853,633902373489015165745963401289),(855,3514721),(856,103669742742809814099181590),(859,188025011970118),(861,196819494182950),(865,1540287703919870025),(866,3481959),(868,2941239),(871,1860043277463175241),(873,1603338648861311012),(877,21270041536699583187071434083579330598),(878,3481969),(879,279808000370424894123485380652),(882,12618104419556572717075),(883,77380661164109754017374368),(884,812122821762973238486863740936),(885,21269940112270350741253668589684523040),(887,229254080528404),(888,292187098568775816061250773030),(889,89466672332408328712167460),(890,9445602261633114284177),(891,2596462900193605457090606491222064),(892,1612358493171146822),(900,106390195064580722184093776),(903,106390195064589518612693065),(904,4169455102501000265774),(905,1540287703919820879),(906,316951037953344632224653967430),(911,109413756493959),(913,4685909892268954984468),(915,38387490413869084560539692),(917,38689205319407381657157652),(919,1022577162761848144025352593430),(920,3800466180031243812937),(921,1387141674337452073),(932,1333127616471048230),(933,12618144960199757389849),(934,131951059410985),(935,2892073),(936,21269615559049534883906320337264082952),(937,8892235968219517862033),(938,63477898218318878034939240429684244518),(939,3416421),(940,1265563178243768342),(941,633898146676301985933656662152),(942,3383639),(944,3383607),(945,35666558584841949149339670),(946,10330428913095199105044),(948,292182262274989864807676690452),(949,1540282755513212950),(950,1396149973103861791),(951,186923151335444),(952,3383679),(953,87421443301508),(955,2596462901704172363723346419310614),(956,316951037805658067101754515487),(957,17247764544),(958,68010047175512486482985096),(959,1535792350428332102),(960,143617668984422448746939432964),(961,17249067072),(962,17248010304),(963,2892119),(964,316951037805698615443466993696),(965,2596462899286431431994423353262112),(966,188572150300692),(968,3137895),(969,1153040265353035945),(970,1148519072331456662),(971,3416405),(973,103668968123693699798007840),(974,224851805790212),(975,3137857),(976,38689795484595755828903956),(977,106115355779241),(978,67101249760377172994998414),(979,84628054252212832490913800),(980,1837530776884428881),(982,77380661164109754017243289),(983,10470203527),(984,8438116297492583911527802901037129),(986,3416373),(987,2793781),(988,3246933232537223594004),(990,5192893615755814619503877564334153),(991,3837364168478144364564),(993,869295895434485910),(995,3514709),(996,3383655),(997,1477224663141916697),(998,58337459914381446253543560),(999,222105241501740),(1000,9445746394416664543325),(1001,77380661308242536426627225),(1002,14646899455855209553926),(1004,767558489734897463723628347399),(1005,100615582834820),(1006,65289410566464070132859025),(1007,86871620378757),(1008,1540279455770402841),(1009,4353854990343867645972),(1010,2793769),(1011,2531625),(1012,65288783422205409042309253),(1013,534850852282945979700842012823),(1014,10603405335),(1015,21269757464108379263739997547835686920),(1016,77380661164111953577451680),(1017,5841613759645180657457954581348376),(1018,106115557081245),(1022,217709342736460),(1023,1387141674337493028),(1024,141299996352662),(1025,1540300898059354182),(1026,1153061707440439455),(1028,11437512784544570728486),(1029,1396185707835744294),(1030,3514711),(1031,2810167),(1032,10920940896786848227366),(1033,10920981429183494561830),(1034,186923487002653),(1035,1603335348313161769),(1036,9445746394416664543327),(1038,1540282755513368631),(1039,257518127232930543143458381832),(1040,316932297389292600005572689940),(1041,10920801285197929955336),(1042,103669742715787666243502102),(1043,66497856775239681491280019),(1044,3514697),(1045,2695465),(1046,1787959290179502084),(1047,9445602261634255151261),(1048,569520428118450452135226318998),(1049,871548175221081539510446325777),(1050,186923151458377),(1051,123709890871453),(1052,9445602263833815408807),(1056,169328481959961),(1057,106692426456441132325404720),(1058,14942110420226847948804),(1061,17248010352),(1062,2531609),(1064,945824577910340335369708093502),(1065,1387139474911428633),(1066,1540287703315718166),(1067,66497856775238581375606917),(1068,14093889002891697963059),(1069,2793753),(1070,154487289839636),(1071,1531277205526126660),(1073,2810165),(1074,77378373727311667630702749),(1075,3481897),(1076,17281748935912820717339926705188536328),(1077,77380144655277889709932703),(1080,1603340847951962180),(1082,140200551833630),(1083,63477776523861256272513163484692340768),(1086,140203907670238),(1088,125731864331660682236395552),(1090,316951035850177091200373620758),(1091,8560262142083443769477),(1092,111225898279992691584786471),(1094,131954281291873),(1095,1080995317645164735),(1096,13245041498890371907606),(1098,17114734823),(1099,1085495068042207416),(1100,77379554463060768935116959),(1101,557139212270719285252192338054),(1102,126458804101254),(1103,6937217977759180293271519933169734),(1104,8301863581822666064020),(1105,60452489789383690295517316),(1107,7969822202789545279623),(1108,316951037030921851898979155990),(1109,316948316947827721182896193558),(1110,115457138711699237825658942),(1111,153935319138329),(1113,68009493773195773157253270),(1114,77380661164111953577377951),(1115,130857454854241),(1116,106390194929467784755159071),(1117,100617059295385),(1118,188029844054113),(1119,55616491367525793297211525),(1120,1540287703718494230),(1121,792320314347832162433081090065),(1124,2393581855892524282393356797263897),(1125,140202632290494),(1128,1540300897858027542),(1130,1148541613527990441),(1131,3246933234736649617428),(1132,14093889002893308969051),(1133,67103094659984316997820566),(1136,93696104730988573316292630),(1138,7969862720892540469396),(1139,792320313167227027617246085137),(1140,127558449897625),(1141,911162558709727164256689332265),(1142,77379554490089514531528857),(1143,127008090169479),(1145,68010194893607205894095007),(1146,68009493665100585403318407),(1147,106390194929469984315015199),(1148,70126220762173494038659208),(1149,65289410679070554162667655),(1150,70125667467947571225632921),(1151,1040432681274646678),(1152,7416419872882147139734),(1154,1638489),(1155,38690312137560403552239638),(1156,8560262138234951344264),(1157,14832672917),(1158,4722803383716452491293),(1159,314470925970250367977818497092),(1160,1153040265353027753),(1161,27447697414),(1162,123709689569481),(1164,1603338648525807652),(1165,828762948092764295),(1166,8560118009301034106889),(1167,633883637721715633571730022553),(1168,1153049063056670873),(1169,77378373754336014710841497),(1170,1387212592434675732),(1171,12618144956902229549135),(1174,224306882388046),(1176,3579087227947629862916),(1178,6937316980619277227859148747866119),(1179,11363487114169940156436),(1180,1387144423116480532),(1181,869295895434592406),(1182,8276168943170207795639795449389118),(1183,871548476862227118711013695520),(1184,10603995231),(1186,99135754527523827859398663),(1187,689133765914558518),(1188,68009493773203469805756551),(1190,77378373727311667160916121),(1192,1842159170477391878),(1193,1387144423116521517),(1194,186922882899988),(1195,1878058226131075149),(1197,292185285143112391167287263240),(1198,68010047175525681025196180),(1200,1153045213155360937),(1201,35666890770368605737631764),(1205,316948316947818711783074684950),(1207,77380144799410672119316625),(1208,314472436869229924189779451926),(1213,1860035029313708057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1279496,get4 s1279496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1279496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda4339894d0e35 0x1cdc16e803d0e7a 0x1f3430d41af838e 0x189c058804901a2) (w 0x1cdc1ac80fd12b6 0x8842b7820c81fb 0xd4417c83130b46 0x4c430d8189123e)) (q (w 0x1a443f187710cea 0x31c40a846b0d1a 0x148c29d814b0e36 0x9d407e873d116e) (w 0x11fc2bc82dd0a1e 0xd640a28739035e 0x14207ec1c70e6e 0x1d02028c5790b6a))) (q (q (w 0x6bc394805101fa 0x71c39b81450e72 0xa4198801b0e32 0x1cf43a5819080a3) (w 0x1cdc198803d0832 0x19fa07ec2dd12c2 0x1ca426688af035a 0x18242f3875d01fa)) (q (w 0xb7434a868d0cae 0x19a421240fd8186 0xb7400d896101fa 0x3f602880c30052) (w 0x14243a081d50e79 0xdec22a858d0a1e 0x35c17441458e72 0xc6434d87210d8e)))) (q (q (q (w 0x8840f9834d036e 0x10142b48521043e 0x193c2a2873d074e 0x9d40cd82330a46) (w 0x20cc3c3833e8337 0x664390870b01ae 0x1c6c344818302aa 0x66c3a085b5063a)) (q (w 0x144c23f85790b2e 0x1c820cdc2dd0f26 0x58438d870b0dea 0x1f8c3b4846b02ea) (w 0x6b606180db057e 0x1cdc0d6819b0e51 0x3f439c847f028a 0x15e402880ff0186))) (q (q (w 0x14601482dd0036 0x131446b828d0f61 0xbac063858104f6 0x1fc438d82030e7a) (w 0x68402d86690a12 0x1cdc16e833111d2 0x11ac35540fd838e 0x1cf42be894d0e36)) (q (w 0x71c39b82dd007a 0x3120cdc0fd0e72 0x1ef439e40c5832a 0x10820d7c50f112a) (w 0x74385847502de 0xa5c0d281f904e6 0x7623580c705d6 0x5540c489410951))))) (q (q (q (q (w 0x124284801d0fe2 0xfe40ea86e90e7a 0x160413d81af0e82 0x1cdc1ac819b0e52) (w 0x179c23580c7038e 0x1aa434886750d2a 0x31438d88150f2e 0x7607e873905ba)) (q (w 0x1cf40c880d710a9 0x1cdc198803d0832 0xc3a062c2dd12c2 0x55c1528229041e) (w 0xafc266867f1082 0x1ca42c0827b01b6 0x18242f3875d018a 0x109434a868d0cae))) (q (q (w 0x258402d86690e36 0x7438c80c30662 0xa4028874305ba 0x1fd438d405b8036) (w 0x2b4327834d08d6 0xc6c09b85e904ea 0x1e4c00e87190536 0x2b616e87430a26)) (q (w 0x120446583210e41 0x16040d680c588ea 0x51439b80ad0e52 0x1c64061805b0e72) (w 0xb740288743003a 0xd1a00ec01b0052 0x1c62014c185092a 0x7421e8905038e)))) (q (q (q (w 0x15bc2ce401b8036 0x1463588430803b 0x162a02dc93f0d6d 0x8f2056c1c306de) (w 0x20ca07ec27b0576 0xbec2ad414582ca 0xc1c2db88ac82af 0x11ec42688ae8323)) (q (w 0x66e13d82c902d2 0x107a0d6c2d711fd 0x114426041af8b86 0x1c541da842c8387) (w 0x7562bc852506d2 0x1b0a101c0d70791 0x1f24105420d8f0e 0x6ac00982950c86))) (q (q (w 0x10c2107c2bd04f6 0x1b240084221904a 0x165400981eb0416 0xaf40df827b0356) (w 0x2b607180ac8023 0x162a114c74f03dd 0xf9a11ec1bd06d6 0xfec2ee426388c6)) (q (w 0x15e4186877884d3 0xa261658724850f 0x7240f786230491 0x122c18680508393) (w 0xac441c8212851b 0xba62c785a28427 0x882146c0e10519 0xa32179c0e3037a)))))) (q (q (q (q (q (w 0xffc44042fb84f6 0x7da182c4810f2e 0x1204486430f8f46 0x219c362820a862b) (w 0xc7613d81ab0ca6 0xc7e3e487710ea9 0xa62191c84d0531 0x1a642f386ef0992)) (q (w 0xc742a943258d42 0x13d426743458606 0xe463cf88588707 0x208a02ec17900b9) (w 0x25c26d4393836e 0x3b408c40979026 0x5cc434439585b2 0x169c40443b580aa))) (q (q (w 0xefe17f81b90e92 0xf0e31586991269 0x2160428201065d 0x8060bb80590ea1) (w 0x130a197c80f0d85 0x1dba1e4c451032e 0xbda1e7c64b0f8e 0x9340a442f78afa)) (q (w 0xf6e29386de87a3 0x942041c083078d 0x33442b4251851e 0xe461c88820851f) (w 0x1dc43da88590525 0xfa619d865d0cbe 0x9ec18186350525 0x8f6071823c8803)))) (q (q (q (w 0xa0a202c57911b1 0x15ec07e42838b02 0x1066170890081fb 0x19aa1a3c5c7068d) (w 0x16d438744218a02 0x98621f826088b3 0x1652230c57f0aa5 0x1c09744a3857a)) (q (w 0x28e06180a2825f 0x4da014c5c70051 0x12140a241378b82 0xfbe0b383ee828b) (w 0x952242c2bb1109 0xaf40094255887a 0x129621c87228027 0x1cc2253c189123d))) (q (q (w 0x142c11944ad8872 0x71613a81c48467 0x14c206ac0d5084d 0x160414644278aee) (w 0xbee2bc82fa851b 0xc7a18ec2bd0639 0x10f43b4431f8aee 0x4962da81248963)) (q (w 0x25c2263c4f50de1 0x10fc1a544cd8872 0x75627b81d48697 0x142110c5810441) (w 0x160417940518b02 0x100615d840085e7 0x1dda105c1ab0415 0x3412844cf8af2))))) (q (q (q (q (w 0x94615e8460801b 0x7c2230c2db094d 0x15e426641f18872 0x82e15e820a894f) (w 0xd2006c28b0019 0x1643d340358b02 0x115e22b846c8517 0x2482236c4530b19)) (q (w 0x219c10544cd85c2 0xa5432186490f92 0x135e15d82fa8417 0xc0407082bb00a1) (w 0x4ac0a8405184f6 0x46c485839a82a3 0xe461c8833c8737 0x129a1cec03b0739))) (q (q (w 0x15cc2c544a781b6 0x136606d85811192 0x136e0df889109f1 0xefc3a488450291) (w 0x61425f44e1857a 0x1dc400e84d0897f 0x7631586290eae 0x1a7432b86c50d15)) (q (w 0xb0c25344d18d42 0x129e24080508587 0x139e350865701f9 0x200a27cc40311e5) (w 0xa52285c75d09ba 0x7d613f80d303ea 0x41a290c0d30ed1 0x6c434345278eb2)))) (q (q (q (w 0x19f20d8c9390532 0x210c25745318f6a 0x91617682448a77 0x7260e4827d0529) (w 0xbf419e83d10681 0x179c31981c887a3 0x13402186a48393 0x95c17e404d8a12)) (q (w 0x8140d988f88a8b 0x3cc0788009055a 0x6c60a481b081e7 0x6ce19e85450685) (w 0xf440d981fb0291 0x7ee0e8850a8367 0xab623f85e511a1 0x2022096c12d0759))) (q (q (w 0x1f62185c30b0372 0x1f9c14c43d181c6 0x45402480b103de 0x18d4399450b8232) (w 0x152e3da83388a8b 0x42a2a8c2bd0e49 0x2ee17880bb0646 0x1aea191c32709d1)) (q (w 0x78c35d4327837e 0xda43ae87c9085e 0x6fc1b484d883c7 0xb340d580ba89b3) (w 0xc3426d40bb82d2 0x136622184d889b7 0x13622a9c27703ed 0x59c47b44d989f6))))))) (q (q (q (q (q (q (w 0x1016202863a8aaf 0xd0c19e825702ad 0xcf630583d684af 0x8b62cc822d0a69) (w 0x10b4218803306e1 0x5ec2ec861c8067 0xd0e06e882c82f7 0xc8e1b2842b0645)) (q (w 0x95e31d814904ad 0x1cba1ebc0db01f9 0x1a8a215c48b01c2 0x9cc2f0425d84ba) (w 0x15c11484ae8ab7 0x8a60bc825907f6 0x1ba40f084cb03dd 0x19d443383f904b6))) (q (q (w 0x4740a144cb8dba 0x19c436c88110712 0x167208ec3f90c56 0xd320a1c5910612) (w 0xd643df43098fea 0x1f0a1a6c1ab0a02 0x30c083438985a6 0x141c2714447888e)) (q (w 0x159e16988968acb 0x72e0e582750611 0x1d02184c1b90f01 0x12ea2b4c7390b8e) (w 0x20822c1c49311b6 0x19041484589818e 0x1c7c1bb459583d2 0xdde27284e90a72)))) (q (q (q (w 0x14e621d87c712a9 0x6a60d4835b0f71 0x21c2118c2370461 0x14ac2b5435b86b2) (w 0x17aa241c4830b6a 0x9342fc44f789ee 0x14ac388424b8496 0x163c2c8856b0a5a)) (q (w 0x93630c848b060e 0x14b623f85b503a9 0x99a090c4510241 0x163e16c81950b92) (w 0xb6422881291061 0x14b621f852c8b37 0x11b22d1c87d0e85 0x17162de85a78a1a))) (q (q (w 0xc9e12886c9064d 0x169a2e6c0b10235 0x25522e8c2df0b92 0x96c43445d58186) (w 0xb744b045e182ee 0x218c3f045e58b96 0x175622485d48bd3 0x6ac2ea87b71081)) (q (w 0x17c62db84008bd7 0x150a07ac17301e9 0x5ce27484e30476 0x9f4124804b0fa9) (w 0xce440881eb04fe 0x1f942ea423b8356 0x138e02c82891046 0x23822aac0590aa9))))) (q (q (q (q (w 0x141c0ec460f84f6 0xa2c42d895483b3 0xb2c2aa428b8876 0xb5616a891a8aab) (w 0x11e429585910b31 0x176c2ec892d0f9e 0x19fa23cc4690bae 0x14f22c8c43d0bd2)) (q (w 0x18ba2f4c50706e6 0x6ac0fa461182f2 0x158a059c0b30512 0x7d60ff8215043e) (w 0x162a0ffc2650fe9 0xc4a10ac1bf06d2 0x12741398351043a 0x32c057421d831a))) (q (q (w 0xc0415d876c815f 0x1a1406383e8843f 0x58c47342658e36 0xc628f803082c7) (w 0x5cc1d383e10bd1 0x5dc29d41738aca 0x13b4217428984b6 0xc0606d875d0b26)) (q (w 0x58a189c0cd0225 0x85c2d543e98cce 0x10be06588a0842f 0x1bfc17e83f10809) (w 0x1b1428c851b0ab2 0x23c34d86db0dae 0x11fc2dc8577063e 0x23aa17ec4c50a4a)))) (q (q (q (w 0xb74171431f87f2 0x1ae139806a85c7 0x10160ca86e70295 0x7fe43281ff0a91) (w 0x13b622685070b19 0xf8a288c51111f9 0x255c10843e3882a 0x8463ab891906b6)) (q (w 0x16721abc35710bd 0xc0c461422d845a 0x8fe11f854286b7 0x6460c887910df1) (w 0x249a048c0910e49 0x146623f84af0eba 0x150e03a82e10aa5 0x18e284845300c5))) (q (q (w 0x13e627c848f0759 0x167a11fc23f09c9 0xc7c39c44e58916 0xc7e3a087250e6e) (w 0xa3a2a9c5b90e85 0x1604305428f8326 0x136616284d88ac7 0x150a0a1c57b0285)) (q (w 0xaf418545438a1e 0xf462c083d08617 0x138a2b2c2c7126d 0x11242aa44e383ba) (w 0x3d616680f48aab 0x17d21abc44506ad 0x15fc2684445887a 0xefe15e83be89a3)))))) (q (q (q (q (q (w 0xcf215ec2bd0bd9 0xe9c2f4433d8b02 0xa2e162828a8b17 0xed2162c2c106b5) (w 0x15fc1a2435b84b2 0xed61638544868b 0x207a0d9c5b70365 0xb3c0e545458886)) (q (w 0x80622582008397 0xa220d4c0c90351 0x10a419142898b76 0x82612582088647) (w 0x95a125c5010995 0x15fc00842578576 0x47627f811c8023 0x10a603d844f0741))) (q (q (w 0x7ca225c0c30e31 0x12ea0f9c275059e 0x123c25f42cf89f2 0xca42d6444f88de) (w 0xe9e1d384728653 0x8b2239c12b0759 0x91c36a83a5090e 0x91e2e3896e845b)) (q (w 0x166a237c46f11d9 0x99a25dc2d90242 0xc1c27244bf85a6 0x1760bb805c8997) (w 0xb6407687950e85 0x5460bf815089cb 0xae416f847b0e59 0xa8c2fb82928573)))) (q (q (q (w 0x160415144f984f6 0x164e068880505f2 0x16fc2c9821f0e41 0x9ec06880fd0e86) (w 0x241421145938576 0x25432584150f8e 0x1a1405887af0526 0x11742378039029e)) (q (w 0xef42d483e1075a 0x1f4c12084bd08c6 0x114415d827b092a 0x117444d40398316) (w 0x227a120c915082a 0x109423184670d2e 0x119e39b89050ede 0x11d42bd80db067d))) (q (q (w 0xf5e1eb8655101a 0x6fc3a4459b8e32 0x141c392873d0026 0x1e3442a40138a26) (w 0x17a61c487208b77 0x16222f6c4ef0035 0x1c6c34282bb0b6e 0x5540d081970e5a)) (q (w 0x564028458984f6 0x39c39489050e42 0x46c3f4806f0fb6 0x65c2d8872d0b7e) (w 0x24422888e9099a 0x31c061844b0e36 0x1be39285ed0162 0x19a439b89050b75))))) (q (q (q (q (w 0xd1c1eb87428b63 0x66c38d81850052 0x15a448887290136 0x3fc00d84f10e82) (w 0x1794396844d0942 0x5641b281908137 0x62c3a184290e42 0x18b446a8741096e)) (q (w 0x1c640488129099a 0x16c42f2872d0136 0x64603787250bda 0x10c004802303f9) (w 0x16c408680a91212 0x1c942f6871908a2 0x10e0c884d500de 0x1c94021809b0b61))) (q (q (w 0xb5c2a0404380de 0x143ef80f901e6 0x16fc2e3823e8137 0x244416b81d10a82) (w 0x195c30740a9889a 0xf142c886a10666 0x2a439485810fc2 0x17b41dd836306ca)) (q (w 0x179439682c9089a 0xc04d40f3887a 0x26e07f85ed01e6 0x244407885bf02b1) (w 0x210414a87290ed6 0x1e5c3ae84250992 0x2430085ff0f6a 0x12403380730212)))) (q (q (q (w 0x113421e801b0136 0x19e2f2872d0592 0x1ce396877b05c5 0x1d7418083230fc1) (w 0xafc34a868d0cae 0x134394895504f6 0x17b403387370892 0x26e21d895480cf)) (q (w 0x1ec349854f0011 0x1a143f4809b0e6e 0x16243da87970526 0xaec2c983030ca2) (w 0x1284228807304f6 0x16fc3a181290e82 0x2a2078c5ed099a 0x1ca4352804d06e6))) (q (q (w 0x1c6404885ed01e2 0x1bc021873d00ce 0x23c2b440438e4a 0x16340db82f90b66) (w 0x13616b82b50566 0xa41a3859b0e85 0x1c6c39b8741030a 0x66c27984f10e42)) (q (w 0x1cb4394801b01aa 0xb8416e82d7087a 0xa62be87250122 0x13c439b856912c1) (w 0x19e00d84a109e6 0x1c62014c7250052 0x10cc0ac843d1166 0xd9432a880d086a)))))))) (q (q (q (q (q (q (q (w 0x1cc3a1817301fa 0x128422688d503ca 0x6b439485810bda 0x23e27e801a80df) (w 0x8d434640a98ad2 0xafc29c809b0caa 0x2a426687190896 0x17b42508737120a)) (q (w 0x1962078c58104f6 0x226412084c3089e 0x1c6c06a8721030a 0x2440cd88ef087a) (w 0x113403780730b0a 0x6b4394858101e2 0x128402180290e7a 0x36c39440298e4a))) (q (q (w 0xa4392809105ae 0x1be05487368087 0x5640d6804d0e79 0x1d0c03788b30c36) (w 0x128422884cd0b7e 0x1cf2026c5ed01a2 0x36c39481ad00ce 0x344021804d0e32)) (q (w 0x1c82014c7250052 0xa4046849506da 0x2414028404388ea 0x13623a837b0e42) (w 0xc2c0a485010579 0x96402b85810ec2 0x19e280853280a3 0x15c12c80510c52)))) (q (q (q (w 0x10c3a18029011a 0x6cc123874080a3 0x11ec38d817d08e2 0x234250865d0c86) (w 0xba2037c70b0052 0xd9c2db87fd0a6a 0x1dc4185842d127a 0x14403787610eba)) (q (w 0x10c3a183030b02 0x62c0a0845101fe 0x123c24983ad075e 0x3742eb85db009a) (w 0x1b4430e847505e6 0x10ec13d81a90686 0xbda026c029011a 0x6fc27d836909a2))) (q (q (w 0x139c07b40518876 0xa40468051009a 0x1d0c18184750b02 0x10c3a1859b0086) (w 0x20d422284568087 0x136221837b0cd2 0x1472028c5eb0051 0x254c34084e109a6)) (q (w 0x1d5c34183dd10ce 0x9ec32886530f6a 0x1be1ac81ab0a02 0x12427483650719) (w 0x45408985870ce2 0x52406881b70d06 0x1bc18580fd1016 0x2e448985db0d9a))))) (q (q (q (q (w 0xd6439e87b90162 0x62c28081ab064e 0x135c11e87210352 0x10ec028871904f6) (w 0xc0c2c08029011a 0x18ac3ab891880a3 0xa04184824f034e 0x1404151829f0ae6)) (q (w 0x10c41d9804c80df 0x19d440688350f96 0x194432986550f2e 0x30405a836700de) (w 0x19a4280828b0a8a 0x114438c80db00b2 0x12841818051086e 0xdec2c08029011a))) (q (q (w 0xd9c1d8804c80a3 0x1642a287cb0862 0x140421d858101b6 0x19d4328879706b2) (w 0x13632a880d0ca6 0x12f434181970d09 0x118c026871908a2 0x12843288797106a)) (q (w 0x1d0c2df8043011a 0xa4280843b00a2 0xbe42d7404d86b2 0x11bc23882a3075a) (w 0xe438d84bd01a2 0x1c8406387d30316 0x9ec0d5821f0f72 0x1604014808d08a2)))) (q (q (q (w 0x1443a185bf0086 0x1ce02683590876 0x2d403782f90b59 0x36c02c828b0182) (w 0x23402680730e32 0x16fc02185810052 0x1c6a021c0510e86 0x245423d84c308e2)) (q (w 0x10c32887370f6a 0x1ca4396827b043e 0x23416c82df021e 0x12341d684510052) (w 0xde41cd404d8922 0x26c39b84ed00e2 0x1ca43e380ef0fb6 0x1a142b286610c96))) (q (q (w 0x1c6c063804d0052 0x12341d684c308e2 0x1582037c4510922 0x3bc08f85fb03b6) (w 0x1d842ba873c80e7 0xce4482864309da 0x1ca42c0827b0fc6 0x31c037872d00e6)) (q (w 0x130c23184710e36 0x344014808d03ba 0x124424683ad08ea 0x1be02684510b1a) (w 0xbe443386f30561 0x56c32386490e52 0x31c12c86850aca 0x68438d870b0e5a)))))) (q (q (q (q (q (w 0x2340aa8197033e 0x1774415868e80e7 0x2414334874d0e16 0x245420784110e6e) (w 0x13bc039806f07d6 0xeb4026858d0356 0xa40468491091a 0x15cc3dc404d88a2)) (q (w 0x1c6c063806f869a 0x11bc39b89050cd2 0xef444783ad0a0e 0x70c25e83e10aba) (w 0xa40d5858d011a 0x2a622885ad0b52 0x2a40c580730e41 0xa42c681ab09de))) (q (q (w 0x5b432340a988a2 0x1a1417c80c7016b 0x1d340d585ad0e36 0x245420a846f0e16) (w 0x70c0218737068e 0xb7c08787290e5a 0xa404680a905b2 0x134390404388a2)) (q (w 0x1ca021c043092a 0xb642c681ab09de 0x31c17886610e52 0x68438d87210e5a) (w 0x114401481970316 0x96c25d8740809b 0x1a14330850b0e52 0x4540588029011a)))) (q (q (q (w 0x1dc10b40c188a2 0x1db423382f903ca 0x192c3b0875d0f8e 0x160413d82950c86) (w 0x30439682d10e52 0x77438d80cf0142 0x6ac00b8119011a 0x2c42c684ef0052)) (q (w 0x10c228804d022a 0x26c3f280668143 0x101c20887370e9a 0x28423883c9072e) (w 0x124248848d075a 0x45408c80a90162 0x1144014808d0b1a 0x1d02026c04d0086))) (q (q (w 0x1cf427080a1912a 0xc7439980b90192 0x194c3da88670672 0x160413d821f0ca2) (w 0xb6416f87290e5a 0x136014808d009a 0xb7c39480390e59 0x1c8424a80a905b2)) (q (w 0x2d201cc043009a 0xe8c03b870b04b2 0x94439e85070356 0x31c15c86430ec2) (w 0x11c41e0871b0d0a 0x23448a83ad0986 0xc0c13d84510052 0xb7c39682d90e52))))) (q (q (q (q (w 0x17c2021c0390e86 0x10543a0874d018e 0x13041a3871b0d0a 0xa4021848f08de) (w 0xb6439480390e86 0x114444c82df0e5a 0x14439640438316 0x13616c82df0e52)) (q (w 0x1ee2054c0ed0711 0x2d60d5866904f6 0x19a4347882b07f9 0x1d34385850300ae) (w 0x23420784110e82 0x30639b89050052 0x118c06ac05704f1 0xeb420483df0e16))) (q (q (w 0x1342c680c109de 0x114401489150e6e 0xfac0c580390e86 0xa406a870a8183) (w 0xa4a06ac73707d6 0xbac13d80c7079e 0x1cb427780d5093a 0x1cdc02680510b1a)) (q (w 0xe43a18029011a 0x12f4231846f0e36 0x62c22880c1091e 0x1d34251873c81ab) (w 0x10c209841509da 0xe43a1802901aa 0x25604c809481ab 0xe5411c814f0f5e)))) (q (q (q (w 0x1ca407682d912ba 0x123c237845d01aa 0x62c22880c10756 0x1cb4342850a8183) (w 0x12ec05481ab0e9a 0x11c4014808d01da 0x70c2478493075a 0x13bc0c580c10986)) (q (w 0x1cf2054c4510b1a 0x1d0c01484ed041e 0x5c45140d58072 0x1f8c06881150efa) (w 0x77406380d5120a 0xe43a185790052 0x11c438d846308ea 0x70c2478493075a))) (q (q (w 0x11440c580c10986 0x1cda054c0a90e52 0xe43a18043009a 0x6ac05a81c88087) (w 0x1cf41b585050e82 0x1df417b842d0092 0x1a5434680d10eba 0x234063876f0fc6)) (q (w 0xe43a185790052 0x11c438d846308ea 0x1cdc021858d09de 0x123c24983ad120a) (w 0x62c06084c30386 0x22741cd40b588a2 0x2d4276807701ab 0x130c02180a900c2))))))) (q (q (q (q (q (q (w 0x11440c580c10386 0xe6c1f286128087 0x1dc0e184c30232 0x13b4228819f082a) (w 0x70c06a84c280c3 0x1852054c4ed08a2 0x81c04486410a96 0x1bdc2db872d062e)) (q (w 0xac417c80a907d6 0x1ca426381b702b2 0x2c31e84db0e36 0x46c00480d10162) (w 0x1c84046854f0232 0x11442c684ef0086 0x1d0c3a085250aee 0x1c2c276873d0072))) (q (q (w 0xa40f280610e9a 0x1cb42db84ca8017 0x2c044c1550342 0x14940218721011a) (w 0x1cf401c87430e82 0x794030874d09da 0x234044400b8052 0x136c4a340898a4a)) (q (w 0xc044811901a2 0x1144046800b000e 0x10c39080390e86 0x1d343a084ed0e7a) (w 0xe01481e500c2 0x1e39e80e109b5 0x130c22d83a7093d 0x6ac03984510386)))) (q (q (q (w 0x1c39487db085e 0x1c41cb80650012 0x13b40f287410006 0xe43a18029011a) (w 0x163427780430e42 0x19a4037400388a2 0xa404689050356 0x1ca2003c0030e6e)) (q (w 0x732005c72105f6 0xa40d5800700e6 0x163427780430e42 0x48439e406188a2) (w 0x6ac0f784df0e9a 0x1a843ed863300d2 0x24142bc80f70016 0x1d0c014808d02b2))) (q (q (w 0x163427780430072 0x124001873708a2 0x7ba001c06101a2 0x1cc2e640618e9a) (w 0x13bc00181ab000e 0x1c8422880290b1a 0x23bc0ec40038086 0x1ca40ee831d0e7a)) (q (w 0x15ec228843506ca 0x13439b861b02b2 0x2343b68655101a 0xe43a1830d0052) (w 0xb6439480430e42 0x185c00440038006 0x75421780170e7a 0x1cdc482804d0016))))) (q (q (q (q (w 0x1d0c2d98451011a 0xa425085690b7e 0x22003c003096e 0x2524096800b802e) (w 0x1974215872905b2 0x102c20a870b02c6 0x1144014808d000e 0x12d4250877b0b66)) (q (w 0x122c0a084b70966 0x1e00185bf0e86 0x4543cb80b112a9 0x24140b1804d0cbe) (w 0x1024201870b0e6e 0x99425b8451000e 0x16cc2df87430916 0x1dec2b4825b011a))) (q (q (w 0x1e01484a10006 0x1b74380824d03c1 0x140c07b869d101a 0x34424585790e6e) (w 0x1ca416c87ea8073 0x1c2c0b1865d0856 0x9940038039082a 0x16cc228808d0916)) (q (w 0x12843bd856904b6 0x1d0c25b83eb0052 0x4ea003c0030b7e 0x100c20580cd08e6) (w 0x121439b82eb0d0a 0x39c394800900a2 0x16cc06880ed01d6 0x15a412d85bf0e86)))) (q (q (q (w 0x12d401484a10ef6 0x2a01cc003096e 0x2e22882d91292 0x1e9409e80930109) (w 0x1004095815105d6 0x2447a80b10f5e 0x10e394812f0e86 0x2c0218585002d)) (q (w 0x24542058415025e 0x172c2df85b308a2 0x12843bd856904b6 0x12dc25984b50052) (w 0x26410d40438006 0xad2037c00900fa 0x1ca403780738076 0x14408c8115002e))) (q (q (w 0x7740218737009a 0x1dec2df874308a2 0x12dc25980290942 0x1c39080390006) (w 0x160c3068094800f 0xe5411c82af02a6 0x1ca439080ed05b2 0x114417c8303060e)) (q (w 0x16fc3a184a10ef6 0xc25b84b3096a 0x5641324007800e 0x62c39083070073) (w 0x1d0c2d9808d032e 0x1dec2b4825b0b7e 0x10e01484a10006 0x3dc38583e90d41)))))) (q (q (q (q (q (w 0x18f408d873700d2 0xc1c2bc8265019a 0xb643ed872102b2 0x16cc228808d01da) (w 0x15a412d85bf0e86 0xa425080030ef6 0x18fa021c04301a2 0x10d4026c70b06ca)) (q (w 0x1be390815902c6 0xefc27f87110d01 0x10d41aa84870912 0x221c03883650746) (w 0x1bc07580e70012 0x23402887370026 0xc0c2bd800708a2 0x15a412d848505da))) (q (q (w 0x19443ab85b30052 0x1d8432e8655101a 0x1d0c021872901fa 0xc3bd80d10b7e) (w 0x1c418940438942 0x32c1ba800880df 0x21603781130742 0x20dc21588270e41)) (q (w 0x1940f780090c52 0x1a1403780850092 0x6ac27f83b505d6 0x16cc228808d0b16) (w 0x10c003802904b6 0x4c181858904f6 0x16fc3a180510e6e 0x128400185690ef6)))) (q (q (q (w 0x1c1a2873c800f 0x12843bd8029011a 0x1e00185bf0e86 0x2a009c2d90569) (w 0xd043428155085e 0x96c2d9808d0676 0x1d24433866305b2 0x1dec0148013036e)) (q (w 0x2e25080030ad2 0x2c009c2f90565 0x1cc08c400b85b2 0x7b419d405185b2) (w 0x32c15a8685036e 0x5c02480510012 0xb6412d8119022a 0xe2028c7370a06))) (q (q (w 0x4c02881970316 0x1c39482d90016 0x1d0c2d98451011a 0x1dec2b4825b0b7e) (w 0x10c01484a10006 0xe641e0853c8007 0x9ec18e82a4800f 0xa40df857f011a)) (q (w 0x2e001871901b6 0xd94321843d12f5 0x23bc0d581d91082 0x1c6401481dd089a) (w 0x2c39e829b0006 0x2c2f587368017 0x2e00187190052 0x4e42a82e70aa9))))) (q (q (q (q (w 0xd3434a85730881 0x112406181ab0baa 0xa439b808d0073 0x19a021c0030e32) (w 0x16fc33d40518c66 0x6143e8842280cb 0x2ec300871b0f2e 0x104c014805501ea)) (q (w 0x10f422585670e5a 0x1ca43a0844d0a1a 0x10c25085690016 0x1dfa033c0030e32) (w 0x1c23a842306ca 0x63c123834708c6 0x10f42bc80670e16 0x104c38c80650e86))) (q (q (w 0x1d0428680030896 0x10c226800b0e52 0x19621e8202800f 0x1d7425c83f50671) (w 0x18042ff84630f6a 0x10f406b80650ba6 0x112c003872102be 0x143420985670e5a)) (q (w 0x23425087410ad2 0x1ca400187190052 0x1e021844d0016 0x19e3dc85730f7d) (w 0x15b419b83b90859 0x1b8c19c82990846 0x18cc3da87970eba 0x7bc434862b0c52)))) (q (q (q (w 0xe6402483650176 0x10f403383550746 0x1be12d84ff0356 0x145c2318083059d) (w 0x11343cb85310846 0x13fc0d5806706aa 0x1054014808d000e 0x4040f340738086)) (q (w 0x18ac34c81ef0092 0x57c38d872100e6 0x19c1aa815502d2 0x141c39e857d04b6) (w 0xd6c385841500de 0x1c21e81ab09fe 0x2340018719089a 0x1ce02184a10052))) (q (q (w 0x1d0c39085bf07c5 0x197c30081b300ca 0xc38c8029011a 0x1960038043089a) (w 0x6c43208529098d 0x176c03287b51272 0x15f4033835f04fe 0x105403785070e7a)) (q (w 0x1284226835b0e16 0x1cc434804b0086 0x23400384ff04b6 0xc38c843d0356) (w 0x1ed4032406f8052 0x1bc05985db10a6 0x1c2c03988690096 0xd7c0ee825b06b6))))))))) (q (q (q (q (q (q (q (q (w 0xc38c843d00ce 0x23400384ff0356 0x1dc442840658052 0xc64314874302b2) (w 0x84c11d82f90636 0x146c2b882eb0c82 0x1ed429883390532 0x15f40d584ff03ba)) (q (w 0x35c2f4406f8e7a 0x2064460407381a2 0x1c2c03984150346 0x1bc315869904ba) (w 0x1dec16984ed0e7a 0x19c1af80650e5a 0x1c6404684a1087a 0x113400587290006))) (q (q (w 0x6ac00384ff0086 0xc22540078052 0x3943904003800e 0x14b445c80078e86) (w 0xc39c83f9087e 0xc1c33b87208017 0x4dc3a1402985f2 0xc39c85b5111a)) (q (w 0x8cc1bb40438e82 0x1fb438c406583a2 0x1cdc06885d10712 0x19439e84f31182) (w 0xb5c277856704ea 0x20e278874080df 0x10e40ba83ff120d 0x1e403d870b0e32)))) (q (q (q (w 0x34418784fd0e6e 0x7442a088ff0622 0x4dc3a180830e7a 0x1ce427787410086) (w 0x6d2021c2d70006 0x15840f9801903ea 0x7d448e401984ea 0x72c0aa8317020a)) (q (w 0x11ac304871b04ce 0x11fc03787e30d42 0x10dc00187390e86 0x1c64039857d0896) (w 0x1cf427987370ba2 0x9d42b380650032 0x13bc16b80430b92 0x11d44b1871a80df))) (q (q (w 0x1bc18d88cb0396 0x112c2be80730032 0x13cc39b85d10e32 0x9d421b80650e7a) (w 0x13bc02185c90ace 0x10e16b80030e72 0x11d424088750b59 0x34406b822280cb)) (q (w 0xb242be80650962 0x171438c844b02ee 0x1ce42de84f30e6e 0x822037c2d70006) (w 0x167c3c5870b07e6 0xbb40fc872700f2 0x8141c8820703ea 0x11a4159872105f2))))) (q (q (q (q (w 0x7c439580d101ae 0x11fc0bb82c90962 0x1cdc0e387190896 0xb5c2c6843709e6) (w 0x1ce42dc850f0a8e 0x1bc3a185770006 0x126c38940798e7a 0x1e2c11382090dfa)) (q (w 0x1cf427987270b3e 0x11fc2d9801b035a 0xc39c84390e86 0x4f405580088107) (w 0x9c4036813f007e 0x1cdc20b81810102 0x1c942f184e30e16 0x81c17582ed0106))) (q (q (w 0x1c6c23184690722 0xb2417c8205036e 0xad425281f10e56 0x16cc2a388010b0a) (w 0x5dc21c874308fe 0xc39c85c90e5a 0x1b606b872101a2 0x14c1af885d017d)) (q (w 0x182435985188107 0x1acc02d40858bfe 0x17a02dc47f0d42 0x15c4212800f0672) (w 0x1adc406870110ee 0xf2c1f983ed0d1a 0x11fc2bc84af0a32 0x1c92007c05b0bce)))) (q (q (q (w 0x16642b881ad0672 0x1adc38983d30e7a 0x3c353875d0ee2 0x11fc2bc805b0bce) (w 0x1c6c4178720801f 0x9d416d835080b7 0x22629b88b680bf 0x23639284ff0141)) (q (w 0x1c9404684f50e79 0x24e27a8724811b 0x15c43b880290b39 0x25621287b90d1a) (w 0x1484042800f0215 0x12c406c80d10872 0xc39c847f0af2 0x1e742d086a0801f))) (q (q (w 0x11a400783a50066 0x5dc39581f10962 0x16e423f85790872 0x22f2019c0030e72) (w 0xd5437e83990936 0x148c01480950ad6 0x163445b81ab0abe 0xcc38c845305b2)) (q (w 0x1cf423f85790872 0x1cdc00187390b72 0x230c02686b6810b 0x1c0c37e86670936) (w 0x157c29180290ad6 0x114c16c858d116e 0xc39c85b908fe 0x1c94042844b009b)))))) (q (q (q (q (q (w 0x1cf4046874309de 0x1d0409987370126 0x1ca439284ff0a02 0x174427f8740810b) (w 0x25627f87248127 0xc940aa82eb04dd 0x172403984310962 0x112c16580950e82)) (q (w 0x140439b80930e32 0x1ca4042872d05a6 0x11fc2bc87250872 0xc39c808d0e86) (w 0x10c44318338810b 0x112c2a880db04f6 0x15e421c85d10e32 0x1ce4046874308fe))) (q (q (w 0x140439b80850006 0x1dc414240938e4a 0x190c1af835d0eba 0x15e421c83390f72) (w 0xc2a04ac1ab08fe 0xaa432e81490ec2 0x176c3858179058a 0x25405880c90fba)) (q (w 0x38c06e827b0356 0x133c390845301a2 0xc0c16082870e32 0x24c39685b90586) (w 0x1c9421c85010e6e 0x2343a1847f0af2 0x1d0404280030e72 0x24b2042c72509fe)))) (q (q (q (w 0x1ee448983e7121e 0x10e439b866907f2 0xc39c85b508fe 0x23ac3f98558811b) (w 0x24e35386d7095e 0xa742b7851b0555 0x120c2cc84790492 0x1dc418580350286)) (q (w 0x187404987610eba 0x160406480b90bb2 0x11fc17985b505f6 0x11ac0d5827b0872) (w 0x24b429584650f52 0x15641a182488127 0x1dc436e84310286 0x190c324835f0eba))) (q (q (w 0x14ac04983390f72 0x160421c87a9125a 0x6ac2da847f04f6 0xcf4218409388ca) (w 0x1ee4321835f0eba 0xbcc2c089130672 0x5ca04ac1ab04f6 0x151c3ae86b706ca)) (q (w 0x5ea04cc5070b2e 0x32405c84e107fe 0xa4440a87090956 0x190c34686a70672) (w 0x25404980990c52 0x6ac046837b08a6 0x1cf42c0808501fe 0x11fc17985b505f6))))) (q (q (q (q (w 0x1c9400187390872 0x2102046c55104f6 0x18242f3810903be 0x24e21882210d42) (w 0x23438c844b01b6 0xc39c843908fe 0x9ec2a885810e4a 0x36c0618092811b)) (q (w 0x1c92049c27b0b02 0x1db439040958356 0x6541a782f90642 0x1384396878505be) (w 0xbac06480b90e36 0x1e5c1488295102a 0x1a6432b86330bce 0x1c6413d85810d42))) (q (q (w 0x10e439285510126 0x1d0c04a80030e72 0x1e1416f88b48133 0xbac27080a18e5a) (w 0x12415e40a98e86 0xb7c20281110486 0x94c3a440ab8b82 0x2ac396888d04b6)) (q (w 0x2a43ff87b50cbe 0x5fc06887430a8e 0x2841df81488157 0x18ac3da829105d6) (w 0x1c6c2ed817f0156 0x9ec05880c70192 0x1dc03040a18e86 0x114c1cf88670092)))) (q (q (q (w 0xd5433486490a0e 0x9ec05087b9052a 0x158c1b2861b0a8e 0x25404c881d0862) (w 0x10e417980930e32 0x21439280030e72 0x9ec2a885810536 0x20d401a40618e7a)) (q (w 0xf4448980a1125a 0x18a43cb87610eba 0x1c6c0bf80a90c56 0x1c6406380c90172) (w 0x10e442087330672 0x9ec2a88581010a 0x1ce4240872108fa 0x1c9403081ab0006))) (q (q (w 0x20d42e18954806b 0x175c1b886e480ef 0x244c3dc835f06ba 0x1dc31b827b0b02) (w 0x1ed43ae87c70786 0x6ac01a86430c96 0x234030847d08ee 0x1c9400187390872)) (q (w 0xd62a88581010a 0xa9406480110141 0x1c6413d81bf063a 0xa9406d861b0416) (w 0xa6c042831d0506 0x2b439281bf0b02 0x1ce421c827b0aa2 0xf62008c0350006))))))) (q (q (q (q (q (q (w 0x18a43cb86cf06ae 0xb7c3d640618c56 0x90c12d872d0f0a 0x186c2ec806103d2) (w 0x6a438c874301ba 0x4426c852d042a 0x1c940df829b010a 0x9ec2a88035015a)) (q (w 0x6ac00187390872 0x91439640118e4a 0x18618e8724806b 0x2362e482df10d5) (w 0x23439682ef02ad 0x97c396409985d6 0x7a4024811105be 0x1ffc324886703d6))) (q (q (w 0x1c6c2ed817f0132 0x26605880c70192 0x36c30d87190416 0x18412882a501a2) (w 0x1d042c0829b010a 0x2b439281bf0022 0x1ce421c827b0aa2 0xa0a030c0950006)) (q (w 0x1c940df8061063a 0x13ac3a140618aa2 0x10cc0db847f06ca 0x1d843ae82830ac6) (w 0x37405c82950c86 0x160400187390872 0x168a04ac50504f6 0xc39c847508fe)))) (q (q (q (w 0x1d7426e881c8143 0x10e414a86430153 0x141413d80030e72 0x2a2055c73d0142) (w 0x141400187390872 0x23439640a98142 0x190c14882eb0292 0xa6c30d817f0152)) (q (w 0x248a054c1b704f6 0x52439685c905be 0xa8c14882f905d6 0x10c435086570bce) (w 0x32438d85db0152 0x6e4055844b018e 0x1ce421c81b7037a 0x28413d85810006))) (q (q (w 0xd2054c73d012a 0xa440f482eb011a 0x194432987b510ce 0x1c6c2ed82a102fe) (w 0x9ec06380c90132 0x1cdc229839e806b 0x20740f5804906fe 0x19240a6875d10ce)) (q (w 0xa5405583550c86 0x34430d80350f72 0x21404a80a90442 0xbcc28285810536) (w 0x284049871904f6 0x443a080610e7a 0x1ce421c87250aa2 0x4639281ab0006))))) (q (q (q (q (w 0x1fba01ac3f907cd 0x1c2c024815504b2 0x1863ee8117022a 0x1c2c23583051029) (w 0x6240ce871b0e42 0x1ce421c8155032a 0xc6c10b408d8006 0xa5c032876a8127)) (q (w 0x3442f3875d0356 0x31c16886950d1a 0x24c0ff871b102a 0x10e4046834f05d6) (w 0xb4c39280030e72 0x44394831b0e82 0x26616585d2812b 0xcb4235816b00e6))) (q (q (w 0x10e404981ff0e36 0xb4c39280030e72 0x25438c80110e52 0x11ac05e80988127) (w 0x664390871b01ae 0xc39c8439031a 0x2a60aa87190e4a 0xb2c06181ab10d1)) (q (w 0x2a4385874d00aa 0x25438c809302aa 0xc39c84390f06 0x15639680850e4a) (w 0xb4c15881b70475 0x18cc18c82cb0e82 0x21421886a10bce 0x11fc21c80c30af2)))) (q (q (q (w 0x1ce40b087210e4a 0x1cc00887290006 0x12c2049c0110e52 0xb2c061809300e6) (w 0x44394872d0e4a 0x1543a1847f0af2 0x1cda049c0030e72 0x4fc2298463006a)) (q (w 0xfc00480cb11ca 0x1c6c45f808105ea 0xad4390826d121a 0xb4c21c83891276) (w 0x16d423f80110e52 0xc39c87410e86 0x444229807c806b 0x1600280cb11ca))) (q (q (w 0x24ec17a8263027d 0x44422980150e6e 0xb4c21c80cd002e 0xc39c85b508fe) (w 0x160028008802b 0x1c8433481650bbd 0x1cf40eb82af0632 0x10e439b852d00ae)) (q (w 0x1ca416980850e4a 0xffc2da847f0022 0x23ea00bc0030e72 0x1ca4169801708a6) (w 0x5400240178022 0xffc008872905a6 0x1600187390e16 0x5c002802d0e35)))))) (q (q (q (q (q (w 0x16d401a870b07fe 0xc39c87410e86 0xeac1d4841a800b 0x118c09f81390692) (w 0x46c229873708b2 0x1c2c034807f03fe 0x1a9c38d8145019a 0x10c4390875d121a)) (q (w 0x34407680e9128e 0x1ca41698439000a 0x16d423f85790022 0xc39c87410e86) (w 0x1540498719011a 0x1522002c72d0e82 0x1c2c2b9819d124a 0x6ac1348817018e))) (q (q (w 0x1a442f386750262 0x1c6c23588350d2a 0x17442c787370cd2 0x1c9400187390872) (w 0xb4c00285c9010a 0x5639680110e52 0x108c16581ab0a99 0x1c6c19682eb08d6)) (q (w 0xb4c2e484bf04de 0x12043b540178e32 0x1d740c183390e42 0x18042ff871b0f6a) (w 0x1cc04c810708d6 0x55438c82cb0186 0x1cb40028015002e 0x10e439280110e52)))) (q (q (q (w 0x1802002c0030e72 0x12c4083856d0a96 0x5600187390872 0x16b200bc32b0b55) (w 0xe740ed402d892e 0x19c1aa82b7008a 0x103439282c70356 0x5c29f802d075a)) (q (w 0x16f419584990112 0x3c49840178a1a 0x1d0c2a9872b0106 0x34406b8721002e) (w 0x1c642258177002a 0x21400187390872 0x1416380110e52 0xec484400f8e4a))) (q (q (w 0x6dc0ed80610e3e 0x1c9407688bb056a 0x229a01ac45305b2 0x76c38f803b1212) (w 0xb6440082b5046e 0xfa42fc403b88a6 0x10c41f784690d42 0x1e2401d80d11156)) (q (w 0x109c01a872102ce 0x15e4026873d0052 0xb642d385b31096 0xc39c8439001e) (w 0x151c0088729010a 0xdec3928005058e 0x118c1e3400f8a1a 0xcd410c85d306c2))))) (q (q (q (q (w 0x1034018851f01a2 0x12641d68177002e 0xca401687190896 0x1d0c42584e50656) (w 0x11d4240847f0e42 0x1ce421c850d001e 0x4439480850006 0x1c9400282c70a8e)) (q (w 0x54050873c801f 0x1c6422581770026 0xb1c00187390872 0x3c39b8725000a) (w 0x1cf40d584de8027 0x1cdc3928743112a 0x118c1474015801e 0x25ac1758685016e))) (q (q (w 0x15e42dc802507de 0x3a44a38721002a 0x10e4068801301da 0x4439480030e72) (w 0xe4a009c00f000a 0x12401482b5003a 0x31c38d81930222 0x8a4033870b0162)) (q (w 0x1cdc16386690356 0x4c2bc85b905b2 0x2140088729001e 0x11fc00284390e4a) (w 0x1ad2009c0030e72 0x1cf4210806503c6 0x4c3a1884b112a 0xc39c843905b2)))) (q (q (q (w 0x151c00887290e4a 0x1c62009c00f0e6e 0x1416380130072 0x3e00787370e4a) (w 0x251402780510cf1 0xd643cb811c8027 0x524115831e802b 0x18cc34186e11026)) (q (w 0x98433c86711052 0x4c2ed801500ee 0x145403380c90172 0x21421c837b06b2) (w 0xc39c8331111a 0xb1c007874104b6 0x5e39281ab000a 0x7600686110149))) (q (q (w 0x199c31983c303de 0x32405c86bd0eae 0x10e403386d30186 0xb62be81ab058e) (w 0xb1c06180b90039 0x17bc02e81f0803b 0x62eb8001079a 0x17cc0a4805d0f41)) (q (w 0x108c232892d0c76 0x9fc14a864b0f8e 0x1c4c0dd801d0002 0x1a6436c881303de) (w 0xb1c21c865f0c56 0xb41af835d0356 0xf6c263400184b6 0x108c13e864108ca)))))))) (q (q (q (q (q (w 0x146c3cb87b50672 0x760d587570706 0x36163800d0b29 0x1abc46085570145) (w 0x3431486310eba 0x2e420e85d907b2 0x1d5c1c1851b003a 0xb1c21c80010f6a)) (q (w 0xd7c1ae857d0356 0x25a000c25b005a 0x131400081c106de 0x1cdc283873d0afa) (w 0x22340088085002e 0x96c00187390662 0x14163800f0e82 0x1204003400d8e4a))) (q (q (w 0x4439480030e72 0xe3c0058718800f 0x1a743ae86750d4e 0x1d0400887290e4a) (w 0x14198800f111a 0x2e1b480030e72 0x215436180d10449 0xc39c84390016)) (q (w 0xbf2005c0110e52 0x21429680010382 0x1d0412d8739111a 0x3c00283310e4a) (w 0xca00bc0110006 0x1ca416387190896 0x5c39280050022 0x7416c846c803b)))) (q (q (q (w 0x3400887290e6e 0x1419885970b9e 0x49200ec003001e 0xc645b80290a46) (w 0xc438c844b0401 0x5c39e801d07f2 0x1ca4042847f058e 0x1ce4198888d0022)) (q (w 0x3c3a0825b0006 0x5e00680050e4a 0x10e4085824b0c09 0x3c3a08331111a) (w 0x1ce40028177059a 0x112c39280590006 0x22240a4401d8e32 0x18cc34186e11026))) (q (q (w 0x98433c86711052 0x5400980770bb6 0xfe412d843906b2 0xcc44468085058e) (w 0xc39c80050e4a 0x2e4064800f0e82 0x107433a84f68027 0x1cf4361834b0d3a)) (q (w 0x223421c80070026 0xfe400b80050662 0x3c3a080030e72 0x2c3a14013803a) (w 0x1ca400e82d9002e 0x5404d400b8022 0xcc444682c70872 0x1ce4002872504b6))))) (q (q (w 0x4c00787410006 0x12c2005c00b0e7a 0x7f2009c0c301ae 0x9c074894700e2) (w 0xb4000803b06aa 0x21416c84530b1a 0xcc444680110e52 0x1d0412d80030e72)) (w 0x340028725001e 0x5639e800b0e6e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,21269940102366528195425638094723162118),(1,225),(2,1376320),(3,92369245421663),(5,1376329),(6,1908904),(7,1974440),(8,1376311),(9,4353854970548900323353),(10,15436415129),(11,1376383),(12,5192893615759947091041291668365478),(13,1384552),(18,572010483352567839),(20,824242852971683903),(21,77378373749830215053598877),(23,102762015477536400832233478),(27,128450951049373550557331463),(30,127007016280233),(33,106115154387049),(35,240186966387724256572365545492),(45,9445602261634254094364),(47,77380144655278988214927513),(49,8523373144339364757657),(53,70124818809616195195641989),(54,77682855941697486115233812),(55,77077913155327785480020033),(57,106115153207319),(60,633898146381073011562695696449),(66,1376361),(70,106113677860977),(71,11342323785),(72,12415467544),(77,22817611796),(78,72845455238512379174199438),(83,109411541598340),(87,707149814161391763),(89,6198502348075754004499),(91,109960827248721),(98,140200685346911),(114,140200014766233),(125,824253301151490198),(129,534845713794706710874597507206),(145,3320765255821773955076),(154,3547423),(155,1148549859328319657),(164,222105711386670),(165,77378373727307819205763225),(214,127005875314838),(215,102762273731953432228700166),(216,122112871268191716920950790),(226,1148544361770131625),(227,140750978621593),(229,633898145016045479153871675549),(241,124828380101244950369992777),(248,576514084724539412),(253,1022608598670481769261687382104),(262,1589827299820945481),(264,8458042134727418272629371311865929),(270,77378373727303970311102609),(272,28413003640132577544945686),(278,8276168943170207795649692798926924),(279,55616823417928518548504709),(280,9445602261634188107936),(281,69823472874997517238272169),(298,3468240117675245903892),(299,53171716259627554917438203751200833568),(304,12101532540046328537156),(324,18777576763039186479381907470037622809),(326,4685869342279451688991),(339,127006949040254),(342,38386973837467281044987926),(362,100616656593031),(384,1022608598670080904359865409561),(391,70124818818631641123307656),(394,576514084523204637),(395,106115691372716),(402,12654939360908164923412),(407,1400676115471384649),(415,1540295950055186454),(427,186923486912585),(466,224306412503116),(490,15237582624165078884425),(503,38386973837475527985979414),(507,106390195001530327132381216),(524,905316444572688534),(547,10330613561229677109270),(549,1245205),(556,12987079847173117673545),(559,633895424932924320242417828000),(560,9445602263832808644761),(594,572010483352313876),(595,436897546729087007),(598,463924094242095177),(600,35666779918736591046230036),(607,9445818439364641030301),(615,316951036920214351563696037910),(619,572005535550201887),(635,99136086636479396184662084),(636,422001315452576172962174286935895906107412),(648,72845750562080486868721817),(659,232759326336479403015212810260),(669,21269940117222110898404196888737087520),(672,1040435979876753577),(673,1085460430070161553),(679,7969822190145161552008),(685,58337681405931763667296401),(723,1153054009248383129),(738,1148550409621012633),(744,132504641609881),(745,27808540730312616896020500),(747,224851335888900),(749,222652312633348),(752,153824911779821018040030118843565664796680),(755,3547445),(766,55616823422432118175875205),(769,576514083986341917),(771,3514649),(772,3547417),(774,7969822193993922060423),(781,12215107607),(790,905316444572688532),(797,222657145061452),(798,65289410679057909577621637),(811,3547447),(820,1638469),(822,55616823417928518548480145),(826,3481929),(841,1040442027190591623),(845,13208400242012188368934),(859,188025011970118),(865,1540287703919870025),(866,3481959),(885,21269940112270350741253668589684523040),(937,8892235968219517862033),(941,633898146676301985933656662152),(942,3383639),(945,35666558584841949149339670),(946,10330428913095199105044),(949,1540282755513212950),(952,3383679),(953,87421443301508),(962,17248010304),(971,3416405),(973,103668968123693699798007840),(986,3416373),(1009,4353854990343867645972),(1012,65288783422205409042309253),(1029,1396185707835744294),(1034,186923487002653),(1038,1540282755513368631),(1061,17248010352),(1065,1387139474911428633),(1076,17281748935912820717339926705188536328),(1082,140200551833630),(1091,8560262142083443769477),(1094,131954281291873),(1098,17114734823),(1108,316951037030921851898979155990),(1109,316948316947827721182896193558),(1115,130857454854241),(1161,27447697414),(1187,689133765914558518),(1192,1842159170477391878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1279496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x6ac000804b10d1 0x5dc163825b0872 0x761fb81228003 0x5438c844b0001) (w 0x223400880850e7a 0x1d0400187390662 0x1c94002800b001e 0x34c2ed81b08003)) (q (w 0x14bc35985270bce 0xfc414484af07a6 0x1d04042843908fa 0xb1c198800f111a) (w 0xc39c800502ee 0x1c94029804b0186 0xe9405985d6802b 0x11a41db86ea804f))) (q (q (w 0x30c0f88439004e 0x1aa400e8446804f 0x109434a87970c12 0x12c0298015004e) (w 0x1d0412d80850872 0x30c0f88725058e 0x5dc198800f111a 0x560018739000a)) (q (w 0x30c00a81ab0bc1 0x21400187390872 0x14163800f0e82 0xfac29d40158e4a) (w 0x251c1538167110e 0xacc158872101d2 0x22dc29185a501ca 0xb6422980070b1a)))) (q (q (q (w 0x1cdc00080150e32 0x3400b87430016 0x3c3a0888d04b6 0x4439480050662) (w 0x1ce421c8725010a 0x1600d80018006 0x71c003c4fd0e6d 0x6bc212400b8e32)) (q (w 0x106439b83d506fa 0x207421880d101c6 0x1aa435387970eba 0x16043c2847f095e) (w 0xcc4021808d0e52 0x400187390872 0x1c002400d8b66 0x3e2a78102800f))) (q (q (w 0x3c0bf84a70e41 0x1a4c2d285410e52 0x114c278873d116e 0x173c396800700f6) (w 0x10e4301871b001a 0x24438c80030e72 0x16cc277854703ba 0x1e00080050016)) (q (w 0x61c38d83150e41 0xc39c84390326 0x153c01180a6801b 0xe8c006862d0832) (w 0x1cdc03a84530742 0xfac1ff83f90e16 0x13bc00585b3000e 0x1c640018739000a))))) (q (q (q (q (w 0x1e00081dd0122 0x153c30680230011 0x114c31684170a22 0x150c03a81dd0122) (w 0x129438d400b8e32 0xc39c80b10196 0x1c8426b87288023 0x4408880e701d2)) (q (w 0x1c6400187390872 0x5600081dd0122 0x27c06883eb1151 0x16cc010801f0222) (w 0x1ce4425847f0872 0x24413b81f90006 0x143c38c807503ba 0x202a00bc0010e82))) (q (q (w 0x74c394873d065e 0x5400b8009039e 0x150c0db800b0e6e 0x1cb438c800100ea) (w 0x212c23f87410b92 0x2e0018739000e 0xd9c1be89510459 0x1dc41ab86b70d86)) (q (w 0x1aa435387970eba 0x15e421c83fb095e 0xaec156401588fe 0x106400a8736802f) (w 0x10e400b80d101c6 0x7600080030e72 0x2dc39e820d095d 0x10e420c81ad0e6e)))) (q (q (q (w 0x7e00080030e72 0x1c6c05b84530fd1 0x22ac390846b07de 0x344074894701da) (w 0x1c2c00e8729003e 0x1cb42bc847f0016 0x16cc2e4884b0036 0x1c6400187390872)) (q (w 0x1d0400081dd0122 0x984108400b800e 0x13cc232866f0d32 0x131425681e30d86) (w 0x10e401e86690e7a 0x1cdc00080030e72 0x1adc1c084a8803b 0x1a343cb875d0d52))) (q (q (w 0x1ada00fc47f0872 0x107c1be83850f36 0x7e23f8439003e 0xa5c024841d0715) (w 0x117c11881a5061e 0xd4c0a582eb05ca 0x16e4396827500be 0x179c235871b095e)) (q (w 0x1a9c34e86750d42 0x38c01b40238eba 0x150c0438913036e 0x2dc04e83a5084a) (w 0xfac1f68387070a 0x119428784390046 0x9ec002801f08d2 0x1cdc23f801d0e52)))))) (q (q (q (q (q (w 0x774048800b0b4e 0x1c6400387410002 0x1e5c34e80030e72 0xdf401740238d32) (w 0x1e5c011836b06ce 0x11a423284390d32 0x169c39b8005003e 0x40ee80910016)) (q (w 0x1ce438c80070e82 0x49c05740238006 0x17f403181d30012 0x1b0c068861b0e7a) (w 0x11ac38d80230862 0x11fc00e8005003e 0xc39c84390af2 0x169c39b850f0b1a))) (q (q (w 0x40ee80910016 0x7638c80070e82 0x8e39e84f30035 0x1cdc00e8743112a) (w 0x24438c800b0b4e 0x1c3a0800103ba 0x225401187368017 0x77404887190b8a)) (q (w 0x7600387410002 0x16e41f780df0029 0x1cb438580b70e42 0x1c6c0ca819302fe) (w 0x10e439b801f08d6 0x2200ac0030e72 0x5fc066861b05aa 0x2c400884a50e36)))) (q (q (q (w 0xc39c80d1022e 0x40ee80910e32 0x51c04581488023 0x1c84014863b004a) (w 0x1c6c257817f07e6 0x11a439481350d4e 0x1a843ae846508d6 0x4421888ab002e)) (q (w 0x16cc396800d0e16 0x71c03d85d108a6 0x15e423f8005002a 0x1d04005801d0e86) (w 0xc39c8439000e 0x1c2a002c7190002 0x59c0b2872d04e6 0x1dcc020872103ee))) (q (q (w 0x1ec0aa863d001e 0x1cb4035870a800f 0x33c0b8816f0042 0x10642a780070e36) (w 0x1ec28984530c5a 0xfe427b400782aa 0x14243a0873d0cd2 0xc39c84390a1e)) (q (w 0x1d02005c7370002 0x8743c285c908b2 0x1d4139800b03f2 0x1c8438586750d52) (w 0x5bc39686910f2e 0x11ac0b8881502ba 0x1400387370872 0x438c81dd0122))))) (q (q (q (q (w 0x1182006c0030e72 0x23c3a0400f8056 0x77404880070e6e 0xc39c80010e32) (w 0x8bc06880168023 0x74c0e880090e52 0x59c390866d0872 0x1c6400081dd0122)) (q (w 0xc39c81790e16 0x26006871b000a 0x2400ac4f30e79 0x77404880070e6e) (w 0x14000801b0e32 0x52004c0030e72 0x150c0048743112a 0x1cdc00d81790e16))) (q (q (w 0x1c640ee8091000e 0x4400187390002 0x150c3854007800a 0x52c390823102ca) (w 0x1cb42e48275001e 0xc39c8011000e 0x40ee80910e32 0x3438d800502aa)) (q (w 0x19c43cb809a800b 0x4289800b0e6e 0x11a43328256800f 0x174c303847d05fe) (w 0x36c3b282550ec6 0x7c416484390b02 0x156a004c0c302ee 0x1c84192870b05d6)))) (q (q (q (w 0xa3419f817505f2 0x36c15f8255099e 0x6c021872904f6 0x10e42bc847f0b6a) (w 0x1406180030e72 0x2e00082dd0e82 0x1a84321865709f1 0x95419f830102aa)) (q (w 0xafc06d85810186 0xc0628738801b 0x5840e2805a801f 0x3c12a800d02d6) (w 0x1e1409b8729057e 0xcc416e800b0e86 0x400187390872 0x2e00280c3000e))) (q (q (w 0x1dac2a0848110e9 0x10943a184c910a6 0x1ed43cb875d03f6 0x34422386010bfe) (w 0x1ca439e82d7035a 0xb240bb800909e2 0x2c396888d0036 0xc39c84390e82)) (q (w 0x1406180070002 0x1bc44a873c8013 0x30c21c80468017 0x1e2006c1770592) (w 0x3ec0d6826b00da 0x4c258872101a2 0x2c3a1857908fe 0xb240bb800d0e52))))))) (q (q (q (w 0x400187390036 0x2e00480050186 0x148c08280490eb5 0x72c34d8155062e) (w 0x1c6c30486c5097e 0xcfc23586a10d3a 0x10c39c84390fc6 0x15f400c81b700e6)) (q (w 0x115413a82330e7a 0x1c00485c90b1a 0x2c39682dd0186 0x1407f80030002) (w 0x11fc0078742801b 0xc39c800d001f 0x1ce2006c00b0e5a 0x2c3968003001e))) (q (q (w 0x6dc3a9870a801f 0x3c12a822102ea 0x1ca413d80db057e 0x17242c68455001a) (w 0x24005872d05ba 0x1407f80c3000e 0x400187390872 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h62 h107 h122 h124
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u26 := (R (R (R Z4048 u62 62) u90 90) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u43 := (R (R (R Z4131 u62 62) u107 107) u126 126)
  have u50 := (R (R (R Z4146 u62 62) u114 114) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1279496 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1062 85),Z2034,Z3433⟩,⟨Z287,(R u57 Z1248 57),(R u43 Z2389 43),Z3666⟩,⟨Z570,Z1559,(R u50 Z2663 50),Z3885⟩,⟨Z805,Z1824,(R u57 (R u43 Z3015 43) 57),Z805⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1111 85),(R u42 (R Z2139 u41 41) 42),Z3500⟩,⟨Z406,Z1363,Z2435,Z3724⟩,⟨Z622,Z1589,(R (R (R Z2804 u114 114) u117 117) u126 126),(R (R Z3979 u62 62) u126 126)⟩,⟨Z822,Z1869,Z3236,Z822⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1171 85),(R u43 Z2230 43),Z3546⟩,⟨(R u42 Z474 42),Z1399,Z2486,Z3786⟩,⟨Z724,Z1631,(R Z2855 u117 117),(R (R Z4163 u62 62) u126 126)⟩,⟨Z946,(R u101 Z1936 101),(R u124 Z3297 124),Z946⟩⟩,⟨⟨Z172,Z1205,(R (R Z2325 u105 105) u125 125),Z3616⟩,⟨(R u43 Z531 43),(R u124 Z1440 124),Z2639,Z3831⟩,⟨Z784,Z1751,Z2906,Z784⟩,⟨Z995,(R u101 Z1987 101),Z3331,Z995⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1077 21),Z2046,Z3439⟩,⟨Z305,(R u26 Z1299 26),(R u43 Z2399 43),Z3689⟩,⟨Z589,Z1566,(R u124 Z2682 124),Z3911⟩,⟨Z809,Z1839,(R u124 Z3095 124),Z809⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1140 21),(R u43 Z2187 43),Z3508⟩,⟨(R u65 Z434 65),Z1367,Z2457,Z3759⟩,⟨Z647,Z1597,Z2813,(R (R Z4063 u62 62) u126 126)⟩,⟨(R u26 Z897 26),(R u101 Z1891 101),(R (R Z3258 u123 123) u125 125),(R u26 Z897 26)⟩⟩,⟨⟨Z141,Z1189,(R u42 Z2238 42),Z3568⟩,⟨(R u42 (R u26 Z479 26) 42),(R u26 Z1406 26),(R u50 Z2557 50),Z3792⟩,⟨Z751,Z1647,Z2861,Z751⟩,⟨(R Z962 u17 17),Z1958,(R u124 Z3308 124),(R Z962 u17 17)⟩⟩,⟨⟨Z178,Z1219,(R u42 Z2340 42),Z3620⟩,⟨Z541,(R (R Z1496 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z3841⟩,⟨Z789,(R u43 Z1773 43),Z2911,Z789⟩,⟨Z1011,(R u101 Z1998 101),Z3341,Z1011⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1083 21),Z2052,Z3449⟩,⟨Z331,(R (R u26 Z1310 26) u58 58),Z2416,Z3712⟩,⟨Z612,Z1580,Z2692,Z3928⟩,⟨Z813,Z1844,(R u57 Z3118 57),Z813⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1156 85),(R u43 (R Z2193 u41 41) 43),Z3514⟩,⟨Z459,(R (R Z1389 u89 89) u123 123),Z2461,Z3763⟩,⟨(R Z670 u69 69),Z1606,Z2823,Z4105⟩,⟨(R u50 (R u26 Z903 26) 50),(R u37 Z1906 37),(R (R Z3263 u123 123) u125 125),(R u50 (R u26 Z903 26) 50)⟩⟩,⟨⟨Z154,Z1194,(R u124 Z2268 124),Z3574⟩,⟨Z512,Z1426,(R (R u50 Z2565 50) u58 58),Z3821⟩,⟨Z773,Z1657,Z2873,Z773⟩,⟨Z971,(R u37 Z1969 37),Z3317,Z971⟩⟩,⟨⟨Z182,Z1224,Z2370,Z3653⟩,⟨Z550,(R u26 Z1512 26),(R u50 Z2648 50),Z3868⟩,⟨Z793,(R Z1788 u33 33),(R u57 Z2925 57),Z793⟩,⟨Z1036,Z2019,Z3353,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1105 85),Z2057,Z3465⟩,⟨Z386,(R (R u26 Z1314 26) u58 58),Z2428,Z3718⟩,⟨Z616,Z1585,(R u50 Z2765 50),(R (R Z3938 u62 62) u126 126)⟩,⟨Z817,Z1865,Z3232,Z817⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1167 85),(R u43 (R u42 Z2224 42) 43),Z3521⟩,⟨(R u42 (R u26 Z469 26) 42),Z1394,Z2482,Z3780⟩,⟨Z719,Z1627,Z2838,(R (R Z4139 u62 62) u126 126)⟩,⟨Z941,(R u37 Z1913 37),Z3274,Z941⟩⟩,⟨⟨Z161,Z1199,(R u37 Z2284 37),Z3610⟩,⟨(R u43 Z521 43),(R u124 Z1430 124),Z2616,Z3827⟩,⟨Z779,(R u50 (R u42 Z1726 42) 50),Z2884,Z779⟩,⟨(R Z983 u81 81),(R u37 Z1974 37),Z3322,(R Z983 u81 81)⟩⟩,⟨⟨Z186,Z1231,Z2385,Z3660⟩,⟨(R Z562 u107 107),Z1553,Z2654,Z3881⟩,⟨Z797,(R (R Z1817 u97 97) u107 107),(R u57 (R u43 Z3011 43) 57),Z797⟩,⟨Z1041,Z2028,Z3401,Z1041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),Z2042,Z3434⟩,⟨Z288,(R u57 Z1251 57),Z2390,Z3668⟩,⟨Z586,Z1560,Z2666,Z3886⟩,⟨Z806,Z1825,(R u124 (R u122 Z3090 122) 124),Z806⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1130 21),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3501⟩,⟨(R u1 Z408 1),Z1364,Z2438,Z3746⟩,⟨(R Z642 u5 5),Z1591,Z2806,Z3980⟩,⟨Z823,Z1870,Z3237,Z823⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R u43 Z2232 43),Z3563⟩,⟨(R u42 (R u26 Z475 26) 42),Z1400,Z2487,Z3787⟩,⟨Z747,Z1632,(R Z2856 u117 117),(R (R Z4167 u62 62) u126 126)⟩,⟨Z956,(R u101 Z1937 101),Z3298,Z956⟩⟩,⟨⟨Z175,Z1213,Z2329,Z3617⟩,⟨(R u43 Z532 43),(R u21 Z1449 21),(R (R Z2641 u113 113) u123 123),Z3832⟩,⟨Z785,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2907,Z785⟩,⟨Z997,(R u101 Z1988 101),Z3333,Z997⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1078 21),Z2048,Z3445⟩,⟨Z308,(R u26 Z1300 26),(R u43 Z2401 43),Z3690⟩,⟨Z591,Z1571,Z2683,(R (R Z3916 u62 62) u126 126)⟩,⟨Z810,Z1840,(R u124 Z3097 124),Z810⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1142 21),(R u43 Z2188 43),Z3509⟩,⟨(R u65 Z437 65),Z1372,Z2458,Z3760⟩,⟨Z648,Z1598,Z2814,Z4064⟩,⟨(R u50 (R u26 Z898 26) 50),(R u101 Z1895 101),(R (R Z3259 u123 123) u125 125),(R u50 (R u26 Z898 26) 50)⟩⟩,⟨⟨Z149,Z1190,Z2241,Z3569⟩,⟨Z486,(R u26 Z1408 26),(R u50 Z2560 50),Z3810⟩,⟨Z762,Z1653,Z2862,Z762⟩,⟨Z967,(R u37 Z1959 37),(R u124 Z3309 124),Z967⟩⟩,⟨⟨Z179,Z1221,(R u42 Z2342 42),Z3645⟩,⟨Z543,Z1500,(R Z2645 u123 123),Z3854⟩,⟨Z790,(R u43 Z1774 43),(R u57 Z2919 57),Z790⟩,⟨Z1013,Z2011,Z3345,Z1013⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1085 21),Z2054,Z3460⟩,⟨Z343,(R (R u26 Z1311 26) u58 58),Z2417,Z3713⟩,⟨Z613,Z1582,(R u124 Z2693 124),Z3931⟩,⟨Z814,Z1853,(R u57 Z3124 57),Z814⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1157 85),(R u43 (R Z2194 u41 41) 43),Z3515⟩,⟨(R u26 Z462 26),(R (R Z1390 u89 89) u123 123),Z2469,Z3764⟩,⟨Z678,Z1609,Z2824,Z4107⟩,⟨Z921,(R u37 Z1907 37),Z3264,Z921⟩⟩,⟨⟨Z155,Z1195,(R u124 Z2269 124),Z3577⟩,⟨(R u43 Z516 43),(R u124 Z1427 124),(R (R u50 Z2567 50) u58 58),Z3823⟩,⟨Z775,Z1658,Z2875,Z775⟩,⟨Z972,(R u37 Z1970 37),Z3318,Z972⟩⟩,⟨⟨Z183,Z1225,(R (R Z2380 u106 106) u126 126),Z3654⟩,⟨Z555,Z1529,(R u50 Z2650 50),Z3871⟩,⟨Z794,Z1797,(R u57 Z2927 57),Z794⟩,⟨Z1037,Z2020,Z3359,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1106 85),Z2058,Z3467⟩,⟨Z400,Z1341,(R Z2429 u107 107),Z3719⟩,⟨Z617,Z1586,(R u50 Z2766 50),(R (R Z3959 u62 62) u126 126)⟩,⟨Z819,Z1866,Z3233,Z819⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1168 85),(R u43 (R u42 Z2225 42) 43),Z3522⟩,⟨(R u26 Z471 26),(R u26 Z1395 26),Z2483,Z3782⟩,⟨Z720,Z1628,Z2839,Z4150⟩,⟨Z943,(R u101 Z1932 101),Z3284,Z943⟩⟩,⟨⟨Z162,Z1200,(R u101 Z2304 101),Z3613⟩,⟨(R u43 Z522 43),Z1437,Z2618,Z3828⟩,⟨Z780,(R u42 Z1727 42),Z2885,Z780⟩,⟨(R Z985 u81 81),Z1983,Z3325,(R Z985 u81 81)⟩⟩,⟨⟨Z187,(R u57 (R u26 Z1239 26) 57),Z2386,Z3661⟩,⟨(R Z563 u107 107),Z1554,Z2657,Z3882⟩,⟨Z798,Z1818,(R u57 Z3012 57),Z798⟩,⟨(R u21 Z1044 21),Z2029,Z3403,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2043,Z3436⟩,⟨(R Z296 u69 69),(R u26 Z1293 26),Z2392,Z3670⟩,⟨Z587,Z1562,(R u124 Z2678 124),Z3902⟩,⟨Z807,Z1830,(R u124 (R u122 Z3091 122) 124),Z807⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1131 21),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3505⟩,⟨(R u1 Z417 1),Z1365,Z2449,Z3756⟩,⟨(R Z643 u5 5),Z1592,Z2811,(R (R Z4032 u62 62) u126 126)⟩,⟨Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3246,Z883⟩⟩,⟨⟨(R u65 Z130 65),Z1187,(R u42 Z2234 42),Z3564⟩,⟨(R u26 Z476 26),Z1402,(R u57 (R u50 Z2490 50) 57),Z3789⟩,⟨Z748,Z1634,(R Z2858 u117 117),Z748⟩,⟨(R Z957 u17 17),(R u101 Z1941 101),Z3300,(R Z957 u17 17)⟩⟩,⟨⟨Z176,Z1216,(R u42 Z2330 42),Z3618⟩,⟨Z533,(R u85 Z1475 85),(R (R Z2642 u113 113) u123 123),Z3833⟩,⟨Z786,Z1765,Z2908,Z786⟩,⟨Z1000,(R u101 Z1995 101),Z3337,Z1000⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1080 21),Z2049,Z3446⟩,⟨Z309,(R u26 Z1302 26),Z2411,Z3707⟩,⟨Z593,Z1572,(R u124 Z2690 124),Z3918⟩,⟨Z811,Z1842,(R u124 (R Z3103 u123 123) 124),Z811⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1144 21),(R u43 (R Z2191 u41 41) 43),Z3510⟩,⟨(R u65 Z443 65),Z1373,Z2459,Z3761⟩,⟨Z651,Z1599,Z2815,(R (R Z4077 u62 62) u126 126)⟩,⟨(R u50 (R u26 Z901 26) 50),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3260 u123 123) u125 125),(R u50 (R u26 Z901 26) 50)⟩⟩,⟨⟨Z150,Z1191,(R u124 Z2266 124),Z3570⟩,⟨Z496,Z1411,(R (R u50 Z2562 50) u58 58),Z3817⟩,⟨Z771,Z1654,Z2863,Z771⟩,⟨Z969,(R u37 Z1960 37),Z3310,Z969⟩⟩,⟨⟨Z180,Z1222,(R Z2353 u62 62),Z3651⟩,⟨Z544,(R u26 Z1501 26),(R (R Z2646 u113 113) u123 123),Z3861⟩,⟨Z791,(R u43 Z1782 43),(R u57 Z2922 57),Z791⟩,⟨Z1014,Z2016,Z3351,Z1014⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1103 85),Z2055,Z3462⟩,⟨(R Z349 u69 69),(R (R u26 Z1312 26) u58 58),Z2418,Z3715⟩,⟨Z614,Z1583,(R Z2696 u114 114),Z3933⟩,⟨Z815,Z1862,(R (R Z3129 u53 53) u62 62),Z815⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1159 85),(R u43 (R Z2196 u41 41) 43),Z3517⟩,⟨(R u42 Z463 42),(R (R Z1391 u89 89) u123 123),Z2475,Z3775⟩,⟨Z716,Z1620,(R Z2829 u53 53),Z4110⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),(R u37 Z1910 37),Z3272,(R (R (R Z934 u81 81) u90 90) u114 114)⟩⟩,⟨⟨Z158,Z1196,(R (R Z2271 u106 106) u107 107),Z3578⟩,⟨Z518,Z1428,Z2594,Z3825⟩,⟨Z777,Z1712,Z2878,Z777⟩,⟨Z980,(R u37 Z1971 37),Z3319,Z980⟩⟩,⟨⟨Z184,Z1226,Z2382,Z3656⟩,⟨(R Z560 u107 107),Z1540,(R u50 Z2651 50),Z3875⟩,⟨Z795,Z1801,(R (R u57 (R Z2929 u41 41) 57) u58 58),Z795⟩,⟨Z1039,Z2022,Z3385,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1107 85),(R u42 Z2135 42),Z3471⟩,⟨Z404,Z1358,(R Z2433 u107 107),Z3721⟩,⟨Z619,Z1587,(R (R Z2777 u53 53) u62 62),Z3965⟩,⟨Z820,Z1867,Z3234,Z820⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1169 85),(R u43 (R u42 Z2227 42) 43),Z3524⟩,⟨(R u42 Z472 42),(R u26 Z1396 26),Z2484,Z3783⟩,⟨Z721,Z1629,Z2840,(R (R Z4152 u62 62) u126 126)⟩,⟨Z944,(R u101 Z1933 101),(R u124 Z3295 124),Z944⟩⟩,⟨⟨Z163,Z1201,(R u101 Z2311 101),Z3614⟩,⟨(R u43 Z528 43),(R u124 Z1438 124),Z2627,Z3829⟩,⟨Z781,(R u50 (R u42 Z1729 42) 50),Z2891,Z781⟩,⟨Z989,(R u101 Z1985 101),Z3327,Z989⟩⟩,⟨⟨Z190,(R u57 (R u26 Z1242 26) 57),(R u43 Z2387 43),Z3663⟩,⟨(R Z564 u107 107),Z1557,(R u50 Z2659 50),Z3883⟩,⟨Z799,Z1821,(R u57 (R u43 Z3013 43) 57),Z799⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2030,Z3424,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1076,Z2045,Z3437⟩,⟨Z300,(R u26 Z1296 26),(R u43 Z2394 43),Z3680⟩,⟨Z588,Z1563,(R u124 Z2681 124),Z3906⟩,⟨Z808,Z1837,(R u124 (R u122 Z3093 122) 124),Z808⟩⟩,⟨⟨Z88,(R u21 Z1133 21),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3506⟩,⟨(R Z429 u41 41),Z1366,Z2456,Z3758⟩,⟨Z645,Z1596,Z2812,Z4050⟩,⟨(R u50 Z896 50),(R u101 Z1889 101),Z3247,(R u50 Z896 50)⟩⟩,⟨⟨Z139,Z1188,(R u42 Z2236 42),Z3566⟩,⟨(R u42 (R u26 Z478 26) 42),(R u26 Z1405 26),(R u50 Z2548 50),Z3791⟩,⟨Z749,Z1642,Z2859,Z749⟩,⟨(R Z959 u17 17),Z1957,(R u124 Z3307 124),(R Z959 u17 17)⟩⟩,⟨⟨Z177,Z1217,(R u42 Z2336 42),Z3619⟩,⟨Z539,(R u85 Z1481 85),(R Z2643 u113 113),Z3835⟩,⟨Z787,(R u43 Z1770 43),Z2910,Z787⟩,⟨Z1006,(R u101 Z1996 101),Z3339,Z1006⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1081 21),Z2051,Z3447⟩,⟨(R Z323 u5 5),(R u26 Z1305 26),Z2412,Z3708⟩,⟨Z597,Z1577,(R u124 Z2691 124),Z3924⟩,⟨Z812,Z1843,(R u57 Z3117 57),Z812⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1145 21),(R u43 (R Z2192 u41 41) 43),Z3512⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1388 u89 89),Z2460,Z3762⟩,⟨Z657,Z1601,Z2816,Z4078⟩,⟨(R u50 Z902 50),Z1905,(R Z3261 u125 125),(R u50 Z902 50)⟩⟩,⟨⟨Z151,Z1193,Z2267,Z3572⟩,⟨(R (R Z510 u90 90) u106 106),Z1425,(R (R u50 Z2563 50) u58 58),Z3820⟩,⟨Z772,Z1655,Z2869,Z772⟩,⟨Z970,(R u37 Z1961 37),(R Z3314 u126 126),Z970⟩⟩,⟨⟨Z181,Z1223,Z2359,Z3652⟩,⟨Z546,(R u26 Z1511 26),Z2647,Z3866⟩,⟨Z792,(R u43 Z1785 43),(R u57 Z2923 57),Z792⟩,⟨Z1015,Z2017,Z3352,Z1015⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1104 85),Z2056,Z3463⟩,⟨Z378,(R (R u26 Z1313 26) u58 58),Z2424,Z3716⟩,⟨Z615,Z1584,Z2753,Z3936⟩,⟨Z816,Z1863,Z3211,Z816⟩⟩,⟨⟨Z113,(R u85 Z1166 85),Z2223,Z3519⟩,⟨(R u26 Z465 26),(R (R Z1393 u89 89) u123 123),Z2481,Z3776⟩,⟨Z718,Z1622,Z2837,(R (R Z4112 u62 62) u126 126)⟩,⟨Z936,(R u37 Z1911 37),Z3273,Z936⟩⟩,⟨⟨Z160,Z1197,(R u37 Z2278 37),Z3579⟩,⟨(R u43 Z519 43),(R u124 Z1429 124),Z2615,Z3826⟩,⟨Z778,(R u42 Z1723 42),Z2881,Z778⟩,⟨Z982,(R u37 Z1972 37),Z3321,Z982⟩⟩,⟨⟨Z185,Z1227,(R u43 Z2383 43),Z3658⟩,⟨(R Z561 u107 107),(R (R Z1551 u90 90) u126 126),Z2653,Z3880⟩,⟨Z796,(R (R Z1813 u97 97) u107 107),(R u57 Z3010 57),Z796⟩,⟨Z1040,Z2025,Z3392,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1109 85),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3475⟩,⟨Z405,Z1362,(R Z2434 u107 107),Z3722⟩,⟨Z621,Z1588,Z2795,Z3966⟩,⟨Z821,Z1868,Z3235,Z821⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1170 85),(R u43 Z2228 43),Z3525⟩,⟨(R u26 Z473 26),(R u26 Z1397 26),Z2485,Z3784⟩,⟨Z723,Z1630,Z2841,Z4153⟩,⟨Z945,(R u101 Z1934 101),(R u124 Z3296 124),Z945⟩⟩,⟨⟨Z164,Z1202,(R u101 Z2317 101),Z3615⟩,⟨(R u43 Z530 43),(R u124 Z1439 124),Z2630,Z3830⟩,⟨Z783,(R u50 (R u42 Z1732 42) 50),Z2893,Z783⟩,⟨Z992,(R u101 Z1986 101),Z3328,Z992⟩⟩,⟨⟨Z284,(R u57 (R u26 Z1245 26) 57),(R u43 Z2388 43),Z3665⟩,⟨Z565,Z1558,(R u50 Z2660 50),Z3884⟩,⟨Z804,Z1822,(R u57 Z3014 57),Z804⟩,⟨(R u85 Z1060 85),Z2031,Z3432,(R u85 Z1060 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
