import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s2569932 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95119098552453) (lf 1794255) (lf 974931)) (node (node (lf 112710479126669) (lf 11275108392) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 5839151123) (lf 3178765)) (node (node (lf 100615985488019) (lf 1015875) (lf 100615985488019) (lf 100615985488019)) (lf 1499289) (lf 121510666272924) (lf 3293509)) (node (lf 105014166282395) (lf 11806208975238779502624) (lf 15973802182) (lf 3449251))) (node (node (node (lf 4630618117) (lf 109961766567966) (lf 4630618117) (lf 4630618117)) (lf 127005875364007) (lf 14832738501) (lf 8389615707)) (node (node (lf 97317584773257) (lf 15435874356) (lf 97317584773257) (lf 97317584773257)) (lf 35737416605737) (lf 103367511432038939215151174) (lf 3440925)) (node (node (lf 48929945329673) (lf 15435874388) (lf 48929945329673) (lf 48929945329673)) (lf 68723570860085) (lf 123710025162959) (lf 3375445)) (node (lf 35736342749209) (lf 55530505183301) (lf 1925227) (lf 86871082516496))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 483375) (lf 14966972615) (lf 115457101795695841518534718)) (node (node (lf 46732801122323) (lf 15772074038) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833297) (lf 53332287348809) (lf 3457321)) (node (node (lf 10404369013426501156891) (lf 15033262176) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 69823350956087) (lf 6510338129) (lf 3408225)) (node (lf 106113677910173) (lf 56630687948871) (lf 131957302050988) (lf 139647641436176))) (node (node (node (lf 40134926082057) (lf 1925283) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 132505178595473) (lf 7584096321)) (node (node (lf 47830433718279) (lf 139650862661696) (lf 47830433718279) (lf 47830433718279)) (lf 11363464594523139899412) (lf 122060556427418) (lf 3473717)) (node (node (lf 85837127663780156267462668) (lf 16107044971) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 140200686117023) (lf 59930162520133) (lf 3178861)) (node (lf 303139) (lf 99135164195684672269221896) (lf 140203773452463) (lf 126454038577176)))) (node (node (node (node (lf 1597573) (lf 10469859356) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 1679437) (lf 1007667)) (node (node (lf 43433863667727) (lf 131952670539816) (lf 43433863667727) (lf 43433863667727)) (lf 11879702695) (lf 48933972254741) (lf 3358995)) (node (node (lf 118208171532423) (lf 13422461000) (lf 118208171532423) (lf 118208171532423)) (lf 1384601) (lf 69825498701911) (lf 3375433)) (node (lf 105014032031895) (lf 12953559217) (lf 130857387475110) (lf 3416479))) (node (node (node (lf 13221568645) (lf 10604019742) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 15906480269) (lf 8389615725)) (node (node (lf 7674638256168252850316) (lf 1015860) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 103367511432038939215052822) (lf 3490079)) (node (node (lf 10330573011789929414664) (lf 1015892) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 68723839311917) (lf 123710025097375) (lf 3490133)) (node (lf 18143888220177) (lf 55531042086981) (lf 1007723) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 13422362659) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 16040714383) (lf 17114579134)) (node (node (lf 46730922074117) (lf 12885450816) (lf 46730922074117) (lf 46730922074117)) (lf 7084346957107568115856) (lf 53332287332377) (lf 3195179)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705591) (lf 123710025212065) (lf 3375461)) (node (lf 123705863954577) (lf 127007486189767) (lf 62129856897103) (lf 10939990040))) (node (node (node (lf 110511187370119) (lf 1335420) (lf 110511187370119) (lf 110511187370119)) (lf 11879686285) (lf 132506252353741) (lf 3227907)) (node (node (lf 30238650327047) (lf 1597524) (lf 30238650327047) (lf 30238650327047)) (lf 11437260579116744491030) (lf 51133398294557) (lf 3408183)) (node (node (lf 8117288054694580748428) (lf 17046683755) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015642808479) (lf 13134568226422340206628) (lf 3244399)) (node (lf 1351843) (lf 99135754527527676485861384) (lf 1974385) (lf 10201563160)))) (node (node (node (node (lf 1335443) (lf 10603487262) (lf 1335443) (lf 1335443)) (lf 56627600613383) (lf 6241755205) (lf 13651140118577370775602)) (node (node (lf 113810124972175) (lf 12885426228) (lf 113810124972175) (lf 113810124972175)) (lf 16040452263) (lf 12544182333624451366932) (lf 3375385)) (node (node (lf 7895918115861830975622) (lf 126457259802696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094124083) (lf 52232909938719) (lf 3490121)) (node (lf 7010483411371519295630) (lf 565315) (lf 57731273498665) (lf 3539325))) (node (node (node (lf 1543577607) (lf 10604216350) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929636) (lf 6376005711) (lf 68727731888189)) (node (node (lf 5570224147) (lf 13087719478) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645491191824) (lf 122060220711062) (lf 3227941)) (node (node (lf 10268893321) (lf 126458199326806) (lf 10268893321) (lf 10268893321)) (lf 68723570810909) (lf 140202699612319) (lf 3424599)) (node (lf 53330676293661) (lf 112713432342661) (lf 68727060930661) (lf 109960827043856))) (node (node (node (lf 22541666164743) (lf 14362001443) (lf 22541666164743) (lf 22541666164743)) (lf 1925295) (lf 53331750395977) (lf 8523849825)) (node (node (lf 83418980732527781374738436) (lf 117660629778496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 6376104027) (lf 3326251)) (node (node (lf 981871590655615122) (lf 16107044964) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216607263) (lf 1013431976714698912) (lf 3506533)) (node (lf 123705863938201) (lf 127008023109831) (lf 110620845065368920025317422) (lf 105563317338136))) (node (node (node (lf 110512261111941) (lf 100066832859176) (lf 110512261111941) (lf 110512261111941)) (lf 12684992653) (lf 123709085524113) (lf 3326211)) (node (node (lf 84023517438318590189256710) (lf 15033983072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437512784544503480342) (lf 53332555767837) (lf 3277119)) (node (node (lf 1302559) (lf 17046683772) (lf 1302559) (lf 1302559)) (lf 7084410014100092207262) (lf 57731273252903) (lf 3482023)) (node (lf 55528357437477) (lf 110514207752328) (lf 7584194609) (lf 92369446043676)))) (node (node (node (node (lf 872488965) (lf 100066161770526) (lf 872488965) (lf 872488965)) (lf 88859811084653856798556166) (lf 14027432133) (lf 7986798679)) (node (node (lf 26939175837705) (lf 688180) (lf 26939175837705) (lf 26939175837705)) (lf 1450033) (lf 52232775720983) (lf 3522841)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 12819325083) (lf 105785658228184424664121374) (lf 3244363)) (node (lf 1318945) (lf 1614019) (lf 62129454227529) (lf 3506559))) (node (node (node (lf 4764917767) (lf 426019) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 14027448519) (lf 68726792364093)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 122060220711062) (lf 3309863)) (node (node (lf 1269787) (lf 14362312790) (lf 1269787) (lf 1269787)) (lf 35738356244535) (lf 140202699514015) (lf 3277149)) (node (lf 53330676293649) (lf 47834058006599) (lf 68726792429613) (lf 9664495632))) (node (node (node (lf 40133852209157) (lf 819235) (lf 40133852209157) (lf 40133852209157)) (lf 3288703013) (lf 123709085573321) (lf 8523620417)) (node (node (lf 47830433718291) (lf 12885778496) (lf 47830433718291) (lf 47830433718291)) (lf 29140480991253) (lf 8255135771) (lf 3211569)) (node (node (lf 1286173) (lf 15772467302) (lf 1286173) (lf 1286173)) (lf 106115691372703) (lf 123709823778976) (lf 3424615)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 132507192058031) (lf 10201235480))) (node (node (node (lf 6198790635083801870468) (lf 109962437656616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228259887) (lf 5839167571) (lf 3547567)) (node (node (lf 87421443301511) (lf 15436636262) (lf 87421443301511) (lf 87421443301511)) (lf 12282290327) (lf 105181121531399715726917660) (lf 3522881)) (node (lf 52231030431771) (lf 35738356260913) (lf 108203214755541699262988326) (lf 3473779)) (node (lf 55528894341157) (lf 1695949) (lf 132507124760752) (lf 10469531676))))) (node (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (lf 92370051022980) (lf 1925327) (lf 974899)) (node (node (lf 112710479093893) (lf 126455112319016) (lf 112710479093893) (lf 112710479093893)) (lf 4228243471) (lf 6107586579) (lf 3244301)) (node (node (lf 118208171532435) (lf 1597564) (lf 118208171532435) (lf 118208171532435)) (lf 12953395353) (lf 1826911) (lf 3342661)) (node (lf 105014166282391) (lf 12953575613) (lf 15973802150) (lf 3187075))) (node (node (node (lf 2483200005) (lf 10603888670) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 15906480325) (lf 8389615675)) (node (node (lf 6493974569610265067656) (lf 876596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941055115281) (lf 103366625961301253300994070) (lf 3490077)) (node (node (lf 10330320810210796666888) (lf 876628) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738221977645) (lf 140202833862871) (lf 3391829)) (node (lf 53328528793625) (lf 55531042054213) (lf 893035) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (lf 10994736881380318609442) (lf 16040714439) (lf 140203773386943)) (node (node (lf 29139004497941) (lf 131953610063926) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 53332287348761) (lf 3506473)) (node (node (lf 10404369013426501148690) (lf 15772418144) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356146207) (lf 6510338081) (lf 3514795)) (node (lf 123705863954589) (lf 56630687883271) (lf 130307833036972) (lf 85772107743256))) (node (node (node (lf 79791760605864921497911300) (lf 16107044899) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3020201997) (lf 123709085556937) (lf 3162371)) (node (node (lf 47832447000599) (lf 13422362691) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136010772) (lf 1810525) (lf 3506485)) (node (node (lf 85837127663781805736230924) (lf 16108052592) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 105015911309471) (lf 55531981545509) (lf 3244397)) (node (lf 319523) (lf 99135754491495030974873608) (lf 8855513644349823500462) (lf 10201423896)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 5436448837) (lf 811091)) (node (node (lf 9961593105864873598982) (lf 11275305000) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040468655) (lf 51132995510293) (lf 3391763)) (node (node (lf 118209782210711) (lf 117661166649416) (lf 118209782210711) (lf 118209782210711)) (lf 105565331456152) (lf 53332690001951) (lf 3408201)) (node (lf 122606218076311) (lf 12953460897) (lf 130857387475110) (lf 3441021))) (node (node (node (lf 13221601413) (lf 126454441230366) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 8707854109071898083468) (lf 8389615709)) (node (node (lf 7674638256168252850312) (lf 17046683700) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 103367511432038389123694614) (lf 3522847)) (node (node (lf 10330573015638421454856) (lf 17046683732) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 68723839311901) (lf 140202833862815) (lf 3539285)) (node (lf 35736342732825) (lf 55531042021381) (lf 1941739) (lf 105562780467216))) (node (node (node (lf 13355901063) (lf 13423108168) (lf 13355901063) (lf 13355901063)) (lf 1925293) (lf 1712209) (lf 140203706269886)) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (lf 8855301943827497320616) (lf 48933972287513) (lf 3244331)) (node (node (lf 120407060603027) (lf 15435874404) (lf 120407060603027) (lf 120407060603027)) (lf 34638307647519) (lf 123710025113761) (lf 3391845)) (node (lf 123708011454623) (lf 127008023060679) (lf 69826438291535) (lf 92369177608216))) (node (node (node (lf 110512261111943) (lf 17046683683) (lf 110512261111943) (lf 110512261111943)) (lf 15906250925) (lf 123709085556881) (lf 3252619)) (node (node (lf 47830836371463) (lf 14362001475) (lf 47830836371463) (lf 47830836371463)) (lf 11437512784544503578662) (lf 68725718605853) (lf 3473719)) (node (node (lf 8117414157133615939732) (lf 17047576702) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551833775) (lf 13134550210374361710628) (lf 3285391)) (node (lf 1368227) (lf 110514274869385) (lf 7584211053) (lf 139648178307096)))) (node (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 7315497029) (lf 8523800679)) (node (node (lf 927837190414786694) (lf 548916) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 12544200348022960848916) (lf 3408153)) (node (node (lf 7896026205551489900690) (lf 13422649416) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4228341787) (lf 69825364418639) (lf 3539273)) (node (lf 8191075032088930599054) (lf 581699) (lf 62129454243913) (lf 3359103))) (node (node (node (lf 2617319431) (lf 139648580960286) (lf 2617319431) (lf 2617319431)) (lf 10920940888539839889416) (lf 7449747535) (lf 8389501021)) (node (node (lf 82814444134824463330082835) (lf 109963377180726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849705) (lf 14899929238) (lf 3309861)) (node (node (lf 10268876937) (lf 14362173526) (lf 10268876937) (lf 10268876937)) (lf 106115557187741) (lf 140202699579599) (lf 3473751)) (node (lf 35736342700049) (lf 109964384813188) (lf 62129722662989) (lf 9664364560))) (node (node (node (lf 40133852209159) (lf 14362632278) (lf 40133852209159) (lf 40133852209159)) (lf 1925307) (lf 62128917192777) (lf 8523849793)) (node (node (lf 85771907383428) (lf 123158187999296) (lf 85771907383428) (lf 85771907383428)) (lf 3557187603) (lf 6241869851) (lf 3440943)) (node (node (lf 981886983952629915) (lf 1015908) (lf 981886983952629915) (lf 981886983952629915)) (lf 96114251527134608856825886) (lf 123709958095008) (lf 3539301)) (node (lf 106113677893777) (lf 127008023044231) (lf 110621361578709332567638062) (lf 10201096216))) (node (node (node (lf 110511187435657) (lf 105564391079976) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 132505178546321) (lf 3350935)) (node (node (lf 87421443301523) (lf 819267) (lf 87421443301523) (lf 87421443301523)) (lf 93696104730988573316399126) (lf 68725987057693) (lf 3375425)) (node (lf 18144022454295) (lf 9371810785588751548574) (lf 61029808365639) (lf 3359091)) (node (lf 29139809902597) (lf 114362699792520) (lf 111225344864161882050265136) (lf 10469408796)))) (node (node (node (node (lf 1409359877) (lf 105563719991326) (lf 1409359877) (lf 1409359877)) (lf 88859811120685952352403462) (lf 14832771277) (lf 7986798647)) (node (node (lf 82208726765350394861289480) (lf 14362001460) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416622121) (lf 48934106488855) (lf 3244315)) (node (node (lf 18143619768341) (lf 14362001492) (lf 18143619768341) (lf 18143619768341)) (lf 104466222637210) (lf 123710025195735) (lf 3260747)) (node (lf 18144022470681) (lf 1630403) (lf 62129454227497) (lf 3539327))) (node (node (node (lf 4765048839) (lf 1335348) (lf 4765048839) (lf 4765048839)) (lf 11342766217) (lf 14966989007) (lf 14020088513050138345532)) (node (node (lf 29138736029715) (lf 12214632502) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 53332287348821) (lf 3375401)) (node (node (lf 17044376608787) (lf 139652339056726) (lf 17044376608787) (lf 17044376608787)) (lf 35738356244511) (lf 9371954918371161194702) (lf 3342685)) (node (lf 87046201075363972919820304) (lf 56630151028807) (lf 110016824881924623630434348) (lf 126453501706256))) (node (node (node (lf 22541666230281) (lf 1335396) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 132505178595529) (lf 8389533793)) (node (node (lf 30238650343447) (lf 15772155968) (lf 30238650343447) (lf 30238650343447)) (lf 1387141674136125476) (lf 14967087323) (lf 3375413)) (node (node (lf 51129505521691) (lf 131956831289446) (lf 51129505521691) (lf 51129505521691)) (lf 140200686117047) (lf 6913040483) (lf 3457383)) (node (lf 123708011454617) (lf 1646665) (lf 140203907735759) (lf 117657945423896))) (node (node (node (lf 9887797121270329483268) (lf 11274977320) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 6107603027) (lf 3383707)) (node (node (lf 118208171548823) (lf 1925187) (lf 118208171548823) (lf 118208171548823)) (lf 104465886920854) (lf 123709890977949) (lf 3547567)) (node (lf 52231030431767) (lf 35738356260897) (lf 108203214782563847118569510) (lf 3506547)) (node (lf 55528894275589) (lf 1679555) (lf 132506990543024) (lf 13087506460))))) (node (node (node (node (node (lf 1204357) (lf 10469802012) (lf 1204357) (lf 1204357)) (lf 94569074278532) (lf 1794243) (lf 1007715)) (node (node (lf 918828892453707908) (lf 11275165736) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 51133264076883) (lf 3244303)) (node (node (lf 118209782145171) (lf 17046683715) (lf 118209782145171) (lf 118209782145171)) (lf 1581225) (lf 53332690034775) (lf 3227975)) (node (lf 122606352326807) (lf 12953575601) (lf 130857387475110) (lf 3219847))) (node (node (node (lf 4630683653) (lf 117658348077086) (lf 4630683653) (lf 4630683653)) (lf 8486285992611741450374) (lf 13758931085) (lf 8523833435)) (node (node (lf 7674566190327676371080) (lf 1925172) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672361) (lf 103367511432038939215151126) (lf 3522845)) (node (node (lf 84628054144109948558278664) (lf 1925204) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738221977629) (lf 123710025162911) (lf 3424597)) (node (lf 35736342749201) (lf 46734143692805) (lf 909419) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 1335363) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 13893165199) (lf 17114710238)) (node (node (lf 46731190542357) (lf 12214829110) (lf 46731190542357) (lf 46731190542357)) (lf 132503030800529) (lf 48934106505241) (lf 3522857)) (node (node (lf 87421711769747) (lf 131956428636256) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956063) (lf 106389051217826615441096736) (lf 3228003)) (node (lf 123705863954585) (lf 98531217785703672605851654) (lf 1957999) (lf 86871619387416))) (node (node (node (lf 92918464454791) (lf 16107462768) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 132505178579145) (lf 3187075)) (node (node (lf 47830836371475) (lf 13423370312) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 53332555817045) (lf 3522869)) (node (node (lf 121506840682651) (lf 1015915) (lf 121506840682651) (lf 121506840682651)) (lf 140200551866551) (lf 57731139018789) (lf 3342701)) (node (lf 417827) (lf 99135754527523827993837576) (lf 9372026984762365821102) (lf 15771828248)))) (node (node (node (node (lf 1335431) (lf 10469998620) (lf 1335431) (lf 1335431)) (lf 30239321546759) (lf 6241787981) (lf 811059)) (node (node (lf 87420906365063) (lf 139649252048936) (lf 87420906365063) (lf 87420906365063)) (lf 12819226791) (lf 12544200349672429731908) (lf 3178773)) (node (node (lf 118209782145159) (lf 123158724870216) (lf 118209782145159) (lf 118209782145159)) (lf 1531963) (lf 69825498701855) (lf 3424585)) (node (lf 105014031999119) (lf 869299194305052832) (lf 62129454243941) (lf 3473789))) (node (node (node (lf 13221666949) (lf 10604077086) (lf 13221666949) (lf 13221666949)) (lf 22542605918217) (lf 1695823) (lf 68727732019293)) (node (node (lf 7674638256168252833928) (lf 105565330604086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 122609976533143) (lf 3244321)) (node (node (lf 10330573015638421438472) (lf 123159664394326) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 33538661785629) (lf 140202699612375) (lf 3359063)) (node (lf 53328528777241) (lf 97926090784102505085681668) (lf 1958123) (lf 9664225296))) (node (node (node (lf 13356032135) (lf 688163) (lf 13356032135) (lf 13356032135)) (lf 1433763) (lf 53331750412361) (lf 140203706269886)) (node (node (lf 46732801187861) (lf 109964048269376) (lf 46732801187861) (lf 46732801187861)) (lf 8855234388183685070992) (lf 53332287234073) (lf 3260715)) (node (node (lf 120407194820755) (lf 876644) (lf 120407194820755) (lf 120407194820755)) (lf 69823216672815) (lf 123709890896033) (lf 3424613)) (node (lf 88521223381137) (lf 118210990497927) (lf 69826438291503) (lf 10200973336))) (node (node (node (lf 110510650499205) (lf 17046986878) (lf 110510650499205) (lf 110510650499205)) (lf 12684992677) (lf 132505178579089) (lf 3260675)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (lf 11437512784544503578646) (lf 53332555767885) (lf 3506487)) (node (node (lf 8117414157133615939724) (lf 16107143280) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200551833759) (lf 13134568226422339960868) (lf 3441009)) (node (lf 1351717) (lf 114362699792580) (lf 62129856946225) (lf 86871887822876)))) (node (node (node (node (lf 873787397950718084) (lf 92369580261406) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540137479) (lf 7315628109) (lf 8523800663)) (node (node (lf 927837191354310790) (lf 1597492) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 12544200349672429617172) (lf 3473689)) (node (node (lf 7896026202252887867526) (lf 131954818023496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8254873627) (lf 52232641437727) (lf 3162443)) (node (lf 8191210140627843104918) (lf 680003) (lf 62129454243881) (lf 3383707))) (node (node (node (lf 4764803079) (lf 11274616867) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929608) (lf 6375989319) (lf 8389500989)) (node (node (lf 10403111059) (lf 12214501430) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 14430027926) (lf 3211559)) (node (node (lf 10805780617) (lf 15772336214) (lf 10805780617) (lf 10805780617)) (lf 106115557073053) (lf 122609976598687) (lf 3490135)) (node (lf 53328528744465) (lf 112163408068740) (lf 68727060930605) (lf 117657408552976))) (node (node (node (lf 40134925950983) (lf 15033172003) (lf 40134925950983) (lf 40134925950983)) (lf 1053944579064430754) (lf 53331750363153) (lf 8523751521)) (node (node (lf 1237015) (lf 12885721152) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 6376087635) (lf 3457327)) (node (node (lf 981886983818403986) (lf 17046683748) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405471) (lf 1013431976714698912) (lf 3359079)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 140203907735783) (lf 13087473688))) (node (node (node (lf 110512261177481) (lf 11274838056) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 132506252353681) (lf 3416479)) (node (node (lf 100615582834835) (lf 1597540) (lf 100615582834835) (lf 100615582834835)) (lf 12819292327) (lf 68725718556749) (lf 3408193)) (node (lf 34636831121435) (lf 9371810785588483047582) (lf 108203214782563847118798918) (lf 3391859)) (node (lf 55528894308389) (lf 114362699776136) (lf 132507124990160) (lf 100066027552796)))) (node (node (node (node (lf 2483101701) (lf 10603749406) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 15906513101) (lf 7986667575)) (node (node (lf 82209907429036952849072136) (lf 15033172020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688745) (lf 65427317907527) (lf 3277083)) (node (node (lf 18143619768329) (lf 15033172052) (lf 18143619768329) (lf 18143619768329)) (lf 1548349) (lf 140202833862875) (lf 3293515)) (node (lf 35736342749213) (lf 1613893) (lf 57731139051561) (lf 83572547584016))) (node (node (node (lf 9597689991) (lf 12214255651) (lf 9597689991) (lf 9597689991)) (lf 11879653513) (lf 16040730831) (lf 2089087)) (node (node (lf 46730922074131) (lf 126456051843126) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766673) (lf 48934106603593) (lf 3408169)) (node (node (lf 32437673631771) (lf 15033204832) (lf 32437673631771) (lf 32437673631771)) (lf 35738356211759) (lf 9371950412022486253726) (lf 3211615)) (node (lf 88521357631641) (lf 56630687899719) (lf 132507057627309) (lf 131951059927056))) (node (node (node (lf 40133852274697) (lf 15435874339) (lf 40133852274697) (lf 40133852274697)) (lf 3288702989) (lf 132506252353743) (lf 8389533761)) (node (node (lf 47830836387863) (lf 131954281152576) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674136125460) (lf 14832853147) (lf 3391797)) (node (node (lf 51129237069845) (lf 15436054630) (lf 51129237069845) (lf 51129237069845)) (lf 106115691307167) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 123708011454609) (lf 40136939708425) (lf 140203907735727) (lf 123155503644696))) (node (node (node (lf 86321394720901) (lf 117659019165736) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 5704933395) (lf 3178761)) (node (node (lf 100615582834823) (lf 16107044931) (lf 100615582834823) (lf 100615582834823)) (lf 1581239) (lf 123709890863261) (lf 3178821)) (node (lf 86441664369572614550798358) (lf 4362592289) (lf 108203214782563297027211302) (lf 3539315)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 1007735) (lf 109961632350236))))) (node (node (node (node (node (lf 1335429) (lf 126454307012636) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 1053962173398220994) (lf 1007699)) (node (node (lf 1171471) (lf 15771959336) (lf 1171471) (lf 1171471)) (lf 91277957943850287122137102) (lf 51133264076869) (lf 3522833)) (node (node (lf 100615985488007) (lf 17047249022) (lf 100615985488007) (lf 100615985488007)) (lf 1581209) (lf 53332690001999) (lf 3293511)) (node (lf 87421577519247) (lf 12953575585) (lf 15503769766) (lf 3375485))) (node (node (node (lf 4630814725) (lf 123155906297886) (lf 4630814725) (lf 4630814725)) (lf 8486322024707295297670) (lf 15906611405) (lf 8255135803)) (node (node (lf 7674638247921714299016) (lf 16107044916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605713) (lf 103367511405016791359471638) (lf 3440927)) (node (node (lf 10330573015638421454868) (lf 16107044948) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 68723839311925) (lf 140202833862863) (lf 3473749)) (node (lf 53330676293663) (lf 55530236715013) (lf 876643) (lf 9664102416))) (node (node (node (lf 13355835527) (lf 1597603) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 16040845519) (lf 17114710206)) (node (node (lf 29138736029701) (lf 139650191573046) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607889) (lf 53332287332425) (lf 3162411)) (node (node (lf 102815008792731) (lf 15033401440) (lf 102815008792731) (lf 102815008792731)) (lf 34638576148511) (lf 123710025212113) (lf 3342691)) (node (lf 106113677910161) (lf 118211393167559) (lf 69826572574823) (lf 10200834072))) (node (node (node (lf 110510650499207) (lf 1015843) (lf 110510650499207) (lf 110510650499207)) (lf 7315234829) (lf 114912724066449) (lf 3195139)) (node (node (lf 47832446984211) (lf 688195) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 68725718605909) (lf 3359031)) (node (node (lf 6936696433977169445004) (lf 1925244) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551866527) (lf 13134568226422340206660) (lf 3211631)) (node (lf 811043) (lf 99135754527527676485877768) (lf 9372022478413690945710) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 139648446742556) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 7315529805) (lf 679987)) (node (node (lf 96217938927759) (lf 12214255668) (lf 96217938927759) (lf 96217938927759)) (lf 11745419407) (lf 12544200349672429731860) (lf 3277079)) (node (node (lf 6715326495144419672198) (lf 13422592072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4228358203) (lf 69825364451415) (lf 3457353)) (node (lf 122608365592719) (lf 1597507) (lf 57731273498697) (lf 3506557))) (node (node (node (lf 1105927) (lf 131951999451166) (lf 1105927) (lf 1105927)) (lf 10920688686960707141640) (lf 5436465223) (lf 68727732019261)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 14899929286) (lf 3178789)) (node (node (lf 10805780631) (lf 14362116182) (lf 10805780631) (lf 10805780631)) (lf 68723570810925) (lf 122610245099679) (lf 3408215)) (node (lf 35736342732817) (lf 97926681079912863791333380) (lf 1941613) (lf 13087408144))) (node (node (node (lf 1122313) (lf 1335380) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 44535523123217) (lf 8523849841)) (node (node (lf 46732801122309) (lf 12885590080) (lf 46732801122309) (lf 46732801122309)) (lf 3691421747) (lf 1794139) (lf 3309867)) (node (node (lf 837756402579759250) (lf 1925220) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823216672799) (lf 123709958095056) (lf 3457381)) (node (lf 106113677893785) (lf 127007083520135) (lf 61029808201775) (lf 100065759117336))) (node (node (node (lf 110511187370117) (lf 11274715176) (lf 110511187370117) (lf 110511187370117)) (lf 11611185293) (lf 132506252353737) (lf 3293443)) (node (node (lf 47832446984199) (lf 15033172035) (lf 47832446984199) (lf 47832446984199)) (lf 11437512780695877238806) (lf 68725987057749) (lf 3522871)) (node (node (lf 8117414157133615890572) (lf 139654083887216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200551768223) (lf 1892455) (lf 3457393)) (node (lf 29140078370853) (lf 936859236700815496) (lf 7584210993) (lf 10940022812)))) (node (node (node (node (lf 1089541) (lf 10603626526) (lf 1089541) (lf 1089541)) (lf 88858040197222780681601030) (lf 7315496973) (lf 8523800631)) (node (node (lf 1187857) (lf 13422362676) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 1761367) (lf 3490073)) (node (node (lf 7896026205551489900678) (lf 13422788680) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685107355) (lf 69825364418591) (lf 3195211)) (node (lf 8191210140627843072142) (lf 811075) (lf 57731273269289) (lf 3441023))) (node (node (node (lf 2617434119) (lf 11275624488) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331913224) (lf 7449731143) (lf 8389369917)) (node (node (lf 84672462880915) (lf 117659958689846) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607919) (lf 122060220711062) (lf 3227943)) (node (node (lf 720660063086346376) (lf 131955757547606) (lf 720660063086346376) (lf 720660063086346376)) (lf 1564735) (lf 140202699579551) (lf 3539287)) (node (lf 53330676293657) (lf 1630279) (lf 68726792429645) (lf 123154966773776))) (node (node (node (lf 22541666164741) (lf 15033720928) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 62127843385361) (lf 8523751489)) (node (node (lf 30238247673875) (lf 126456722931776) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 6376087579) (lf 3178801)) (node (node (lf 981886983952621714) (lf 15435915366) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117051) (lf 123709957996704) (lf 3408231)) (node (lf 123708011454621) (lf 8486430125394151096454) (lf 132507192058063) (lf 109961363914776))) (node (node (node (lf 110512261243017) (lf 13087604776) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 8855378520966094717072) (lf 3514795)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 12819292311) (lf 68725718556701) (lf 3440961)) (node (lf 52231030448159) (lf 1581121) (lf 108203214782563847118798886) (lf 3424627)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 132507124990128) (lf 105563585773596)))) (node (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 14027432077) (lf 8523849851)) (node (node (lf 114908697059465) (lf 819252) (lf 114908697059465) (lf 114908697059465)) (lf 35737416622097) (lf 52232641372183) (lf 3293467)) (node (node (lf 48929945346057) (lf 819284) (lf 48929945346057) (lf 48929945346057)) (lf 35738222026805) (lf 123710025195679) (lf 3342667)) (node (lf 18144022437905) (lf 46734412161093) (lf 62129453998121) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 14027448463) (lf 8523604031)) (node (node (lf 29139004465171) (lf 12214689846) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607917) (lf 48934106603545) (lf 3424553)) (node (node (lf 50029859676187) (lf 126458870415456) (lf 50029859676187) (lf 50029859676187)) (lf 35738356211743) (lf 1843297) (lf 3318163)) (node (lf 88521357631633) (lf 47833655336967) (lf 131957302051020) (lf 9664692240))) (node (node (node (lf 40134926016521) (lf 15436374118) (lf 40134926016521) (lf 40134926016521)) (lf 7315267629) (lf 123709085573265) (lf 8389402689)) (node (node (lf 30238247673863) (lf 12885917760) (lf 30238247673863) (lf 30238247673863)) (lf 1387137825643986964) (lf 14967070875) (lf 3424565)) (node (node (lf 85837127663781805736280084) (lf 139653412798566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200686117039) (lf 59930430972003) (lf 3539303)) (node (lf 7084274890716363292816) (lf 99135754527527676485877828) (lf 140203773452495) (lf 10201366552))) (node (node (node (lf 95118293082253) (lf 123156577386536) (lf 95118293082253) (lf 95118293082253)) (lf 3154436111) (lf 6107619411) (lf 3227913)) (node (node (lf 118207768879239) (lf 16107724912) (lf 118207768879239) (lf 118207768879239)) (lf 1499305) (lf 123160135155916) (lf 3227973)) (node (lf 88521357615255) (lf 4362575905) (lf 131407143297191) (lf 3252619)) (node (lf 88255274414894044026257412) (lf 1695939) (lf 974947) (lf 10469670940))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25ce1de84c10941 0x59a4bac4790949 0x952136c26d04de 0x1d2a137c35706be) (w 0x1804251435f8f12 0x19ec39684a38952 0x25de09584a98d22 0x128a4bcc50b0986)) (q (w 0xb724bdc50b0986 0x12ba4bec2cf0196 0x1e54396497f8a66 0x1b9a4c1c7091303) (w 0x261e34889858f2a 0x2626167812705da 0x12fc093498b8196 0xc5c0ab498d81c6))) (q (q (w 0x1a424c7c16902de 0x147c20349919302 0x183c25249938a52 0x147420349958c06) (w 0xb3c17649978a4e 0x123a4cdc0ed1333 0x12ca4cec479097a 0x1e543c9499f81f6)) (q (w 0x12f407684a68f27 0x48a4d0c4790c3a 0xb724d1c1ab018a 0x183c19289a58186) (w 0x25ee06e897a934f 0x26a614682f5044d 0x20c24d5c30910e5 0x26b64a388df0396)))) (q (q (q (w 0xd561aa835d04a9 0x1c824d7c55b0ae9 0x12844d8c72d0f2a 0x1b7c3c086a09367) (w 0x26d63c486f48d43 0x12424d5c3071355 0x1dcc30849b79362 0xdbc12a47738cf6)) (q (w 0x1b7e3c086de9373 0x14dc4ddc3610c91 0x1d6c3b88732937b 0x27064c286da937f) (w 0x1c8a4e1c60b0ad5 0x1a8417049c58f12 0x87c2c349c782c6 0xe044da86dc9393))) (q (q (w 0x136418a8142936b 0x19d436e82de862b 0x272e1e584b489b3 0x1f2c4e6c3050fa1) (w 0x1e0439249cf9356 0x274629284b28e4b 0x12da4e9c30910dd 0xfca4eac537079a)) (q (w 0x1b7c17149d788de 0xbaa4ecc3810dee 0xbaa13fc28304fe 0x11bc2ac42838dce) (w 0x1a8e33b86a293b7 0xfdc367873f0e39 0x19cc368471d8486 0xd840cb46d18486))))) (q (q (q (q (w 0x277e306856a93bb 0xfca4f0c537133d 0x1b7220cc3f10832 0x1d0c37149e38f12) (w 0xb7c4f3c72913cb 0xb3c4f5c49113d3 0x1d3c3b8872693db 0x27c62b5849113df)) (q (w 0x1fa21b2c36504a9 0x27d64e789f38cbe 0xb86170860f0925 0x22424fbc7430e51) (w 0x233a4fcc89d03b6 0x234a4fdc91d03b6 0x12c24fec1d1039e 0x1e543aa49ff8a4a))) (q (q (w 0x15e4501c7491403 0x281e3078490940b 0x1562367c6cf0485 0x14ac2ab4a0989c6) (w 0x13742a94a0b838a 0x10841e48406941b 0x64a507c3f507e6 0x110c2f34a118292)) (q (w 0x285621185f49427 0x110426d8421080d 0x138250bc5570ab2 0x14ac4ee414b8296) (w 0x19d437449dd8396 0x5250cc6dd05da 0x58a409c813103e 0x3d400a481f89e6)))) (q (q (q (w 0x3d648388c701fa 0x246a07ec6df0f15 0x133426489090796 0x286e32f88d08dbf) (w 0xfd250ec939060e 0x28862258a1f809e 0x1b7c1e58a1d0fb5 0x245c2638928943b)) (q (w 0x1f34180888e9447 0x289e18088b4944b 0x131c45a4a298fb2 0x131c3ec4a2b9166) (w 0x197c4674a2d8fae 0x131c32f88cc945f 0x288c5168307145e 0x24a236fc6df143a))) (q (q (w 0x28763ec8307145e 0x28c636e87890d79 0xaac2cd82db0462 0x1e0437b4a3383ea) (w 0x130c50e46bf8d7e 0x14ea36fc6df0976 0x65c0c8844109be 0x12ac33c87368323)) (q (w 0x183c16e453b8dde 0x28760d387c48def 0x19a251ac05f0f39 0x43658a378efe) (w 0x451b87189473 0xb3c16d4a3787ee 0x28f63bf87189477 0x185451fc5090941)))))) (q (q (q (q (q (w 0x1c8c3c4870a9483 0x291616782ea9487 0x7d42b54a478c2e 0x19c633986709493) (w 0x1234339c60b0acd 0x1d2e33a87230e96 0x1bb4525c7430e69 0x293e0fa8230949b)) (q (w 0xd045234a518b36 0x13c4066848e948f 0x295632887e894a7 0x295e0fa859d0ad5) (w 0x27d252cca550fd5 0x1f441ad82230452 0xa3402681eb0cbe 0x19dc3768a4493eb))) (q (q (w 0xcdc30e84a10e6a 0x15fc4fa864694b7 0x22424fac7e914b2 0xa3411183050cbe) (w 0x233252cc04d03d6 0xc9c52ec8d50746 0x1b6c390897d092a 0x32c17586e70cf6)) (q (w 0x22b252fc60f0c02 0xc9c40d4a618cbe 0x1b8c174897d01b6 0x1ca433d86770dce) (w 0xb3c52f848f0e42 0xf2c29b830514c2 0xcdc27786df040e 0x1340f5828d0446)))) (q (q (q (w 0x209252fca590196 0xc9c06d88d106c2 0xbac4be82e90c3a 0x19ec3738337059e) (w 0x1ca433b86e30e42 0x20641b08a6094c7 0x1cb453188b712f6 0x23424bdc7210cf6)) (q (w 0x1b6c4be8327060a 0x22dc17586e70cf6 0x123c300860f08f2 0xcdc27783b712f6) (w 0x88c52c8a5f0196 0x13410381eb051a 0x1874250497b8dbe 0x66418e838c94b3))) (q (q (w 0x22ec2d888c294bf 0x296623c8a5894c3 0x27d42bf897b0c8d 0x10e42de840692f7) (w 0x298e1cd85f90bee 0x25ee2bf897b0c89 0x191a532c479091d 0x9ac2fa4a6785ea)) (q (w 0x299c4bd426b8bf2 0x2934251497b8afe 0x266e30e899a94d3 0x29ae2fa826b0b85) (w 0x29b614482390445 0xbd41118305145d 0x1340f58647051a 0xbba4bdc57f12f6))))) (q (q (q (q (w 0xb3c2518a2f949a 0x3744bc4a6f81c6 0x29c63a1871092f3 0x19e434c4a738d86) (w 0x12ca53ac12d0d33 0x19444954a778a5e 0x19444554a7992f6 0x29f61d1848c94f7)) (q (w 0x1e2a53fc0c50fe5 0x197c47047258e4a 0x19ac33480009503 0xa0e33d82828cd3) (w 0x19ae32883051501 0x2552541c1f512a9 0xf2c542c9190746 0x125424784791276))) (q (q (w 0xb7c37186770e52 0x2a0c16f46779506 0x125452183e09507 0x2a26349812c950f) (w 0x19de44680cb0ced 0xb3c545c2fd118d 0x1b7c32f88e10cee 0x27d44bd866b09de)) (q (w 0x7d4497466b94f2 0x123c4d88a3e8cef 0x123a53cc4790c2a 0x1c8c16f8a8d8c1e) (w 0xa241c64a8f8dba 0x112c2fa4a91851a 0x19ae328866a9527 0x17dc2fc841d0b85)))) (q (q (q (w 0x2a5e2ce83e4952b 0x29ea54cc1470329 0x2452335c66b12f6 0x4aa4bdc90f0b62) (w 0x18454b4a7b80b6 0x225c1d1889e952f 0x22ec1d188b29537 0x1b1633c86c4953b)) (q (w 0x5b2377c6790ddd 0xb3c16f4a9f828e 0x19e43724aa18196 0xeac1d2890e8cf3) (w 0x28e651c82429547 0xbaa365c6cb0485 0x1841f24aa58c1a 0x2aa62ce8950954f))) (q (q (w 0x1dba38cc71907ed 0x16641ef476f8ee2 0x5242704aab8746 0x114c5554aad8a62) (w 0x2abe06588a89557 0x4b2558c0d50965 0x14c43224ab3809e 0x2a541248a6306e2)) (q (w 0x8e446f866112da 0xa3417a8223060a 0x7ac4b389710c8e 0x1a4a11cc57f009a) (w 0x2ad636e8a638f12 0x294255bc35f0e15 0x281c16f4a518556 0xb7a55cc6dd0e46))))))) (q (q (q (q (q (q (w 0xd3c4c54abb8196 0x1c3a55ec61701b6 0x2afe34a870f8ee2 0x9d253fc0cb14fd) (w 0x290c2484ac180fe 0x18402e87a49587 0x185c06d82f0958b 0x2b264e28692958f)) (q (w 0x2565c4ed0919 0x254a566c6650cc6 0x8e2567c9170746 0x298c55c4ad18cb2) (w 0x32c1d181f5025a 0x298e03088a912a6 0x2b44569c2fd11bd 0x914182822295ab))) (q (q (w 0x6d43df82c7152a 0x222a56bc96703d6 0x2b5c5318ad9860a 0x15fc0268ad5122e) (w 0x2b4446f83cb0dbe 0xd3c5634a6392da 0x298c32a8238958f 0x298e0fa89528473)) (q (w 0x19ac11c4ad19152 0x1c8c247423993ea 0x260436d47238cea 0x2a8456bc4a715ab) (w 0x2b6e23c861d01c6 0x1a5456ec7710d81 0x140c326897095bf 0x15fc1db84a1147e)))) (q (q (q (w 0x191c4b84a3f8dbe 0x10a454f4ae18c2a 0x9ac2fa82550b86 0xebc528896d08e6) (w 0x6fc33186650dfa 0x448b87bf1062 0x36406e831d101a 0x7c030805100b6)) (q (w 0xb8c52984e309da 0x2a3c55c812d024e 0x1a4435d86db0e42 0x1cb4397867b0cea) (w 0x237c0db8ae1147e 0x88417e82f51116 0xedc56d88c5043e 0x1b7c2bf820703d6))) (q (q (w 0x11e4480886712ce 0x264425342218196 0x1874071898d04d7 0x28bc25342f588f2) (w 0x187407182cf0cc7 0x19d632c88de8ccb 0x87c4458ad10441 0x11e44548665118a)) (q (w 0x1b7c10383b71272 0x2aea110c23913ea 0x2b2409342398cf2 0x123a51fc48f13eb) (w 0x79455d4a8f9592 0x19ac1104a9f83c2 0x25e60d189788443 0x2ae630e833f05e1))))) (q (q (q (q (w 0x2902536c1eb14d9 0x180c1744ae188f2 0xbf445b42e985e2 0x37440c42f191a2) (w 0x2b9655a82de95c7 0x29ba573c2cf05dd 0x183c2534a6f8c3a 0x2bae063812c95d3)) (q (w 0x2bb60fa859d0465 0x19ee33d86e705dd 0x19ac4944aef81b6 0x1fc05442218442) (w 0x1a5c4f282dc8cd7 0x2bc655f812a93cb 0x2a2579c0dd1041 0x1845764af58582))) (q (q (w 0x2a5c5398aec95ef 0x51405b4a7380c2 0x19361b3864c828b 0x22ca54bc3010441) (w 0x1bac3888a471556 0x1b0436187710e86 0x1e5435d46c194a2 0x198a373c6e70d87)) (q (w 0x64441846638c3a 0x191c33180d501da 0x81c111828f051a 0xb3c02683b703d6) (w 0x15fc1848939118a 0x22a411086df0a7e 0x24a449c8479152e 0x20340e788de8323)))) (q (q (q (w 0x1c843768a53148e 0x1cb439a87950e86 0x88a0e7c47915c2 0x191c14687118612) (w 0x24e40c881cf12e2 0x1341db81eb040e 0x22a411086df0afe 0x6464948a97118a)) (q (w 0x191c4b686c112e1 0x237c122828d152a 0xc1c53682231116 0x81c0c883cb0612) (w 0x15fc02683b703d6 0x2a5c45482210dbe 0x646494895312ce 0x24a0e7c33f1489))) (q (q (w 0xcc43fb46c1851e 0x294e52684a68dbf 0x2382179c61d05e6 0x2be632f8aab8ca2) (w 0x88402681eb0e21 0x19de33b887c95f7 0x2a0257ec6510321 0xa343238afd060e)) (q (w 0x8840c88a9715f6 0x2a544b741918afe 0xc9c16782451466 0x2234470897112aa) (w 0x29b445588c70446 0x25ac1808309060e 0x1c42110c1eb040e 0x884323828d0602)))))) (q (q (q (q (q (w 0x191a110c04d03d6 0x1340f58223051a 0x22b423c8664851b 0x1f4446888cf1122) (w 0x231453789388e23 0x230a519c7e91152 0x11e452d4a818cba 0x296e5408a6f0fb2)) (q (w 0x296e52d865d126d 0x226444782f51135 0x1c445198a5b0f9a 0x226425f889a8e23) (w 0x270416e4a338f9a 0xc9c540cab914b7 0x233c41182cf01c6 0x2a0254bc4bf116a))) (q (q (w 0x1f14167832701da 0x2a0654b87cf139e 0x2a5e49b865d11a1 0x12fc4944a819502) (w 0x28cc54087e91272 0x5405b80b90e22 0xfd42ac83b10332 0x2a544cb8463141e)) (q (w 0xdc412482530632 0x81c28e852b022e 0x191c11483b703d6 0x191422083d50a06) (w 0xa3410e83050476 0x1341cd857f14da 0x247425f8a6e843b 0x1f7445c892d113a)))) (q (q (q (w 0x81c3228503043a 0x8762bf8191076e 0x1c4648e84cb1219 0x265e32285230fba) (w 0x32c1748987024d 0x234c48e80db0342 0x148c41388b9113a 0xcdc10386450a6e)) (q (w 0x148c3224a0f8c8e 0x265c50787dd14df 0xa34182821d0796 0x15fc53381910afe) (w 0x12fc33288aa843b 0xf2c49d892b08f2 0x2744419428d876e 0xbbc0e7893b01aa))) (q (q (w 0x1ca4248860108f2 0x1b8c3c487430dd2 0x2384193897d0dba 0x32c539888d060a) (w 0x255449583a30996 0xa3448c83b712e2 0x252446388ab059e 0x88410e82070fd6)) (q (w 0x8ba146c57f0322 0x29ac14c8423143e 0x8be23785f90bea 0x25bc1178af71231) (w 0x1b743c486bd14a2 0xc9c0fa80cb05c6 0x25ac4b889551256 0x223445582fd11c2))))) (q (q (q (q (w 0x1fac4a4828d043e 0x15fc1038221043a 0x1b14118421d8322 0x8be29b84b28443) (w 0x15a2146c7950e91 0x1ca616f86dd8c1a 0x1bec3c086e50e9a 0x17da372c7910f16)) (q (w 0xbd220ec5f9083a 0x193c45342f5897e 0x129c30585748e9b 0x31427b899c8f17) (w 0x283e27b848e932f 0xfa250fcac90249 0x290c1f44a678e16 0x31450f84909487))) (q (q (w 0x14842574a1f8336 0x2a0628d84ae94e7 0x192257bc1050969 0x26c42474afb8a46) (w 0x16c3d84afd92ea 0x1c842474aff80c2 0x29fc39684f70f2a 0x2264519847912ea)) (q (w 0x22a43f984970232 0xccc19a82549603 0x2c0e29586488667 0x492582ca5d0921) (w 0x153a092c3e7157e 0x173438e4abf8a02 0x182c2bc4b078b96 0x2c2e271854e9613)))) (q (q (q (w 0x1db2586c98307c9 0x3ec25b476d8f02 0x26744d884a6896f 0x11e430c83bd097a) (w 0x1d0c3ae8578961f 0x1faa39ac7350c1a 0x13dc170475d8c9e 0xbca170c0cd0662)) (q (w 0xbce30c84a70e6a 0x124c392c7250c75 0x2c461d485b70e6b 0x205a589c9ef0acd) (w 0x264e44a88a51326 0x155a3adc7710eb5 0x14942ab4b1588ba 0x11742908556962f))) (q (q (w 0x2c6e27e85589633 0x2c7628d84fb0aa5 0x257a361c6c30ea9 0x171432247558c9e) (w 0x2c8632788aa963f 0x2c8e493864f1255 0x24e44b885171061 0x1c9c37082e0964b)) (q (w 0x2c9e4f3849285c3 0x249a594c64f1229 0x1dc43a74b2b8c9e 0x1c32596c2e10e9f) (w 0x1d743f3470d8eda 0x2cbe1db85868edb 0x51c18d4b31840e 0x24dc1de8914828f)))))))) (q (q (q (q (q (q (q (w 0x15ac146872c9667 0x156c1de83a3094e 0x2cd60208586851b 0x259bc45707d1) (w 0x17c1f446718ce2 0x230c076882e9673 0x2cf61de857a9677 0x191a1b2c36b06c9)) (q (w 0x5740be436b8b8a 0x1c843538491091a 0x1cb439887950f02 0x11e425e83a3094a) (w 0x1a9e2ad857682bb 0x1ef2396c5230965 0x1be2398c2ab0552 0x156c2bc46f98df6))) (q (q (w 0x25b259fc619077a 0x44a5a0c7bf055a 0x25d2089c1170016 0xf742484117897a) (w 0x1d663c087589687 0x2bf25a2c0cd141d 0xef42504afd88f2 0x1eac15688dc968f)) (q (w 0x2d2e32e88a69693 0x1aaa5a6c64f101d 0xf3c4eb46ab8df6 0x2d4619b8648969f) (w 0x1bfa5a9c60905da 0x28f61d783f7147a 0x175432689b90c91 0x20c407688c48c9b)))) (q (q (q (w 0x9541b386489373 0x202c507896c96ab 0x1b0602286c096af 0xf622f3c5ad0bcd) (w 0x16b42f143d98736 0xf5e1cd83d68bc7 0xed21eac39b07a9 0xe641d943b58732)) (q (w 0x88e0f582228767 0x892113c1eb044d 0x16b42f2422583d6 0x16fe2d585be8bcb) (w 0x170a2e0c5ab0b81 0x7a410145c38b56 0x7a60f482048407 0x284a102c1eb1351))) (q (q (w 0x168c2dd49a98b5a 0x85e0f182168b77 0x86210dc1e30435 0xe441d7421983c6) (w 0xf161c983c4875f 0xeb22e9c5a50ba5 0x16942e843ad8722 0x15762d3855c8ba3)) (q (w 0x7fa0fec1e103f9 0x4244ea41ff83c2 0x3d643680f493ab 0x2cfa509c4bb15c1) (w 0x18644b94ae18b1e 0x2ae60768ab892e7 0x29e250bc399142d 0x13d45884a798976))))) (q (q (q (q (w 0x2c1e2d28b069623 0xa322fec5fd16a5 0x19bc000428d8c32 0x199e33380008cdf) (w 0x2ca000c66d0001 0x1a2c059466d8d12 0x1a2636382428167 0x90a345c6c90485)) (q (w 0x1b5414342438d9a 0xa1e36982868d8f 0xfda364c71507ed 0x1c6c1fb46cd8e2e) (w 0xfde38f83f68da7 0x157236ac7450ab9 0x1dd4308455d8e8e 0x1c5e3bb86108e2b))) (q (q (w 0x184238dc77d0c21 0x1de4308471f8ef6 0x19b63ca866c8c23 0x1c52059c7890165) (w 0x1dc436347158f12 0x1c5e3c087168d8f 0x1aa234bc7430d2d 0x1bec35246a98e86)) (q (w 0x1a1e37d86868d4b 0x1b22344c7830d11 0x1e1433346c98f06 0x1a2e3c2868a8ccf) (w 0x19fa366c7850d99 0x1dfc358467f8efe 0x1ade3bf86b68d63 0x1c1237dc77f0dfd)))) (q (q (q (w 0x1dfc36a46ff8efe 0x63b580008dab 0x1b4a121c76b0485 0x1cfc34f46d38ed6) (w 0x1c0639f87008d3f 0x19ba382c73f0e0d 0xffc00a466f8e7e 0xe661cc801487ff)) (q (w 0x521c7c38f0029 0xfec00a439b8736 0x1016202801487f7 0x52383c8770029) (w 0x239400a473f91ea 0x1d1647480148e87 0x523a3c8cb0029 0x241c00a476b9206))) (q (q (w 0x1dd647f80148ee3 0x523bbc8ed0029 0x23e400a47799162 0x1df63ea80148ef7) (w 0x523bfc8f10029 0x1ebc00a4781912a 0x563fd80148f07 0x101a009c013080d)) (q (w 0x242034785908e 0x3e00784068013 0xe3a203c8610f09 0x79c2ae438f908a) (w 0x1b560f386d48abb 0x1cfa383c8370e0d 0x212c3a1473f90b6 0x1d1642787448e87)))))) (q (q (q (q (q (w 0x1daa3a3c8430e8d 0x21b43b8476b90d2 0x1dd643287748ee3 0x1de23bbc8530eed) (w 0x217c3bd4779907e 0x1df63e4877c8ef7 0x1e023bfc8570efd 0x1e8c3c147819076)) (q (w 0x563f780148f07 0x1ca2146c58f0519 0x7d42b6472983ea 0x7d44ef82da8f0b) (w 0x1e560348b4e8f13 0x1e8e19283271019 0x1ebe16982d11471 0x1f5617182dd03e6))) (q (q (w 0x1e264f1835f0f11 0xbb23f7c35f0ad1 0xbb23fdc33f01da 0x149c00748458dde) (w 0x104c38e48478a3a 0x15a42b585a304be 0x225c1de88a09097 0x12041df866890c3)) (q (w 0x1fea43bc4a50946 0xcac3f94895859e 0x11742a748b1864e 0x208419f88b29197) (w 0xb4c09d866c91cb 0xb3c52d899a91d3 0x1d3c2b448ed867e 0x23d630288f18dc2)))) (q (q (q (w 0x28da47cc6fd0759 0x125247fc47d08f6 0x2b2424a4903818a 0x3144efc12d120f) (w 0x281c16e4a3789e2 0x28e2503c9e3138a 0x19a259fc20b0422 0x83c3534b4f81ae)) (q (w 0x1714281864496a7 0x2d6e16a8a3896b3 0x2d763d481d30fe9 0x35c5afc2d705d9) (w 0x2d8e272848c96c3 0x20622b1c5630e29 0x20ca5b2c8c706c2 0xd665b2835906b6))) (q (q (w 0x123c307860105d9 0x1a4c34889c5130a 0x2125b2c0db024e 0x6fc3fb4425884a) (w 0x83c2bc4b678f56 0x2dae1e3897e96d3 0x2400780130e8d 0x1841d183e896db)) (q (w 0x2dc610682ee96df 0x25ac004800f0ee1 0x1f403680ac96e7 0x2dde271848e96eb) (w 0x15d25bcc3610719 0x2d3a5bdc55b0b8e 0x1840954b4f81be 0x74c0e087a096fb))))) (q (q (q (q (w 0x2e06086877096ff 0x5f25c1c0db05d9 0x16c42b34b858d56 0xe441cb88f31202) (w 0xd4c12186f0970f 0xe442464353861e 0x1d842dd46f1872a 0x15c11946c98d92)) (q (w 0x1b262d186c89713 0xac615886890dad 0x1c0a36bc25f0b75 0xe4401283ad0ce2) (w 0x2e2e2d385688e07 0xbaa5c6c60d0af1 0x71c5bc4b8f84f2 0x2e4e0e08b789723))) (q (q (w 0x1a9a01cc0390af1 0x23fa5cac27b04ee 0x1bc424784950752 0xe601b8038972f) (w 0x20c25ccc5370c91 0x161a5cdc9710a6e 0x24644af8b9d8796 0x2e862ea85f8973f)) (q (w 0x15b25d1c55b0acd 0xf9a20ac411082a 0x168c5c54ba580c2 0x2e9e22a83e89717) (w 0x123a5d4c0230465 0x1cfa058c0bd0162 0x2eae0048013001e 0x2eb60fb8057046d)))) (q (q (q (w 0x8da5d7c697024d 0xbea5d8c12d15be 0x236c5b64bb38216 0x102c207874a96db) (w 0x22e045809a8817 0x25c44188b9b1375 0x230c16387a88137 0x168c2d38566881f)) (q (w 0x2ede06d82ee976b 0x1b3a5dcc0130735 0x1dda5ddc29b0542 0x24d40098009001e) (w 0xf3408684b4926b 0x2efe23d848c977b 0x19225e0c61b16a5 0x1c3c1f44bc384de))) (q (q (w 0x181431d4bc58d2a 0x9bc3234bc78ad2 0x83c1194bc9857e 0x2d4c21b85789797) (w 0x83c30d855b0b22 0x2d4e2ea8644886f 0x19225e6c6ef0ebd 0x261c1744bcf86de)) (q (w 0x11ec5b14bd18256 0xa0e14186ba96c7 0x2dca35fc6bf0701 0x208a5b9c96b0026) (w 0x20725e9c92b0a6e 0x48a5eac9050a6e 0x2f663768bd78d2e 0x4aa554c59f1551))))))) (q (q (q (q (q (q (w 0x2f6e11a8adf95be 0xafe15f82b704a9 0x2312577caef0d21 0xd7c2b34bdd89de) (w 0xf1c1e68bb897bf 0x2f8630d8b689773 0x258c009800f0ee9 0x2f961d883f497c7)) (q (w 0x19c1f94be788ce 0x10641da83f097d3 0x1604148822297d7 0x1b45f34bed8b0e) (w 0xfcc01483ec97cf 0x2fbe1da83ec8053 0x19845f8c65f12d9 0x2fd632d88dc97e7))) (q (q (w 0x178a5fbcbf311be 0xd9c3234bf9852a 0x2fee16082b904aa 0x2a25fec5db14d5) (w 0x191a047c2b9011e 0x28a15cc5dd06de 0x2fec2fc4bff811a 0x30061db83f297f7)) (q (w 0x2e9a601c0db1049 0x3145074ba780ba 0xe842db8566980b 0x302637888e6980f) (w 0x302e06d833f05d9 0x186c19e821305d5 0x2d3c10a82ee981b 0x303e36786cb0cde)))) (q (q (q (w 0x3046219842f0ae9 0x174a609c3b707bd 0x14b425745d38ece 0x303e30d8c0e982b) (w 0x18f42c0821d0b05 0x305e22183d6843b 0x12c22084ad07a9 0x306e05a81569833)) (q (w 0x14a460ec4590aad 0x64c1498092983f 0x100428f8195832a 0x308e327888a9843) (w 0xdd2612c5e30c8d 0x22221b9c373049e 0x308c44643758cba 0x309e327888c9847))) (q (q (w 0x1282614c44107b1 0x182c39a4c2b8a06 0x181c31d47358c0a 0x27dc3c68493185b) (w 0x1e362b387510e9e 0x1d44617c9f70925 0x1cd431d85670c0e 0x2f262ea8bc88e6b)) (q (w 0x2742618c04107ad 0xfc59a4c3381f6 0xa442bf8224966b 0x1944445457f809a) (w 0x197c4454c3590fe 0x19444464c3790e6 0x150460984ae9873 0x11041eb45418a06))))) (q (q (q (q (w 0xeba609c4b50966 0x222a1d7cacd0dfa 0x2c244b94c3b8cb6 0x16040c885829613) (w 0x25cc4d88a7c987b 0x30fe30c897492e7 0x21ea481c3a31205 0x26fc2bc4c418746)) (q (w 0x310e30a8afc937f 0x57a622c3650c91 0x17459b4c478272 0x2604500878a9893) (w 0x312e23785fa8f17 0x25d2626cb130921 0x132c4814c4f8a06 0x31461d184949207))) (q (q (w 0x16342b44c53898e 0x62c0b44c558ab6 0x84c5ad418b830a 0x2d6e17482ed16c2) (w 0x123a62bc46f0aad 0x129a62cc4d109aa 0x1743d64c5b81c6 0xe4c225847507c2)) (q (w 0x15040be43e18722 0x1d4c3a886ab14e2 0x21d44798a570b3a 0x69c1cb83910612) (w 0x239a2a0c8e3067e 0x15064718541098e 0x14342e286451209 0x1aa4107817d0afa)))) (q (q (q (w 0x1bac37688750eb6 0xcfc08782ed0612 0xe5c1c98171034e 0x1436457861b01aa) (w 0x240262ec2cf05b9 0x1b8c351815f09e6 0xc9406181ab18ba 0x52407d87f90fa6)) (q (w 0x2d409c850d103a 0x12bc1e588f70966 0x143645782cf09be 0x143462fc55311dd) (w 0x318626f84dd0a1b 0x1a5c09384cb11cd 0x318447182dd0dc6 0x1fe419280c30356))) (q (q (w 0x1f4c087817f0292 0x12cc06a88af059e 0x150462f4c6189be 0x3ec40e812f01aa) (w 0x3184097850d0966 0x137426f81390966 0x137c25980b5115e 0x137c05a84b28a1b)) (q (w 0x49c0d68c5e8a83 0xe54248872b0d32 0x23bc26480c30722 0x5243fc88e70aa6) (w 0x12cc06a810f02fe 0x232418387d30a82 0x224c26e84df0a1a 0x14360d68a3682ff)))))) (q (q (q (q (q (w 0x24122a0c907024d 0x28de32489078ca6 0x28da62fc1db0aa5 0x5640a78a378632) (w 0x7442a94c6189be 0x3196167889298c7 0x2404633c4ef0de1 0x1fe40a4881c98d3)) (q (w 0x31b6061812698d7 0x31be0d181ad18d5 0x2832638c1990aa5 0x262c4494a0d89be) (w 0x1fe40a4881d067e 0x239c25f82f5018a 0x31c4071861d0726 0xbd2639c4df09ba))) (q (q (w 0x75c3fc88e7018a 0x31c45068c731192 0x31c626e84df0726 0x31ce06284f10929) (w 0x1cbc4e28c6911cd 0x31c447784c318b6 0x23ac30e83950726 0xcac066815e98d3)) (q (w 0xd843fc88c90362 0x241440e86490292 0x26042538a4101da 0x13bc39587210d4a) (w 0x224c47384bb18ce 0x4e41ca83931202 0x5fc475861d09be 0x3344764a41915e)))) (q (q (q (w 0x52c0a687f9103a 0x154a0a5c4dd09be 0x23243fc8c61038a 0x318c26f84dd18be) (w 0x224c48083270296 0x29044778c5f1192 0x22bc63487d311ce 0x5fc47584dd09be)) (q (w 0xe4c25f8c5a8297 0x1bc20a6c61d072a 0x279c16e417f89ee 0x29062ee864a8de3) (w 0x317e3258297032d 0x31aa630c46f0a9d 0x15520d3c1a70362 0x11bc47141b188ea))) (q (q (w 0x2e165c2873698d3 0x31ae0e881c502a1 0xe541c98b850955 0x31c6293864a970b) (w 0x241c74c758bb6 0x31de22e838f8026 0x2da263cc0cd05b9 0x31da5b4c3970726)) (q (w 0x14ac3254c7788d2 0x176c29c864a98f7 0x2fbe0148bee8a73 0x1cda1f0c3e118d1) (w 0x142c5c24845908a 0xe445244c6981da 0x8843a94c7d872e 0x31fe22f85568443))))) (q (q (q (q (w 0xb7c640c6790ea5 0x32164c881269907 0x321e25984410969 0x57a642cc85094d) (w 0x31a2350c2dd0d42 0x1b6c16e4c698c3a 0xb3c5c14c898ee6 0x33459382dc9917)) (q (w 0x8da593c391072a 0x13246394c8d8d7a 0xcc406186a098e7 0x320416d46a1859e) (w 0x186c2cb8b68991f 0x324e16787729923 0x1dca64ac4430c89 0xe5430b861f18ca))) (q (q (w 0x31963908901072e 0x232264bc65b11f9 0x23bc32f8c999376 0x196c4804c9b9202) (w 0x319464d8904993b 0x239c48088ef18ce 0x327e18c86489937 0x241464f8c1b0965)) (q (w 0x23bc4758c9b0ca2 0xc1c3e94c1b9202 0x32c4494c9b9192 0x1f4c06d81a30a82) (w 0x207432f88c9060e 0x240447784ef0722 0x5c46328bd49943 0x23bc6338c1b1942)))) (q (q (q (w 0x306e475890111ce 0x3196183865f1191 0x1f4a20cc3cb0831 0x22bc60d84c918ca) (w 0x240447388ef0296 0x7d42c8856a9837 0xc2444988f310ea 0xe5c1c88b5311ee)) (q (w 0x1c9c3a78c9718cb 0x2964281814d0fa6 0x1c844c08a13120a 0xe4c48084bb18ce) (w 0x22bc47788e71836 0x306e47d8c769427 0x282c0e88c9f02a5 0x23220a9cc1b0aae))) (q (q (w 0x197447e4c77860e 0x187429d415382a6 0x23ac19f80ed1336 0xe4c2958523103a) (w 0x325e4838503072a 0x52c50981531201 0x23ca0a9c901120e 0x325c44949078b1a)) (q (w 0x284c48088af02a6 0x224c649874882a7 0x23f41cb8395170e 0x54e0a98c769927) (w 0x232263bc2cf0e29 0x31f443a4ca1992e 0x1dcc4648749060a 0x224c47982cf192e))))))))) (q (q (q (q (q (q (q (q (w 0x187c30b8397072a 0x1fe435088929947 0x153c0cc816509c6 0x328c350c1390aae) (w 0x145c5c24ca39836 0x38c2554ca5869e 0x32a61af8b86994f 0x284c0a58ca31925)) (q (w 0x22bc30b81530fa6 0x23ca649c9010c3e 0xe4c6534ca38b36 0xd3c6454ca7872a) (w 0x23ac292881d1917 0x1c6c52586ef194e 0xe5c1ca82cf0e3e 0x32ae281861f0c2e))) (q (q (w 0x75c2aa4cad9126 0xe54167871e995f 0x32c630f8617072e 0x224a350cc1b0d41) (w 0x23f2659ca4b1962 0xc1435088751946 0x324c65686531192 0x284c480814b115e)) (q (w 0x43a0a5c1530fa6 0x148c05a86490312 0x12fc4db41898e5a 0x32c0c488eb029a) (w 0x22bc1c8839511ce 0x52c48281530fa6 0x280c5b4414b9426 0x280458f857482a7)))) (q (q (q (w 0x320a0c4c3970726 0x224a350cc7d03ea 0x7242ab414b8296 0x12bc02584b29427) (w 0x320e3278904963f 0x23f2649c4cb0fa5 0xc9c4be4ca38b26 0x1aa635486ec995b)) (q (w 0x31f265ac33f02fa 0x224c479859102a6 0x36c65a8c0a82a7 0x31f43298bd498fb) (w 0xb3c64b88ef036e 0x1f4a63ec8930a06 0x54c43a8c7d0612 0x1a820a9cb1f0272))) (q (q (w 0x239c47980cb0b22 0x21d444982cf0d43 0x232418387d3060a 0x52c457890102a6) (w 0x31f602484b482a7 0xf4c65ac58707a6 0x52c0a983d391ee 0x32a6654870a82a7)) (q (w 0xf4a65bc523163d 0x52c45781530c36 0x3c2ef864482a7 0x5540e1855309fa) (w 0x55664f800b11f6 0x137432481810aa5 0x75c1b8415582aa 0x191432485530bc2))))) (q (q (q (q (w 0x5540ab814f09ba 0x5560a5800b193e 0x75c5c2833f1191 0xf4e076861d0332) (w 0x69619f81a502f9 0x23241c683050599 0x156423587ad034a 0x1cdc2ea86ab07a6)) (q (w 0xc5c18c84ab0c8e 0x13f40768249049e 0x211c40e815702a2 0xe4c28184df0a56) (w 0x2c09c839511f6 0x52c45781550c3a 0x23220aac15311d6 0x23f432483610cc2))) (q (q (w 0x69c64d41a596a6 0x20740ab8c6918de 0x327c32481a5066e 0x52c0058139115e) (w 0x554477815311d6 0x29644d88c66834b 0xe4c47389010976 0x23bc0d28503034f)) (q (w 0x54c47588af02aa 0x69628481a682ab 0xc1e78b3517d5 0x1aae0e18552862f) (w 0x1fe42718503103a 0x5fc2468a591342 0x32c447789f71496 0x239c4808651097a)))) (q (q (q (w 0x241418b88e31126 0xe441ca839302aa 0x54c475814b115e 0xe54065849082ab) (w 0x32a41ef417f8722 0xe441c988f30b32 0x31a66588900970b 0x3a637c17f1125)) (q (w 0x156426f843b08d2 0xc2443a4c9b8aa6 0x28040a68c910fa6 0x12f460487211302) (w 0x327e02e812a9813 0x32c60cc81c90f5a 0x239a651cca307bd 0x328a604c4e31812))) (q (q (w 0x32c42ac8c9b0896 0x1cdc39986990e1e 0xe4c07184c518b6 0x18741c8839511f6) (w 0x14ac64188fc9963 0x1f4c0e285531936 0x3092658c8fb1962 0x55c29e824f0632)) (q (w 0x156464d84df0876 0x232218cc00b0aa6 0x76c26f814f146e 0x5420a7cc6b03a2) (w 0x4e428184df07a6 0xf8465143d3903a 0x1c3c1e9854f0896 0x1f4c2628c5b0e66)))))) (q (q (q (q (q (w 0x30246588319029e 0xe5447d83931202 0x23bc30e800b0722 0x19220a7c8eb11ee) (w 0x24121f0c64517f2 0x116423783e1194a 0xc640cc83d30a9e 0x1874005813911f6)) (q (w 0x3b40a788e311de 0x241218cc8eb103a 0x140c42384ab1966 0x240400784590aae) (w 0x13740a884fd02ca 0xe5447d83930632 0x238c477861d0016 0x23ac40e80ed029e))) (q (q (w 0x155c65587d282a3 0x21d20b2c46f060e 0x171c2be820f060a 0x18443ad816511fa) (w 0xe5c1ca8393059e 0x23240e588930c3e 0x544480861d0ca6 0x23dc477814f11c6)) (q (w 0x52c0a988eb02aa 0x307c1f04165915e 0x155c23783e08633 0x14ac5818181183e) (w 0x238c0a88165120a 0x54c0a588ef029e 0x1f4a0a5c155115e 0x26043a7814d18ca)))) (q (q (q (w 0x12ec63387210e4e 0x5360d388e70a06 0x69c33085031931 0x1944482814d11fa) (w 0x83c332414f9202 0x224c3e988750986 0xe541c98307060a 0xe4c2618c5a82a3)) (q (w 0x23aa0b2c61d072a 0x52c4578153029e 0x54455c88c8829f 0x12ac39b86ef041e) (w 0x3b41c983950a16 0x225444941518c3a 0x54443a83051192 0x142c25587370dde))) (q (q (w 0xe4c0a7881d01da 0x54c475861d072a 0x52c0aa88f7115e 0x53e61585528297) (w 0x5460be86a905d9 0x239a0a9c4630aa1 0x3c60d415598de 0x606291854e82fb)) (q (w 0x5f20d3c00f071d 0x69a0bec45d11f6 0x1bc424841a791f6 0x146c29081a6871f) (w 0x137628e84e087a7 0x137e21d843d0c95 0xf421f809f0329 0x2c9a04fc193026e))))) (q (q (q (q (w 0x15f63fc843f8662 0x171e27184fd1202 0x10fa03bc07707e5 0x24043fc8893059e) (w 0x10fe27184fd11ce 0x325c48046118a9e 0x224c2ac81db1192 0x55221fc611087e)) (q (w 0x1cbc4e288e7097e 0x148c475861d194e 0x22bc2818cab120a 0x171c47341559202) (w 0x171c0aa854e8b8f 0x22bc21f87d3059e 0x75c18541559126 0xd04176443f83a2))) (q (q (w 0xc1465081888b8f 0x2da45bd8875120a 0x28041c9861b0b1a 0x138c27d857c8313) (w 0x177c0d384dd0afb 0x187c3b944dd843a 0x23dc26e89050c2e 0x240447982cf0312)) (q (w 0xe5c1ca889311ce 0x6260aa814b115e 0x240416784dd1905 0x52c457889311ce) (w 0x23dc4838b8689bb 0x6243a4815509ba 0x13762958a128313 0x147c320834f1039)))) (q (q (q (w 0x1e5c2be854f0a06 0x241430b861f0e2e 0x17142eb85d5034e 0x239c4808a6b059e) (w 0xe5c1ca88fb1126 0x3b429d899a8c23 0x14ee482881d069e 0xe541c9851d0a3e)) (q (w 0x149c29d46658a06 0xe4c33281a70a52 0xf4c4758503072a 0x2f6229dc61b1126) (w 0x16c5db86a981b6 0x1fe43d6881d0186 0x10fc10781dd0396 0x66430d88750616))) (q (q (w 0x1f4c4578893059e 0x1c5e1938900887f 0x124c395867905ba 0xc1446488e70196) (w 0xe441ca87d3087e 0x22bc44982cf09c6 0xc9459388e6887f 0xc1c0e888c90ff2)) (q (w 0x224c16784e3087e 0x14ec2a78557115e 0x62447e861111ee 0xf8a0aac8af02aa) (w 0x167c0c4c05f1952 0x117c47e88e30f5a 0xe4c0d3817d08b2 0x15f21f1c44b0722))))))) (q (q (q (q (q (q (w 0x224c473843f859e 0x52c45783e309c2 0x224a1f1c90102aa 0x69c29dc61d0cca) (w 0xf8c1e9843b11d6 0x23aa1f1c155115e 0x24021e9c3d30a76 0x224c27088e7087e)) (q (w 0x52e45783d30296 0xc244738c931709 0x116447e88e307a7 0x112c0a581a702fa) (w 0x52e1f1887502aa 0x5f61c883930311 0x5f20c4c3d311f9 0x112c0c488750b3e))) (q (q (w 0x11a447e846311c6 0x5540a5846b0f5a 0x52c64e88ee8297 0x5f60d2890482ab) (w 0x2fb20c4c32705b5 0x23ba0d2c3cb196a 0x69e480814b0cbe 0x21d40d286a111ed)) (q (w 0x232418383050fa6 0x22bc44982cf034e 0x22bc0a68900834f 0x55447e814b11de) (w 0x22bc0be81a711d6 0x69c475814b11de 0x319c4f78a56829b 0x239c263890111e6)))) (q (q (q (w 0xe44184889310ea 0x238c0a588ef072e 0x1334637417d829a 0x69e47788e30fa6) (w 0xf4e23680810159 0x1cbc4e281a711cd 0x5340be87d302ca 0x596457814b11de)) (q (w 0x5fc0d3cac90251 0x27dc63443e38196 0x22bc473889302fe 0x1f4c0a588ef099a) (w 0x10fe0a688e302fa 0x2f546488b5311ed 0xf8c39080db1402 0x10fc482889302fe))) (q (q (w 0x13340aa88fd11ce 0x594475814b11de 0x1f4c0a688e300c2 0x23220aac8af02fa) (w 0x224c4be83050e2e 0x239c637872b0cf2 0x1f4c266815510ea 0x22bc0a688e302fa)) (q (w 0x17e20a5c14b11de 0x1a409b414d88b6 0x59619b82fa82ab 0x1c520bec46f07e9) (w 0xc040a5417f85b2 0xf8e1b682fa85b3 0x245c49c84bd1251 0x11b632e8928887f))))) (q (q (q (q (w 0x38c4e7453b919e 0x108c1da457d915a 0x2632308c3ed0052 0x11745fe46658196) (w 0x265417746a187f2 0x2400987448e2f 0xf623cbc925001e 0xfb41fa84430082)) (q (w 0xef411683e48f5b 0x17542c4481d95c2 0xd241a6871c8b13 0x15e41408216912b) (w 0x6dc50e42178aea 0x3040678670915f 0x3c009877c91d7 0x3a3f2c7e50012))) (q (q (w 0xbb247bc45908c6 0x2614071861d132a 0x245f148fb9302 0x66c636490792c6) (w 0x1ebe3d782dc924b 0x1ac40778b7103f9 0x1ac636786cb0cde 0x178e14b84490bc5)) (q (w 0x6260f081e50311 0x3b43768a4b022d 0xa32509c61d1336 0x16c42b4428d88f2) (w 0x28de1d1856a943b 0xfd2593c1e703c2 0x16c0964b6988e6 0x1714281864a970b)))) (q (q (q (w 0x1fbe3f786bc970f 0x4b2532c4ef14c9 0x110c1ea4bd58352 0x5325fec58317c7) (w 0xc1c420414d8bb6 0x8762ea821c9813 0x306e183865f1081 0x204443583371605)) (q (w 0x21040e78a47148a 0x78c60d8855060e 0x62460448119072 0x204437489e31072) (w 0x2044180883c9023 0x27dc315848e9023 0x2a7c36d86e30ee6 0x20e406581e703ca))) (q (q (w 0x20443e384bf08f2 0x19e43af41e5909a 0x204621d85588c57 0x20f20f2c1e510cd) (w 0x2a7e0f2861d05fa 0x2a7c420865d10cd 0x1854435821d10c6 0x7960f2861910ba)) (q (w 0xbdc19b82e91079 0x148c396864901aa 0x218e0f2885103c6 0x2614431865f10a9) (w 0x219c41c81890db6 0x21562ce8b268313 0x219c0c4865310d5 0x62418288408313)))))) (q (q (q (q (q (w 0x13c1db83f090c7 0x15ac1198579073a 0x69442e85910c36 0x1d3c42c88551092) (w 0x1b6c3708a0115ba 0xc1c41e87c71542 0x79c0f081e305fa 0x62442081e510a2)) (q (w 0x213441c8863106a 0x78629185528313 0x155a0f1c475162d 0x1b6a0f2c1d908ea) (w 0xb643e941e78cf6 0x1b561cb86d485b3 0x2e421cbc3970ab9 0x2fc474455d858e))) (q (q (w 0x1f1e2c68b7a817f 0x1fea286c4c90a19 0x13345d347d38c3a 0x20d60058c128ff7) (w 0x1a8241cc61d18b5 0x12f414644038806 0x1a862ce8b6e851b 0x1c5a3c5c6190f15)) (q (w 0x16445e047178c3a 0x1f1e30987c6907b 0x102a350c4cb0d41 0x13b41fb440b881a) (w 0x156c524440d89ca 0x2bfc51a87d69083 0x21360bf84909093 0xef42ba8b590941)))) (q (q (q (w 0x1912428c7570e5e 0x28e242ac5df0a4e 0x9e418780af0072 0xbbc11882df05b6) (w 0x1bbc3628679148a 0x624107861b059e 0x8c412d82da90b3 0xb3c362867910b2)) (q (w 0xa0c118425b841e 0x186c2c88b95050a 0x19ba141c83d041e 0xbbc0128039015e) (w 0xd7c4c282df0ad6 0xb3c35e86bb13c6 0x186c2ad82e50296 0x624107859103ea))) (q (q (w 0x96c00d82de8073 0xb940a582cf0cf2 0x188423e871a815f 0x17b436b866f075a) (w 0x212c00f83dd0826 0x2bc3a9856b0ad2 0xe41198231006a 0x1b3c34487010ec2)) (q (w 0x15e421b82e50296 0x156c30d820f0b22 0x16940fa82cf0506 0x1c6a12dc189107a) (w 0x1c6a142c6270906 0x1bec31183ad11fe 0x62420987190d92 0x2b3423d88f88907))))) (q (q (q (q (w 0x120c31382850e36 0x104c2f6825f04b6 0x1d4c2b5856907ba 0x10dc172814b015e) (w 0xd4118883d0b4a 0x83c2c885790466 0xa160c4855b0c36 0x1232209c1fb05bd)) (q (w 0x11e425e83a31486 0x8440288232886f 0xebe0c483ae8907 0x15aa2f6c9e705c5) (w 0x2804387874f103a 0x11e453e87210e4e 0x1c5a313c55b097a 0x1562364c9851302))) (q (q (w 0x36425346d788e2 0xef426286fb8902 0x32042b547018c32 0xdb4324471785be) (w 0x49c4c889748ec3 0x21760718b0e90b3 0xc3e187831105d5 0x9ec13c8aa50aed)) (q (w 0xc461de857484f3 0x38c09445758ab6 0x219e4a78baa90c7 0x34a0f2c52303c9) (w 0x1462005c00b0006 0x25a4069c6cd0e7a 0xef42534519920a 0x16cc2b3473d8c32)))) (q (q (q (w 0x21ae30583a10b67 0x23a607382d705dd 0x1552408c8110aa5 0x2c0a47cc46909fa) (w 0xd7c39448ff86c2 0x28e608184b2946b 0xf2c5404a438a4a 0xd3c07682e89493)) (q (w 0x143c289871c953f 0x117c0044aa58312 0x6840954aff88d6 0x6245834b2781ba) (w 0x1f560c487d4960f 0x212a59fc189167d 0x624566484b8312 0x60c48000959b))) (q (q (w 0x19c2333c1890ccd 0x62433446718312 0x19be0c4866e8cd3 0x1b42367c1890d9d) (w 0x62436546d18312 0x1a260c486888d97 0x90a345c1890d15 0x62443b42438312)) (q (w 0x2dbe0c48b9690ef 0x2eea38ec1890e39 0x6241584b7b8312 0x1c0e0c487028563) (w 0x2d3a1a9c18906a5 0x6246074b4f8312 0x2d6e0c48b5a9723 0x1eba44ac1891129)))))))) (q (q (q (q (q (q (q (w 0x62447547af8312 0x6260c486b091d7 0x862358c10b13a1 0x1b3a5cac66f0d72) (w 0x7d44a54b978cde 0x2eae5ee88b4974f 0x2eee3f484ef0fb1 0x19f25e0c8eb07ed)) (q (w 0x1aca33ec063159a 0x21625eec1fd0cde 0x25ba604c61d01c6 0x2512607c9490cc2) (w 0x303e60786570cb2 0x4c004800f0efd 0x19c41fb4c139286 0x309619c8b7a9837))) (q (q (w 0xd843e7899b0f89 0x12ca615c33706b6 0x7d416f4c5b820a 0x21ec265887898cb) (w 0x32c06187fe98cf 0x31ae25f897498d3 0xb6c16e802317b9 0x68406e885897bb)) (q (w 0x141c282871898df 0x9ee13d85d09907 0x306a648c32518f1 0x38c1764c93873e) (w 0x129264bc2cf0c3a 0x326630a851701ba 0x160264dc1f5046d 0x32762d68583009a)))) (q (q (q (w 0x328638c86ff0789 0xcc427b85b10f19 0x328e1078a448f1b 0x329610780db05d1) (w 0x4a2653c19f0255 0x27142464ca98196 0xe142d686469957 0x32ce10782349963)) (q (w 0xa0c13283210d9d 0x280416d85690072 0x1af435d89e306be 0xb3c4b381f50462) (w 0xbf446088a5041e 0x16442ad85a10532 0x96a01cc887129e 0x328c16d834904ca))) (q (q (w 0x26144f18613059e 0xd7c2b486bb1402 0x16442ad81f50d7a 0x886110856884cb) (w 0x8c2141c6971249 0x134438e45a184ca 0x258c3278966924b 0x32c44b580390586)) (q (w 0xb0e17e8a6c8073 0xb3c11b8a3105b5 0x32741614cb183ea 0xe44ac85ad0b06) (w 0xb0e07186c88073 0x17d265ac0e70949 0x194c4b34cb988ea 0xe432f88da9977))))) (q (q (q (q (w 0xbfc1b84cbd92ce 0x250c32386450a56 0x94c12885ad197a 0x32ec46d42538072) (w 0x94e129896b0072 0x164410781f50b41 0xb441698b3e8b43 0x32ee1d1884092d7)) (q (w 0x32e62d585ad1971 0x250a584c3bd1611 0xb241658cb9197a 0xe4128824b04a6) (w 0x92e1b68b028073 0x4da129cb8d05d5 0x31f2165c4b51862 0x28045844943809a))) (q (q (w 0x165c3134b099302 0x293c36186a68c4f 0x258c32e8966971b 0x236c2d580390bee) (w 0x88a618c5ad05fa 0x9442d68583193a 0x1d24500883c84a3 0x156c62a82210bde)) (q (w 0x16544a781f50b62 0x221c1288959041e 0x9464608305114a 0x259c128865d11b5) (w 0xe42fb89631862 0x1ae201cc5ab0b5a 0x281a10bc2170cde 0xf7a128c4cb0196)))) (q (q (q (w 0x1a422d5c567156e 0x7d416d45ad8f16 0x11e02383d68bdf 0x221e2ad81f51439) (w 0x1b2a452c337192d 0xb4416d48c1969e 0x32c1d18a0691b7 0xe8c2738bbe929f)) (q (w 0x258e59f857892b3 0xa860f882a1046d 0x259e0fb83ab0ad5 0x19a250ec5130e31) (w 0x19c255bc6cb041a 0x1ad25dfc0d901c2 0x19a2345c2190d16 0x8343374c3181de))) (q (q (w 0x156c057823298ab 0xe8c4e140af83ea 0x31f60f4823e9387 0x4a264ec0cf0cd1) (w 0x129a65cc05101c2 0x2efe5df86710786 0x65c022828f0449 0x14ac0e183e306da)) (q (w 0xa3e0d98062808b 0xf8e369873909f1 0x1232369c52b0361 0x10341fb87398752) (w 0x8dc13b821a997b 0x13f45b6421b8466 0x16c11b427789f6 0x330601d8232997f)))))) (q (q (q (q (q (w 0x209a661c2070b0d 0xe32662c1c103ae 0xf7451e4cc78532 0x129c0948435003e) (w 0x12442088c6b18b2 0xb8a51ec479091e 0xb8a664c1f5064a 0xa3a665c32303f2)) (q (w 0x11bc1f6428f806a 0x333e2318906999b 0x33461d283b91835 0x1dca5d4c01b1751) (w 0xb8a669c5a90b4e 0x276a66ac1ef0646 0xa743654cd783a2 0x139c38c429d854a))) (q (q (w 0xc8446d42a589ea 0xcec1a186ca91b7 0x124420883ae8677 0xefc6684cd9891e) (w 0x3ac4754cd1873e 0xe7c66883f7094e 0x330266dc0c108f2 0xc41194cc1806a)) (q (w 0xc666084a7006e 0xb4401bcb3f0aed 0xcb41714cc185a6 0x39c253432d83de) (w 0x13e626884f899bb 0x234c46689fd18ad 0x19224fec7d10fee 0x1541f24cdf86b6)))) (q (q (q (w 0x83c2bd4ce1877e 0x2d7e0738b5e99c7 0x952137c03904dd 0xe450b42558072) (w 0xd5601c8354942f 0xcca54ac0391529 0xe453543338072 0x193601c864c94d7)) (q (w 0x2d521b2c03906c9 0xe40044b558072 0x3e01c800e8013 0x211a009c0390025) (w 0xe45e148478072 0xafe01c82be9787 0x2f225fdc03917f5 0xe45dc4bc98072))) (q (q (w 0x311601c8c449773 0x2bfa47bc03911ed 0x243c040398072 0x339619e86ce95ff) (w 0x225438e834701a5 0x27f64fe88dc912b 0x1de2552c34d1549 0x1daa673c0090026)) (q (w 0x23dc0048ce98026 0x2dca675c46308b2 0x1e7a676c46308b2 0x1e7e5b381c70382) (w 0x2d9e21a843107bd 0x20124d8c9b10e79 0x72c3f64cef8382 0x2bfa662ccc51006))))) (q (q (q (q (w 0x33ce0098cf1801e 0x33d600480130e0d 0x290267bc2b916a9 0x156c2b44a4186de) (w 0x1f14065881699f3 0x240078ce899f7 0xc7c19186ce99d3 0x1f74065889c99fb)) (q (w 0x34061df84a699ff 0x65a681c55b0ad5 0x317a682c64b0bc6 0x32c453436f86de) (w 0x3343e64c5f8fce 0x3402683ca7f0f86 0x7543d34d0981de 0x34362d8856c9a17))) (q (q (w 0x18a687c9c510a1 0x67c1d183ab006a 0x49c51e84a70252 0xa94069867f01ba) (w 0x124427a84ef09a2 0xcbc44a403588f2 0xacc15d825480c7 0x206a689c23f1a23)) (q (w 0x206268ac1c303ae 0x7443fb4d178396 0x3ac6804d1983b6 0xda41b1825481d7) (w 0xf642208c9486c7 0x34062ee85f886d3 0x17e268dc0810769 0x9c66c4d1d88de)))) (q (q (q (w 0xc8c0fc82da99b3 0x175415d85f69a3f 0x33d60078cf49a43 0x862673c00f19cd) (w 0x345c45c4d2384fa 0x324e1d28c929a2f 0x349605e80c90ce1 0x349e24883a31479)) (q (w 0x30406786690549 0x2e5a694c491091a 0x7f25cbc0c1019e 0xcc4392426184c2) (w 0x161a392cb4509ee 0x1c2c1f24bfd97fa 0x343e6878a7c9a57 0x2632696c21d114d))) (q (q (w 0x34be23c84911592 0x283a698c9bf1071 0x15624fac1ab13ea 0x1d2c3974a0f88ea) (w 0x11e44d88a7c8e97 0x1a5c5258a3c9363 0x34ce37486ed138a 0xfd269ac6691905)) (q (w 0x17145494d37873a 0x2a4e1de857507be 0x20e269cc6e905d9 0x292c0938129051e) (w 0x34ba147c0e30d2e 0xbca69dc0c50356 0x2d82179c3c3042a 0xa3e338828f0dda))))))) (q (q (q (q (q (q (w 0x28fa69ec9811071 0x13f40094d3f89de 0x2c4c2464d4189f6 0x350e4dd88169627) (w 0x76248801d034d 0x349414783ab13e2 0x13d415283f70cfe 0x12fc07182f30ab6)) (q (w 0x16e45ad41a788f2 0xd7c24885670192 0x1cdc39786ef138a 0xbcc0d383c11072) (w 0x139c07184bf08f2 0xcc33e428f8ab6 0x1bbc09482e916c2 0x302439b86910366))) (q (q (w 0x38c25f8c6b11f6 0x2c3658688388cff 0x205a5b0cbc50255 0x1c3c1f34bc59606) (w 0x2f3e5e78b549a8b 0x343e2ad84791a1d 0x1f9a6a3c65d1289 0x18cc5ef4d498cba)) (q (w 0x11e42ad8d0f10a2 0x145433f46338746 0xa3c0d383ab0916 0xb940a5861d09ce) (w 0x344462541a7867e 0xca42dc863a851f 0x1bbc6058b5b0c12 0x25d447d87370f0e)))) (q (q (q (w 0xcfc172814b0c3a 0x38c0d08a3f0192 0x28fa33fc479097e 0x2ca448b47878352) (w 0x251c327894490a3 0x2c4e1d18b1291f7 0x2ca632983051121 0x2d6e281850b1a85)) (q (w 0x13ec6a0884715fd 0x15642ab884789fa 0x13ec6a08cf095ff 0x153c678c4fd17bf) (w 0x69c179867f0a06 0x2bfc0e18817067e 0x27d20d3c0e308f2 0x69a179c7f314fe))) (q (q (w 0x2284319889708de 0x197c44e861d043a 0x38c179865d114e 0x274c3e684971466) (w 0x227444f840308f2 0x22a432e88a70cbe 0xbfc182888f1122 0x8a44548b291156)) (q (w 0x1cbc4e2884c834f 0x12f423c873d051a 0x325a146c55b0746 0x230c1a0897d1382) (w 0x306a179c96f0fce 0x27dc51e4633877e 0x1b6c37189810d2e 0x2ff2426c97d0cff))))) (q (q (q (q (w 0x38c426421f843e 0x3e40798770909b 0x3e655a812681e7 0x10d401a49f585c6) (w 0x25ce23c8972806b 0x1c7251ec9e71921 0xce419e89e31996 0x404083876a95ff)) (q (w 0x343e3778c969653 0x344627a84e70e39 0x1abc0fe80270039 0x9f41a9401d8d12) (w 0x26c4316856683fb 0xd7c2ad83a3051a 0xa3623c873d0e5e 0x292c66d80eb1a51))) (q (q (w 0x1bb428a8511138a 0xcfc4cd8a130dd2 0x336e193847911da 0x28f61678a3d1689) (w 0x312a1b3c3671531 0x66c51f4a998b5e 0x350e4fb8b449a53 0x266a6a5c4650bf5)) (q (w 0x28fc39581770dde 0x32c23c848f15fa 0x194c3f54d4d81ba 0x23326a8c7d11a9f) (w 0x194c3e84d538ca6 0x355e27e87e49aab 0xcbc64b8aa518d5 0xe3c37789810642)))) (q (q (q (w 0x2c1452e872b0e42 0xb3c065861508f2 0x2a960d383db01c6 0x2bf4377863f192d) (w 0x2a9427a848f0e56 0x11e432988ad01c6 0x69c06586150296 0x18fe17f83091aaa)) (q (w 0x156428184e31885 0x22b423780e30aae 0x32c31f8653119a 0xbfc18481a71aaa) (w 0x10d462c85188c7f 0x26044fb883918d6 0x1b6c371867f0752 0xb3c071897d071e))) (q (q (w 0x231c06583270c3a 0x52c31f87eb11c2 0x69c23c817105fe 0x31aa28cc3090a7e) (w 0x266c28b86ed1496 0x22b440d80e3069e 0x18fe30a8d550ca6 0x32c552c32711d9)) (q (w 0x1fac47088c71066 0x69c28c82ff0c7e 0x9c40b445198612 0xe3c67b80b902d6) (w 0x1f941d184fb0292 0x23e43e484030fbe 0x1f0c19382cf0a56 0x69c12587cf147a)))))) (q (q (q (q (q (w 0x1f5a0b4c30908f2 0xc243e8816918ae 0x19320b4c5190a56 0x16bc54988bd1a42) (w 0x1d5c301860d189a 0x2a744a7838f0e16 0xf6c06584791176 0x5ae125852b107e)) (q (w 0x25f41c783a30cfd 0x187416780e304e3 0x92c0a5847902d6 0x123a0b5c1a70196) (w 0x27dc41c8c6b006a 0x1b6c37189810d2e 0x1874071897d006b 0x11e4193816b1166))) (q (q (w 0x92c0a5863d0452 0x14ac62b81a70196 0x32c23c827082d7 0x9c607182cf0c3a) (w 0x23541468b5311ad 0x2334456861d01c6 0x92c0b48c5702d6 0x5a628c81a70a56)) (q (w 0x1f5c5258c4f18ad 0x1f4c0768cdb0dda 0xbfc3e7861d059e 0x69c16c87d10f8a) (w 0x49a0b5c1690612 0x2a74128438f8342 0x3740d081270d26 0x32c1ed82711032)))) (q (q (q (w 0x140c62b464d8296 0x2a4e40c88b318de 0x260428180e318d5 0x25f441086db18ae) (w 0x2a4e0658a9311da 0x1b8c06e81a1175d 0x180c30e82dd1032 0x32c193864d1526)) (q (w 0xa3410e88d69527 0x69c30e80e311aa 0x2ebc4ed88cc975f 0x206c30e8d4d09c6) (w 0x5ac17f8a93115a 0x5a60d3851902d2 0x231a0b5c3091aa1 0x194c40745198ca6))) (q (q (w 0xbfc28c8a3d1527 0x5a40e181a708f2 0x199417f88ac989b 0x1fdc5a2872b0d32) (w 0x69c23c81c3189a 0x31360b581690332 0x23844638aa51065 0x32c62682ff0c7e)) (q (w 0x5ae18481a702d6 0xa6431fc6111895 0x1bcc2538381076e 0x1bb44c2846f1496) (w 0x1f4c19f80ed0fae 0x1f0c0e187c519b6 0x1f3c30e82cf147a 0xb643e882ff064e))))) (q (q (q (q (w 0x66418481a708f2 0x29d43954aa582d2 0x26419b838094eb 0x1a9409681631606) (w 0x13dc39586f90d32 0x32c3fa87a9168a 0x2ad44be4099864e 0xc9c04c86a58cca)) (q (w 0x38c51f409988f2 0x2643fb88ad09ee 0x11e412581c30392 0x265204cc0cb0332) (w 0x153c16e8c4d8a06 0x1a4427189e31302 0x313e0938a3f0d26 0x206445980dd08de))) (q (q (w 0x1a9635280cb08f2 0x69c19382ff0c9a 0x145403186a48c9b 0x2ebc27a84e70696) (w 0x28fc30e898b1812 0x206c06e82ff115a 0x32c04c864d1192 0x5a40cc816b154a)) (q (w 0x18e29f81a708f2 0x2b3c02783b707dd 0x4a441c8475073a 0x1a5c52587bf0922) (w 0x1ba437681b3138a 0x38c1a08c971316 0x25c430a82ff118a 0xc243f480cb08f2)))) (q (q (q (w 0x138c3914099834e 0x1efc64b81b10dd2 0x32c23c81b306f6 0xe7c1dc892482d3) (w 0xbd46048a3f067a 0xc7c0b4898b1a5e 0x315c48b82710646 0x1874065890108f2)) (q (w 0x278c648416981c6 0x49c406869302d7 0x38c0b481990386 0x14ac12588c5059e) (w 0x5a618487e90196 0x23140d8c2cf0fa5 0x49c348898505fe 0x5a441880dd0342))) (q (q (w 0x237c3f480cb0132 0x18e0d3830900c6 0x194c04cc65d12dd 0x193632788dc82d3) (w 0x1c8e0b486a591c2 0x249630c861d1179 0x8a44e783091a91 0x29343e94aa580c6)) (q (w 0xc243f449a19342 0x2c0a552caa5175f 0x20bc452c985114a 0x230c4be88ed0db6) (w 0xbce065811905e6 0xbca355c52b0d55 0xbce0d383270cba 0x20e2426c0cb1099)))))))))) (q (q (q (w 0x31be4c082ef1662 0x235c39587210dde 0x11e41ed828d160a 0x38c167861d0196) (w 0x187423c8034851b 0x14ac18c403581c6 0x5dc4ba43198386 0x1bbc3978665192e)) (q (w 0x1dcc38d87150d22 0xc6440d8d4d0c62 0x187423c88d70ab6 0xcc43fb80e3059e) (w 0x2c162318b6c8633 0x336e2a985590a3a 0x199469785630d25 0x35343188cdb0332))) (q (w 0x215413b86ab1036 0x2a8419887f70632 0xa34466803512fa 0x8a423c864f11c2) (w 0x187446e814b0196 0x2a9417988ad059e 0xa360d382ff00c6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,10470203527),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,9683563504370676231183245121180970275906332573716),(20,114362699792517),(24,56830500705233119050761780671291883527),(26,3445636656257247015813895792160548101449523220),(27,32702415028987521927355516847590045967915260461060),(28,1013429776952729733),(34,631418941572030865646854316182),(35,1035941177416278159),(49,4888617845532405811732847392383061),(59,936859236700594329),(69,370272078236985594391291418254612587675654),(71,72845455265533977341075596),(76,1144046255204180033),(77,968380031213469726),(79,549708549720457967030062203028),(87,589428548463732511108972005697780283940902),(88,102762089264516540538216467),(89,126033542186047456325828627),(95,124824616379946375282081811),(105,2555846082366163931527589801771038),(117,846786653429897554816993058823),(121,9371662145907978174590),(122,9371635123209427206198),(124,11400484171913575448596),(126,3121461),(137,963870386419859607),(139,103367511432038389325045782),(146,17281748995341499459303909360840900616),(162,716158662482231443),(163,855787295844065437),(165,1491011),(166,1148550410023805104),(167,6937141223963373274494996591558726),(168,2393557084698662332589892580884502),(169,8302034753246612496544),(170,7416311777694326096007),(174,160630060596891669320068071977207424327702),(178,100616455241791),(180,139654083878977),(181,15384967399179777622045),(190,1085491218744901768),(191,1032478869355378394698168442901),(192,1148541614803312848),(196,231980319633811849511895247523618401842687926962634756),(197,67405731727066671241920652),(200,127006949040225),(202,549707643026093256057979797638),(210,1040449724912943272),(211,6235476935654773530676),(216,11437373174605322559519),(231,93696104744499372399837215),(240,1148541614803312800),(241,8892344071652400947345),(242,9408924968811555397777),(243,11400619292548458135574),(244,11544076420),(254,311992928795602618697113722910),(255,10773348927599370608644),(257,11275640964),(258,126456656355462),(267,3991994021096221501340137090413146846458331140),(268,10847144907794660253702),(269,6004321182859828938078344638955526),(270,17114734823),(271,8523359642337515217030),(272,267426484283635801780595769380),(273,819750800968704134),(274,1035923583082487942),(275,1035927981531652230),(279,140202162249878),(284,15975263202941212065817),(289,1806001728584532012),(293,140202833535135),(296,126033652970117782307250201),(297,7261870196598804012851694345314342),(298,102266259734690),(301,886396201694690895436865437737),(304,10773348932546904498180),(306,89767428043307229095829545),(309,84931392655893696445202454),(310,6383316631413488566420),(311,1148524020670759074),(312,17614056011622515865817634935279099929),(315,8302030241949530955840),(316,7261870196598804012843447135625254),(317,13503521126143398363185),(319,11437512780695877312527),(321,129660541019333776495550486),(322,59488956659663841706005026728650768388),(323,126941269622481847775969294),(326,37388432022556176167640635039160131669),(327,72846488508404628244996258),(334,14610330271413866733609),(336,89464348029149190027550728),(338,119688268305299409180672066),(344,277330607695589446404865884176),(348,140203907211423),(351,1085473625552068770),(353,124825059259460919339827225),(357,569517405435038579036746072212),(364,548888),(368,128150748948012475185659933),(372,1396149973036613654),(376,117653516058678),(377,326708460473299385064490559522367347367961),(378,26297272838392927807021076),(391,11437512783995016241190),(392,886400735498763035597200875593),(394,1270082716897075218),(395,15503794311),(406,11363433064927097757716),(409,869298643609600157),(413,14610298723676822274079),(425,311992928795602618697247981598),(426,869299742987010207),(428,869299739899117598),(431,3416421),(433,860288145685758111),(434,1148522920622260386),(435,77077212197062438848536726),(436,1148544363179597958),(437,17114316911),(439,9408839372927153725590),(441,1144019871287656606),(442,1080956277934792744),(455,84628054292732034997731348),(459,224307217989731),(460,887298196832829572),(461,896305396087570564),(470,11953868503918762827780),(471,247610980104290664207699984388),(473,13423386756),(474,13691822212),(482,12027736546106405347334),(489,72845344589573134576918664),(490,963883583378350214),(491,1035941177416278150),(492,1035945575865442438),(496,1148549861811667150),(497,2515281263158786803703400460992540),(507,15053020595190753755202),(509,923326993851793540),(511,932334193106534532),(513,140203907621071),(514,986377388634980484),(515,119860593524899),(517,126034354072504369630814285),(518,123314344747336099095494722),(519,7121262964898364047376),(521,11363649242107861958661),(522,13134550210374026240036),(524,1040449725181534344),(526,132507124736176),(530,887303695062114436),(539,257522056942897136030431387656),(543,117661166960729),(566,7583989825),(577,89464348038143194538647559),(593,12617996333166656798742),(596,10367493556174091501590),(603,999917328065093785),(620,1878030185027371028),(622,1148541613997547665),(623,140201759989950),(636,105181121531400815439872028),(646,3579051193653321211912),(652,1144014369299374134),(668,1148550410023714975),(669,12885827668),(672,227807566732794247322431307796),(686,9408924951217557463185),(698,886400735498763035597402202185),(702,7084369427269700354071),(703,131404995559591),(708,1148550411634393254),(720,38387195256937462955900969),(725,2190757759251544668352068463411268),(726,695755551375809803273168797718),(729,107598567378292548068548676),(733,13429788193594314162220),(735,16108069068),(736,16108069036),(737,15906472108),(739,93696437024588977114857494),(744,13503521126143398363182),(745,14462814868921438027822),(753,131957436235919),(754,1144046262788145326),(755,1144045712428351662),(758,1535760461839237140),(759,11363649245956354228265),(766,11438129865658947002390),(776,130306088181958),(787,255046176864326375480163336233),(789,2941237),(793,17614096576439607659686152916426702852),(799,8892344067806862033072),(806,1080969472209035328),(817,217903744076384856869003640854),(818,84628017489329076144701465),(819,1769950938648330244),(820,1787965337157812228),(821,62870636653085369849487502),(822,124824616366432827151122451),(823,1823994134176776196),(824,1842008532686258180),(825,13134568226422340083780),(826,105561640108129),(827,963862685005815845),(828,3547445),(829,15237542059880044871702),(830,178283314408939000453610389508),(831,420608613777400800944368634766114299232276),(835,3547409),(836,1751958533056086060),(837,262474118076930293647676858374),(843,3514649),(844,3547417),(847,3318043),(848,99135643833552435346219033),(849,3514653),(850,1144046259633365056),(851,108203214782563847118823462),(852,93996011761017758568054792),(853,1148541614802854045),(856,123709488029855),(859,3252519),(863,10957658747848140128288),(864,113260906021007),(865,2941225),(866,3547433),(867,128452426897000134244352014),(868,124825059259460919339827222),(869,1783483730447679532),(870,14499618272979467206722),(871,1819512527466643500),(872,1842030525603495980),(873,77077913344507011067535505),(874,218259904036963),(875,1013430875927609489),(878,13134568226422339821604),(879,7084252354570109820981),(882,115154169283443240294711316),(883,2548009),(887,3547447),(888,1535760461839351828),(891,1387154318989631508),(892,3547457),(893,103367511405016790553796627),(895,3252551),(896,12618036865012607426579),(897,25390246441303524251942918),(898,3318087),(899,756685010740740136),(902,3023177),(903,3481929),(904,1008916274136948761),(906,15385134061506068627506),(907,257522057164172478927826354196),(908,14610298737421724516418),(909,15938536383717355175986),(910,262470492037476332793191841836),(911,15790962431127678763058),(913,139654084427901),(914,309521886043736398337828888605),(916,881506399244266231986032812052),(918,140202833797270),(920,1080943079768596521),(922,63140865368410444705342629295335899156),(924,102762421323925919114084429),(926,103366958002694580072947734),(927,80273342496868),(929,900800198816596040),(930,80273342496852),(931,864771401797632064),(933,849259511784278145045908594756),(934,131949919182900),(935,3481957),(938,1144040757578834022),(940,3449191),(941,3481959),(942,1143997876625350680),(944,140202632208543),(949,80273342496892),(950,1144046256949010456),(951,3481969),(952,1143994578694602878),(953,15237560108916392214578),(954,1080944183911415920),(955,963850593599782998),(956,819735405523927094),(957,1035908187637710950),(958,684627416702812184),(959,1008886589873487968),(960,80273342496820),(961,657604719426961424),(962,107598382910851808959569961),(963,1866199586675566969388622258798609),(964,126034354072493372836585513),(965,1022571721747150195846537592854),(966,20771479603946580317128939724305834004),(969,3383679),(970,8892371098750474723463),(971,119860593524820),(975,725166955476254736),(977,85766269542453),(982,8818579612809165349060),(983,51177427936563469212387987540404125700),(995,13208440776058035019846),(1001,11437373174605322534943),(1002,51177427936563469212387987541813526534),(1010,981897982155882520),(1015,10957852425724613115940),(1021,99135754568056224505602065),(1032,123709823770784),(1033,711649014467035166),(1038,487338849888236706186831970438570788069413),(1039,703187724824897537175839735820),(1050,1035946125218201747),(1052,103366404595866019574505497),(1054,13208364209366676987945),(1056,107598235332395619655786537),(1058,12654997893409333985302),(1059,77077323039690005949947956),(1060,900803498021822473),(1061,484579372508127609298420768501293839138852),(1062,160630891486085968999382879855730305179673),(1064,131954818146376),(1066,140203236532431),(1068,2393557092557860909331686183059476),(1070,255043456596755788029891911700),(1072,1035937871297044532),(1073,84628054391824420939399176),(1075,119860593524836),(1077,107598567378292547061915721),(1083,65969876167093161339265914265216925700),(1091,881451091072486304541118472233),(1098,144295676237479092629783422816950273032236),(1106,1022615549772475493019061493785),(1111,711652310518341665),(1112,85770296107069),(1120,2150098843603716468584700197396484),(1125,1085491220154384591),(1133,1387177408666705956),(1138,7379517371482253041727),(1140,11437512798288398827539),(1141,15089819494550180372486),(1142,26296534923593984560586772),(1144,11400574283493642354724),(1146,11400641839687277518884),(1147,1013429776953188487),(1148,8892344075503711551645),(1149,131956428759136),(1151,140202833617055),(1153,102762421323924269040902169),(1155,1080983771162443888),(1170,126456051982423),(1178,981902380337037398),(1185,14429773959),(1191,1032472521387962221729939890201),(1196,102763306808175503287689289),(1201,32702415023542671729326757736682564768141433520132),(1203,107598235323386772274356229),(1205,2150190453584401461496005454520324),(1209,2089338282383977228402261456756809),(1210,103367511432038939215175702),(1211,232759326963731751916120752136),(1212,3579060201952221798408),(1213,1080973870121197640),(1214,11363577188362450542617),(1215,140202162643142),(1216,3383639),(1217,2810185),(1218,3383607),(1219,2547993),(1220,2393542229418190921537392270819348),(1221,2393542236369772647757286555721750),(1222,84628017489329074735357972),(1223,544759509646406076895413289100),(1224,2810137),(1225,1013432525395492894),(1226,12617996333166656643094),(1227,102763306745121808962527257),(1228,11437512784544503603222),(1229,11437373172956055117855),(1230,12544200349122673844244),(1231,122060220391577),(1232,215427259202862901175739891743),(1233,84627943612266493228793864),(1234,11363464594523139842073),(1235,11363568183911840456729),(1236,1144045712428294318),(1237,10268180520),(1238,725147716170547230),(1239,108203214782563847118823494),(1240,255046176864330880180107681814),(1241,103065279977135281921474630),(1242,11400380605617169367072),(1243,12654862798066708676628),(1244,819742001922236439),(1245,140202632290463),(1246,140202162528415),(1247,103669742931986839857840166),(1248,2548021),(1249,107598235323379625314820132),(1250,3416405),(1251,1866130252360779871084523250941964),(1252,127006882062505),(1253,127008023060630),(1254,92918933618712),(1255,4295295000),(1256,123709487833238),(1257,10268082216),(1258,1148536115969646727),(1259,1085491218744918152),(1260,160950945671151468505186172948),(1261,1085491220020011168),(1262,9408852893621573304462),(1263,227807566732794247322431291400),(1264,140202162249881),(1265,3416373),(1266,1265544484197122068),(1267,2793781),(1268,1535756613347213332),(1269,217903139613466041255649902612),(1270,217903139613466042355362856980),(1271,2924885),(1272,2109620692289638961272484285153300),(1273,83569393803288),(1274,217895582757038166813528211476),(1275,3514709),(1276,725163659089150004),(1277,725163659089313856),(1278,549703410014553401917477978136),(1279,1013428126947205270),(1280,3383655),(1281,2941285),(1282,107900983300638041969311782),(1283,126033763704625420093005844),(1284,123709018079325),(1285,1148541613997547673),(1286,123709756276891),(1287,1085491220019675281),(1288,67103463383179566070808718),(1289,232759024658503399257558917151),(1290,1085498366040318149),(1291,1013424278723928224),(1292,11400619296397084475414),(1293,963875881762955350),(1294,980486898419931577271290789954),(1295,1785062519713513710875546589773832),(1296,110514072592393),(1297,109959485071449),(1298,3624304664),(1299,10268344374),(1300,5637586968),(1301,900819987542515766),(1302,900803494868099096),(1303,12654997889560707645462),(1304,2531625),(1305,117657945448500),(1306,1032535084037082625523725967380),(1307,107598235323386772274618404),(1308,122060220391571),(1309,1387141674270367780),(1310,309511609325692414004512071709),(1311,227807566732857297717214494740),(1312,1148550411030225055),(1313,123709487833235),(1314,11437512784544503603238),(1315,11437553318590417379366),(1316,1040455223679312073),(1317,3514711),(1318,2810167),(1319,89464348029142593159110694),(1320,89464680070542517336350758),(1321,93998336303003415255498774),(1322,83571407331352),(1323,107598124629397786098835497),(1324,103366625961301253502320695),(1325,1400652473018236948),(1326,900825484295184448),(1327,869299193498804257),(1328,1080963974516547638),(1329,68173278027813),(1330,102763306790159455443656724),(1331,125732122559049518329397256),(1332,11474298200596664598550),(1333,132507124760780),(1334,100067437764742),(1335,140203706294487),(1336,3514697),(1337,123709488226502),(1338,12581075792630986735624),(1339,120410952949910),(1340,38386973855493776128655380),(1341,84628054184646193696653329),(1342,102762421323925919114084425),(1343,85767611424789),(1344,123709756727494),(1345,93096659623798584367194132),(1346,1144024264971296837),(1347,1866199586675493380595453123526664),(1348,15348087403687419478024),(1349,139650929770550),(1350,12544200349672429477908),(1351,10367484548974702641172),(1352,869298093920936096),(1353,1144000075648213020),(1354,132507124498604),(1355,1080981571199017046),(1356,1085491218744737901),(1357,109956867596340),(1358,900819986737045558),(1359,11437553330685045162015),(1360,11363577185613537116185),(1361,109956867596293),(1362,4564017580877738488298147456655384),(1363,812120101089475198925517692953),(1364,131948442361897),(1365,1144019866857775168),(1366,1148538865956675741),(1367,68175425380373),(1368,14899929111),(1369,10330793722806957973524),(1370,2531609),(1371,17613609726801645310645872814238875652),(1372,11437373174605322436639),(1373,11363577184513824161817),(1374,314463369482712331315556114457),(1375,8302034752147302219932),(1376,71333560125763489279221905),(1377,12138353964002841231380),(1378,756683907134595081),(1379,11437553313091718209561),(1380,2793753),(1381,102762273731957281459380292),(1382,1751936540138848260),(1383,109959484973125),(1384,8321835045),(1385,12281937984),(1386,2810165),(1387,93393873393196100668145686),(1388,12953026600),(1389,217903744187065321311462260761),(1390,3481897),(1391,10957762314144546209800),(1392,13208332683068834390054),(1393,6715326459403781218327),(1394,1265540635704983572),(1395,11437512780696078565398),(1396,103367511405016790554009622),(1397,84628054238689389224984581),(1398,89464237222577360865640456),(1399,84931392507254564823752729),(1400,12138353934861957513224),(1401,7379409246058533036055),(1402,72845455256526777146785932),(1403,118210789040275),(1404,139650862653537),(1405,140202833797310),(1406,292182262422707962826025254932),(1407,4649849670400538459709215430784441014704054292),(1408,47152460819958130486222870),(1409,140202833592479),(1410,68010121075104613750276160),(1411,314470321470415540720478142508),(1412,8376927351593283010995480424947750),(1413,123709957996637),(1414,17281749012675380203244990994883747848),(1415,31133234447846165530722324),(1416,309521885785468468857410125844),(1417,2190757759251544686370865824809033),(1418,1085491220154278048),(1419,1013428127618302111),(1420,1085491219684516000),(1421,1013424279126278301),(1422,1013430327111319709),(1423,14899929223),(1424,139646366261300),(1425,139654083878996),(1426,1144031963700494431),(1427,84628054391829918900232200),(1428,824246153117728892),(1429,131949919182932),(1430,107901241469467436509331485),(1431,15503507527),(1432,15502729255),(1433,8855401035659521876039),(1434,15503270023),(1435,812122821762932697843544236040),(1436,812120101089506725772176728081),(1437,8855256897381701705751),(1438,886400735498763035596462563366),(1439,2150190453584585897409895756611588),(1440,1080943083728019497),(1441,841825826218405936610255470601),(1442,102763306749625409194074141),(1443,846786653983331405525146026057),(1444,8855301925678172479529),(1445,131949784473652),(1446,1144000075648606236),(1447,14647012062339038109700),(1448,17114579007),(1449,140203907670238),(1450,9408839372378203242655),(1451,841871768019124067221748989972),(1452,17113669727),(1453,9408708725652643831860),(1454,7121262956098378498064),(1455,11437512798288868728851),(1456,2109588500407897874208609993408520),(1457,12544222869320035377220),(1458,1866199586674829216723113083084820),(1459,99135754559057272326660164),(1460,1085478024269406344),(1461,140202162643145),(1462,981897982156210240),(1463,56494340006368608151984496294695583748),(1464,93696104699460626541625351),(1465,1144034165945630846),(1466,62871559003799854209179781),(1467,12544781314024360525844),(1468,9408708775685859311775),(1469,14905446628855839596585),(1470,84628054328766330044620822),(1471,869283249304879120),(1472,76774722469722402436710526),(1473,93696104730988573316341785),(1474,84628054184646193696636945),(1475,140200484135007),(1476,89464347758918368374235141),(1477,1603340298196131876),(1478,2393596711475411687838498813190182),(1479,93696104699460627078701094),(1480,3456759802610970293228846808983953707041439748),(1481,9408708775685859303581),(1482,252559716987521837668862312452),(1483,2150145887743171664255145149112326),(1484,140202162503839),(1485,1004420922860339230),(1486,127008023060646),(1487,9371914354632258535496),(1488,1148550411634475184),(1489,13134568226422474448964),(1490,812120101089506725772310945817),(1491,1035883992945336357),(1492,10920940888539839766533),(1493,100062068449334),(1494,89464348029139843910148101),(1495,11342413848),(1496,2109588490735310581555671108583432),(1497,968378385771577503),(1498,1603340298196131908),(1499,93696104699460626340372505),(1500,65894390187793823386845316),(1501,83569394032664),(1502,118210990366855),(1503,556758779173054506858215528194726961496068),(1504,2150158272886700134584118252052486),(1505,1148539963723579554),(1506,1148541612788711454),(1507,7708197100478522779962659396091940),(1508,9408924972108614082722),(1509,89464348038150891455676424),(1510,2941239),(1511,1148539962314211487),(1512,217896187293743957622208512008),(1513,1004420922860011550),(1514,84628054130599149541924872),(1515,15827450544176243048456),(1516,11474018942780788867080),(1517,2109588490735310590562870363340808),(1518,51177306242105847302383458256748167174),(1519,8302030241950336262196),(1520,108202698242201285109932073),(1521,1076477972109123718),(1522,936861435924906117),(1523,112713431916677),(1524,936859236700397703),(1525,110514207260804),(1526,1040440377788924038),(1527,114362901143750),(1528,131948912320577),(1529,16106922049),(1530,1080969472074588224),(1531,16107700321),(1532,1080995317645164735),(1533,77077913403047209287803025),(1534,1040449175089889414),(1535,53198639737299335484866695),(1536,114362699284551),(1537,7895918079571503816727),(1538,102763306749625409193877529),(1539,107599010100150317097787465),(1540,232759326963799318555384815636),(1541,93696104744499372198453273),(1542,11437445232199360462895),(1543,139654084689985),(1544,108203214755541699263078479),(1545,1008926177124515936),(1546,140202431144134),(1547,1076486768202145926),(1548,122608969900183),(1549,262470492037476332790507159556),(1550,1013431975842226336),(1551,1013423729102028959),(1552,557139212270719285252192338054),(1553,139649251942440),(1554,122105418783589787157012521),(1555,1144006672718372904),(1556,1035950524204638342),(1557,767599900499239686596781842456),(1558,14020088505352483135548),(1559,15827720793143261036564),(1560,119989097627488584571437060),(1561,123709487833241),(1562,123156577640488),(1563,105564391350312),(1564,1144006672718241832),(1565,92366560829480),(1566,15973802081),(1567,103366958029716727928627222),(1568,756660267634958376),(1569,314465183129844807774209490964),(1570,1148539963052490914),(1571,85839452097665674579779604),(1572,812122821762932697843544301585),(1573,1085497267669508272),(1574,12618577297518587437078),(1575,2509116964387246057968554002279828824713773076),(1576,102762421323925919114010644),(1577,102762421346446116274118676),(1578,122406174453919455710953476),(1579,1085491220154228896),(1580,12544213862120780636180),(1581,122060220588179),(1582,1387141674270367764),(1583,1080947480969519125),(1584,1085491220154384585),(1585,1013431976714281113),(1586,11363649242107862130708),(1587,900812290423848985),(1588,85765463941141),(1589,103367511432038389324652566),(1590,84628054238689389493559318),(1591,562197982423755806023955225993634864373782),(1592,1148548761964372158),(1593,12544222866020157857817),(1594,1148550411231813822),(1595,126035018231857714196570165),(1596,11363577188362316300317),(1597,1148548761964232863),(1598,6494028626001543626884),(1599,1013431975841890449),(1600,2924853),(1601,119687567288493311217205314),(1602,2393542236974973494869998593818644),(1603,14430101654),(1604,302093036513242585241462652948),(1605,93696437024583479422345241),(1606,15348159470078624301064),(1607,1607818055877279780),(1608,11363577191111095369757),(1609,2150158272886700121074969509773318),(1610,140202632405191),(1611,11437373172956055117849),(1612,103367843446410118131081241),(1613,89464348029142593159110664),(1614,119989023840511190087385094),(1615,84628054328761381772509201),(1616,2150187984958800258232302042628102),(1617,93696104915640006664953897),(1618,93695551328666361425813529),(1619,84628054139606348930883592),(1620,84628054382816122173046792),(1621,15384998937023700680772),(1622,93091900179186579986096153),(1623,8302034753246813757597),(1624,257522055762161382530610438152),(1625,89464348038150891925479432),(1626,846786653651262990050518294547),(1627,140202833797255),(1628,84628054391816724358004743),(1629,881444743842984925567394422825),(1630,555397317154977942491610418834173057417282),(1631,89464347790445215033270289),(1632,32702415028987521927355516847590023453765615820804),(1633,15503769639),(1634,869283245211238428),(1635,869299194304921649),(1636,93091014645392451370721300),(1637,11363649248705133256724),(1638,1085491218744918212),(1639,72543851193610551338541168),(1640,2150158273491421285300415744196626),(1641,1860051524471373874),(1642,11363487112520941248532),(1643,8892344074403931463833),(1644,3791262811320206470940772103624475840977453062),(1646,846786653429897554816791928851),(1647,140202632290487),(1648,812120101089538250969568321543),(1649,886400735498763035595321565225),(1650,122105418783589787358388268),(1651,981897982156128310),(1652,119860593524860),(1653,1013429776953188476),(1654,9371959419221405409406),(1655,869283249439670300),(1656,1013431426018943028),(1657,119860593524788),(1658,981897982156013608),(1659,9408924967159402348703),(1660,13134568226422474448932),(1661,711652309712748565),(1662,14905446628856040955950),(1663,1008889885857849365),(1664,1148550410090709167),(1665,13134550211474074664996),(1666,631421964071222995437049077910),(1667,85772108210197),(1668,846786653429897554816993255431),(1669,1013398437380915216),(1670,107599010140684363212816420),(1671,15975272215088604815385),(1672,2535563671855448907461402672087084),(1673,72844643581776435227148424),(1674,1013398437381013534),(1675,7121262956101197283358),(1676,1013398437112578076),(1677,887295447986708612),(1678,1085498367181136048),(1679,11363649248705133297709),(1681,10847144917140509089798),(1682,15089819494548301324294),(1683,255945842735248664961679791642918711764035261968859156),(1684,1866199586675566978398020738138132),(1685,125732122559045669837373448),(1686,140203235606580),(1687,217903744187056314110798143508),(1688,160630559239959010684460686724348699263001),(1689,423330872712768308652075631625568444923924),(1690,2150175607069896720337864199553028),(1691,114362699284549),(1692,15348222528170928521238),(1693,217903744187056319609899819033),(1694,124824837894025687425540121),(1695,2535541387423584514093872616488980),(1696,1013431426018943123),(1697,129661906236050908331286557),(1698,128452205653182433972502536),(1699,1080987064260624449),(1700,1080947481841770520),(1701,1085497266327330992),(1703,1143997876624957464),(1705,900825487114215496),(1707,68010231796101449700802584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x325c177827d0039 0x34cc190832f1542 0x38c146884d0cfe 0xbcc456861d059e) (w 0x8a423c82ff0296 0x69c55280cb00c6 0x1cac1bd8d0e803b 0xe8c13884911a5e)) (q (w 0x20c2146c0cb08f2 0x25f447686db114a 0xcfc4c542f38196 0x13ec67543198342) (w 0x14ac0e186ab0aae 0x195c4b882f30f46 0x187407183191062 0x1cec20884f885e7))) (q (q (w 0x1b4451f8d2f1812 0x34cc64b833d06f6 0xa341928323063e 0x38c179891704e2) (w 0x25b417f88c50c3a 0x32c00e890111be 0x11e429f8063154a 0xc243ee401d834e)) (q (w 0xc243ef40638cbe 0x194c01a897c84e3 0x18c065865f1172 0x740d38229064e) (w 0x273a01ac2ff0296 0x7f2031c0350452 0x150c57e428d865e 0x18c06580e31a7e)))) (q (q (q (w 0x22b4469861d09de 0x69c23c82ff006a 0x19644a34035803a 0xbce01a8bae80c7) (w 0x2bfa27cc2ff1189 0x1a4c1d484350a0a 0x34bc17a8c091316 0x231430e80e30cca)) (q (w 0x69c065890105fe 0x251c46f82f3036e 0xd44a9801d006a 0xd62818cde803b) (w 0x231a179c4f70f85 0x158e45e8543843a 0x1f7a318ccc305dd 0x196c4a8467f860e))) (q (q (w 0x76182801c8e77 0x21361e183c11835 0x1fac452c21d1a91 0x2bfe25f8aa58ca6) (w 0x306e0e1852b18ad 0xd7c38a86290acd 0x306c3e287d30dd2 0x1f842ad865d0fce)) (q (w 0x11e42448d0715fe 0x12f43eb84bb0fba 0x194c3f582cf0c3a 0x22943f04567897e) (w 0x1714176849b135e 0x26145008645066e 0x1f1436d852b1606 0xc9c2b388ed05ba))))) (q (q (q (q (w 0x194c3f582cf0c3a 0x9c425f84bb0fba 0xc244e782ff0f9e 0x2462138c4bf0452) (w 0x9c40d3456790a2 0x7425f8baf003a 0x5ae0b586e8803b 0x198a138c84512e9)) (q (w 0x171a3e9c2150786 0x23ac20645c7859e 0x214619c8ce4908b 0xb8a452c31d02dd) (w 0x278c4e28a0719b2 0x324455a866495ff 0x25f2661c2cf0356 0xcf44f186d10646))) (q (q (w 0x28fc349840d0672 0xe3a206c5071316 0x334407438f81ba 0x336650082848da3) (w 0xb7c38b86db0756 0xb3c0fa855b04ca 0x28be51784a499b7 0x123a3e9c0ef0fa5)) (q (w 0x8da4f4c1f513d2 0xefc3314ce58532 0x17c59b4d0f841a 0x115622a8b38966f) (w 0x1d4c3a486c519b1 0xb3c2ad81f50ad2 0x2f8e5f18bec9673 0x29ea66cc05f0f55)))) (q (q (q (w 0x34863d38a7b836a 0xa72697c1b51709 0x86e10d82370d6e 0x216235bc3911925) (w 0x185406e85170336 0x145c1a782709927 0x19e43a787289a9b 0x1f52394c72b0e4e)) (q (w 0xbf4447432d865a 0xc4630c83109aa3 0x12422c2c5d70b09 0x35564e28aa10aca) (w 0x19026accab50251 0x175c2fc46258c4a 0xe340a382be9ab7 0x35360768d4c828f))) (q (q (w 0x3576077820d145d 0x9d26afc2cf1a99 0x1242c342038406 0x9d618187c88093) (w 0x2b743ad89670509 0x156c37486eb06be 0x1d0a181c2cf03ea 0x35860098009001e)) (q (w 0x345e07180dd1a2d 0x986550826112f9 0x31dc45146af8d5e 0x359655a82e29ac7) (w 0xb8a2c2c3c90b09 0x1cbc33c8a070aca 0x116c6ad4d678e6e 0x35a61818ca29ab7)))))) (q (q (q (q (q (w 0x1d3c67cc59119f1 0xb4c16889629ad7 0x35b642483e492c7 0x336a0cbc363032d) (w 0x6cc5d84cdb8b22 0x1b9c5224d6f80b6 0xcf619e820914a2 0xc635e872f0061)) (q (w 0x1bc03481450ee1 0x2f12034c1bd026e 0x12920a2c337067e 0x7442ac41bd949a) (w 0x293630c8b468dcf 0xb6a26bc4d70281 0x3bc6874b4783de 0xae0158424978b))) (q (q (w 0x21aa212c5911081 0x187447448418b32 0x1b4e0e486d290d7 0x171a474c61d16bd) (w 0x18642ba45c78c2e 0xebe1c883ae8aeb 0x328a5afc59d1975 0x186c6714ca38c36)) (q (w 0x221e2c688869977 0x26c2671c61d1a11 0x167c59b49b1897a 0x302625f8c08966f) (w 0x3282584c6191611 0x132c4a74ca18726 0x33461c98cd0929f 0x21324b9c4bb12e5)))) (q (q (q (w 0x36c18c484d8726 0x324e25f8c928633 0x357a684c61d1a99 0x12fc42c4d0f8c2a) (w 0x9e6109827890b3 0x2e323c6c0cd0f19 0x164459c4b8d8b22 0x34fe2648d3e9673)) (q (w 0x9c2517c61d145d 0x18746ae42718c3a 0x20762c7881c9a9b 0x2efa142c1f50509) (w 0x18740c44bbf8c32 0x15d62c785748313 0x324a313c3a30c4d 0x16441814c93818a))) (q (q (w 0x9e630d82788607 0x1242431c06110c5 0xedc1f64d5d8746 0x6642818c089abf) (w 0xf8a6b8c5590a9e 0x71460f43e389a2 0x167c2cb895a9ae7 0x35d62c6801c8b3f)) (q (w 0x35de0d9805d0259 0x17d26b5cd6b0dc1 0x33e41ce85af0f5a 0x280456e82849af3) (w 0x13c1ce817c9af7 0x35fe42685789afb 0xb3c19f80ed04e1 0x30060278c0084e3))))) (q (q (q (q (w 0x360623184590011 0x49a6c1cbcd0af1 0x19ec3484d858356 0x36260f982de9b0f) (w 0x16146ad82890445 0x356e2938c1c8513 0x198a01fc03f07dd 0x38c30e8d310c1a)) (q (w 0x12fc25d87dc87df 0x362e3c486bc9a63 0xcf45288c5519f9 0x3b40de8a9e867b) (w 0x15520dec61d0a2e 0x3343fa4a518386 0x1ff4066889698ab 0x1b4636888aa9b1b))) (q (q (w 0x20126c7c0cd100d 0x1d6c1294d91819a 0x94e39b87330dde 0x171a6c9c58f113d) (w 0x2c2a6cac7370dde 0x41c3b84b0b8a06 0x365e28e8906820f 0x3666437859d113d)) (q (w 0xb4c06c80f905bd 0x12a6254812681f3 0x332c17181fb0f5d 0x28d64f18a349997) (w 0x29218fc31f16f5 0xe60a481870072 0x61e10f804b1391 0x115c10fcd450d29)))) (q (q (q (w 0xe24e4cd7700ba 0x332a01cc07d0386 0x210438c4ccb99fa 0x2106252887708fe) (w 0xfd26a2c2d105b9 0x34543fb4d9b88e2 0x367e15482369b3b 0xfa41f383a10c65)) (q (w 0x7d40f781888743 0x24542cd890e8313 0x6cc64f46339552 0x52c1678188993f) (w 0xb3c605418985ca 0x2b8e0718ae29b43 0xb64566868d01a1 0x1a362408cb481a3))) (q (q (w 0x32d61a682091489 0x2dc2046c08d0149 0x28c417140a581de 0xb3c2f74a31846e) (w 0x1fac18388e096e3 0x369618388909b47 0x7d45c685eb0441 0x279409342218ab6)) (q (w 0x26044ca82dc93cb 0x49c349869113c6 0x325c14186ec9b4f 0x29a44cd428381da) (w 0x29ea534c34f01da 0x2140534da981c6 0x3b407187c4810b 0x91412483709b57))))))) (q (q (q (q (q (q (w 0x19e45d48c648493 0x2ce467c87530d8a 0x83c167859103ea 0x87e10f812c9673) (w 0x1b0e57086c315d9 0xc940618d650259 0x2bc657883e69753 0x83c59c85f10441)) (q (w 0xbbc3058d828443 0x87442f4d838cc6 0xfbc3078d8290bf 0x36b65e6883c87df) (w 0x303c4704daf85d2 0x36ce64082e29b63 0x2b826dac061164d 0xac0534db7841e))) (q (q (w 0x7dc1d3856a8057 0x145c53440a78b3a 0x29a606e8da68ad7 0x83c1f7c0e307dd) (w 0x83c1de83ee9b4f 0x296e52d8c9687df 0x2ea2572cae510c5 0xe025d4c1ab03ea)) (q (w 0x24426dcc2a90dea 0x167e2cf89150b2a 0x3236156805b1919 0xfba6ddc60f0e79) (w 0xfbe2cb84c50c3a 0x2be362820f015d 0x155a110c59b0441 0xcdc5c34dbd8a4e)))) (q (q (q (w 0x367e02f8d9e970f 0x12826dfc5af19f1 0x33921c9c393072a 0xf044d74395809e) (w 0x1c0c63243c18b92 0x1c0e1dc88408b93 0x21063378c0d1995 0x255a606c0e71861)) (q (w 0x174a618c5a50aea 0x15d457086cd0502 0x127c31842819862 0x38c6364575876e) (w 0x31c05d86708ba7 0x1ae638286b88c63 0x2a9a083c101020d 0x38c2e346cd877a))) (q (q (w 0xfd402083ec8e0b 0x30c623487e4954f 0x116e22d84650011 0x31b607083c30945) (w 0x85e1de8701042d 0x28043c582e70af5 0x15ee2938d9685cf 0x128a380c2ad197d)) (q (w 0x280410b47038e06 0x7542aa42179302 0x332e17b8648997f 0x183c4f84ce58a46) (w 0x7d42ce83a30e2e 0x148c665872c9b2f 0x236432f89649997 0x22fa6e0c8bf05fa))))) (q (q (q (q (w 0x24cc6e089411996 0x194c4b2493392d2 0x2ed26e0c2fd11b2 0x10e42574bb58746) (w 0x37160eb85529b87 0x5de0bb817b024d 0x123a0bdc3a30f19 0x280c5c546f78dee)) (q (w 0x16942c881f5135e 0x132406581268b4b 0x22fc6e089328f1b 0x2e2e17e88ce9267) (w 0x34255bc209156d 0x19a438c82a509d6 0x105c03d40d185b2 0x10c430584a080f7))) (q (q (w 0x194449444179822 0x197446744eb923a 0x2adc5a782ee9b83 0x371e16780bb018e) (w 0x160c2c0804d0445 0xb7407e863a8447 0x3f619880cd09ee 0x349a645c6171915)) (q (w 0x11e434b89f71496 0x1bc45a24d27897a 0xe944f546f1819a 0x166c2b64b4583e6) (w 0x372658f83d68adb 0x2bfa6e5c9c112f9 0x1e8257fc60f05a6 0x1eaa3d0c1b30342)))) (q (q (q (w 0x1e863d0881b033e 0x24226e6c04d05f5 0x12ba6e7c7b300ba 0xe8c5d14dd1878e) (w 0x23c64788c649ba7 0x21e26e8c5211ba1 0x30726eacac51092 0x16c6534dd78a42)) (q (w 0x37664b58232994f 0x376e21c800f07ad 0x49a63fc52118fd 0x2b26eec12b0036) (w 0x2d1a6efc4730582 0xe6c2574b47865e 0x378e32e89269bc3 0x378a6f2c929119e))) (q (q (w 0x196c4944de3843a 0x24a26f4c91d1bcf 0x37b648e8deb8cbe 0xaa402f86bf046d) (w 0x37be32989288d7f 0x26043c58b590945 0x2d6617f887a8f17 0x92c4118b2700c2)) (q (w 0x163c262878b0d22 0xc043ec83bd123e 0x1354140478b9716 0x26045008c070e7a) (w 0x1a4c348843106be 0x13144bb812b15e2 0xef42c7855b0ade 0x37412588228863)))))) (q (q (q (q (q (w 0x135618087d90f16 0x1754493865d1715 0x17e23c5c9290c8e 0x1ecc2ea84750582) (w 0x19740d086bf124e 0xd6c1b288cf064e 0xc043ec884f066e 0x92c41181f50b3a)) (q (w 0x21ec44c89290f16 0x247c26a892105fe 0xbf46f188ce8583 0x37a21adc9211252) (w 0x35421843658582 0x1f6447382fb1252 0x233c0db863d0602 0x81c1b6836505fa))) (q (q (w 0x1844bc86c31046 0xd6c1de889916b2 0xc043ec82c1123a 0x37bc5c542c1923e) (w 0x2932160c2c11256 0x233a1adc47f0a1e 0xb3c52d43658ca6 0x26044d3873c8863)) (q (w 0x3614349869113c6 0x25c223fc4c50186 0x195446e44d596a6 0x1afe29f8c0f1b62) (w 0x1b0e6cb860b1ab9 0x214c1e581eb0b0d 0x14cc2968cf28f17 0x296e27d840692f3)))) (q (q (q (w 0x2d6647c8b190aa6 0x21a25c5c65310d1 0x37a64328db18cba 0x28da5c5cb8b10d9) (w 0x217c6f44def9902 0x44003800d0e8e 0x278c2f7885a9be3 0x278440981cf0dd2)) (q (w 0x83c30d8869064e 0x1e043bc82cf1be2 0x1d1c18483010e0e 0x37c600680070022) (w 0x1d1c6f8865310d9 0x21a400680070022 0x328c5e68db69be3 0x28ec315825a9be7))) (q (q (w 0x21a419c83270b72 0x16440fa86191ad2 0x1c00687811672 0x1c1c3bc87450022) (w 0x214c3a383090602 0x44003800d1be2 0x18ac42f8b8a8c57 0x44003800d0e8e)) (q (w 0x1d1c3e48de910b6 0x18ae00680070022 0x296a42fcdb10e8d 0x345fe4a5b89fa) (w 0xeec1ef41eb83d6 0x54a5fecc111717 0x30464e415389fa 0x327621c83d69823))))) (q (q (q (q (w 0x36c631583070f91 0x1b826f4c0cb0d85 0x35ee16786db1af6 0x2b6a6f8cad51071) (w 0x2fb41db884f097e 0x3400387790f16 0x186c1104adb8022 0x36c456d877b0443)) (q (w 0x1e040fa82fd0ef2 0x3400383050e0e 0x132c6f44adb8022 0x36c44f38aa09b63) (w 0x1de43a28de983ea 0xbf43c0877d0e0e 0x2b6c3a18307060a 0x3400380110e7e))) (q (q (w 0x37d60e58b1695b7 0x217a6fbc41b0aa5 0x34003801115b6 0x2b6e0d98b8490bf) (w 0x1dc24ffc0fb13fd 0x3243374b858ca6 0xa442f24df9817a 0x32a22f2c5870b02)) (q (w 0x68c3c64ca980c2 0x2ce45f6877a9bf7 0x1c1c17e87810ef2 0xe6c182873f0b62) (w 0xffc3b5865d16da 0xffe42f840507f6 0x11e44318ac91ab9 0x2d9c52c4781897a)))) (q (q (q (w 0x148458f4b678772 0x37fe28d8b1e9bfb 0x2c4e30386051625 0x199a700c0db14f5) (w 0x241ff4e038176 0x23dc0098e05920e 0x156428e88f788c6 0x1e5a703c5531022)) (q (w 0x13f427d892b1ab6 0x19e033808c9c13 0x12fc23c8df112f9 0x12fc0658a68811b) (w 0x382e1e48bee94d3 0x25c2378c3310de1 0x270c2464e0d89de 0x2ae24e1c9c506be))) (q (q (w 0x186410b4ab9930a 0x8da10bc05900a6 0x83c5734e0f95be 0x2b92708c0e315cf) (w 0x197c4b84ae5859e 0x83c1de8d829c27 0x361c0954e158c3a 0x2f2a6c3c053042a)) (q (w 0x4145c04bcb80c2 0x1260248bec9703 0x2b7e0308adf15d9 0x1c5a539c3d114e5) (w 0xcc41714e178ab6 0xc8455b4e198186 0x387621a8ca09c37 0x12ca70bc1f51c2d)))))))) (q (q (q (q (q (q (q (w 0x13345be4e1f8a36 0x164456e8b8896fb 0x257c370820f1af6 0x25540d281f518ca) (w 0x246449d82cf0196 0x132c25f88ab118e 0xc146d182fd111a 0x28125c4ce1311c2)) (q (w 0x16442ad8425041e 0x116e22d8028940b 0x17bc50283a71af5 0x24aa1d3c61b059e) (w 0x183c3924a059712 0x1cc0be46098c12 0x192417b84b29713 0x388e2de8d4a9c43))) (q (q (w 0x22366c4c50d99 0x382a5dccbb9078e 0x16042f283f9087a 0x10ec20d8cf29c4b) (w 0x2cc4251443b89b6 0xb0e07189810586 0x154c2ac84691325 0x366421b889a8947)) (q (w 0x138c44c8c33113e 0x112c0b881c50946 0x225c23a87a700be 0x2cc6184886f08de) (w 0x22a445586531b49 0x22a2598cb311416 0x19744484d998c9e 0x11ac22f8cf29c4f)))) (q (q (q (w 0x38ae2e28c7a9c53 0x153c09784390961 0x389a716c5211022 0x22aa717c8a9060e) (w 0xa5c04a4e318ca6 0x38ce32e88a8852f 0x224271ac6531151 0x2ae43794e378ca6)) (q (w 0xcfc4508381041e 0x22a4512832b043a 0x27e40ec87a70552 0x1b9c2ac87f30332) (w 0x464184846910de 0x38cc448432b8a7e 0x2ae671788a693f3 0xcae44d88ab0656))) (q (q (w 0x225c2fa821d0f59 0x3b432e815d114e 0x28940ce833f0c3a 0x227c08c83071122) (w 0x22a444c87f31136 0x10ec27e8421084e 0x149c40b8cf30656 0x22ac295851d0a46)) (q (w 0xc1c44886530a06 0x10dc44c415d9152 0x38be27b88988657 0x191271cc12f0965) (w 0x83c6d74e3b887a 0x2d4c32288a10b8a 0xc24437815d113e 0x205c0768da5067e))))) (q (q (q (q (w 0x4645128ab91662 0x289471a88aa944b 0x38e462b4a259b4a 0x2c7c20183d69663) (w 0x2cc46d7c4af16a6 0x226c45486531156 0x57455c8da5144a 0x4240818de082bb)) (q (w 0x32cc6a841038966 0x33ca084c38d0532 0x155a512c45d08d2 0x14846fe84af193a) (w 0x156428d8e289573 0x13f46794b318aa6 0x2cc427d8c7f1967 0x2f7c2a94b3183aa))) (q (q (w 0x36ba5efcb1911f2 0x146c5124dfd8a46 0x22a271ac5530ab2 0x38c2717c7f31c5e) (w 0x22444fc88a71bfa 0x22624fcc3db1152 0x36c6fec12b0996 0x28946fa88170336)) (q (w 0x38e60ae87cd1c3e 0x37f60ae8dfd0f99 0x6a440b81e30f4d 0x3546fe81990336) (w 0x78e0ae87cd1c72 0x2f7c71a851b1965 0x22625efc1d71632 0x1a4c4e2889f1206)))) (q (q (q (w 0x1845ef87f303c6 0x5743e6830510de 0x2f7c71789f91aa2 0x148c59041e393f2) (w 0x138c7178dc51207 0x22a2659c8a71152 0x11da481c8a71206 0x155c6e284fd1b86)) (q (w 0xf6c0eb8b311206 0x155c0ee87a688ef 0xcaa481c44b08ae 0x7742a9832b89c6) (w 0x38a419585589663 0xcae0ee8b310a3a 0x2cc622b819f16c1 0x240c423c8470ab1))) (q (q (w 0x2cc43d3832b0896 0x37450f87f303ae 0x166442a88ff102e 0xe8c265821d114e) (w 0x5743e68061113e 0x22a4713889908f2 0x2a1a195c21d114e 0x11dc65989031a0e)) (q (w 0x12bc32e83b71122 0x184195889b0a46 0x132c10e88a71152 0x22641d1815d0f9a) (w 0xc144fc432b913e 0xcac43781a71136 0x229c44f88a30b32 0xf82195c899043a)))))) (q (q (q (q (q (w 0x148c25783c70796 0x12bc58f8c16878f 0x29bc29188970656 0x22846d68ca488ef) (w 0x23fc0d28337102e 0x148c0ae87cd0c92 0x29bc2e28ccb111e 0x11dc182886f113e)) (q (w 0xd84652881688ef 0x36644534903866e 0x15e4600812293f3 0x1bac376875b0d2e) (w 0x205c0cd8ac701b6 0x341c44b846f1bea 0x229c5ef81e30fe6 0x21bc6cc820f0b22))) (q (q (w 0x156c44c83051aa2 0x1f344508613113e 0x10842514a1f82ba 0x205c1f68bef0396) (w 0x83c6d381bd076e 0x1f34309846f1aa2 0x164444c847902ba 0x35420dec89f10de)) (q (w 0x21bc0de889707de 0xc144fc815d0f9a 0x226c0ae88a11466 0xadc2f341bd943e) (w 0x194445442b78bea 0x287e32d889c93f3 0x310a4fcc9f91155 0x2e8a537c5090976)))) (q (q (q (w 0x22a2543c5b10b1a 0xccc1c64ba38cb6 0x305e2cd889e97bf 0x381c0b7802d0765) (w 0x38a427e80810856 0x1704324851d19e6 0x1c342f9402d859a 0x225c54d84571892)) (q (w 0xb346788e06859b 0x177c01682bd0f4e 0x17a418387cd0b8a 0x16c4182886f182e) (w 0xe3414c88a9113e 0x2274323889903ae 0x67c4bb402d9746 0x140c29583b7102e))) (q (q (w 0x1e9c325858b00b6 0xb415a85e11522 0x38c182886f071a 0x354444d83070f9a) (w 0xb65d1889d03ae 0xb419985e10c8d 0xb5455b402d9076 0x26145c188e9056b)) (q (w 0x383c5e8869103ee 0xab402d819f194e 0x2e0a156c0e30c3a 0x2eb215ec2e9056a) (w 0xaf430681f70fde 0x38c30e8b8311d2 0x2b4238889683ef 0x80a15ec04f00c2))))) (q (q (q (q (w 0x13f40ab85bf000a 0x55e0b7816709f6 0x2e0c0fb822b0db9 0x1a441af898505d2) (w 0x55c05c81290d26 0xab43d3807f057a 0xd84137881704ae 0xcdc1c1838506ae)) (q (w 0x187441d88a31126 0x226c18387cd01c6 0x21bc60b81d71aa2 0x227444f85b1060a) (w 0x55e45485e91746 0x33cc29384df0aad 0x225c70384fb09fa 0x55c01688a107de))) (q (q (w 0x226c5d1889d03ae 0x1f34182886f1aa2 0xc1c51985e9060e 0x11bc2938846805b) (w 0x874450415798ae 0x55c44b83ef02df 0x21bc6a8889b03ae 0x229c18387cd060a)) (q (w 0x17745ef4157805a 0x240c3d38647058e 0x1cdc34886ef14f6 0x20ec5ad8c3f0d92) (w 0x83c44e8a3301c6 0x55c10e88a11132 0x354444d802d114e 0xc1443783070f9a)))) (q (q (q (w 0x74c3488d2083ef 0x83c5ad81f70d92 0x55c44e821d1142 0x38c01688a71466) (w 0xc1c6a8886f0f9a 0x227a016c89b060a 0x17142ea88a1107a 0x1a4419b8a010c8e)) (q (w 0x36c02d8a7b17a2 0x7040e988170f4e 0xb423b889d0332 0x22842cb810882af) (w 0x191c2ee83330baa 0x2f4434a833715ba 0x22740d1806116fa 0x26f440b80db08ee))) (q (q (w 0x4260ab883b005a 0x2804481836b1079 0x346c1fa41f7930a 0xb1c2398b75015a) (w 0x29ec09587a7009e 0x228444f81f70d22 0x55c0848897043a 0x36c23b889d0346)) (q (w 0x42601689bd102e 0x2d4c5e4841d12f1 0x22620abc83b0baa 0x83c08442038992) (w 0x227410181571142 0x4266a8802d08ee 0x424115c30510dd 0x4246d287cc8213))))))) (q (q (q (q (q (q (w 0x11dc50f410986ee 0x424453802d055b 0xab4454402d9152 0xe745b48a9a8213) (w 0x34bc639804f0f4e 0x7dc3488721025a 0x354444c8d07113e 0x1fcc0d6830510de)) (q (w 0xc1c3e68203005a 0x55c4508477113a 0x2c02084c109114e 0x35443e680e316b6) (w 0x228430c802d060e 0x55e084889b043a 0x227c24781f70e41 0x13dc23c8d0710de))) (q (q (w 0x28cc44c83051aa2 0x55c44e815d0f9a 0x1fcc454821d1142 0x55e084889b005a) (w 0x13dc23c8d071a51 0x23fc44c8a33102e 0x226c01687f31152 0xb60ae87cd0212)) (q (w 0x28cc23c8d07147d 0x7de3e6889b1132 0x42444d80e30059 0x22746a8815d0f9a) (w 0xb60ab88a71746 0xadc2fd410993f2 0x80e6c988a082af 0xccc19a85d91529)))) (q (q (q (w 0x160c0268a6c855b 0x315c44b42b78b02 0x138c27e8a7d1326 0x1f34251889f1602) (w 0x25d439789c508f2 0x22640ae84971466 0xba412b82b4857b 0xad619b835505da)) (q (w 0x193c45386150579 0x227401688ab1152 0x354215ec1710212 0x5743e682bd01c6) (w 0x160a15ec109113a 0x2b1c32082070b8a 0x1bbc3cc8d51069e 0x3744ba87371496))) (q (q (w 0x1f3430f82bd102e 0x57424b8a330c2a 0x22ac0de88a91132 0xaf6084889d005a) (w 0x205a166c5d719e5 0x75c0e587f31926 0x5743e68899057a 0xb44558109113a)) (q (w 0x78e0f18896857b 0x6f418282fd034a 0xb44558109113a 0xb445588a90e9a) (w 0x22a40168b20866b 0xb345354355914e 0x4a468388f909f6 0x1a6438783e5093e))))) (q (q (q (q (w 0x112c39587270aaa 0x11e4281843714fa 0x1f34030889f0b3a 0x2c341df8d24859b) (w 0x13d41fb8d510f02 0x224c2ce8061059a 0x143c3e688a91146 0x225c0ae8a330a26)) (q (w 0x315c54d889f08f2 0x140c28b88170396 0x226419a889b057a 0xb445581bd06aa) (w 0xb61158109113a 0x4264318ac91339 0x12c20decdc91829 0x112414b422b9bb6))) (q (q (w 0x22a40168e36852f 0xdb41c78816857b 0x5743e68839111e 0x26043958699113a) (w 0xb3623c848f0e42 0x22a42a68c571695 0xcd601688910876 0x229c2cc85b10e69)) (q (w 0x218410e889f1536 0x1e3c1668335112e 0x341c23c848f13ee 0x192444c8a331162) (w 0x22a421d84e309f6 0x22ac0ae802d1122 0xb3624b889d057a 0x38c40b836d111d)))) (q (q (q (w 0x38ec679435581ba 0x22ac20d843b059a 0x10e44bf42cd857a 0xf6c1958c9c86af) (w 0xcac19a88968657 0xd5c6798b1f182a 0xaf445582cd1136 0x197c20d843b113a)) (q (w 0xb3601688911152 0x1372195c40109fd 0xe7c565433588e2 0x155c166855286d7) (w 0x146c2908cf2859b 0xa4e14980948707 0xe8c2d886731ab9 0x222a21bc35f138a))) (q (q (w 0x31c701443b975e 0x105e21784168893 0x4a2033c46700cd 0x30c400442f9baa) (w 0x128e44d849f8fb6 0xeb2140c56f0501 0x10441d743ad803e 0x1c5a1d7c491091e)) (q (w 0x124430784118c16 0x13fe1ff877489bb 0x2d222dfc85f10c9 0x11e437845c18e62) (w 0x25b440589370bb3 0x341c5ab45e1924e 0x11941fa4673924e 0xf1435c8d228d93)))))) (q (q (q (q (q (w 0x1b760ee8c7e8d73 0x32fa386c0c317a9 0x17b4248473588ea 0x1d3628d85568bdb) (w 0x38c25f8a5305d1 0x9d4315477588f2 0x1ee133807a84eb 0x267a315c6591c25)) (q (w 0x187434647ef8a5e 0x29630e80a48d1b 0x1b321e0c6190781 0x132c65446cd8b2e) (w 0xdae263836a9077 0x36a235cc03b0d71 0xb3c142483d8986 0x211e25f8d3a850b))) (q (q (w 0x16fa129c61b04a5 0x186420b45bf96b2 0x217e1fc8e0a882f 0x270a432c5971795) (w 0x164470b48b18746 0x21de1c988769207 0x35a24bbc2a91add 0x2ec07c49798c36)) (q (w 0xb9e30d82e681f3 0x38524cfc4c51619 0x46421749c38b2e 0xb2e64382ca885f) (w 0x2ba4fcc6191b05 0x33c5a240af8b22 0x294e02e8b30943f 0x85a536c0df1b0d)))) (q (q (q (w 0x12fc084421780c2 0x127624e85748213 0x1c0a2bac4bf1a65 0x358c45f43938726) (w 0x1fa22d4c5a90b4e 0x15d41774703955e 0x70c67d4a91859e 0x18243784a9b9a0e)) (q (w 0x13ec28f8a508c13 0x1fac0a687e494a3 0x285650a8a6a829b 0x24fa557cbc91741) (w 0x219a563c93d084a 0x8c2564c46908ba 0xcc44d24acb971e 0x19e0408066934b))) (q (q (w 0x318a069cc5901a5 0xc2443c4b0d89f6 0xc9c4f182e303ea 0x7c00d87169643) (w 0x99451d82331af6 0x7d42ad82cf041e 0x2cc61838d528037 0x129421a827d1129)) (q (w 0x260441c8c9705de 0x38c30e82cf130a 0x139c1078e1c912b 0xbbc41c84a509ea) (w 0x26144c0848f014a 0x11e43498691138a 0xb3c071861d097e 0xa945b74b458196))))) (q (q (q (q (w 0x1b8c37f890f13ee 0x8b421a8aa1078a 0xbbc41c84a5041e 0x11e447189851302) (w 0x15c65c82cf0c3a 0x244c48b8b450252 0xf1625f80cb01c6 0xebc116857510d5)) (q (w 0x1b6c3908aa118ca 0x32e40948057078a 0x244c16780cb168a 0x187425f847911c6) (w 0x225c1e2c91701c6 0x129428386b88dff 0x1ae6071861d1072 0x271424780cb112d))) (q (q (w 0x11e435c8b498e5e 0x245c48684ef097e 0x12fc23c8b488d73 0x2d26486891709de) (w 0x2d2441c85710039 0x21e425f84791226 0xbb417786ff0d72 0x24622b8c61d01c6)) (q (w 0xb941a088e51606 0xc1446646b9866e 0x1bfc43c85710d72 0x15c6071861d05da) (w 0x15c62b882cf112d 0x1ae602b80c90251 0x34e237fc6ff10f1 0x22cc590861d059e)))) (q (q (q (w 0x92c48788cd066e 0x239644b88ff1606 0x19740ca84751229 0x23fc04f88cd0016) (w 0x106c2808401141a 0x23942ab855301aa 0x33459889190a56 0x1ff43eb81c5112e)) (q (w 0x27845988918832b 0x6563eb81951216 0x23962928df7162d 0x1b6c0938a5f12f9) (w 0x237a52fc0cb0d22 0x25c2590c3071922 0x2cc619b83411606 0x11c44fb843f091d))) (q (q (w 0xb7423c80930dc6 0x1e8c49480b90016 0x2834586809f0326 0x106c322843d19d2) (w 0x282c1b7855309c6 0x125c0e282cf0a56 0x11c45068c208127 0x33440a7409f99d6)) (q (w 0x267424884e309d2 0x125c4b28917087e 0x5520a7c92908f2 0x23a40a7809f0016) (w 0x1b8c4c2898113ee 0x24a40668c910db6 0x2e40682cf038a 0x322c49c85251061))))))))) (q (q (q (q (q (q (q (q (w 0x31ac494414f8e0a 0x292c281861701c6 0x22a40aac14f0dda 0xc6c147436f8fd2) (w 0x25b4185817d0846 0x132c02789170cae 0x32c18c831d0246 0x1a5c09c892912fa)) (q (w 0x68406d815113c6 0xdcc67486e90dda 0x146c290814f1062 0xddc43485030a4a) (w 0xd0430b863d05ca 0x43a0a7c2cf0232 0x11bc0e1854f1a82 0x25743e3896d18ae))) (q (q (w 0x37444a983b70796 0x1e8c25784b3163e 0x1bac4f1875b12fa 0x24a406a85c70dd2) (w 0x464172814f0966 0x278c3d1897c851f 0xbb408786e91a82 0x11bc30d81830a9e)) (q (w 0x2fe406a895d18ae 0x374449483cb066e 0x1914324872d163e 0xa3c4b88523095e) (w 0xa3e167811905ca 0x26644fb86011ab9 0x132c4be86e90dc6 0xcdc06a80cb129e)))) (q (q (q (w 0x192439689531252 0x262a1b9c9170a46 0x192c0cc861b066e 0xf44221855712ba) (w 0x33a2274c5230872 0x154c58e87c789fa 0x16644e487bf03aa 0xf5c10e896d12a6)) (q (w 0x1e8c06584cb09d2 0x1cb406a8b1f06e6 0x148c48b84af076e 0x97455b43739252) (w 0x271c4ec82e90276 0xc344c286a302be 0x1b6c37187a3033a 0x2c840fa88df06e2))) (q (q (w 0x24044b2843b060e 0x20c43f482cf05ca 0x5c19b880d019a 0x1924202829512a6) (w 0x2c7c06a80f70c8a 0x33a43f78b0d0966 0x155c271841b06ae 0x24a429188690aa6)) (q (w 0xc2444540178fd2 0x278c37a83810552 0x1e8c19f825d9922 0x203446f88310f7e) (w 0x7440ed81c503b2 0x1fa449480170332 0xa3c1b94017859e 0xdc65eb86e2861b))))) (q (q (q (q (w 0x254c4458c6500b6 0xb3c06d87bf060a 0x32c18688df06e7 0xcdc5b244058336) (w 0x11c448b84cb0c92 0x7742a9855709c6 0x148c406819b080a 0x1016065830d11be)) (q (w 0x75c67483570aad 0x148c6e284fb09fa 0x13a4202892889d3 0x2312202c30d11be) (w 0x22a400b84e98602 0xc3445440178fd2 0x23a670f8500861b 0x18f404d840508ed))) (q (q (w 0xc3446f409b802e 0x5c66588c50136 0x154c20d8556802f 0x35dc0e487be8137) (w 0x1b8c55e86971062 0xb3c48b8c910996 0x25c406288a9051e 0x23142ab8199002e)) (q (w 0x1e8c12e87be818b 0x1fa445481d9059e 0x5c4b88341018a 0x23142ab8199101a) (w 0x22a43818372818b 0x26b40ed81dd0fd2 0x14fc46280c511be 0x2572062c5570332)))) (q (q (q (w 0x376455d425d8796 0x1a4c34a89e315ba 0x26dc39e430d8246 0x195c46f437388f2) (w 0xc2438141db83b6 0x12ba202c88b1252 0x23140a784779b92 0x15bc45482ff1572)) (q (w 0xdcc49c801712e2 0x2b3c18487e90996 0x237a4dbc929122e 0x26de4db89c7860a) (w 0x24a449c843f06e5 0x132c4c549c9922e 0xbfc46f88c50682 0x184c18487e9060a))) (q (q (w 0x6644e4801712e2 0x22a448b8acf136e 0xa3c46249b79252 0x237c21d89c985fe) (w 0x2836454888b060a 0x306c62b815512e1 0x44c661880d0386 0x16344b682ff118a)) (q (w 0x22a44b28119003a 0xc1446f892912a6 0x26dc5068baf1272 0x452089c4051116) (w 0x266208ac00505fe 0x23439b837b0dde 0x231430e883905ea 0x237c5f583b705fe)))))) (q (q (q (q (q (w 0x12fc23c88a9060a 0xc08a41559252 0x45649c811902aa 0x12442b28aa109f1) (w 0x4a434989e3138a 0x12fc00e8115009e 0x254c4b2893908f2 0x237c4e488a91252)) (q (w 0x5b208ac8a9060a 0x138c027807d0072 0xc743d181290f7e 0x6640d98103092a) (w 0x20c44e2894f0d2e 0xc6437486ed1316 0x21a42e38341029e 0x22a449484cb12a6))) (q (q (w 0x13e400b89710c2e 0x4545678917138e 0x127441c40399252 0x1c8437789810586) (w 0x23146ae82cf0e56 0xe449c818708f2 0x22a408a89170996 0x357201cc92912a6)) (q (w 0x2eba081c479097a 0x1014089895d0072 0x53c46f40399116 0x231418487e9060a) (w 0x5c259897105fe 0x44e01c888b1152 0x306c62b836f12e1 0x203448b896d0386)))) (q (q (q (w 0x330c2c7858d1062 0x237c462801d0632 0xc2418282ff097e 0x22a444589650876) (w 0x24e430c892912a6 0x127425341158226 0x1bb46378720829f 0x1fa43818d270206)) (q (w 0x259448b843f0612 0x24a423c89531202 0x24e430e88a9059e 0x156452887c682ab) (w 0x20c40e18c1f013e 0xc5c25f880d0632 0x5544e3843b1986 0x257417f88c50c3a))) (q (q (w 0xe40898939022a 0xe649488a91116 0x36c49c89d11061 0x10ec17f88c501c6) (w 0xe601c80d51116 0xcfc4548a131251 0x140c295809f9062 0x27e281809e8227)) (q (w 0x33f44a9859d1961 0x18744b28985196a 0x326a08ac2a900be 0x1aec4a981558b3a) (w 0xe402f82a9022a 0x456454811312e2 0x13f432b8a0f12d9 0x1efc36d8c91101a))))) (q (q (q (q (w 0x1c642e8862482db 0x32d425083b90cae 0x5b44c289810f26 0xd0430e8965022a) (w 0x10240e2811312e2 0x27c28f852919d2 0x140c6a680e70cde 0x287c4808c0d0ed2)) (q (w 0x12f423c88a9059e 0x94c526409f8072 0x11e41078597077a 0x365408b4115897a) (w 0xe44548115013e 0x25c41a085030c3a 0x25c41b789290226 0x211c1f1409f8226))) (q (q (w 0x25944a98acf14fa 0x11e426283db1202 0x325c06585748227 0x259407188a91bd2) (w 0xd0430e80391202 0xcf420a85ba822b 0x22c456e8d1f0f0a 0x1bac4f1835f0f12)) (q (w 0xb3c48089650dd2 0x5b61d181f50b3a 0x13c2c383b707c9 0x81c3c481370e16) (w 0x171c5238cfd01aa 0x19bc3b2816d196a 0x27ac05c80c111d6 0x7d46f983a312ba)))) (q (q (q (w 0x287c0e289530b3a 0xb3c6878bc51062 0x12f408a87e91152 0xe4480896508f2) (w 0x45649483410c3a 0x7c435e835f146d 0x183416a8ab70542 0x4de2ce82ed05d2)) (q (w 0x25d41dc840b0225 0x38c030899f0d42 0x167425e84790c3a 0x1c3c37489c50746) (w 0x44e3768a4b0dd6 0x154c3c481d10f45 0x138c08987e91152 0x14fc37489c514fa))) (q (q (w 0x167425e8479013e 0x137a089c3a30072 0x13f41768ce9066e 0x20342a980d5161a) (w 0x33450581c50126 0x7d40d889eb1062 0x187401c88a9059e 0x11e408a8971013e)) (q (w 0x24e08983a3097a 0x32405e8b51026d 0x1fa407180610f02 0x24044b281130126) (w 0x25c404f861d0072 0x245a049c953022a 0x2c0498b0d19d6 0x22a430e8b311252))))))) (q (q (q (q (q (q (w 0x2032005ca0b0a56 0x33ac648855909fa 0x24c374891713c6 0x231446f82cf0362) (w 0x22a41808307025e 0x147467480171272 0x276204fc9290a4e 0xcdc0668113835e)) (q (w 0x7d4324880d0f46 0x254c58687bf1682 0x245c62b8ceb08e2 0x231446f85570126) (w 0xe41808307025e 0x24e00b89391152 0x24c295809f1061 0x8744b640939252))) (q (q (w 0x33c4ae833d013f 0x319418185ef0182 0x1bac4f18add12a6 0x187416781b10dd2) (w 0xc0418388c511be 0x22a401c890112ca 0x4de49480171272 0xc1c462800b11bd)) (q (w 0x24c09b88310602 0x44a005c0171272 0xfd403987bf0552 0x20343d180cd15a2) (w 0x33a42ac84fd0842 0xd04454803919d6 0xc1c46f8301118a 0x25b2039c00b12e2)))) (q (q (q (w 0x147c62b80938cae 0x237c005897100e6 0x24a40e28c1f060e 0x2c5c21c8ce880e7) (w 0x7144ff87ef11ca 0x231408a88de8227 0x245c08ac301060e 0x44c49c800b12e2)) (q (w 0x182c617407380e6 0x4de18b8bec8227 0x8a44a9830312ba 0x11e425583b7118a) (w 0x245c4dc8b250c2e 0x266c3768a4b022a 0xd3c01c88a91272 0x1cc418800b12e2))) (q (q (w 0x4564948301118a 0xc040e885490189 0x17ea062c929022a 0x25b437a83810532) (w 0x32440ce865713c6 0x13f4213880d0f46 0x155c3a6852119d2 0xd3c18388df018a)) (q (w 0x1cc418800b12e2 0x45418088c5059e 0x36e2062c8a91252 0x76464887bf13c6) (w 0x156440687a30332 0x237c01c80c50dce 0x2c4b8834f060e 0x231416780731062))))) (q (q (q (q (w 0x31649488a90602 0x387c4b6846919d1 0x24a0b6c12f03b6 0x154c28d8ce908d2) (w 0xc1c46f8e2d02da 0x31408a800b12e2 0x20340b582ec82db 0xb3c2598b1d01aa)) (q (w 0x33a422e809282d7 0x151c20d854d02d6 0x45449480c502da 0x237c4548617069e) (w 0x20c41808307118a 0x2e005897100e6 0x1ce1f6842117dd 0x129c1d4843501a5))) (q (q (w 0xc644f685c712ea 0x12fc4c2898113ee 0x1b8c30e847901c6 0xa3c55089390db6) (w 0x22a4568870312a6 0xe429f890112ca 0x24e494800b0fd2 0x245c4548de912a5)) (q (w 0x2c3f489290126 0x239411540938072 0x26b429280c59bea 0x35406d8e1f1062) (w 0x2192069c8df0a7e 0xbbc3758add15a2 0x24e445482cf01a6 0x2c3f483db07de)))) (q (q (q (w 0x83c30d856f0126 0x31c14240d38072 0x2b7437489e318ca 0xbbc08ac6eb0eb6) (w 0x254c45482cf02d7 0x83c30d800b0fd2 0x33ac6fa416d8072 0x36c49c88311c3e)) (q (w 0x245c0b680d501c6 0x237c00587e901a6 0x12fc69e40938126 0xedc49c86db08f2) (w 0x24a45f681a51542 0x8a418b88a915a2 0xb9400587e90072 0x2b92049c09312ba))) (q (q (w 0x37a449440d3898a 0x24c48b88a912a6 0x24e00587e90072 0x11e439e89911075) (w 0x11e456186cc82db 0x143c28986b6830f 0x1cac3068238833b 0x32c0fa8db11b2e)) (q (w 0x245c45481db8996 0x254c00587e90072 0x35f424841f19252 0x1cbc34c89c50252) (w 0x18541db84a70e6e 0x24e40148479097e 0x1fa406a810b1652 0x24a4005870308de)))))) (q (q (q (q (q (w 0x7c44b6824b12e2 0x5f2115c093118a 0x7240368239942e 0x123a036c46f0052) (w 0x20344e281c31412 0x16c56d8ba90d26 0xbf446f846f0072 0x11e44a987031152)) (q (w 0x8ac4e88939097e 0x24c462896d1252 0x94e00587e903e2 0x140c24783b71365) (w 0x283c62b84e300e6 0x185412987bf0392 0x274449c8479097e 0x1fa412589710456))) (q (q (w 0x24a4005870308de 0x7c404988c512da 0x276408281648457 0x15fc14c876b1272) (w 0x17d4625804114d2 0x109c5f3817d0f46 0x11046748a1709fa 0x315c26d80730a06)) (q (w 0x22a42378229141e 0xe456889290e06 0x237c11588310342 0x25b404988c505fa) (w 0x59600587e903e2 0x972129c4bf071d 0x312c2d7861119f2 0x25c41a283810532)))) (q (q (q (w 0x1bd41298939002e 0x1b8c4f1874f0d2e 0x20343d18cc90dc2 0x24a438188a908de) (w 0x68401c8ad112a6 0xbf446f822b1062 0x7c44b68093118a 0x59212ec00b0fd2)) (q (w 0x258a0b2c25d03aa 0xd7c5008c6512ce 0x8dc35e86bb13c6 0x25742ad85910c26) (w 0x24044b283b70796 0x2bdc014876a84bb 0xd144ec832304ba 0x11bc00b8bbd12e2))) (q (q (w 0x254c49487031152 0x8ac41881a115a2 0xaa400587e900b6 0x237c01c81650f7e) (w 0x25b404988c505fa 0x3134632416583e2 0x138c4f189810a9e 0x94c51f86930d22)) (q (w 0x24e423c84bf01ba 0x8ac41881a102ca 0x237c454870312a6 0x25b423782fd1252) (w 0x231400587e90072 0x27c20b2c1f10126 0xb8a115c9eb0c1a 0x2ec435e89e306fe))))) (q (q (q (q (w 0xe741fa804f046e 0x7d423c84bf0456 0x1efc23882ab0b36 0x12fc0fa859b12ee) (w 0xe400587e902ca 0x24c4628ad303e2 0x22a44a989291272 0x25c432b8ad283e3)) (q (w 0x24c46281f1002e 0x1c0c494401782ca 0x1382005c0170016 0x2e3200bc14909f6) (w 0x18a049c20f0c36 0x30f2031c9710016 0x166c04f41658baa 0x2a4204fc88b12a6))) (q (q (w 0x7c630c80e3041e 0x27c4ae859112a5 0x2b4c031809f9116 0x2b546324063918a) (w 0x1c0c07182cf12ea 0x12ec18387e91152 0x27c4b885090c2a 0x222c031800b128e)) (q (w 0x251c04f89710cea 0x2a82031c9530016 0x1a6433c8129045a 0x32c4ba8a2f0e6e) (w 0xb3c30e847901c6 0x976568888a813f 0x2fda147c30711bd 0x1fa42f482e9860e)))) (q (q (q (w 0x251c25d809f067b 0x2fb21a2c88b0016 0x2a8419e436f87aa 0x254c0fa800b128e) (w 0x2114361437b9116 0x328466e437f94fa 0x27ac1d583a90ce2 0xb3c30e847911d6)) (q (w 0x27dc018837f197a 0x1b6c37189e31302 0x14144a981f506f6 0x24044b283450a0e) (w 0x2c4a384bb08f2 0x22a430e80631116 0xd161d58d7a8063 0xc0c17780e30679))) (q (q (w 0xb3c445820f0c3a 0xeba19ec00b128e 0x27dc4358233003e 0x1b84371898515ba) (w 0x83c4f582df0db6 0xdee23c82cf0fa6 0x17a400582e9128d 0x18c19e837b0e06)) (q (w 0x12ec45480311116 0x320a19ec00b128e 0x1aec4e28b0906d6 0xa3a1b5c4790d7a) (w 0x19a41b582310556 0x270c50f87e901ce 0x24044b2833d07de 0x1f4c445820f00c6)))))))) (q (q (q (q (q (q (w 0x12ec45482cf0062 0xc623c800b128e 0x22a40188a631115 0xaae18f88de8063) (w 0x22a4445830312a5 0x237c1918850863f 0x237a191c965060e 0x2b741188307184a)) (q (w 0x19bc1918a3b0dc2 0xc8e4808965019e 0xe941cf8d351611 0xdec00f8284867b) (w 0x280456e833d0466 0x27ac16f86db0dc2 0xbbc07187e90646 0x24044b2831f1946))) (q (q (w 0x222c107861d00c6 0x12ec45482cf0fa6 0x97423c800b128e 0x270c181837a863f) (w 0xc7c073886b0182 0x251c25d820f04ba 0xb3c031888b0016 0x16244b8425d9152)) (q (w 0x129c1038509076e 0x26144c0886b0d1a 0x39c06082df0db6 0x2c4a384bb08f2) (w 0x1352073c2cf0c3a 0x2c4a385030a12 0x26045978a58863f 0x12ec16f86db067b)))) (q (q (q (w 0xc7c167800b128e 0x12ec19e436b92ba 0xcf618f800b128e 0x1b6c16d8cfd051d) (w 0x81c1678965067a 0xdac38180cf0cde 0x2404103820d0412 0xcf6454895d01ce)) (q (w 0xb6c11883070555 0x1ba437589e315ba 0x33c191866f05d6 0x8c6167890112ca) (w 0x13c1ee83f1122d 0x260456e8a590466 0xe7436d86e10322 0x8c44f582df06d6))) (q (q (w 0x187403180e7067a 0x1fa416784791a9a 0x9744ae831f013e 0x222c454803112da) (w 0x2b4400589470976 0xbf446240319116 0x254a073c8df0062 0x180c34989e318ca)) (q (w 0x251c25d8859024e 0xdb432342318016 0xaae298864884bb 0xbec2bf803f0449) (w 0x222c0fa822b073a 0xaac674895308ca 0x14e40b2825d0bba 0x20c4315803f86da))))) (q (q (q (q (w 0x6dc11880d501ba 0x12ec23c87e90e06 0x2314031800b128e 0x222c07388a90062) (w 0x8c601888c50602 0x28fc1d884e30855 0x16f406a8b2904d2 0x6dc01f84651c46)) (q (w 0x1fa4381853919d2 0xc041b68c450556 0x142c284883112e2 0x11e443482310a06) (w 0x18c00589470976 0x39c4548031118a 0xc601884e8807f 0x18e3f481db12a5))) (q (q (w 0x245c44588a90062 0x37442c4031807e 0x1445ed403f8196 0x2fda028c21101c2) (w 0x251c07383770062 0x39e5d780318016 0x38c4c6840d1811 0x32c25d84790c3a)) (q (w 0x24044b284f9036e 0x39c018800b128e 0x22a4018c031138e 0x11ec23e86b681cf) (w 0x1cb2118c495091e 0x182c53e425d81ee 0xb7e60384f504d3 0x39a175c1db1135)))) (q (q (q (w 0x11bc505431f8cbe 0x9cc21485c28647 0xcf61e78be884e7 0xdae719802d1121) (w 0x205a1bdc02d1c4d 0x6640d082cd0a56 0xd561aa864a86ff 0x194c455865d1a59)) (q (w 0xebe454802d1122 0x228c44c81a70406 0xedc02789d68407 0xdfc0a2877517a2) (w 0x38c44c8203112e 0x197c44e888f0c3a 0x229c32988ab1466 0x22a401688910cba))) (q (q (w 0x46418584970232 0x2ba417643b1805a 0xf7630e89851302 0xf8e24b815d1465) (w 0x1844202c23d1895 0x15bc430846f13ae 0x5bc1db836b114e 0xe020b7c36b114e)) (q (w 0xb543678329054e 0x37e405e867d05da 0xbd40958ddd028a 0x854109820306fe) (w 0x1bbc34c83af1142 0x20e439b83b10df2 0x187415e88ab02de 0x224c451888f01c6)))))) (q (q (q (q (q (w 0x1f3401688911152 0x11e411483e302ba 0x28420a2c2ff1132 0x2a6c40b8993010e) (w 0x2c9c04e80d514fe 0x1a643438af115b6 0x1e9c38981b30552 0x11d42348a25174a)) (q (w 0x21843e680610896 0x21e450859707b6 0x7fc10582630115 0x1b143438237046a) (w 0x176c1aa873c8117 0x293435b850f1156 0x22c38987370d9a 0x37e433486b30d0a))) (q (q (w 0x224c45180c9017a 0x165c028847900c2 0x2a3c0964051885a 0x33cc271862700a2) (w 0x1840e18a510aaa 0x1464c9881708f2 0x1fcc6838a75132d 0x14ac718408b8f9a)) (q (w 0x205c0e1805111f2 0xdac45380871142 0x22440d9808b0552 0x21bc3e68061005a) (w 0x22a40ae83e3028a 0x3741358b2680a3 0x27615e88aa8117 0x11e404588170a56)))) (q (q (q (w 0xf6c43088a10c32 0x1f34030802d1122 0x5741f1814510de 0x138c313889e817b) (w 0x1e9c0e480bd0aaa 0x21c045881700a2 0xb4448889908f2 0x1841f1836b114e)) (q (w 0x514437815d0f9a 0x228430c83db10c2 0x13ec0074051875e 0x1eb40fb83d90842) (w 0x153c32284e300e6 0x15646538d0a810f 0x33cc39b84fd0d32 0x140c28e8b01094a))) (q (q (w 0x205c30c80dd010e 0x100c1bf824b1142 0xf8c24b8891043a 0x11e443787cd08de) (w 0x5740a2830b1132 0x225c1b588a7005a 0x70c58d405180a2 0x22a40288e30810f)) (q (w 0x29aa028c02d1122 0x176c322408b8886 0x13ec67982bd1156 0x14444d83830a9e) (w 0x1440f1889a817b 0xc2c6728e308193 0x57401688911152 0x312a0a2c0511136))))) (q (q (w 0x9240ef85c3058a 0x22ac3248daf0306 0x23a40a282ff0ca6 0xe0c166854f017a) (w 0x57401688911152 0x5f205ec0511136 0x5162108427080a 0x5142a785231c61)) (q (w 0x2f401688911152 0x226c0f180511136 0x332c04e40bd80a2 0x57401680bd0616) (w 0x322028c0511136 0x229a028c05108de 0x146454805106f6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,1843324),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1013431976647188637),(13,314468205850280745918492221481),(14,761166618121920597),(20,114362699792517),(21,515042602433362833698198765704),(22,1581108),(24,68175560089653),(26,140200686051423),(27,32702415028987521927355516847590045967915260461060),(28,15100510248),(31,292182262238226992594793259033),(34,631418941572030865646854316182),(35,1035941177416278159),(36,1040440377788924055),(40,1843252),(49,5608368691495641194537),(51,61964864567030738534408327),(52,628934294346180579468625739902),(54,8892344063955752329349),(57,121509995159750),(59,936859236700594329),(61,1207024624592855044),(66,4219246330294658328979492876386436),(67,1013424279126270109),(69,1085481873298784455),(70,26297272838395678129823769),(71,72845455265533977341075596),(73,33249260523575288963399721),(76,1144046255204180033),(77,123709957972128),(79,232759326963799318556794232857),(82,11437373169107428777991),(83,13134536697924534214661),(87,1072164276793168497290850508841),(88,102762089264516540538216467),(89,126033542186047456325828627),(95,124824616379946375282081811),(98,38219868970688424804708458194023997590),(104,20771337599837721755763337266649415684),(105,215423631761244696245591810068),(115,8322211925),(117,846786653429897554816993058823),(121,9371662145907978174590),(122,9371635123209427206198),(124,26599578003701240913141779),(126,37783433354946639397535773),(129,12544240881519320178708),(131,9371770235597569949822),(132,227807264501361874308731969556),(137,15827752322189144653844),(138,770029838001851637697752670233),(139,103367511432038389325045782),(146,17281748995341499459303909360840900616),(155,1040442028130222248),(162,8892344074953956073641),(163,596745436616959212169813287069),(165,1491011),(166,596752992919899192157222715416),(167,465557790218209284516013937829603046735894),(168,2393557084698662332589892580884502),(169,8302034745000006516893),(170,89464237222577361335427080),(171,76775681939148450454683841),(178,140203907670113),(180,139654083878977),(181,19608202276097197868631411723912552470),(182,2089306092920309132497576909807638),(187,84628312650749450949697556),(189,2535581006341135292618279110483997),(190,1085491218744901768),(191,1032478869355378394698168442901),(192,1148541614803312848),(195,2089306092920309132505823247015956),(196,421967749017621098016838501415330152333316),(197,67405731727066671241920652),(200,127006949040225),(202,557133469836169100870030000152),(203,549700692145365843807275499662),(206,2576128491667288976621953020477446),(210,1040449724912943272),(211,6235476935654773530676),(216,11437373174605322559519),(222,77077507502626044510847176),(231,93696104744499372399837215),(237,3726625148993387438105),(240,1148541614803312800),(242,9408924968811555397777),(243,11400619292548458135574),(244,11544076420),(245,127007955943587),(248,144296839413380026924446053385247345811476),(254,311992928795602618697113722910),(258,126456656355462),(267,68623504908040331697814292930874253321),(268,10847144907794660253702),(269,402913099930024543022337191212044221743110),(270,17114734823),(271,2109588500407897883215809248133128),(272,4169428086949006450729),(273,1071983717122425000),(274,1035923583082487942),(275,1035927981531652230),(277,2109620689267213718252972620939284),(279,140202162249878),(280,6896281736338437305702642129993734),(284,72846082603473813841903752),(289,1806001728584532012),(292,864796144030818462),(293,140202833535135),(296,126033652970117782307250201),(297,84628017489334572226387988),(298,102266259734690),(301,886396201694690895436865437737),(302,1148541614467260563),(304,6247705145133938837241673724141572),(306,89767428043307229095829545),(308,102762421355453315730284617),(309,84931392655893696445202454),(310,6383316631413488566420),(311,1148524020670759074),(312,232759326963799324054486687775),(313,1941645),(314,11342733336),(315,8302030241949530955840),(316,108210298305266000844955695),(317,13503521126143398363185),(319,11437512780695877312527),(320,487305287043602413890328299680920874065986),(321,217903743338447538825424248857),(322,886454532439467932373360123908),(323,126941269622481847775969294),(324,72846303959899097588367494),(326,2555893127108827505275501581492254),(327,10268672064),(329,927846537203146886),(331,131402243891334),(334,14610330271413866733609),(336,89464348029149190027550728),(338,119688268305299409180672066),(341,140202430939295),(342,72846303896842105332711581),(344,277330607695589446404865884176),(346,28318746505200550665036495331992181121973519269892),(347,130857387344049),(348,140203907211423),(351,1085473625552068770),(352,100611153100873),(353,124830113694359265424629785),(357,69521167628600769326006420),(364,548888),(367,7221379655909477970148592739524681),(368,128150748948012475185659933),(371,8376907544552654404374835960995895),(372,16107380833),(373,64681257979041852273532953),(376,117653516058678),(377,5756068766866458976280),(378,26297272838392927807021076),(385,93997782959226897801060393),(390,649855940775686133694504631868813896527100195749553569796),(391,11437512783995016241190),(392,108202919607636519910301769),(394,1270082716897075218),(395,15503794311),(396,292180448775620523464566497305),(399,53332153114689),(401,9408924968810615922841),(405,123160135065804),(406,51177427936563469212387985891740778502),(409,869298643609600157),(410,1148541613527785617),(413,14610298723676822274079),(414,1040445876621942919),(418,765078077844845233383405953065),(425,311992928795602618697247981598),(427,140202162659535),(428,869299739899117598),(429,103367843513966311968006217),(431,3416421),(433,860288145685758111),(434,105561640116308),(435,77077212197062438848536726),(436,1148544363179597958),(439,69823362217059869143662726),(440,11400231966485950660616),(441,255042247670936173401589596180),(442,1080956277934792744),(455,84628054391829918900232212),(457,3969998171224803875597914686913573309043097604),(458,10921269704093625294884),(459,224307217989731),(460,887298196832829572),(461,896305396087570564),(464,245448422574926069058715598029328151317532899547348996),(467,255046176163273525740431646761),(470,11953868503918762827785),(473,13423386756),(474,13691822212),(480,108203030288100962368938063),(482,495202312986999510088120868889),(483,1148549861476065481),(489,72845344589573134576918664),(490,963883583378350214),(491,1035941177416278150),(492,1035945575865442438),(494,124824837894019089818902550),(496,1148549861811667150),(503,3800421132487614603289),(507,15053020595190753755202),(509,923326993851793540),(511,80273342496881),(513,140203907621071),(515,119860593524899),(519,7121262964898364047376),(520,257522056610770156716539805716),(521,11363649242107861958661),(523,886468435123296014099766976591),(524,1040449725181534344),(526,132507124736176),(530,13134545706772720951337),(535,693306874489548260895185092628),(536,26296424243129542303227924),(539,8458074323888559693647280920403988),(541,8321826840),(548,14499438108649850052614),(554,812120101421584147895967621137),(557,1085487370454220933),(566,7583989825),(571,1035949974515990728),(575,255041944922882352690147565590),(577,89464348038143194538647559),(590,93700273843785612973760562),(591,7895909108658213396501),(593,963856092365504533),(596,232759326963731751916120752148),(603,999917328065093785),(619,10404391531424638009371),(620,1878030185027371028),(622,6896276787298363258308959276400660),(623,140201759989950),(629,15033426004),(639,131951194325124),(646,3579051193653321211912),(652,1144014369299374134),(669,12885827668),(672,227807566732794247322431307796),(673,1085494516004143158),(686,9408924951217557463185),(689,1085467574210969654),(691,139654084493384),(693,38386641791573103357632543),(694,107598567396306944564469796),(696,93699130109623146518077465),(701,9408920465212465315952),(702,7084369427269700354071),(706,1085494517682479270),(719,1080990367828746281),(720,38387195256937462955900969),(722,35667259745789626152296489),(724,1878101108091347026),(725,2190757759251544668352068463411268),(726,695755551375809803273168797718),(729,107598567378292548068548676),(733,13429788193594314162220),(735,8302034750495014518941),(736,1080969473349263401),(737,15906472108),(739,11437553318590417379350),(740,419244659253953566905695262797196106547206),(745,693273021577825671729526317081),(748,37782178881774034973245469),(752,72543445085964418597429298),(753,131957436235919),(754,1144046262251274438),(755,1144045712428351662),(758,217903139613466045104141926420),(759,11363649245956354228265),(766,11438129865658947002390),(772,37782916756040584928862237),(776,130306088181958),(787,31133566511758590756855849),(789,17046446145),(792,15089733919008555704326),(793,131954817966121),(799,8892344067806862033072),(806,1080969472209035328),(817,217903744076384856869003640854),(818,84628017489329076144701465),(819,1769950938648330244),(820,1787965337157812228),(821,62870636653085369849487502),(822,124824616366432827151122451),(823,1823994134176776196),(824,1842008532686258180),(825,102767549807043972705222738),(827,963862685005815845),(828,3547445),(829,15237542059880044871702),(831,12952829976),(836,1751958533056086060),(837,262474118076930293647676858374),(843,3514649),(844,3547417),(847,3318043),(849,3514653),(850,1144046259633365056),(851,108203214782563847118823462),(852,93996011761017758568054792),(853,1148541614802854045),(855,7870337527507329603326250598998020),(856,123709488029855),(859,262470492295739760873408970758),(860,84628054382809525103280133),(863,139654084427873),(864,113260906021007),(866,3547433),(867,128452426897000134244352014),(868,1085480223628624008),(869,1783483730447679532),(871,1819512527466643500),(872,1144000075715485717),(873,9408924968811890991249),(874,218259904036963),(875,1013430875927609489),(878,1013428127551463569),(879,7084252354570109820981),(882,115154169283443240294711316),(883,1013430876397346969),(887,3547447),(888,37782178872765186451062813),(891,841892317396766186440894095380),(893,103367511405016790553796627),(895,60452489478600126802354201),(896,89464680084040120937947153),(897,83571205906453),(898,93696436884977388666396697),(899,756685010740740136),(902,84628054238687739957616648),(903,3481929),(904,1008916274136948761),(906,15385134061506068627506),(907,257522057164172478927826354196),(908,14610298737421724516418),(909,15938536383717355175986),(910,262470492037476332793191841836),(911,15790962431127678763058),(913,139654084427901),(914,309521886043736398337828888605),(916,103064911087296948547690516),(918,140202833797270),(920,1080943079768596521),(922,8892344075504718160017),(924,102762421323925919114084429),(925,131949784760417),(926,103366958002694580072947734),(927,80273342496868),(929,900800198816596040),(930,80273342496852),(931,864771401797632064),(933,849259511784278145045908594756),(935,3481957),(938,1144040757578834022),(940,3449191),(941,3481959),(942,1143997876625350680),(944,140202632208543),(949,80273342496892),(950,1144046256949010456),(951,3481969),(952,1143994578694602878),(953,15237560108916392214578),(955,963850593599782998),(956,819735405523927094),(957,1035908187637710950),(958,684627416702812184),(959,1008886589873487968),(961,657604719426961424),(962,107598382910851808959569961),(963,1866199586675566969388622258798609),(964,126034354072493372836585513),(965,127007083225174),(966,84628386424209449414762518),(970,8892371098750474723463),(971,119860593524820),(975,725166955476254736),(976,864777999537676313),(977,85766269542453),(982,8818579612809165349060),(983,51177427936563469212387987540404125700),(1001,31133086873891925379137543),(1002,51177427936563469212387987541813526534),(1010,981897982155882520),(1021,99135754568056224505602065),(1032,123709823770784),(1033,711649014467035166),(1038,59489605696771159777096836939048624165),(1039,703187724824897537175839735820),(1050,1035946125218201747),(1053,84627943648308485461057558),(1054,84628386433217748785111057),(1056,231997674965759239698600977497331906474287371810553860),(1060,900803498021822473),(1061,484579372508127609298420768501293839138852),(1062,262474421489161483201370275844),(1064,14905446628856175190060),(1066,140203236532431),(1068,292182262238226981049451331604),(1070,255043456596755788029891911700),(1071,127007553347785),(1073,693273021577906737622934560788),(1074,89464311009554755215458329),(1075,119860593524836),(1077,1396163716931960851),(1083,8052963399303364421297108674592772),(1091,107599010140683813456879657),(1098,37726193083782838196819537885029680833363750256665),(1106,8117288054694178029629),(1111,711652310518341665),(1112,1032473428561973812063675949092),(1120,2150098843603716468584700197396484),(1125,1085491220154384591),(1133,1387177408666705956),(1138,1013428127416975519),(1141,15089819494550180372486),(1142,26296534923593984560586772),(1144,2190757759251544510709586683265044),(1146,11400641839687277518884),(1147,8855450585157538005193),(1148,8892344075503711551645),(1149,131956428759136),(1151,140202833617055),(1153,31133566403653505653219348),(1155,1080983771162443888),(1170,126456051982423),(1177,7181353014),(1178,981902380337037398),(1185,14429773959),(1191,126034243319974085320417305),(1196,102763306808175503287689289),(1203,107598235323386772274356229),(1205,2150190453584401461496005454520324),(1209,255046177048825345263880806473),(1211,257518126937652015980712460305),(1212,257522661737839316826474324009),(1213,1080973870121197640),(1214,11363577188362450542617),(1215,140202162643142),(1216,3383639),(1217,2810185),(1218,3383607),(1219,2547993),(1220,2393542229418190921537392270819348),(1221,2393542236369772647757286555721750),(1223,544759509646406076895413289100),(1226,12617996333166656643094),(1228,11437512784544503603222),(1230,12544200349122673844244),(1232,215427259202862901175739891743),(1233,84627943612266493228793864),(1234,11363757328498918924313),(1235,11363568183911840456729),(1236,1144045712428294318),(1237,10268180520),(1239,108203214782563847118823494),(1240,31133566511758590756855830),(1242,11400380605617169367072),(1245,140202632290463),(1246,140202162528415),(1247,103669742931986839857840166),(1248,2548021),(1249,255042247670882120309248696342),(1250,3416405),(1253,127008023060630),(1254,92918933618712),(1255,4295295000),(1256,123709487833238),(1257,10268082216),(1258,1148536115969646727),(1261,1085491220020011168),(1262,9408852893621573304462),(1263,227807566732794247322431291400),(1264,140202162249881),(1265,3416373),(1266,217895582757101217208311398420),(1267,2793781),(1268,2048751177535551570127936144351252),(1269,217903139613466041255649902612),(1271,2924885),(1272,2109620692289638961272484285153300),(1273,83569393803288),(1274,217895582757038166813528211476),(1275,3514709),(1276,2109625641027444592700024500305942),(1277,725163659089313856),(1278,549703410014553401917477978136),(1280,3383655),(1281,2941285),(1282,139646433239129),(1283,126033763704625420093005844),(1284,123709018079325),(1285,1148541613997547673),(1287,1085491220019675281),(1290,132507124760773),(1291,1013424278723928224),(1292,11400619296397084475414),(1293,963875881762955350),(1294,980486898419931577271290789954),(1296,110514072592393),(1297,109959485071449),(1299,10268344374),(1300,5637586968),(1301,900819987542515766),(1302,900803494868099096),(1303,232759326963785807757710770198),(1304,257509664014224383754369138696),(1306,126034501659974902867107860),(1307,107598235323386772274618404),(1308,122060220391571),(1309,1387141674270367780),(1310,309511609325692414004512071709),(1311,227807566732857297717214494740),(1312,1148550411030225055),(1313,123709487833235),(1314,11437512784544503603238),(1315,11437553318590417379366),(1316,1040455223679312073),(1317,3514711),(1318,103366958029716727928602697),(1319,89464348029142593159110694),(1321,2292169803339871679421640620556305),(1322,83571407331352),(1323,107598124629397786098835497),(1325,1013431426018992285),(1326,900825484295184448),(1327,68459156758447083138455226750624538646),(1328,1080963974516547638),(1330,102763306790159455443656724),(1331,125732122559049518329397256),(1332,232759024658444847513057091609),(1333,132507124760780),(1334,2393579375478051402244477753171975),(1335,38386973855493776128262164),(1336,3514697),(1337,127008694264015),(1339,120410952949910),(1340,38386973855493776128655380),(1341,84628386437713650757320721),(1342,102762421323925919114084425),(1344,123709756727494),(1345,93096659623798584367194132),(1346,1144024264971296837),(1347,13134644792563942072388),(1348,15348087403687419478024),(1349,139650929770550),(1350,12544200349672429477908),(1353,1144000075648213020),(1354,132507124498604),(1355,1080981571199017046),(1356,1085491218744737901),(1357,8301759996277893087253),(1358,900819986737045558),(1359,11437553330685045162015),(1360,11363577185613537116185),(1361,109956867596293),(1362,1040415085195436056),(1363,114362699776135),(1364,131948442361897),(1365,1144019866857775168),(1366,1148538865956675741),(1367,9408924972109620846754),(1368,14899929111),(1369,10330793722806957973524),(1370,2531609),(1371,2150098843603716459575852614696964),(1373,11363577184513824161817),(1374,314463369482712331315556114457),(1375,8302034752147302219932),(1376,71333560125763489279221905),(1378,756683907134595081),(1379,107602884456835000595554345),(1380,1085491219885858916),(1381,51513588722093454341494791137673920548),(1382,1751936540138848260),(1383,109959484973125),(1387,93393873393196100668145686),(1388,12953026600),(1389,84628054292737532555853841),(1390,3481897),(1391,2048741269480584687254327867416598),(1392,13208332683068834390054),(1393,819741999438700567),(1395,93696104915636158239940630),(1397,84628054238689389224984581),(1398,89464237222577360865640456),(1399,84931392507254564823752729),(1400,2109588500407897883215809248149512),(1401,7379409246058533036055),(1402,72845455256526777146785932),(1403,118210789040275),(1404,139650862653537),(1405,140202833797310),(1406,292182262422707962826025254932),(1407,567607605159135185196445648264706773909510),(1409,140202833592479),(1410,68010121075104613750276160),(1411,314470321470415540720478142508),(1413,123709017546845),(1414,1013431976647172249),(1415,31133234447846165530722324),(1416,309521885785468468857410125844),(1417,304565894498710824090293936201),(1418,1085491220154278048),(1419,1013428127618302111),(1420,1085491219684516000),(1422,1013430327111319709),(1423,14899929223),(1425,139654083878996),(1427,84628054391829918900232200),(1429,131949919182932),(1430,107901241469467436509331485),(1433,8855401035659521876039),(1434,15503270023),(1435,99136086568917154631327761),(1436,3984960646211910934569),(1437,8855256897381701705751),(1438,886400735498763035596462563366),(1439,2150190453584585897409895756611588),(1441,841825826218405936610255470601),(1442,46691668915615212095897234805843370009),(1443,11363757328498919055401),(1446,1144000075648606236),(1447,14647012062339038109700),(1448,17114579007),(1450,9408839372378203242655),(1454,7121262956098378498064),(1455,107598198429891477224464425),(1456,2109588500407897874208609993408520),(1457,12544222869320035377220),(1458,1866199586674829216723113083084820),(1459,56831149707673279064043743775665193015),(1461,140202162643145),(1462,981897982156210240),(1464,11363649245956488470569),(1465,1144034165945630846),(1467,12544781314024360525844),(1468,9408708775685859311775),(1469,14905446628855839596585),(1470,84628386370159656816549910),(1471,869283249304879120),(1472,9371914363979785339006),(1473,93696104730988573316341785),(1474,9371603588666186768449),(1475,140195182403647),(1476,8892344063958235422865),(1477,812120101642945080629511397444),(1480,3456759802610970293228846808983953707041439748),(1481,9408708775685859303581),(1482,252559716987521837668862312452),(1483,2150145887743171664255145149112326),(1484,140202162503839),(1485,1004420922860339230),(1486,127008023060646),(1487,9371914354632258535496),(1488,1148550411634475184),(1490,812120101089506725772310945817),(1491,1035883992945336357),(1493,100062068449334),(1496,2109588490735310581555671108583432),(1497,968378385771577503),(1498,13134563722822712729673),(1499,93696104699460626340372505),(1500,8043748802220925706402),(1501,83569394032664),(1503,67963718123630520544414784668303507460),(1504,2150158272886700134584118252052486),(1505,1148539963723579554),(1506,217903744076398367667885776903),(1507,7708197100478522779962659396091940),(1510,2941239),(1511,1148539962314211487),(1512,217896187293743957622208512008),(1513,1004420922860011550),(1515,15827450544176243048456),(1516,11474018942780788867080),(1518,51177306242105847302383458256748167174),(1520,108202698242201285109932073),(1521,72241841081616430636793990),(1522,936861435924906117),(1523,112713431916677),(1525,110514207260804),(1526,1040440377788924038),(1527,114362901143750),(1528,131948912320577),(1529,16106922049),(1530,1080969472074588224),(1531,16107700321),(1533,77077913403047209287803025),(1534,59489605733910268203474826212166672452),(1535,53198639737299335484866695),(1536,114362698752009),(1537,7895918079571503816727),(1538,102763306749625409193877529),(1539,107599010100150317097787465),(1540,28412966877248818111520788),(1541,93696104744499372198453273),(1543,139654084689985),(1544,14647097636781151133702),(1545,1008926177124515936),(1546,140202431144134),(1548,122608969900183),(1549,9408924968810615922845),(1550,1013431975842226336),(1551,1013423729102028959),(1552,557139212270719285252192338054),(1553,139649251942440),(1555,1144006672718372904),(1556,1035950524204638342),(1557,767599900499239686596781842456),(1558,14020088505352483135548),(1559,15827720793143261036564),(1560,72846082648514208631816216),(1561,123709487833241),(1562,123156577640488),(1563,105564391350312),(1564,1144006672718241832),(1565,92366560829480),(1568,756660267634958376),(1569,314465183129844807774209490964),(1571,85839452097665674579779604),(1573,1085497267669508272),(1575,2509116964387246057968554002279828824713773076),(1576,102762421323925919114010644),(1577,102762421346446116274118676),(1578,6715317451105015078933),(1579,1085491220154228896),(1581,122060220588179),(1582,1387141674270367764),(1583,1080947480969519125),(1584,1085491220154384585),(1586,11363649242107862130708),(1587,900812290423848985),(1588,85765463941141),(1589,103367511432038389324652566),(1590,103366958029716727928135687),(1592,1148548761964372158),(1594,1148550411231813822),(1595,126035018231857714196570165),(1596,11363577188362316300317),(1597,1148548761964232863),(1598,6494028626001543626884),(1599,1013428127551193233),(1600,2924853),(1602,2393542236974973494869998593818644),(1604,302093036513242585241462652948),(1605,11437553313092724842521),(1606,125732454672478996179132433),(1607,1607818055877279780),(1608,11363577191111095369757),(1609,4685864854621132136473),(1610,140202632405191),(1611,11437373172956055117849),(1612,103367843446410118131081241),(1614,1035942826683719814),(1615,84628054328779523714367505),(1617,11437445230550093045801),(1621,15384998937023700680772),(1622,93091900179186579986096153),(1623,8302034753246813757597),(1624,257522055762161382530610438152),(1626,93696437024583479422476329),(1627,140202833797255),(1628,84628054391816724358004743),(1629,108202919607636518030991401),(1632,32702415028987521927355516847590023453765615820804),(1633,26297272815874931079487513),(1634,869283245211238428),(1635,869299194304921649),(1636,93091014645392451370721300),(1637,140202833797303),(1638,1085491218744918212),(1639,72543851193610551338541168),(1640,262470492369558262365773406226),(1641,1860051524471373874),(1642,11363487112520941248532),(1643,8892344074403931463833),(1644,7084198282787278888969),(1645,314467903544966805623409025044),(1647,140202632290487),(1648,812120101089538250969568321543),(1649,103366404595866019775832071),(1651,981897982156128310),(1654,9371959419221405409406),(1655,869283249439670300),(1658,981897982156013608),(1659,9408924967159402348703),(1660,13134568225872583925796),(1663,1008889885857849365),(1664,1148550410090709167),(1665,13134550211474074664996),(1666,631421964071222995437049077910),(1667,85772108210197),(1668,38386641791581349694816287),(1670,107599010140684363212816420),(1671,38386641791581349694840863),(1672,2535563671855448907461402672087084),(1673,72844643581776435227148424),(1674,1013398437381013534),(1675,58337386136381010359820311),(1676,1013398437112578076),(1678,1085498367181136048),(1679,11363649248705133297709),(1683,71282244860768930182929207435332861972),(1685,125732122559045669837373448),(1687,84628386437713650757304337),(1688,1008889885388103765),(1691,114362699284549),(1695,309514329408786528776199782420),(1696,1013431426018943123),(1697,129661906236050908331286557),(1698,1387141674538803220),(1699,1080987064260624449),(1700,1080947481841770520),(1701,1085497266327330992),(1703,1143997876624957464),(1705,900825487114215496),(1706,567642165431866175188881030437783216529428),(1707,68010231796101449700802584),(1708,11400484168065083408392),(1709,1148541613930782880),(1710,102762421305909871135760404),(1711,114362699776071),(1712,981897982156275784),(1714,1265544484197007380),(1715,849258604979174418986444431380),(1717,11400574282943886073892),(1718,54502404685479578232721733377042448425),(1720,557139516272737322872904818708),(1721,1013423729102020761),(1722,51081285320316933118812245),(1723,84628054328779523714351121),(1724,484602138154273502610773683440693411127332),(1725,93393320049403090404974596),(1727,3991994021428548795083833469492981830307168260),(1728,1013429776953188485),(1730,84628054292730935486103572),(1732,11363433067675876753413),(1733,89766579484054497595400233),(1734,900805693085909013),(1735,8486204891529061244949),(1736,702616523155873813),(1739,250093509865237177021342490644),(1741,1013420430231478408),(1742,8301899612812734611484),(1743,89464347903048400192700433),(1744,93696104744499372399779865),(1745,139646432968728),(1746,10268180532),(1749,711652309847171095),(1751,9408924968812025667784),(1753,1607818055877165076),(1754,693273021577906743120492748825),(1755,108202661339699891323461673),(1757,103366958002694579468787734),(1758,1148541613997940896),(1759,13135149190224514719780),(1760,105561505800276),(1762,1013431976714576029),(1763,4427119891651573693960647503465179189317148693),(1765,11474257652804707852313),(1766,896320791733518471),(1767,900799095948648457),(1768,123709488226505),(1769,107598382910852910686052425),(1771,1013428127551529120),(1775,72845197002109745213046920),(1776,8191322731717166416004),(1777,1148544906961780801),(1778,16107700308),(1779,7584096340),(1781,6510248001),(1782,15033073729),(1783,93393356942914879471820836),(1784,93392766584045328883179545),(1785,255046176679795871702692831273),(1786,1013428127618572447),(1789,84628386424209449347653654),(1791,123709756727431),(1792,693275741697813286195451600913),(1794,8855419053362740609158),(1795,9408920465212263964832),(1796,68010231719514967267852372),(1798,1143983581094977621),(1799,2109588490735310581555671108599816),(1800,767558491469035524589986586649),(1801,139646433239105),(1804,11363757328497979400217),(1805,170158797070203461017491916287379673071620),(1807,123709756727446),(1808,140202632470711),(1809,1085480223628460205),(1810,1144046262251233478),(1813,1148541612789588079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305204ec07117c9 0x2f6200821d07ae 0x22a4028865f1139 0xcaa016c02d1122) (w 0x1fc57a405187f2 0x57620083e08193 0x2ee2023c445008d 0x1b14565416f880e)) (q (w 0x2c520f1c2090dde 0x16bc59c41f78a4e 0xd845c1882483ff 0x2aba101c38d066e) (w 0x26d416e421588de 0x8d606682cf064a 0x24a2131c2eb1235 0x197c4a942a789e2))) (q (q (w 0xb363288954857b 0x222c22985b10be5 0x24da16ac8891102 0x194407342eb8cb6) (w 0xcae07389288653 0x12fc2f043559272 0x125c3f382cf124e 0xdee17e88c286d7)) (q (w 0xc1c016836b86d6 0xe0e27d890686ff 0x140c60f855302a6 0x12fc684809f105e) (w 0xbf44618927059e 0xc1c3f3802d06fe 0x54e48a83051112 0x13ec2bd8c1d120d)))) (q (q (q (w 0x25bc703836b09fa 0x2454016830702a6 0x249c66d837a82a7 0x25bc4a883051112) (w 0x2fb21b5c0c3078e 0xdfe18b83cb05fa 0x146c66743af860a 0xec66eb85530ab2)) (q (w 0xdac40584fd0705 0x375c1d7895b0762 0x24540168153126e 0x240a0a9c3070fce) (w 0xd161678c65068a 0x4545db89bd105d 0xdae167861b041e 0x25b21c1c88906f6))) (q (q (w 0x16c15843b18ca2 0xec61d8896e8563 0xdfc4ad43838706 0xdfe4a883050706) (w 0x32c23c84ef13d1 0xb3c493895112da 0x130c44482fd1186 0xc143f3837f126e)) (q (w 0x13bc247437f928a 0xf8e27789268707 0xc1c48a815306fd 0x19441aa4153805a) (w 0x10160d1803e86ff 0x216a205c819116a 0x20dc41f82cf18ca 0x5dc0fe440d8196))))) (q (q (q (q (w 0x29bc17784a519a6 0x38c30e8c97065e 0x11e427782cf18ba 0x1cac33c86990dde) (w 0x32c53287211302 0xd64285840a83fb 0x2494199838d16f2 0x1fd44638ba10bba)) (q (w 0x17e42d786090ca2 0x1ea420784730bf6 0x10340fe88711a5e 0x299439586990cf2) (w 0x102e065837708f2 0x103618286771541 0x194418e82031275 0x11cc2fd85af0c76))) (q (q (w 0x1ed43008607058e 0x27dc3c88d2f091e 0x1b8c33c89850d2e 0xbc4167840d0db6) (w 0xddc277840b10fa 0xd5406582fd060a 0x5ae107816a8407 0x1ecc17789871079)) (q (w 0xe3449082c7041e 0x102e30e80e302ca 0x2e40b3807f0f65 0x49c3ff813914f6) (w 0x142c14181510d2e 0x325c41186ed0346 0x102c19b826f06c2 0xb3c182887b109e)))) (q (q (q (w 0x340209cc61d01c6 0x1ffc3d9833308e6 0x278c34b89a514f6 0x83c17786e90dda) (w 0x4e41c481651242 0x18741bf892b06aa 0x21ec45a82cf01c6 0xc14101884f1236)) (q (w 0x4e6016815305fa 0x97c65a830f0561 0x45400d82330b46 0x164459c85a104ca) (w 0x83c167861303ea 0x6c32889528037 0x16c5d8415186ee 0x19444624167836a))) (q (q (w 0x32c1a2415182a2 0x24ac46389550407 0x103c065816684bf 0x7d42c88093116a) (w 0x2bbc70041678532 0x20a4167820f0c36 0xb1c0b388bb0f72 0x219c1018ce682cf)) (q (w 0x59c2fd84650f2e 0x191c29685370b8a 0x328a0b3cb6b0c92 0xc32137c2cf022a) (w 0x6d402d89df0756 0x9bc45a87a90196 0xa0e0a581f50b22 0x1ee430d81b51315)))))) (q (q (q (q (q (w 0xa0a0dac8bb123e 0x138c0da826f117e 0x2d45e184e104ae 0x35408780110026) (w 0x11cc2328b1f0966 0xd842fb85fb0c86 0xbf40b38337070a 0x183c1c140b596d6)) (q (w 0x19e44fb80cb1576 0x1d4c3a888b5118a 0x6d60fa8cf91672 0x2edc06a822f1051) (w 0x10414b422f85de 0x2a42fc8611015a 0x1ee416384730aba 0x1a5c4be8d2f063a))) (q (q (w 0x8bc37486ed13c6 0xb3c107861b0196 0x9cc0da88bb123e 0x54412f80b50b5e) (w 0x2e4c4af40b585fa 0x1944403831d052e 0xf3407e863b0152 0x17ec30885af04e6)) (q (w 0x181c16384730bf2 0x1e4469783830f76 0x1b8c33c869713ee 0x32c16784ef18ca) (w 0x248445e894b12ba 0xc1417e81a5016a 0x25f41978b908153 0x1a4c34889e3130a)))) (q (q (q (w 0xd2c1a3847d0756 0x2d9451f85410f1a 0x32c16781a301b6 0x26f461c40b589de) (w 0x222c0a8c0b5102a 0x21c443d88811106 0x4e40d280a9110a 0xc1c18282fd0296)) (q (w 0x2462054c153005a 0xd144888651043a 0xbf445941398196 0xc1443c81390507) (w 0x4e64848917121e 0x1c3214bc3890559 0x4e2156c9a5156a 0x2a60a9802d0152))) (q (q (w 0x83c08a8bb71045 0x248448d89bd0c36 0x4e6167821d10f6 0xac649081a51235) (w 0xddc09c801b1409 0x130c43d82fd0562 0x247c45a81398992 0x1324484830505fa)) (q (w 0x2a60a9802d0152 0x24a187c3070fbe 0x17bc2e2831d198e 0x33c19b8d7b0c8e) (w 0x1f842c8834512f2 0xb3c52a87eb043a 0xc143e582fd0f9e 0x78c38d40938fb2))))) (q (q (q (q (w 0x3b42f783530c5e 0x16e406782ef1af6 0x2ce41a2830312f2 0x7d4107855b0b22) (w 0xcce30e82cf08f2 0xc1c0548093061d 0x32c2049c153005a 0x3f414c8c890abe)) (q (w 0x1f0c68385fb0662 0x5f427e8427009e 0x1cc2208a170fca 0xb3c237855909b6) (w 0x2c30f87df0fb2 0x315c3e587d908f2 0x55a054c7db0c2e 0xebc3f2830f884e))) (q (q (w 0x1f3c31e80a91bae 0x11bc2ac84db05fa 0x1f7a054c30518ae 0x1f6c3f0800b0666) (w 0x2a43f58523155e 0xbf43e587cf0fb2 0x1f5c182846f18ae 0xddc3e487dd0fc6)) (q (w 0x30a4020817c8153 0x27a1a9c46f142e 0x24ac446893b097e 0x315c2818353043a) (w 0x102e237855900e6 0x148c446825f12bd 0x1564039840b0796 0x102e172846f18ae)))) (q (q (q (w 0x24fc206c3451279 0x247443f821d0196 0x102e182840b1292 0x243c1a2830510f1) (w 0x2464065821d1222 0x24c054840b1212 0x102e183802d02a6 0x148c20ac35300e5)) (q (w 0x11bc62b82150ab2 0x2a2c17e88b9107e 0x24c0a9840b0506 0x12842108d5e8817) (w 0x1c8460f898119ce 0x12fc57e848f15c6 0x1564271861508f2 0xebc1878ce68853))) (q (q (w 0x315c26d846f1bae 0x22d46838428861f 0x22d2214c55909fa 0x17e4207819f007e) (w 0x339c60f84471032 0xc3c17886150852 0x315c2ac850309b6 0x18f41bb88b908de)) (q (w 0xc1c05482fd0816 0xc3e01681530126 0x103e06584bf1885 0x103c3cb844714d5) (w 0x156426d84e30a06 0x10a60718c5708de 0x30c0d483711349 0xb1c20787b30ffe))))))) (q (q (q (q (q (q (w 0x2c0be85fb009e 0x10a427e8421084e 0x315c28182cf01c6 0xdc6237855909c6) (w 0x1a8c0d48c470635 0xe2415f86e30f6a 0xcc44d28385058e 0x2c40084a30bf6)) (q (w 0x156427184fd084e 0x48a15fc85308de 0x1bb43da8697033e 0x36c64582c7009e) (w 0x20942fc83f30196 0x307c22384411236 0xb3c1b882bf126a 0x315c237855909b6))) (q (q (w 0x55c213816e857f 0xafc6eb83af00e6 0x11bc62b855909b6 0x69449f41578c7a) (w 0x21fc1bb893d0036 0xbbc08a893c82df 0x38c43f82cf041e 0xedc6f88c64857f)) (q (w 0x2fb40658479097e 0x24fc18b891d127a 0xb3c0b7892d057e 0xc3c0ab887f0c2e) (w 0x24c054830505fa 0x102c183802d02a6 0xc1437f890882af 0xc1c04980a902ae)))) (q (q (q (w 0x1ff20b7c02d02a6 0x212458e81230352 0x11d46b080d50f62 0x20846fa88e513a2) (w 0x1b8c4c286971916 0x2c644878c650db6 0x5bc484890b0196 0x2a4167830510f2)) (q (w 0x102c183802d02a6 0x24e0498157121a 0x2a643c81f51c31 0x24e0ab80930505) (w 0x236c11980b1167d 0x278c4e28add061a 0x2a8c34986950546 0x13bc4ef8d2f1762))) (q (q (w 0x212448480cb0992 0x72c0e3890d0f62 0x186c08a8bb71042 0x238c0cc8591041e) (w 0x243c0fa82cf1226 0x2a44e08c8a8163 0x75c0e587fd1042 0x87448c8651121a)) (q (w 0x21e448780b11222 0x24c17e88b3060a 0x21ea054c917060e 0x21fc43e887103fa) (w 0x34bc0e387a88163 0x1cac51f869915c6 0x7f42778a6508f2 0x54e0cc83770196))))) (q (q (q (q (w 0x231a0abc5af01f9 0x16a46628b450a2e 0x49c51f869309ee 0x32c23c84bf10b2) (w 0x10c20b7cd170332 0x208c0618331069e 0x24ac0eb81cb0ffe 0x5be0b7891d116a)) (q (w 0x5bc0a9837f1255 0x194449642838126 0xa8e64588250396 0x24c4151821d1275) (w 0x32c36d8345130a 0x24bc48d82cf1576 0x2d12151c8b70cee 0xb3c23c866519a6))) (q (q (w 0x59448e42bf8c3a 0x213c490892b042a 0x199415f8690842b 0x247441e87b2857f) (w 0x26943ff81d703a6 0x74e16786910db6 0x18f40b781390505 0x2614177820f042a)) (q (w 0x187415f891f03a6 0xa8c0cc82cf01c6 0x5be04980a906aa 0x28fc0eb84f70fe9) (w 0x12fc0a98d171172 0x5bc45a80cb08f2 0x24c0cc83550546 0x16bc6b58e1882a7)))) (q (q (q (w 0x7d40eb8c4b0fea 0x59c328825e82df 0x22e426481b50b5e 0x22d446288bd02de) (w 0x5be1c3838b1176 0x6c2d7816704bd 0x6d61bb81391672 0x13241c381670599)) (q (w 0x3f4677882882cf 0xb3c0cc861f157a 0x261406d8a5e83a7 0x97c4de822f1052) (w 0x13240b385af03a6 0x83c30d81b5123e 0x59e16783870716 0x36c3dd81c71055))) (q (q (w 0x1b8c34b878d1a5e 0x252c06584c918ca 0x125c0cc81670562 0x2f5a0b3c2cf034a) (w 0x1eec37180db00b6 0x72c0ee8c651056 0xac44a5893f0196 0x209a0dac2cf0332)) (q (w 0x97c5db8c4b137a 0x2ce400d81150b5e 0x186c10782cf06ee 0x26944e08bb6822b) (w 0x75c0e588051052 0x83c30d8115127a 0xe2c24b8167036a 0x257208ac2cf034a)))))) (q (q (q (q (q (w 0x59e49489530406 0x54c0d2816f022a 0x54208ac0930152 0x222c43d88850272) (w 0x187c57d888c8273 0x312c3f885af01fa 0xe1c09c887f03ae 0xb3c445887b0716)) (q (w 0x1bc40eb87f08273 0x21f423c84bf0162 0x21c4167887b06ee 0x4e40d288828163) (w 0x21c4440888b0162 0x24c054814b022a 0x1a4c30784d88153 0x456065878d1a7e))) (q (q (w 0x2a618282fd0151 0x142c3f0820f145d 0x1f743e2816501da 0x1bc43e181d70382) (w 0x1f8209cc479059e 0x87462587df03fe 0xc143e581391a62 0x352c0a641398fb2)) (q (w 0x192459c852d0b5e 0x1fac10e87df0fc2 0x1f6c09c80e6829b 0x1f2c3f587d9029a) (w 0x19443ee4139860a 0x312c0ab87c2829b 0x187c167814d03ae 0xe1c17e87cf0272)))) (q (q (q (w 0x24c05487d70716 0xc1c05487d9060e 0xb418380a90fd2 0x1ef40e3882e8153) (w 0x222451f8d2f01ba 0x29943958699060a 0x32c23c896d09de 0x24c49384c30332)) (q (w 0xb418380a90fce 0x11e425f8a3e8273 0x30c06e84f7029b 0x202c417896d124e) (w 0x4e44a281d70396 0x2a43f380930332 0x5aa049c02d060e 0x25ba09cc2cf0c36))) (q (q (w 0x6944ad836b0036 0x2224049893712a2 0xb417e88c3060a 0xc1c05489150fce) (w 0x147c00b409386ee 0x84c13c86c6802f 0x5461a6827f0b9a 0x170a0a9c52d0965)) (q (w 0xf2c0144157884e 0x5ae634802c82cb 0x5be2ab84db0ab1 0x1ffa0dac51b18c1) (w 0x27d20e0c4ef09e6 0x278c6aa41d382d6 0x22cc25f85710dd2 0x11e418482ff0fae))))) (q (q (q (q (w 0x1f620ffc5991216 0xbe425a42038602 0x130c0658a64842b 0x1fc425f8608845f) (w 0x2c4a3425f90f6 0x9fe28e864884f3 0x206c4688c930fed 0x2422141c7d1119e)) (q (w 0x196c46242a38582 0x197446242b19186 0xc1445688c30583 0xf444bf42c785fe) (w 0xc362358558859b 0x230c18382c11159 0x22cc0ed802c8583 0x22d445d82c710e2))) (q (q (w 0x22dc0d282c10f9e 0x196c07342c1858e 0xc1c32e88ac861f 0x138c36b87a88637) (w 0x1af424781d70e02 0xc2c45987290fea 0x76c0658609146a 0x1f3c2d8859b03ea)) (q (w 0xb445c88710636 0xc6c3e7830f097e 0x22d416080e708f2 0xb0616388c31176) (w 0xc3e18082fd0fa1 0xc6e0fa8b2d0f09 0xc3a1b5c64f1275 0x38921b8c2c10cba)))) (q (q (q (w 0xffa1bfc3cb078e 0xf2c19e802915ee 0xbf446a433d88e2 0xbf446643858cba) (w 0x13c65c821a8713 0x32c26e839d07ea 0x234425f81f50b36 0x23643d58471067a)) (q (w 0x1af4380838905fa 0x76c3948a350d26 0xb042b7859b03ea 0xbf4439421b8196) (w 0x23840ea8e06867b 0x1c0427182fd0f56 0xc8435e863b0712 0x86c51a86e50c46))) (q (q (w 0xcf42cd81f503b6 0x16c432e80cb0c9e 0xb1c1608371070a 0xb416082fd1b82) (w 0xcf632e87f68437 0x1b941c2c8f50c75 0x166c0fa84f71c32 0x21cc46a88cf0b62)) (q (w 0xf4632e838b8662 0xbf419e440b85fa 0x86c016816b0816 0x86e16082c706e2) (w 0x235446781db1199 0x86e10d800a86e3 0x1f9a205c16911b9 0x24540ed84298602)))))))) (q (q (q (q (q (q (q (w 0x10b64448951005a 0x140c1db86150941 0xcd42a883ed12de 0x20bc27181d508e2) (w 0x94c339848f0f7a 0x260434b89f715b6 0x17b436d86e3073a 0x1f9c62f84bf05c6)) (q (w 0x25440fa84790602 0xbf446e8327124e 0x24da21ac00b005a 0x249c216843506fe) (w 0xb04163821b1112 0x131c1348a368437 0x27dc370874f09de 0x2fdc4a242698dc6))) (q (q (w 0xbf45f888dc858f 0xdfe10d82c1128a 0x10b63fe81db1009 0xb0421ac2fd17ed) (w 0x110e32d87e8887f 0x1954222c65b12e1 0x20c40d18b7c888f 0x196c48b4453922e)) (q (w 0x365c305822a8923 0x386427b83848947 0x19744a343858662 0x10fc17e84a591a6) (w 0x86e160821b06fe 0x9e4329821d1291 0x22e410d82fd11a6 0xdfe32982788583)))) (q (q (q (w 0xdc43e8443f9292 0x13f4041818a86e3 0x5c0e1800911f2 0x62e151891a8107) (w 0x1f6a151c65306e1 0x12d6497890b03b6 0xc04151c2a30059 0x21c00444d585fa)) (q (w 0x16140b28111002e 0x1366001800508de 0x136e27e84fb0011 0xc0410d84d909a9) (w 0x76c3e244d585f2 0x1e1a26ec8291042 0x1eac27b8479097e 0x194c3fb830f05e2))) (q (q (w 0x138617e83011a0e 0x594088806d06ca 0xbf426a82a308de 0x1406a821b0602) (w 0x44c52b406d8006 0xb84171874f0dc6 0x13dc0fa8331019a 0xc2c0ed80a88227)) (q (w 0xb411485e90f9e 0x8e6237823882cb 0x154c3fa845d09b5 0x2a7460c81130aae) (w 0x4c409782391166 0x22d40168bed02ca 0xc10d806d1176 0x21ca036c00b0452))))) (q (q (q (q (w 0x2c17e82ff0ca6 0x194c45642a380da 0xa8c438830505c3 0x86a036c06d0016) (w 0x2232151c06d0a86 0x86c26ac21d05fe 0x1faa274c2a300da 0x13e64aa891903b6)) (q (w 0x203c23c84bf1a85 0xb8c26c893b0dc6 0x76c1938919173e 0xbe43f588e10196) (w 0x24ac2b7830105fa 0x255401681f5043a 0xa8c274821d0016 0xe3a036c21b00da))) (q (q (w 0x238419382a39aca 0x12fc06581db0126 0x7d449d87eb1066 0x24ac5c080f5020e) (w 0x135410e800b12aa 0x86c016806d0bd2 0x41e27c888c81eb 0x86c2b780f50ac5)) (q (w 0xc140b2887081eb 0x2c17080f482cb 0xb0410d88b502ca 0x594170438f9176) (w 0x306458a42e18016 0xe6c11c80f706de 0x4c409780490096 0x86c41f838f0612)))) (q (q (q (w 0xa0a024c2c100da 0x4046a082838ca6 0x296c0e484e086df 0xdbc1cd81110e8a) (w 0xc0406a8c570a9e 0x12c1ea846f05fa 0x614504840e8393 0x1ddc08887450efa)) (q (w 0xa0a088c50301aa 0xed41fa807903aa 0x40429e83fd02de 0xf5423781c90222) (w 0xbf4180802d0c7a 0x1d0a03cc04b05fe 0x1c1c3a2877d03b6 0x1e408283cb0e7e))) (q (q (w 0x160c005804b0bae 0xb407a806d0b0e 0xbe417f83010436 0x1e61b8887280db) (w 0x126160806d0091 0x41a036c1db1041 0x194c10d802d043a 0xc040c580790016)) (q (w 0xbfc17e82c1005a 0x19a42738a1c81eb 0x32e424784a10df6 0x260434b89f7076e) (w 0xeac36d86e3199a 0x2c442f682e3073a 0x12fc23c80cb0c3e 0xfa080c1f50c2a)))))) (q (q (q (q (q (w 0x153c0cc8d9d0a06 0xcc43fb82770ab2 0x232446c86150202 0x194c46782f110e6) (w 0x2c237885f005a 0x194c46a403f8436 0x283a01fc00b007e 0x4b43e084e30332)) (q (w 0x27dc0278adb091e 0xe7437183f50d2e 0x12fc19385ed05c6 0x23840fa80cb08f2) (w 0x13544aa892b1276 0x11bc005821d007e 0x86c160802d01ea 0x205201fc2ff05fa))) (q (q (w 0x3d6414806d80da 0x24aa080c653020d 0x1e408081118ca6 0xfc665800b1396) (w 0xb0401680490602 0x2a01fc2ff05fa 0x355c2ac40498ca6 0x8746a7410182de)) (q (w 0xc0401f830f0016 0x22b201fc21b0582 0x616005821d0a32 0xb820e4c6530071) (w 0x150c45d88b50232 0xa0e01f82c10436 0xb8623484fd0dcd 0xa0c3e783070309)))) (q (q (q (w 0xfe10d82c1007e 0x86c2b785630ca2 0xa0e17f8185918a 0x6141aa82fd15f1) (w 0x86e10d803f043a 0x61401f81910429 0xf2c32f80788323 0xc0417e81910b0e)) (q (w 0xfc1418185005a 0x6442c3403f8436 0x1fa20c8c21b0796 0x64448b81db0602) (w 0xfc4a9888b1252 0xfe1418185005a 0xe8c2ce81f50945 0x64632f81fc830b))) (q (q (w 0x199210ac7eb01ce 0x25f4371837d0d2e 0xc243f580cb0862 0xfc18288e1064e) (w 0x86e49d802d01ce 0x7bc27a84e71129 0x20ec06981090d22 0x39c23c82e50296)) (q (w 0xa0e06580e3097e 0x16c3e084710aad 0x2d1415f81290332 0x252428182831232) (w 0x38c0658215013e 0x39c4b487eb097e 0x86c446802d1276 0xb3c5414215807e))))) (q (q (q (q (w 0x12ec1c142bf807e 0x311a160c0e708f2 0x1f0405b880f035e 0x4cc098808707f6) (w 0x138c5b98b8900de 0x276c0b78a170472 0x1e54237828917da 0x2384436803f05ca)) (q (w 0x20cc04c81c5060e 0xc1c47083270362 0x1a8c4fb82c11292 0xafc36d86e3130a) (w 0x2234016893b01ce 0x1be10a803f0436 0x246425e818512a9 0x86c446893b00de))) (q (q (w 0x78c365406f805a 0x9a446d872b168e 0xb3c2ce81f514fa 0x24645e28c1112aa) (w 0x39c30e89690296 0xb9410d888d08f2 0x1bc01f802d059e 0x2de49d8e0d0976)) (q (w 0x2384099c65b0125 0x2dc1ed80e7063e 0x17bc4aa40b79276 0xa2601f82cf111a) (w 0x197442f808312dd 0x5c0348ced01e6 0x6c4419830711c2 0xc9c14486db130a)))) (q (q (q (w 0xb449d830711c2 0xc9c6d14069807e 0xfc16780838bde 0x25645b3871881e7) (w 0x1c3c3a789f705be 0x1b6c37086e31302 0x2a14608859d01e6 0x246425e8bc512aa)) (q (w 0x1b4405b894900d2 0x85408c806f0172 0x86c446802d059e 0x52c49d80e708f2) (w 0x1a64b4803f05ca 0x29cc58e82e116e5 0x252468681d112de 0xe8c37082690e9e))) (q (q (w 0x44c407808300d2 0xe8c0fa81db020e 0x8a416789190b3a 0x1be4b88955007e) (w 0x2384041c65d0015 0x2de037888d060a 0x2de05b84451291 0x3ce1828e1311c1)) (q (w 0x203a083c06f111a 0x138c27b8a0f03aa 0x27dc6bb84950f82 0x25f44a786e30d26) (w 0x238406584cb064e 0x255454287eb0072 0x41c4a48309060a 0x1bc44680b712de))))))) (q (q (q (q (q (q (w 0x294a01cc919007e 0xe4016406f81b6 0x20cc06d81228073 0x1b8c52181b30d2e) (w 0x25f406587710f82 0x1fac027806b00ea 0x1dc01483f3064e 0xc1467688e112e2)) (q (w 0xb407989491492 0x1a401c83cb007e 0xe401f82e5034a 0x343201cc92b00d2) (w 0x1a60fa8c651902 0x2f1a035c4c510c5 0xb203bc5b10662 0xfc46780e703fa))) (q (q (w 0xa3416e40b78986 0x1bb43718c9705de 0x3ce16780e30c3a 0x125c083c65f06a9) (w 0x8745fb40b7816e 0x3bc011866e83fb 0xb6c16e8d1f10a2 0x19e452282ef10d6)) (q (w 0xb3c172814b0dde 0x194401c40238c3a 0x85618387da81df 0x16c427b8b130e49) (w 0x194c01c421b8b32 0x2f02144c21d04d3 0x23b42888515077e 0xb940a582711342)))) (q (q (q (w 0x1974469428d859e 0xb0632f87d0857f 0xb7e1848aa50fd1 0x87407742e1939a) (w 0xb7c4d582e085f3 0x3fc27f42df8452 0xc7e327809285c3 0x293c02a8c110539)) (q (w 0x2d1c46d8ab715da 0x33c3a986c50cf2 0x16c4034856d0182 0xe8c16782e50296) (w 0x40214ec59d03ea 0xa743f38b191862 0x44c3e181d7163a 0xb43eb87df0746))) (q (q (w 0x1f8c3e587dd075e 0xdbe16f803f060e 0x2e5a1c1c3070fb9 0x78c0528b4711b6) (w 0x1a43a986ef0cf2 0x16c4172814b0f0a 0x1a630e81f5059e 0x381c052c64f0071)) (q (w 0x40423187e509f6 0x17a437887c303ae 0x2fb41e482cf08f2 0xb7c01f82e5062e) (w 0x4042a38e0683c7 0x30ac3e1864903ae 0x193c3a7803900ee 0x28d437286e10dd2))))) (q (q (q (q (w 0x78c244848718ca 0x1f5c18b8bed0792 0x7d414e8069059e 0x1f8c3ed802d0b36) (w 0x17a42d88307139e 0xdbc1bb803f05ca 0x402034c2df0706 0x2f8c2eb800f08d2)) (q (w 0x5c0a3835d0446 0x75c14b8d0f0f8a 0x12f410e87c30072 0x1f243ed87e70226) (w 0xfc1728307139e 0xe8c1ed82df06ee 0xdbc034802d0126 0xa9411840178706))) (q (q (w 0x31dc1cb86d511d6 0x1a6172814b138a 0x1f6200bc0170cfd 0x9e400b8147860e) (w 0xfc172830a802f 0x5c14487d083c7 0x1f443f48d490fd2 0x11a4326435d802e)) (q (w 0x1564408851f16da 0x2d1c5cb436f8aa6 0x369416781f513d6 0x1c8433c898119c6) (w 0xdbc2718a7d0e56 0x52c4668a5d097a 0x71446c803f05ca 0x30ba1b7c47911aa)))) (q (q (q (w 0x17bc64486e30ac2 0x1fdc19880cd01fa 0x2c121c7c4e304ee 0xe3c2a985590a3e) (w 0xdbc6b98da5059e 0x71401f861708f2 0x21cc46788d50c3e 0x9e4619803911a2)) (q (w 0xd341a788d31036 0xfc01c83410692 0x137c20d8b6c86df 0x7142958a0b0aa6) (w 0x1ccc3878b36871f 0x233408b8a5d097a 0x11ac3d58397919e 0x1874281887308c6))) (q (q (w 0x1d2a1eac52311a2 0x233452e8117097a 0x28d4397411791aa 0x36941db80cd0956) (w 0x16c423c811700e6 0x9dc13c87f7119e 0x3b41ea855909c6 0x140c29188d10c3a)) (q (w 0x166c01f8b6d0136 0x21cc10e88dd11aa 0xf562ef8c70822f 0xe5e30e839710e5) (w 0x4d42d88d370635 0xe5c4fd82791b4a 0x148c2a588d101da 0x34643d586490a06)))))) (q (q (q (q (q (w 0xe3c40d811703b2 0x21cc46e88d50b36 0xf5410e827f007e 0x9fe32e8278826b) (w 0xcfc324852b105e 0xcdc01f821d026a 0x87413f8944826b 0x4d41c7c8d30637)) (q (w 0xb7c00b835d06de 0x13d41cf8caa826b 0x11e40d8828d0dd2 0xdbe00b838e851b) (w 0x5c1c7c65311a5 0x2e5a1b7c36f0072 0xdbc13c4397841a 0x764398838086df))) (q (q (w 0x10e42c541d98332 0x28dc49343fb8bbe 0x24dc1e38633122a 0xff64a885ff0c3a) (w 0x2cec3de83350329 0x249c49b81af097a 0x2c3470f880b0bc2 0x155c04d83fb120e)) (q (w 0xfc167827905ca 0x3541ae836f043a 0x14ac59d8936832b 0x12f448a441b8a46) (w 0x11c42f08927126e 0x241c3988b0d1c3e 0x26c0ca83fb0702 0x81c06a841b0aae)))) (q (q (q (w 0x7641fe8a4505da 0x278c4c2874f0dea 0x7d45b886db0dc2 0xc9c16782e512a2) (w 0x9e43298039043a 0xd741b7803f026a 0x6541448888832b 0x12ca0cac2df04f2)) (q (w 0x65401641d985c2 0x220cac2790cba 0x2c342ab809b06ae 0x17bc19887f71a32) (w 0x7d42b487530cf2 0x76446a85b10b36 0x874291825d11ba 0x185c30e803911a2))) (q (q (w 0x76601f82cf0bfe 0x1164467829d1199 0x21cc2a9855704ee 0x97668c87f711b2) (w 0x147429581171035 0xfc68c825d0a4e 0x45c07e88ce822f 0xd741b7803f059e)) (q (w 0xb7c00b81950b62 0x91454a425d814a 0xe5a111c2b70446 0x29146328b4711b6) (w 0x52c3778679196a 0xa760fa82cf05ca 0x1fdc68c82770aa5 0x11e424c86f0856f))))) (q (q (q (q (w 0xbb406a84b311a2 0xcc42f786db130a 0x1e6c3208503056e 0x88c2e285d7053a) (w 0x237410e8039119e 0x236409a82e504ba 0x21cc0ec803f059e 0xd741b782df032a)) (q (w 0x5c0ca88d5002e 0x15a41988c8e826b 0x16c42cd811703ea 0xe410e88dd11aa) (w 0xb3c09a86050c3e 0x21cc1ae836f007e 0xb416f8017032a 0x5e00b819511be))) (q (q (w 0xb940a5832f1c35 0x5a09ac2db022f 0x6920cac8df17ea 0x237a0ecc03f05ca) (w 0x65400b821d01de 0x1154458870a832b 0x65618381948447 0x5a12ec2f9126d)) (q (w 0x1fa40ca87e70cb6 0xbe43f4429d832a 0x65600b8195053a 0x65410e86590071) (w 0x65400b8bf3002e 0x6566208878802f 0xd5214ec46707e9 0x35041cd42b7834a)))) (q (q (q (w 0x360401442df89b6 0xb860718c028053 0xbe61e78b3507e1 0x38121aec6530c99) (w 0x350427d836f801e 0x98c497439789fa 0xdbe009836e84c7 0xdba186c1d50619)) (q (w 0x7541868b1d18fe 0x22242cc8880879f 0x133448443f18c66 0xdd443943fd8992) (w 0x106e6a388d286eb 0x21fa222c0db08a5 0x2ad4209445383b6 0x27aa02cc05915d6))) (q (q (w 0x1a5c09444118822 0x31c02c44138dda 0x319408d82ee80b3 0x1af435d89e3130a) (w 0x46e03082cf15da 0x20ea22acd5918c9 0x2adc5a782ef130e 0xb3c172814b0d96)) (q (w 0x24f4229890c88cf 0x11c657c835488a7 0x5c1aa80b71435 0xb941828136816f) (w 0xed417c4137807e 0x8ec2c342f98006 0xb9417c8bed0913 0x106c1aa4499807e))))))))) (q (q (q (q (q (q (q (q (w 0x4dc2f28c1517ee 0xd5405b838e8947 0x12bc297810e816f 0x87401c80b71396) (w 0x2fac00280090946 0x2fbc21e81370932 0x46401f82e50b02 0x234a05bc2f9002e)) (q (w 0x106a17cc6530ca2 0xbe401c821d17ee 0x1a2a20dc355071f 0x4a4632827d0066) (w 0x1bbc34c86791332 0x198c19783210e6e 0x11e425f808d094e 0x247430e80e30196))) (q (q (w 0xb3c4968941127a 0x128e23689268933 0x11c61bb8471043a 0x6442388133119d) (w 0xd5424c83db0986 0x5c01683b70796 0x2342238c56f007e 0x1264238865f0266)) (q (w 0x2dc1db83cb06aa 0x5c01f802d0ade 0x8ec20c40b787b6 0x2de05b841b173a) (w 0x8ee01f82e5056e 0x8ec18281d906a9 0x2de18280b683b3 0x76211dc0750539)))) (q (q (q (w 0x11c409b429d871e 0xb9414e81a5125a 0x4ca05bc0b7007e 0xe3c0ec80b707b6) (w 0x2c0c01c40b783b2 0x20bc01f83370682 0x24dc06588ed0862 0x194c01c821d124e)) (q (w 0x5c01f83270cba 0xb0a09bc02d0016 0x25f436d8985093a 0x76625f82cf011a) (w 0x1c843778981029d 0x18dc2478afd0e56 0x12fc30e80e303b2 0x233c46880cb08f2))) (q (q (w 0x5c01f82cf026e 0x4de01680b70016 0xa45f584890349 0xb9409b83cb1492) (w 0xe12014c0b7007e 0x29400541378dca 0x2dc01483db0126 0x75c1cb8e06814b)) (q (w 0x53e1ed80930bd2 0x1ecc27181dd1c0d 0x166c3808077070a 0x2b7405285e903ea) (w 0x19e43c886e10e9e 0xfc01682cf134a 0x2dc00585b1002e 0x6961ed80290126))))) (q (q (q (q (w 0x76643d808d10f9 0x69448f808d125d 0xb400b833103b2 0x2fb41db83af0016) (w 0xc1401f82e5062e 0x31920d2c0b70052 0x11e425f861d15ae 0x1ffc40087f1100a)) (q (w 0xb840a7816b034a 0xedc1e480a511fe 0xc141d7831717da 0xb3c17280b70052) (w 0xa600b803f005a 0x1152052c093119d 0xbba05bc0c700ae 0xb3c3778679026a))) (q (q (w 0x17404988cc826b 0x18ec32d865f00f6 0x2b3434e8681062a 0x35c06f80190002) (w 0x49c40f815f01b6 0x1a5c3518791025a 0xcc427986e30cf2 0xb3c172814b134a)) (q (w 0xb40618029007e 0x254a00cc017035a 0xa448b89f718a6 0x5c0308ad8829f) (w 0x14320d2c029122e 0x324446f81a5159e 0x24a4278814f0dc6 0xfc16783fd0032)))) (q (q (q (w 0xb400b80c30052 0x239436e87968033 0x246c41187b31c3e 0x3d20a7c8cf123a) (w 0x8a425a845313a2 0x9041898a450432 0x1ad403d81610286 0x2d3c33386830d36)) (q (w 0x181c23d80fd1546 0x13dc37884950c02 0x37c0cc81ab029e 0x4b406a80db01ae) (w 0x52c2b782ad0252 0x30c014811905ca 0x1a5c36d89850662 0x269437189f70d46))) (q (q (w 0xb4167801904f2 0x29120a7c017007e 0x904189805b172a 0x1a0c34d814300f6) (w 0x4745a7815f02c6 0xb940a580db01be 0x1b6c4c283310186 0xb3c4d286e30d46)) (q (w 0x243c2d8809280f7 0xcc13e8b9500c2 0x3614177899914ba 0x11f400f80fd00f6) (w 0x1254300860708f6 0x52c2b784f70de2 0x2614061802905ca 0x1b8c4fb86970db6)))))) (q (q (q (q (q (w 0xfc01682cf134a 0x27444114033802e 0x361403dc0d501b6 0x18443d8305119e) (w 0xcc48e891b1212 0x1a5c0618029029e 0x6413c89a50dc6 0x5c01f802d059e)) (q (w 0x171c6f180388067 0x1846338305119e 0xa401f802d1212 0x47600b811f04f2) (w 0x8742fe897b01f9 0x23342e380390a46 0x1b6c4c28029060a 0xfc01682cf134a))) (q (q (w 0xddc0f14143802e 0x1da0a7c0170232 0x17a4487863303ea 0x53c46681618126) (w 0x242c486814310f2 0x47c08e84f70996 0x1d3c36d89850052 0x269433c87910dc2)) (q (w 0xb4167801904f2 0x4760198017007e 0x50c466816110f1 0x1b843a780291346) (w 0x19e43c886e30d2e 0xfc01682cf134a 0x208208fc4f7002e 0x47c06a80db13a2)))) (q (q (q (w 0xa4265890b121a 0x5c01f801904f2 0x5a019c11d0066 0x1da03dc03f00f6) (w 0x2aa40fa892709c6 0x21ec23a8553123e 0x1ecc1828df50a4a 0x66c0d488cf1046)) (q (w 0x1ec09181990356 0xcc48e891b1212 0x1d3c34b8791023a 0x269437086e30cf2) (w 0xfc167801904f2 0xb400b80c30052 0x19640fe80388033 0x76c445830511be))) (q (q (w 0x24a4014891712a6 0xe3a019c02d002e 0x115203dc0330a7e 0x2ec08b411d80c2) (w 0x36c0d1811d15be 0x278c5b8411f859e 0x12e208fc693023e 0x3d4411414381aa)) (q (w 0x3be077803281eb 0x3bc019821d0e75 0x2dfc3cf87ec829f 0x49c09680db00ba) (w 0xb520b0c3770332 0x192c1f882990b8a 0xd8429b821d071a 0x15020d2c3050052))))) (q (q (q (q (w 0x69403680db0346 0x317418e8161060a 0x1c9c34c86790ede 0x13bc1d18c530e56) (w 0xcc01f802d0196 0x3bc00b802907fa 0x196c4934161829e 0x3bc0198161043a)) (q (w 0x2df20b0c0330266 0x36c0d180b7023e 0x26f407a40b7859e 0x4cc0ed8923016e) (w 0x3bc0a781610452 0xff4019803f005a 0x6403d80170052 0x1b741cb83ce8067))) (q (q (w 0x28d435e87010f62 0x18cc4bd890f03ea 0x24c18285e910f2 0x5c016890d0ffa) (w 0x219a03dc2790052 0x239458b84b10872 0x35406d88290a4a 0x148c6458038816f)) (q (w 0x13f44728dc51052 0x1a444c28a7310ce 0xfc0ed80b71076 0x75c58e8017005a) (w 0x67c1f88b60816f 0x1e94225846901b6 0xc342ac806d158a 0xe8c26584fd11ca)))) (q (q (q (w 0x29cc67a406d9102 0x75c58e80b700da 0x5c0168029007e 0x1b421687f080db) (w 0x32c03d802908a6 0x1b6182802d002e 0x2cac01c407b923a 0x37142ac852308d2)) (q (w 0x2c74539879709fa 0x1b403d87ff03ae 0xa24405406d84f2 0x367203dc7f70cba) (w 0x2de2a98199157a 0x2db455e830d0f41 0x9dc292851b1036 0x233c13b84cb016e))) (q (q (w 0xfc5398653119a 0x1ec014802d002e 0x1ba05bc06d04f2 0x1eac26583a30b32) (w 0x235446788dd1036 0x1a4c6bb406f919a 0x1ef4265894f0196 0x197448a8951124e)) (q (w 0x1aac1e7806f064e 0xe4166821d072e 0x5c01f802d016e 0x9e4036807b0052) (w 0x9e417c803880df 0x1b403788d30636 0x323200cc0190066 0xc1443e4033946a))))))) (q (q (q (q (q (q (w 0x64485801704c6 0x2e84134406d8052 0x21f449b82c508ea 0x35dc3da82630cba) (w 0x132c4be86e30d2e 0x5c01f891b0196 0x234419380291216 0x6449c802d00da)) (q (w 0x24e432d825c80db 0x6600c806d125a 0x2bc4348803b0cf5 0x1b606f80530256) (w 0x1be43c83c51211 0x1ee0938ab518b9 0x135a05bc0cb123d 0x21dc240866d02f2))) (q (q (w 0x1a7c06981f30312 0x52c36586cf1b8e 0x325c4c084c505ca 0x18744c282ef0412) (w 0x2692069c2cf01c6 0xdba077c0c31ab2 0xc342a988110a3a 0x4ce51a86bc823f)) (q (w 0xb4466830500dd 0x640148017007e 0x1a2c177406f8cba 0xd1c1a5832f130a) (w 0x1b44c4807b0d22 0x25c22b819f085e 0x20543d28885059e 0x28d44a680d280db)))) (q (q (q (w 0xcbc190863500da 0x1a4c34889e318ba 0x2b14077861d085e 0x1b616780e3098a) (w 0x2f44065819f0f65 0x117c1038ac500da 0x1314071856f07f6 0x3d419b85e907e2)) (q (w 0x197403c83d506c2 0x215401c406d8232 0x47443d40978c9e 0x1bc43f840ef923e) (w 0x5ac07784790212 0xb3c2718097072e 0xb42f4803f01c6 0x5c00c806f098a))) (q (q (w 0x76c4a68282812f 0x325c0bb8c6a81eb 0x1ba4349872f01e6 0x2214079c4371a4e) (w 0x52c07780f51102 0x38c30e82cf05ca 0x107c45240ef898a 0x133c268836f0c76)) (q (w 0x112c03683b90742 0x18143058caf094e 0x1e441c985690a06 0x4d438987370ea6) (w 0x75c2d8806103ea 0x5ac48f887b1246 0x2e406580bb018e 0x52c1f8807901de))))) (q (q (q (q (w 0x38c30e811905ca 0x193c32e865b0bd2 0x5c01f8097098a 0xe401680190052) (w 0x3ca036c06f0c9e 0x235446c80cb03fe 0x125c172814b0a76 0x193c32e80e30c3a)) (q (w 0x66c03d4079898a 0x5ac3ff88230662 0x1b41828078812f 0x1bc01f8029005a) (w 0x2472036c0170032 0x234c182887f0506 0x1974037806d1282 0x5c01f802d0cb6))) (q (q (w 0x6424b83550032 0x1be195801880db 0x2d0c25340798ca2 0x1a6439789f70252) (w 0x11e438d87150e3e 0xb3c2d389230196 0xb401f80e30c3a 0x3be00b8019098a)) (q (w 0x11d42fd82730159 0x5c43d8dcf058a 0x1a2a056c04f0052 0x25f41a4834d065e) (w 0x1bb43718c9705de 0x14c0cc80ad1a4e 0x15bc0358129024e 0x187416782e50296)))) (q (q (q (w 0x1314016803f01c6 0x187c07780170032 0x184056405380de 0x5c0b581c30196) (w 0xad41c640ad805a 0x32c436d8299130a 0x247c14b859d16e2 0x46a079c2e50296)) (q (w 0x21ec48f80f3022e 0x4ac32988cf060a 0x31c0b581c3015a 0xb402980cb0176) (w 0x131401f80e30c3a 0xe430f80ef002e 0x125c01481eb00de 0x2d1c06940538032))) (q (q (w 0x21ea056c2cf134a 0x1a2069c8cf060a 0x35746358ce30a26 0x2b406980cb08f2) (w 0x260464b87050692 0x1a444f189c5130a 0xb42b780530d26 0x131401f80e30c3a)) (q (w 0xe430f80ef002e 0x234a029c01900de 0x21fc37683050e0a 0x52c06582831a4e) (w 0x64071861d05ca 0x3bc016803f002e 0x14c48e806f0c3e 0x249a029c03900f2)))))) (q (q (q (q (q (w 0x5c01f802d0506 0x1bc30f80ef0032 0xc141ae406980da 0x1b402980691112) (w 0x14e01c807900de 0x14c034c0931aa5 0xe4037806d0052 0x242425f8d0880a7)) (q (w 0x1c1440d40799042 0x32c6938d090dda 0x187416782e50296 0x2b61b284c501c6) (w 0x1e6c32085c50b01 0x145c2b586ef076e 0x18744118c8b069e 0xa403c861f098a))) (q (q (w 0x1bc01c8053059e 0xfc00b802d0032 0x3424182881481e7 0x3bc05680f30506) (w 0xb3c29f8079098a 0xfc00b80190052 0x1bc01c861f005a 0x55449e407980a6)) (q (w 0x1904224876704f6 0x1a5c3cd806100d6 0xefc1dc887f15ba 0xc1437586ed0dde) (w 0x322c1a785170ad6 0x1314328882705f2 0xb4172814b0ade 0xfc00c861d002e)))) (q (q (q (w 0x1bc01c861f00da 0xa4034807900a6 0xe601c806f00da 0xb40c8806d124d) (w 0x5c03784c5007e 0x14e01c821d0032 0x2372034c21d0071 0x1b8c4be8327060a)) (q (w 0x32c1418d271112 0x14c0348961124e 0x38c30e82e50296 0x1b401f80170032) (w 0x245200bc02d00de 0x1b401c8017043a 0x13411f40178052 0x1eb430883eb06d2))) (q (q (w 0x7b414c8d1d1896 0x278c37982db0702 0x6c419f86e9130a 0x11bc24b82cf0342) (w 0x5ac19b84308033 0x644118c1b1606 0x2424467800b064e 0x17a4049802d002e)) (q (w 0x10c41be807a8033 0x39c06580e3064e 0x66442c4029897e 0x9dc2a785590a06) (w 0x23343fb846f0806 0x12fc23c86f10052 0x38c00c80cb01ce 0xb3c2f480930c3a))))) (q (q (q (q (w 0xb140424019805a 0x92404a800500ea 0x9dc0c1810f03be 0x17743248cb70e5a) (w 0x153c3228403028a 0x2334291846f18ae 0x17a4049830911a2 0xe743d6403985fe)) (q (w 0x181c0c184931c3e 0x16bc0ab863b0492 0xe0428082991896 0x6642718145066e) (w 0x315c2a786490c8a 0xb419382ff002e 0x186c605403f88de 0x148c2958931104a))) (q (q (w 0x13ec00782de80a7 0xfc0398a5b028a 0xfe23784030a9e 0x14c01f8daf1215) (w 0x26144fb86f50f22 0x1b6c37189e30cf2 0x5c01c832712fa 0x6416785e90126)) (q (w 0x317201fc02d0196 0x5ac19b80d51432 0x100c16f86490e5a 0x148c25783cd18c2) (w 0x246c484884f0c36 0xe401f83271242 0x5c16780190016 0xb1463e4019805a)))) (q (q (q (w 0x77c124800500ea 0xb7c0c1810f040a 0xf343968c610c92 0x1629184af18ae) (w 0x5141da800306d1 0x19142a787ad00e6 0x2b8c635403988de 0x359c01c85030a56)) (q (w 0x22dc49284bf003a 0x100c4628327000a 0x20fc45f80cb1176 0x6445988b5115a) (w 0x24c0168309002e 0x12aa00cc2ff0bd2 0x31dc5258621109a 0x30406786e90dda))) (q (q (w 0x3b447681b10812 0x14ac28e87c50fca 0x1f6c01c84790a06 0x100c193855b000a) (w 0x1f6430d87e90fbe 0x9d43eb89cf0fc6 0xbfc00c87e10f9e 0xb41848229002e)) (q (w 0x242a002c5e90126 0x244c665890f1aea 0x245448480171222 0x32541f04019800a) (w 0xa44858523095e 0x644598305119a 0xc2400b87d71212 0x1f7a00cc005005a)))))))) (q (q (q (q (w 0x1f843f187e71aea 0xc141e38a970052 0xb400b8309000a 0xc146f280190016) (w 0x2ddc703401d800a 0x1ec371819913ee 0xe5a01cc0cb12fa 0x344201fce071ab6)) (q (w 0x262451f834b0a2a 0xfc0cc8d9d1812 0x1fdc01c832f0642 0x12fc06584790de2) (w 0x1f4446788d90afa 0xb3c54b8925003a 0xb41848229002e 0x52c00283c7060a))) (q (q (w 0x7600c800b05fe 0x230c45d8d75116d 0x7445e88b5117e 0x1400c83c705fe) (w 0x325423b4005802e 0x2afa00cc523095e 0xf8432283f9087a 0x5a4470401d82ba)) (q (w 0x1400583050c9e 0x14e5a6880a8073 0x102a034c64f0015 0x2c00283050072) (w 0x1b632788c68073 0x1faa037c64f11c1 0x24ea03cc97d0612 0x302c01488330a4a)))) (w 0x186c03c89c1059e 0x1e600b800512be 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(2,140202833420360),(4,119860593524869),(5,1843324),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,231),(12,1148544363917926600),(13,2576143349366128454663085173841945),(14,9408920467961378750620),(17,8782545832198088765692615363829798),(20,3210116310531607797785),(21,515042602433362833698198765704),(22,52),(24,68175560089653),(25,18777536198221186589015966786099773457),(26,140200686051423),(27,32702415028987521927355516847590045967915260461060),(28,131956496212040),(31,9408920465210988560541),(34,631418941572030865646854316182),(35,126457260597391),(36,15100534849),(40,15034196175),(41,1144046257217445916),(44,250090486997141690403250184197),(49,5608368691495641194537),(51,61964864567030738534408327),(52,15100534897),(53,84628017435285879810891796),(54,1144014369299767350),(55,1144019866857906240),(57,121509995159750),(59,63145550647121569770728624058783793181),(60,306291185887266331246356848511205708832793),(61,217895582830901704302031716372),(65,15100420161),(67,1013424279126270109),(69,1085481873298784455),(70,26297272838395678129823769),(71,72845455265533977341075596),(73,12952928328),(75,3205006992451399833876177646460950),(76,1144046255204180033),(77,123709957972128),(78,936861435925176453),(79,232759326963799318556794232857),(82,61578288889920),(83,13134536697924534214661),(84,132504104075336),(87,1072164276793168497290850508841),(88,4340913555048945251133479736115225),(89,126033542186047456325828627),(90,1393940871747597633542218670862463755765407769),(91,54979138363413),(94,9408924965513020899462),(95,124824616379946375282081811),(98,38219868970688424804708458194023997590),(100,72845455256526777952116878),(104,20771337599837721755763337266649415684),(105,5637668904),(115,8322211925),(117,846786653429897554816993058823),(124,26599578003701240913141779),(126,37783433354946639397535773),(128,68009752126687048956575768),(129,12544240881519320178708),(131,14362091585),(136,139646366023745),(137,309515538334565630801816657949),(138,309514329408655926586499080214),(143,77077876451018863648415889),(146,17281748995341499459303909360840900616),(153,89766727071536027625922580),(155,20771378191898561579017341289728516116),(156,31133566345106709893292054),(161,122060220710935),(162,8892344074953956073641),(163,12952698904),(165,1491011),(166,27808503967428858670661652),(168,70622499146272975151635090492348579887),(169,140202431144086),(170,89464237222577361335427080),(171,15906611372),(174,1148549861811667163),(178,72844901894732561506803766),(179,8486060750500314554393),(180,139654083878977),(182,2089306092920309132497576909807638),(183,123709756670112),(189,2535581006341135292618279110483997),(190,1085491218744901768),(191,1032478869355378394698168442901),(192,1148541614803312848),(194,30528623955072463600427028),(195,2089306092920309132505823247015956),(197,117661167444052),(200,309514329519489540355665600537),(202,900812291229392936),(203,549700692145365843807275499662),(206,2576128491667288976621953020477446),(211,6235476935654773530676),(216,11437373174605322559519),(218,8892344074405139898569),(222,77077507502626044510847176),(224,85770296369245),(228,123703581483048),(231,93696104744499372399837215),(233,386263890838918167029124112406),(236,529889114281380988619269144601),(237,3726625148993387438105),(240,1148541614803312800),(242,9408924968811555397777),(243,11400619292548458135574),(244,11544076420),(248,144296839413380026924446053385247345811476),(251,1148550411231813792),(257,12281610264),(266,117660696887320),(267,68623504908040331697814292930874253321),(269,2535581005433961254012946357854237),(271,2109588500407897883215809248133128),(272,4169428086949006450729),(273,141574248110178724484604095163747841376273),(274,1035923583082487942),(275,1035927981531652230),(277,2109620689267213718252972620939284),(279,102763306790158905553362969),(280,6896281736338437305702642129993734),(282,210469454010727376716709494813),(284,8892344063958436806792),(285,923348437684265105),(289,1806001728584532012),(292,864796144030818462),(293,140202833535135),(296,126033652970117782307250201),(297,84628017489334572226387988),(298,102266259734690),(301,886396201694690895436865437737),(303,3407831088488654421404240830595097),(304,6247705145133938837241673724141572),(305,963817604156563481),(306,89767428043307229095829545),(309,84931392655893696445202454),(310,6383316631413488566420),(311,31133566376633007601950745),(312,232759326963799324054486687775),(315,8302030241949530955840),(316,1015904),(319,7584088129),(320,487305287043602413890328299680920874065986),(321,2150173128771892709854917366718489),(322,886454532439467932373360123908),(323,126941269622481847775969294),(326,170158797516480854247553116847219757457439),(327,10268672064),(329,927846537203146886),(336,89464348029149190027550728),(337,1785067466335441070212333336469524),(338,119688268305299409180672066),(339,68176231243805),(341,140202430939295),(342,309511608144956658305802051592),(344,131953609941046),(348,140203907211423),(350,6711681089),(351,1008911878036791392),(352,864774699728248856),(355,131956429291632),(357,69521167628600769326006420),(364,548888),(368,963857185367072791),(371,8376907544552654404374835960995895),(372,16107380833),(373,1080981566702493782),(376,117653516058678),(377,5756068766866458976280),(378,26297272838392927807021076),(380,123158188253309),(385,93997782959226897801060393),(390,1013430876196020369),(391,12281446424),(392,108202919607636519910301769),(396,292180448775620523464566497305),(399,106111395930184),(401,9408924968810615922841),(404,69825498636373),(406,51177427936563469212387985891740778502),(409,171523084265777589059811838985334428180521),(410,1148541613527785617),(413,14610298723676822274079),(414,864776898751635484),(418,31133566480215799031472148),(425,596756620472220387226360012960),(426,1753212),(427,140202162659535),(428,869299739899117598),(429,103367843513966311968006217),(430,131954281275517),(431,3416421),(433,860288145685758111),(435,77077212197062438848536726),(436,1148544363179597958),(437,1144031961485811798),(440,7379562404179454894121),(441,255042247670936173401589596180),(442,1080969474960498728),(445,131954348261430),(447,8523612225),(449,123158255108120),(450,63140865368410444705311086503610523673),(452,109963444289600),(453,3894638629537421724547573577097236),(458,10921269704093625294884),(459,1080987620459790493),(460,887298196832829572),(461,896305396087570564),(467,255046176163273525740431646761),(470,11953868503918762827785),(472,139654083772513),(473,13423386756),(474,13691822212),(480,108203030288100962368938063),(482,495202312986999510088120868889),(483,1148549861476065481),(487,8855450586257451884689),(488,475419754582204794310886629396),(489,72845344589573134576918664),(491,1035941177416278150),(492,1035945575865442438),(494,124824837894019089818902550),(496,1148549861811667150),(497,1080932637562642525),(503,3800421132487614603289),(507,15053020595190753755202),(510,109957673066521),(511,80273342496881),(513,140203907621071),(514,292183169190855145391458082841),(515,119860593524899),(518,554628270981863138216743608340),(519,314465183129840303072923033622),(520,2109620689267213655194331299217428),(521,11474271144359921614856),(522,4888630234908429443690686047658144),(523,886468435123296014099766976591),(526,132507124736176),(530,13134545706772720951337),(532,131953677172760),(534,60452046747717564251734041),(535,693306874489548260895185092628),(536,26296424243129542303227924),(538,16107626593),(541,8321826840),(543,139653009899585),(545,83570467807256),(546,5679569912795326975002725555888153),(547,17046577249),(548,14499438108649850052614),(557,1085487370454220933),(563,10779756630519066279875238405321336348071161905156),(566,7583989825),(571,1035949974515990728),(575,255041944922882352690147565590),(577,89464348038143194538647559),(584,109958746873928),(591,7895909108658213396501),(593,16106815553),(594,123158188138592),(596,232759326963731751916120752148),(603,999917328065093785),(622,60452120836452627115221022),(629,15033426004),(639,131951194325124),(652,1144014369299374134),(672,227807566732794247322431307796),(691,139654084493384),(693,38386641791573103357632543),(719,1080990367828746281),(722,35667259745789626152296489),(724,1878101108091347026),(725,2190757759251544668352068463411268),(726,695755551375809803273168797718),(729,107598567378292548068548676),(733,13429788193594314162220),(735,8302034750495014518941),(736,1080969473349263401),(737,15906472108),(740,419244659253953566905695262797196106547206),(745,693273021577825671729526317081),(748,37782178881774034973245469),(752,72543445085964418597429298),(753,131957436235919),(755,1144045712428351662),(759,11363649245956354228265),(772,37782916756040584928862237),(776,130306088181958),(787,31133566511758590756855849),(789,17046446145),(792,15089733919008555704326),(799,8892344067806862033072),(817,217903744076384856869003640854),(820,1787965337157812228),(821,62870636653085369849487502),(823,1823994134176776196),(824,1842008532686258180),(827,963862685005815845),(828,3547445),(836,1751958533056086060),(843,3514649),(844,3547417),(849,3514653),(850,1144046259633365056),(851,108203214782563847118823462),(852,93996011761017758568054792),(855,7870337527507329603326250598998020),(856,123709488029855),(859,262470492295739760873408970758),(860,84628054382809525103280133),(863,139654084427873),(864,113260906021007),(866,3547433),(868,1085480223628624008),(869,1783483730447679532),(871,1819512527466643500),(873,9408924968811890991249),(879,7084252354570109820981),(882,115154169283443240294711316),(883,1013430876397346969),(887,3547447),(888,37782178872765186451062813),(891,841892317396766186440894095380),(896,89464680084040120937947153),(897,83571205906453),(903,3481929),(904,1008916274136948761),(907,257522057164172478927826354196),(908,14610298737421724516418),(910,262470492037476332793191841836),(913,139654084427901),(914,309521886043736398337828888605),(916,103064911087296948547690516),(918,140202833797270),(920,1080943079768596521),(922,8892344075504718160017),(924,102762421323925919114084429),(926,103366958002694580072947734),(927,80273342496868),(929,900800198816596040),(930,80273342496852),(931,864771401797632064),(935,3481957),(938,1144040757578834022),(940,3449191),(941,3481959),(942,1143997876625350680),(944,140202632208543),(949,80273342496892),(950,1144046256949010456),(952,1143994578694602878),(953,15237560108916392214578),(955,963850593599782998),(956,819735405523927094),(957,1035908187637710950),(958,684627416702812184),(959,1008886589873487968),(961,657604719426961424),(964,126034354072493372836585513),(965,127007083225174),(977,85766269542453),(982,8818579612809165349060),(983,51177427936563469212387987540404125700),(1001,31133086873891925379137543),(1002,51177427936563469212387987541813526534),(1021,99135754568056224505602065),(1032,123709823770784),(1033,711649014467035166),(1038,59489605696771159777096836939048624165),(1050,1035946125218201747),(1056,231997674965759239698600977497331906474287371810553860),(1060,900803498021822473),(1061,484579372508127609298420768501293839138852),(1064,14905446628856175190060),(1068,292182262238226981049451331604),(1070,255043456596755788029891911700),(1074,89464311009554755215458329),(1091,107599010140683813456879657),(1111,711652310518341665),(1112,1032473428561973812063675949092),(1120,2150098843603716468584700197396484),(1125,1085491220154384591),(1133,1387177408666705956),(1141,15089819494550180372486),(1142,26296534923593984560586772),(1144,2190757759251544510709586683265044),(1147,8855450585157538005193),(1148,8892344075503711551645),(1149,131956428759136),(1151,140202833617055),(1153,31133566403653505653219348),(1170,126456051982423),(1177,7181353014),(1185,14429773959),(1191,126034243319974085320417305),(1203,107598235323386772274356229),(1205,2150190453584401461496005454520324),(1209,255046177048825345263880806473),(1211,257518126937652015980712460305),(1212,257522661737839316826474324009),(1213,1080973870121197640),(1214,11363577188362450542617),(1215,140202162643142),(1216,3383639),(1217,2810185),(1218,3383607),(1219,2547993),(1220,2393542229418190921537392270819348),(1221,2393542236369772647757286555721750),(1223,544759509646406076895413289100),(1226,12617996333166656643094),(1228,11437512784544503603222),(1230,12544200349122673844244),(1232,215427259202862901175739891743),(1234,11363757328498918924313),(1235,11363568183911840456729),(1236,1144045712428294318),(1237,10268180520),(1239,108203214782563847118823494),(1240,31133566511758590756855830),(1245,140202632290463),(1246,140202162528415),(1247,103669742931986839857840166),(1248,2548021),(1249,255042247670882120309248696342),(1250,3416405),(1255,4295295000),(1256,123709487833238),(1257,10268082216),(1258,1148536115969646727),(1261,1085491220020011168),(1262,9408852893621573304462),(1264,140202162249881),(1265,3416373),(1266,217895582757101217208311398420),(1267,2793781),(1271,2924885),(1272,2109620692289638961272484285153300),(1273,83569393803288),(1275,3514709),(1276,2109625641027444592700024500305942),(1278,549703410014553401917477978136),(1280,3383655),(1281,2941285),(1283,126033763704625420093005844),(1285,1148541613997547673),(1287,1085491220019675281),(1290,132507124760773),(1291,1013424278723928224),(1296,110514072592393),(1297,109959485071449),(1299,10268344374),(1300,5637586968),(1301,900819987542515766),(1302,900803494868099096),(1303,232759326963785807757710770198),(1304,257509664014224383754369138696),(1306,126034501659974902867107860),(1307,107598235323386772274618404),(1308,122060220391571),(1309,1387141674270367780),(1310,309511609325692414004512071709),(1311,227807566732857297717214494740),(1312,1148550411030225055),(1314,11437512784544503603238),(1315,11437553318590417379366),(1316,1040455223679312073),(1317,3514711),(1318,103366958029716727928602697),(1319,89464348029142593159110694),(1326,900825484295184448),(1328,1080963974516547638),(1331,125732122559049518329397256),(1332,232759024658444847513057091609),(1333,132507124760780),(1334,2393579375478051402244477753171975),(1336,3514697),(1339,120410952949910),(1340,38386973855493776128655380),(1342,102762421323925919114084425),(1344,123709756727494),(1346,1144024264971296837),(1347,13134644792563942072388),(1348,15348087403687419478024),(1349,139650929770550),(1350,12544200349672429477908),(1353,1144000075648213020),(1356,1085491218744737901),(1357,8301759996277893087253),(1358,900819986737045558),(1359,11437553330685045162015),(1360,11363577185613537116185),(1363,114362699776135),(1365,1144019866857775168),(1366,1148538865956675741),(1368,14899929111),(1369,10330793722806957973524),(1374,314463369482712331315556114457),(1376,71333560125763489279221905),(1378,756683907134595081),(1379,107602884456835000595554345),(1380,1085491219885858916),(1382,1751936540138848260),(1383,109959484973125),(1390,3481897),(1392,13208332683068834390054),(1393,819741999438700567),(1395,93696104915636158239940630),(1401,7379409246058533036055),(1407,567607605159135185196445648264706773909510),(1411,314470321470415540720478142508),(1413,123709017546845),(1414,1013431976647172249),(1415,31133234447846165530722324),(1420,1085491219684516000),(1422,1013430327111319709),(1425,139654083878996),(1427,84628054391829918900232200),(1433,8855401035659521876039),(1436,3984960646211910934569),(1438,886400735498763035596462563366),(1443,11363757328498919055401),(1447,14647012062339038109700),(1448,17114579007),(1450,9408839372378203242655),(1454,7121262956098378498064),(1455,107598198429891477224464425),(1457,12544222869320035377220),(1461,140202162643145),(1464,11363649245956488470569),(1469,14905446628855839596585),(1474,9371603588666186768449),(1475,140195182403647),(1477,812120101642945080629511397444),(1480,3456759802610970293228846808983953707041439748),(1484,140202162503839),(1485,1004420922860339230),(1490,812120101089506725772310945817),(1491,1035883992945336357),(1493,100062068449334),(1497,968378385771577503),(1498,13134563722822712729673),(1499,93696104699460626340372505),(1500,8043748802220925706402),(1501,83569394032664),(1503,67963718123630520544414784668303507460),(1510,2941239),(1511,1148539962314211487),(1513,1004420922860011550),(1516,11474018942780788867080),(1518,51177306242105847302383458256748167174),(1520,108202698242201285109932073),(1523,112713431916677),(1527,114362901143750),(1528,131948912320577),(1529,16106922049),(1531,16107700321),(1533,77077913403047209287803025),(1534,59489605733910268203474826212166672452),(1535,53198639737299335484866695),(1536,114362698752009),(1538,102763306749625409193877529),(1539,107599010100150317097787465),(1541,93696104744499372198453273),(1543,139654084689985),(1544,14647097636781151133702),(1545,1008926177124515936),(1549,9408924968810615922845),(1551,1013423729102028959),(1552,557139212270719285252192338054),(1553,139649251942440),(1555,1144006672718372904),(1556,1035950524204638342),(1558,14020088505352483135548),(1559,15827720793143261036564),(1561,123709487833241),(1562,123156577640488),(1563,105564391350312),(1565,92366560829480),(1573,1085497267669508272),(1575,2509116964387246057968554002279828824713773076),(1576,102762421323925919114010644),(1577,102762421346446116274118676),(1578,6715317451105015078933),(1579,1085491220154228896),(1581,122060220588179),(1582,1387141674270367764),(1584,1085491220154384585),(1586,11363649242107862130708),(1587,900812290423848985),(1588,85765463941141),(1590,103366958029716727928135687),(1594,1148550411231813822),(1595,126035018231857714196570165),(1596,11363577188362316300317),(1597,1148548761964232863),(1600,2924853),(1602,2393542236974973494869998593818644),(1604,302093036513242585241462652948),(1605,11437553313092724842521),(1611,11437373172956055117849),(1612,103367843446410118131081241),(1614,1035942826683719814),(1615,84628054328779523714367505),(1617,11437445230550093045801),(1622,93091900179186579986096153),(1626,93696437024583479422476329),(1628,84628054391816724358004743),(1629,108202919607636518030991401),(1632,32702415028987521927355516847590023453765615820804),(1633,26297272815874931079487513),(1634,869283245211238428),(1636,93091014645392451370721300),(1637,140202833797303),(1640,262470492369558262365773406226),(1642,11363487112520941248532),(1643,8892344074403931463833),(1644,7084198282787278888969),(1645,314467903544966805623409025044),(1647,140202632290487),(1648,812120101089538250969568321543),(1658,981897982156013608),(1659,9408924967159402348703),(1660,13134568225872583925796),(1663,1008889885857849365),(1665,13134550211474074664996),(1666,631421964071222995437049077910),(1667,85772108210197),(1671,38386641791581349694840863),(1673,72844643581776435227148424),(1674,1013398437381013534),(1676,1013398437112578076),(1679,11363649248705133297709),(1683,71282244860768930182929207435332861972),(1685,125732122559045669837373448),(1687,84628386437713650757304337),(1688,1008889885388103765),(1698,1387141674538803220),(1701,1085497266327330992),(1703,1143997876624957464),(1718,54502404685479578232721733377042448425),(1720,557139516272737322872904818708),(1723,84628054328779523714351121),(1724,484602138154273502610773683440693411127332),(1725,93393320049403090404974596),(1727,3991994021428548795083833469492981830307168260),(1730,84628054292730935486103572),(1732,11363433067675876753413),(1733,89766579484054497595400233),(1734,900805693085909013),(1735,8486204891529061244949),(1736,702616523155873813),(1741,1013420430231478408),(1742,8301899612812734611484),(1743,89464347903048400192700433),(1744,93696104744499372399779865),(1745,139646432968728),(1749,711652309847171095),(1753,1607818055877165076),(1754,693273021577906743120492748825),(1755,108202661339699891323461673),(1757,103366958002694579468787734),(1758,1148541613997940896),(1759,13135149190224514719780),(1762,1013431976714576029),(1765,11474257652804707852313),(1766,896320791733518471),(1768,123709488226505),(1769,107598382910852910686052425),(1771,1013428127551529120),(1775,72845197002109745213046920),(1776,8191322731717166416004),(1779,7584096340),(1781,6510248001),(1782,15033073729),(1783,93393356942914879471820836),(1785,255046176679795871702692831273),(1786,1013428127618572447),(1789,84628386424209449347653654),(1791,123709756727431),(1796,68010231719514967267852372),(1798,1143983581094977621),(1799,2109588490735310581555671108599816),(1800,767558491469035524589986586649),(1804,11363757328497979400217),(1808,140202632470711),(1809,1085480223628460205),(1813,1148541612789588079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11bc1fc844117dd 0x101c5dc8352810b 0x15640b7814500e6 0x312a04ac08508de) (w 0x26a414582450b86 0x2b62378bef14d6 0x231c3f580791255 0xbfc18483270ca6)) (q (w 0x1e601680050016 0x367406586a91915 0x22b447087d1119e 0x14940ef815900f2) (w 0x344c3d6823b009e 0x93c62581e90846 0xa2c1488245049a 0xb417f83091352))) (q (q (w 0x2b404e80950332 0x5c00285e90126 0x5f203cc03908de 0x11bc2fc8a15047a) (w 0xa2c03c863e812b 0x5c04280950bce 0x1e6002803908de 0x1e448c80491199)) (q (w 0x1401c85e90126 0xb401488cc8073 0x242417f83051166 0x2464034891480f3) (w 0x11740454069800a 0x1a4257847707f2 0xe400b80791216 0x155c0e8850080d3)))) (q (q (q (w 0x1e620083f90a9e 0x1a603483090fad 0x2384042c1690015 0x514056408b860a) (w 0x5c045809598c2 0x22e00280690072 0x2a04ac0170129 0x254182809d86ba)) (q (w 0x22c0348039000a 0x12ec277848c800b 0x15ac40a403988f2 0x2c3428e851f111a) (w 0x22e32989aa80d3 0x1174444865d1355 0x14ac505809b19ea 0x1a40e8853f04f2))) (q (q (w 0x5c44183bd097a 0x20544d089aa80d3 0x5c44183bd00d2 0x22c4464069859e) (w 0x1a629f827900d2 0x1a4045c30110e1 0xb3c0454069805a 0x1a43f8802d0de2)) (q (w 0x12f429f827908f2 0x374125881480d3 0x14fc13c84f7161e 0x22e06580171106) (w 0x35406e80451029 0x7545074045802e 0x1cdc2718699085e 0x1fc402284a7161e))))) (q (q (q (q (w 0xf6c23c86190116 0x12f400b8883077a 0x13f418640458196 0x148c18f888c8117) (w 0x21e444584630aae 0x5746134095870e 0x146c524846f1112 0x222c04a8cf502de)) (q (w 0x25643c83871bae 0x21c2077c0170031 0x1f2c05a80f385fa 0x3bc43f84c71356) (w 0xb443d8881102a 0xddc4428875137a 0x2a41ed80171106 0x1aba07ac88b0bd2))) (q (q (w 0x6541d286e30d12 0x198c1b98d270426 0xc40658321065e 0x21d443d81d908f2) (w 0xb3c30d83db110a 0xc643e83bd01c6 0x2a426280171106 0x3cc016887d0bd2)) (q (w 0x1414603828081e7 0x25cc500874f0a0e 0xe427787210e4e 0x156c2c7819510fe) (w 0x222c43d888100d2 0x21d443e80f30f96 0x2a41ed80171106 0xe607a863d0bd2)))) (q (q (q (w 0x12546e986391115 0x163c4e2835f129e 0x30d444640f38196 0x2b141f440f58072) (w 0x20546fa844b08ea 0x3cc374870b1916 0xc4440858f0746 0x2a400b88830996)) (q (w 0x3d401c888d0bd2 0xbf44388377139e 0x57201cc87b005a 0xc2054c0170a3a) (w 0x21c4633802d01de 0x220c1bb82fd139e 0x97a079c879002e 0x22042d880b1007e))) (q (q (w 0x11e401c888901e6 0x1922058c87b10fa 0xb40588523012a 0x3cc1ed82fd139e) (w 0x2224611888b06ee 0x30ec44440958072 0xe604a887f0072 0x25633786b304c1)) (q (w 0x2c61d581fb0e2d 0x19ac05180411939 0x33d2020c04700fe 0x2c6405e85230136) (w 0x21e4034887d01fe 0x1ca023c12f10f6 0x11c4ed846f0472 0x28fa023c12f0262)))))) (q (q (q (q (q (w 0x18640d088591616 0x205406e84bf08f2 0x32c665824b10fa 0x11bc43d802d0616) (w 0xe443980171106 0x11418540a38f96 0xe4077887d005a 0x21fc05188790f96)) (q (w 0x194c32f887b111a 0x2f601c837510e6 0x222a079c5211195 0xc443840bd817a) (w 0x220c43d802d008a 0x28c43c84c5002e 0xdd44398653111a 0x1f2c43e80391116))) (q (q (w 0x1cc1a98c568063 0x3343f88cd703a2 0x11bc191881511da 0xc9c43d806910f2) (w 0xc418089d310e2 0x194c4468375002e 0xe4439887d1116 0x148c02384b28063)) (q (w 0x21cc3298375111a 0x222c01880bd0072 0x21fc01c8c368063 0x14dc5e740318062) (w 0x100429681bc8073 0x11e07689c2808b 0xa4a034c0171241 0xb3c63c40a3831a)))) (q (q (q (w 0xd1c1a586ce817b 0x4337868f01e2 0x3c60f782e28003 0xb3c1778cb51181) (w 0x123c305857681eb 0x24c443892e8213 0x1d3c56e893910ca 0xc1443e802d0dc2)) (q (w 0xddc17880171262 0x43e182802d0cee 0x362208bc41305dd 0x2a8448d411b818e) (w 0x43c1bb82f1005a 0x43e01683050cee 0x7bc522834901e9 0xbf43e740f583e6))) (q (q (w 0x5c3f0802d1672 0x1f7c1ed80050f96 0x47432e87d0823b 0x2c3ef87e70b62) (w 0x49e6408e18823b 0x4c663483d10679 0x20bc49380dd0299 0x116447b4135926e)) (q (w 0x7600b801c828b 0x4c663481310269 0x31a419e81ab0715 0x20bc0d088dc826b) (w 0x29a44934135826a 0x11b20a6c937105e 0x1e8c0a6833d09ee 0x23741c587f6829b))))) (q (q (q (q (w 0x4d4098814d18d2 0x74281852b0a46 0x2c1ed8005005a 0x7d4019401d823a) (w 0x16342d8802d0196 0x237446788d50f56 0x1400b887311ae 0x16c518403387b6)) (q (w 0x256c3de81f50b22 0xc9c2e0865d12a2 0xb425183750196 0x7401f81d50066) (w 0x4741ed8017000a 0x11e4602401d8016 0x29240ae4033897e 0x148c2ab8c57028a))) (q (q (w 0x4c629b84b6823b 0x4d628e84fb0e69 0x23e20a6c09311b9 0x4e4016414f8386) (w 0x51c00b892101b6 0x51e182887b123e 0x208c4958bd31375 0x278c4e286f682bb)) (q (w 0x5cc0ba82ec82c3 0x83407482ee82d7 0x1e44616848e81d3 0x5ce371867913ee) (w 0x212a087c10f0429 0x5c498417591b6 0x43e08788d082ef 0x5e62c9855b02f5)))) (q (q (q (w 0x5ee48d892f1272 0x24e2089c3a30225 0xc0445b4183864e 0x8cc00f84248313) (w 0x1b846bd8add0e9e 0x1644107818316e2 0x24c443e86770312 0xb4184892f002e)) (q (w 0x7c10a88d0803f 0x197c496401f8232 0x6263a78d028307 0xa120c6c65b1259) (w 0xb3c6328425004a 0x291419c825a804b 0x16e436d89851402 0x186c1078b3916e2))) (q (q (w 0x6961758938832b 0x17e20d4ca210259 0x22da0dec5570142 0x1ea0eccae305c2) (w 0x12c6e641dd81c6 0xcc406181dc8097 0x82c19641e3835a 0x7ae0658d7683d3)) (q (w 0xf5a0f7c2591475 0xf7a0feca811bfe 0x39a0ffc39f08a2 0x10040fe42058ca6) (w 0x2ee44bf41fd802e 0x82631c8494840f 0x1f62105c0f51541 0x2532106cc691a0e))))))) (q (q (q (q (q (q (w 0x12a210ac913176a 0x624393421981c6 0x62662983a30b1e 0x203210ec58f1ba5) (w 0x27920e0c1c1054e 0xec1f242398196 0x8ee5e68be08077 0x167426383a30445)) (q (w 0x221c0fa8db28447 0x9162d88b388483 0xa12111c1f50445 0x9943a480cf1402) (w 0x20d2127cb5f19b6 0x252a07bc01701ee 0xe9c4024259802e 0x186c0bb425b8fea))) (q (q (w 0x209c0d087dc82ef 0x6dc3db425d915e 0x6e43ee425f8f3a 0x163c45d41b98366) (w 0x153c29185e684c3 0xed41fc8421142a 0xe6424b878b049a 0x9961d984ff08de)) (q (w 0x156416480a107e5 0x24c00285fb07b2 0x11bc1fc84210846 0x5c1d983b507b6) (w 0x91c1ff84ff04ca 0x1daa002c399049a 0x210c002877f0cbe 0xe641ff83db0126)))) (q (q (q (w 0x18740bb40058766 0x10e02180a28143 0x28b2051c46f0289 0xcc073414587fa) (w 0x5de0dc825e8067 0x19a0dcc58d0781 0x8bc0734067837e 0x93632780e6845f)) (q (w 0x7fa12fc01707c1 0x13140b641ff898e 0x99625e837282db 0x5920c8c4bf0321) (w 0x75408f416585fa 0x2c606780b0823f 0x29b20f5c4cb03d5 0x11d40de42698c36))) (q (q (w 0x5463098150837b 0x2139c28d01cd 0xc24018400185b2 0x874316817e84eb) (w 0x69c2ad86191362 0x1d6c387881d0062 0x9941ed82150e66 0x1cf4397835f1a06)) (q (w 0x39c2c78479097a 0xaec018417f8746 0x8061008030834f 0xc210ac2ff0061) (w 0xb14018427b860a 0x8f611e803084fb 0xc2142c2b30061 0x194018407580ea))))) (q (q (q (q (w 0x1c6038803080cb 0x892018c23f0061 0x8a418542258452 0x2b845018a368453) (w 0x7fc140423f8ab6 0xc9c0ca873e83ff 0x1dac180802d0ef2 0xc1c3a380170ef6)) (q (w 0x2c46bd419584ea 0x1dfc6658b848503 0xffc04987470cbe 0x76c1a287790ed6) (w 0x1cfc0ca877d0196 0xa2400b877a8513 0x874104894e8513 0xd7c4e280cb0746))) (q (q (w 0x197c13d87468413 0x16fc00a428d8ed6 0x378411c8d850332 0x2744292869701aa) (w 0xc6465688130dc6 0x1de4193861b059e 0x1dfc13d82150e8e 0x1df4065876b051a)) (q (w 0x5c3bd8289032a 0x91c0ab8180802b 0x194c1cd8c4b0ee2 0x5f43a383ed047a) (w 0x1dfc3a1809308de 0xa2400a84c90996 0x1dac00284ff07fe 0x563a281950efa)))) (q (q (q (w 0x1e0c3a183350ee1 0x204c0d983bd0682 0xc640ee808d0862 0x1dec30c84bf0196) (w 0xc9c00a8777002e 0x1df43a2865f0efe 0x34aa0abc76b032a 0x1de211ec721042e)) (q (w 0x9ec3a38157042a 0xfb461481bc82af 0x1e0c23783f50f5a 0x1d1c32f89770efe) (w 0x7d42c887430126 0x55c3bd873f03b6 0x1d1406584bf002e 0x1dac1ff80150eee))) (q (q (w 0x6543be800509fe 0x24c46c4005805a 0x65604988de82af 0x123c307860b11e1) (w 0x235a0dec1f50e52 0x91e00b87e1060e 0x9560d3828504a9 0x1af402a803b0465)) (q (w 0xc9c62e403b8e16 0x3c004800480ab 0x2bcc3eb40098026 0x6c1a0826e801f) (w 0x2b743ad80248027 0x1ba437589e306be 0xa2618088b884df 0xb2146c9e1104d)))))) (q (q (q (q (q (w 0xa242c8833f12f2 0x5c49f893d123a 0x9d4146830711a6 0x209c19b8b988513) (w 0x1b6c4c28da11332 0x22e430d891d195a 0x9ec10a802d11a6 0x1f7400b893f128e)) (q (w 0x24f2146c0d50512 0x1f7400b893f0272 0xa3406a8289005a 0x12b4296845a851b) (w 0x251c32e89450c92 0x1417e88d305ee 0xa3445c8105021a 0x2ce42d88278820b))) (q (q (w 0xbf401688b9127a 0x5c49f809304f6 0xa36252810d87b6 0x16bc1fa83950bf5) (w 0x1d3c5638cf9073a 0xb8c23286e115ba 0x16440fa80cb1826 0x24f448e8b6b064e)) (q (w 0x24fc1468945128e 0x4344698153002e 0xb414487dd020a 0x304c29984b0851b) (w 0x54e0a988571772 0x209c36d89851b41 0x12cc48e8537195a 0xb445c89470c36)))) (q (q (q (w 0x434469828d042a 0x1f7400b893f020a 0xa243ee87110512 0x24b4698891c820b) (w 0xa045b84105820a 0x247445c8591059e 0xb4193830104ea 0x234c00b893f0ab6)) (q (w 0x2f82082c105060e 0x261450082ef0936 0x24f2086c20f0c32 0x1b6a082c279020a) (w 0x156c1678b71021a 0x103445c410d8b22 0xa264a182268503 0x4144a485e911f5))) (q (q (w 0x247446984cb0126 0x8ee11d8ca2851b 0xa36469828d0705 0x4161468105087d) (w 0xa360fa8db316bd 0x63e1b1818f0191 0xb6c2ad858f1bdd 0xb419382cf127a)) (q (w 0x259c48e429383da 0x2dc40118d7b0ea6 0x156c1078941064e 0x251c00b893f0b22) (w 0xc0401688b9127a 0x8e13a830711a6 0xde43af86c5149d 0x83c6f98db7074e))))) (q (q (q (q (w 0x34214bc3bd0b2e 0x2804538829d97fa 0x8444df80ea854f 0xace1de85970c32) (w 0x2ffa15ac3211a89 0x25ac6bf406580ca 0x139c3168c8905a6 0x27dc67c848f0b72)) (q (w 0x1b843718a010e9e 0xb8c1d483ab0db6 0x156c2c881f513e2 0xade07384790c32) (w 0x3841e1826b1971 0x7cc518426b8c32 0x80401841f380ae 0x261c0b884448403))) (q (q (w 0x179a0b8c831176e 0xa166a585f5050a 0x24a203cc45d00f1 0x76c4a8406380c6) (w 0xb0e29588228577 0x2205ec3310179 0x109c00442c59632 0xb266eb816f0ab2)) (q (w 0x1d82166c0231259 0x13f400442d58a6e 0x74404d800885bf 0x1e6291804500f2) (w 0x26e63a82ab0011 0x12155c0910011 0x1e0088007001a 0x3619b8e2b05cd)))) (q (q (q (w 0x22008c3a90b65 0x1c27e84fb040e 0x1fa2103c52318c2 0x37ea170c8310346) (w 0x388c00442e781b6 0xb3616687dc85d7 0x22176c65f1171 0x2ac457342ef88d2)) (q (w 0xbde60887ae85e3 0x1dca17fc2bb1229 0xcea16bc2d708fa 0x2d1a17bc34305ee) (w 0xc745604305859e 0xc2e27d82de8613 0x1f74186c4430fcd 0xc5619386de8627))) (q (q (w 0x6fc1e982ab0155 0x2ac23080088157 0x2552055c27d07a6 0xaae48c895f16be) (w 0x2440648535032d 0x1c0df810b08c2 0x3260fa88b08123 0x1ea402781bf0155)) (q (w 0x16aa055cd77025a 0x1c642dd844d0776 0x156c02c8b4f0ec6 0x25944808953159e) (w 0x262a0cbc2cf122e 0x254c2c7819716a2 0x186c0db89170bd2 0x24a4511801712ba)))))))) (q (q (q (q (q (q (q (w 0x20c45cd803904ae 0x8545d5861b0632 0x288c4b8801712ba 0x1c49484ed09ca) (w 0xbaa0cbc6590876 0x20c401c8aad034e 0x2eac5b5861b0632 0x5c4ae8971042a)) (q (w 0x65c49484c90382 0x10ec32c800709c6 0x10920cbcbf30cbe 0xe7412bc1f51b66) (w 0xc5e32f895c85d7 0x183c115431b802e 0x8ae2c881f51206 0x16bc0278a351511))) (q (q (w 0x8ac1ce842b07ea 0x2dac29680090102 0x25c43df84731c42 0x19644bb8917118a) (w 0x18c1a281b70992 0x7d42c887030fd2 0x20c218ec4e312a6 0x83c30d8303039e)) (q (w 0x25c41808bab13c2 0x70418e89530cb2 0x197c18d8bf31bd6 0x6d40fe4197832e) (w 0x11a40c08110836b 0x247407981b50012 0xc760da82ee8383 0x97a18fc0f30dce)))) (q (q (q (w 0x97e291854f06ae 0x70448e86531256 0x65c27181c184f2 0xcb60ed893c8657) (w 0x2eca18cc61b0631 0x8940028c5b031e 0x2045f38067011e 0x11cc04881bf0012)) (q (w 0x5c0858a77000e 0x19e55983f4800b 0x14239869704ba 0xe7448687b70dc6) (w 0xa344bb82e31172 0x7d42c8834504ae 0x41413c8327127a 0x1f7467f8017127e))) (q (q (w 0x13c0a18128800b 0x243402082930062 0x1f7400b893f020a 0x33fc02a86e30d2e) (w 0x10403a8dde8083 0x6fc03f8065044e 0x10645c81a7002e 0x243406a8e2302a5)) (q (w 0x1edc0bb81eb00f6 0x15437186970082 0x29040d382d51172 0x41419385370072) (w 0x10600387dd19fe 0xc64032c2151171 0xdfc4a48041104e 0x41413c8945000a))))) (q (q (q (q (w 0x19743ee8017127e 0x160cb832b04f2 0x10632989e11291 0x83c0e783031279) (w 0x209c18088b90c36 0x9d400b893f0082 0xcac0cb8279000a 0x95c2438976800b)) (q (w 0x1fac2c881f50196 0x194c4af89550f82 0x24234808b0302 0x5c27180f3036a) (w 0x11ac0044041864e 0x7417f407f88be 0xddc32e81690fce 0xcac0cb82790082))) (q (q (w 0x78404c4041800a 0x1040e8831f0ca6 0x140cb827909c6 0x186c6e58da08083) (w 0x1fac4af8833118e 0x11a40c080870ca6 0x3cc0da8009042a 0x262040c327002e)) (q (w 0x9d4040865304be 0xcac13c80050082 0x9e2002c19709c6 0x23e401804189ee) (w 0x97c2a788cb0639 0x13dc54940918a46 0x704047809104f2 0x16002819709c6)))) (q (q (q (w 0x1f82047c16904f1 0x5c0ed8165049e 0x234c27788de8133 0x13bc19687dc8217) (w 0x42c049827b00c6 0x50e2f4800509d6 0x2472085c10b119d 0x5de3ee8153865a)) (q (w 0x261456e80f510c9 0x83c30986db0dc2 0x60615d814c81eb 0x25b20c7c0050215) (w 0x13bc490419787c6 0x19540cb41bf92ba 0x3c619780f08383 0x50e0a181c111f5))) (q (q (w 0x5720e0ce0d1255 0x13bc0b8415d828e 0x83c30d89bd02ba 0xf6c17e8bab059e) (w 0x5c0df85e90126 0x178c325415d8382 0x24a4122891e82e3 0x13bc1a289528383)) (q (w 0xbf45d581c10196 0x5c0df815d032e 0x145dd810b04f6 0xbf414041438286) (w 0x1f740658017127e 0x50c469891d04f6 0xd2c38e4143800a 0x18c403d89890642)))))) (q (q (q (q (q (w 0x1ea0aec0db07ee 0xfdc0ae8631065e 0x9a409283bb01b6 0x186c167819f01b6) (w 0x163c1048a66824b 0x13dc411415d8746 0x13dc02941978fda 0x10446740539646)) (q (w 0xd7400581428083 0x244002827b11c2 0x1f620cfc4e30286 0x24402941bf85e6) (w 0x14e0a184e30016 0x706417864f1065 0x230c092c4cb0249 0x5344ad89610f7a))) (q (q (w 0x139c2cf814b0c9e 0x49446341e18196 0x257c4b489190f82 0x167c06581c103c2) (w 0xbf43b6814b09ce 0x28c20488491646 0x2c7429280090896 0x37141e788110ab2)) (q (w 0x14005805303ae 0x67c2718091002e 0x13dc46740538286 0x24435241258fee) (w 0x50c00280530016 0xbf445a405389c6 0x14940cb8147033f 0x15640eb800b0a9e)))) (q (q (q (w 0x3cc0da800908d2 0x65e271814300a6 0x6fc0cb84f70859 0x24c0eb83db0016) (w 0x11a42ac85e904f6 0x138c07981b50012 0x1ba20cbc14300a6 0x2af4645848518ee)) (q (w 0x184c4678215115a 0x8da0e0c01711ae 0x17d414c85af0266 0x1842099c1f5083a) (w 0xa2c17d8c4b095a 0x4cc2f38291052a 0x233c1b880cb0267 0x4c2c8805b115a))) (q (q (w 0x187c04587ab0382 0x206c2ad800b024a 0x23843e888d711aa 0x15642928199032e) (w 0x6d400484690a9e 0x24402985e901e6 0x142718143002e 0x14c183818e80a7)) (q (w 0x49659c88ac81e7 0x1fdc183853f0081 0xc7c04e4041860e 0x3cc04888e10082) (w 0x138c0028053060e 0x1060388200800b 0x278c4e28a8d18c9 0x1c60038b5480a7))))) (q (q (q (q (w 0x33da048c00717f5 0x1c01c409d800e 0x1e00382548073 0x2f430d89c115cd) (w 0x8401b40f381b6 0x16442ad8613160e 0x11345c54021884a 0x4f409d80208287)) (q (w 0x57c0b18267027e 0x28043a786a319f2 0x1b6c37086e30752 0x7d406682e304ae) (w 0x184c107820a8043 0x255209dc6790dde 0x4f648c892b03b6 0x278c1d1847d0129))) (q (q (w 0x36c3498541147e 0x9ec5fb413f85ce 0x58e32d82e082bf 0x2a1a0c7c4911229) (w 0x65e1d1849513de 0x6d629b83611a09 0x83c08b80d502c6 0x66406582cf0c36)) (q (w 0x331415687b682c7 0x209c4a381b5038e 0x83c08b80d501b6 0xbf445c82cf0c36) (w 0x24320dac017127e 0x111c1d841c182a6 0x7860658de6838f 0x206206fc0df0461)))) (q (q (q (w 0x68c411882b02c6 0x58e2668bf700c2 0x20c430d80db15cd 0x196c4c2895d118a) (w 0x13340b1812d0d22 0xbf44de81e100c2 0x58e00b844717ee 0x58c5f88181124d)) (q (w 0x57e0c7815f061a 0x41448e8cff18a1 0x32c265819682c7 0x193c49589550303) (w 0x1ba0f0c0170eaa 0x78413c406f8cba 0x57c13c80050eba 0x54415a8b9083c3))) (q (q (w 0x187c30982cf05ae 0xd720a8ca010196 0x9e40f0896f04f6 0x33fc0cb41e182be) (w 0x41449f891d127a 0x233c0c088d4832f 0x5c00c81968303 0x65c00c8944832f)) (q (w 0x5c002827903c2 0x642b3419782be 0x57c00b8197121a 0x1cac3af8108832f) (w 0x426309813b041e 0x2a220f0c8fb1291 0x32c19281ab02c2 0x14940e580c48403))))))) (q (q (q (q (q (q (w 0x45c06a80db1066 0x132c167820f0c36 0x193c49588c70196 0x18400b82fd0eaa) (w 0x119a037c06f03fa 0xc1415a811b01ae 0x42407a81170b9a 0x184c03082cf041e)) (q (w 0x249a062c4cb0196 0x78413c806f0576 0x9e2037c19702be 0x1f9c3f580f58c9e) (w 0x1be2b3815f00de 0x247467f81b5057d 0x1f744a2806104f2 0x1bc0cb815f020a))) (q (q (w 0x57c03780ef121a 0xba4252894480df 0x1c8a08dc06f060e 0x6429f8279060e) (w 0x1be03780170236 0x46e32e8bf304f1 0x1a920afc44703c1 0x57c29f827904f6)) (q (w 0x366a0cbcc0f02bf 0x20c0cb41b580ea 0x303c0a6415f82be 0x2140af806f07b6) (w 0x1bc1ed815f029a 0xf1c5fb88d2810b 0x46c037808504f6 0x2141e3827b058e)))) (q (q (q (w 0x1324084408580de 0xb940a5894d123e 0x257c11089548213 0x46c32a80f48237) (w 0xf6c0a68085002e 0x111c0a640f580de 0x53208dc27907b6 0x23820afc3db0c9e)) (q (w 0x3d408d815f1516 0xddc35f40f580de 0x23c07a411b81ea 0x59c462408f8236) (w 0xf6c0a680170cb6 0x8843ef40f5886a 0x1f843e882fd0f9e 0x46e1ed814d002e))) (q (q (w 0x75c41480f31009 0x22ec48f811d0396 0x3ce4a5893d11aa 0x75c3728385100d) (w 0x24fc490811d0196 0x1c0470c8b5c82bf 0x22e43628679023a 0x57c4438b390ea6)) (q (w 0x57e2d8859b03ea 0x16c40af812511ad 0x53400b827901e6 0x234a079c11b07b6) (w 0x3d407982fd003a 0x3d65f980f38236 0x46e07a827f01e5 0x3d408d801d1289))))) (q (q (q (q (w 0x21404780f306ee 0xc04456408580de 0x2354147824501e7 0x4641ed814d048e) (w 0x198407ac275060e 0x49618088ba8237 0x46e07a811b04fd 0x251207acbf301e9)) (q (w 0x23c08d80f5078e 0x237a037c06f010a 0x9ec555408584f6 0xc243fb408f810a) (w 0x7e40a840f58b5e 0x1cac39087270cf2 0x82424a84110dd2 0x132c0658a5d0162))) (q (q (w 0x23542ad858f119e 0x1f4446b88d911c2 0xb3c0a5827b119a 0x46e13c801705ca) (w 0x9ec0a8c2151159 0x23e002808f0236 0x4542a08027027d 0x32c0d180db04d2)) (q (w 0x4560a38822804f 0x1eaa013c2cf004d 0x2f44be821d01ea 0x1c2c33c874f0ff6) (w 0x824395872703da 0x29742c78c530312 0x206c01c81a711aa 0x32c46488cd004e)))) (q (q (q (w 0x1f4446b8151119e 0x5c0a2808504f6 0x9ec00c88d2804f 0x5c002808f004e) (w 0x76c490401980de 0x5c12380279296 0x1cac2e580de810b 0x32c09d8109022e)) (q (w 0x25344aa891f00c2 0xb940a582cf0fbe 0x24aa047c61b041e 0x1f62009c1db0026) (w 0x23c00987eb049e 0x2f617e88ba811f 0x76c495865100c5 0x37e2f48093017a))) (q (q (w 0x37c3f580990fb1 0x165c04740bd817a 0x5142f48093010a 0x24c00c8005017a) (w 0x2522047c06f0bd2 0x247a00dc93d0036 0x2c4a68955018a 0xb9400d80130296)) (q (w 0x4e2f48093010a 0x67c00dc1db1175 0x165c00980bd85fa 0x4e2f48093010a) (w 0x1fac3ec80990fbd 0x14049808f0026 0x4e00c806f0bd2 0x4e00983710031)))))) (q (q (q (q (q (w 0x36c4de84dd0229 0x4e405b8116811f 0xb3c107861b011e 0x23e2f4809300c2) (w 0x2f200dc01b1169 0x17a40498085011e 0x2bc0b24085828a 0x2d7c06487530eae)) (q (w 0x1f843ec85970fbe 0x140a280850fc6 0x24c0098019002e 0x5da042c06f0bd2) (w 0x17a4049808501de 0xdc4009801900de 0x1a4c05540138032 0x21617688c48033))) (q (q (w 0x2472047c65f122d 0x19e465640998392 0x125410a872b118e 0x24ac26580cb150a) (w 0x18ac13c86531232 0x196402487dc8157 0x2ae05580498fd6 0x4f205bc62b0025)) (q (w 0x1405580b706fe 0x33243e140b78026 0x75416240bd841a 0x1f740fe80bd0116) (w 0x19e46cf879d0cb2 0x1f645af87530d8a 0x1fac3ef859703ea 0x2ac05b87e10fae)))) (q (q (q (w 0x4c0378017000a 0x197c18c88308157 0x1bbc33c8840816f 0x1642a0872b01ae) (w 0x254c4b28acf18a6 0xb3c13480cb0cbe 0x52c0428deb036e 0x85404781450a7e)) (q (w 0x18a02cc017062e 0x4c02c808f0cbe 0x32b40324059800a 0x24340b1872b0cf2) (w 0x9e4077891d127a 0x18c07781c080c7 0x2ac009800500b2 0x27cc07787dc80b3))) (q (q (w 0x4e00980ab00b2 0x17a40ca80931555 0x16600983db00de 0x36c645804f17b1) (w 0x3f40cc8d9d02fa 0x16bc1648423059e 0x187c10a8285115a 0x2b423788e1032a)) (q (w 0x24c46780cb002e 0x18e6e885e907b6 0x1fdc18a819b0041 0x16c09940219192) (w 0x22c27e87ab18c2 0x1644358881b0042 0x32c6e880630452 0x11bc46788d5015a))))) (q (q (q (q (w 0x235c470805911a6 0x5c0028157032a 0x17a400983db0126 0x264495402180de) (w 0x109c6e8828480b3 0x11bc292854f015a 0xbe44a44063802e 0x2040da81de80cb)) (q (w 0xa1416484270846 0x11bc03180ad1ba2 0x18ac13c805900ca 0x17a41ed8093002e) (w 0x8dc14c8c4a80b3 0x5f467c804f0b5e 0x1b841ce8add0e9e 0x164406582e304ae))) (q (q (w 0x257c4aa892b03ea 0x9e419380650ca6 0x5c01080590c56 0x17a400983db0126) (w 0x1243e8402180de 0x4c1ed80930042 0x102010c06f0bd2 0xa241148015034e)) (q (w 0x275415c8e211472 0x24c00b80390a6e 0x151201cc5e907b6 0x1a4c3a0839d0352) (w 0x3884029822b0a06 0x68c05a88ad042a 0x235440d80cb0992 0x65446488d7119e)))) (q (q (q (w 0x24c00b800502ae 0x8401c85e907b6 0x2da020c06f0026 0x19a024cdeb0992) (w 0x14c1158693073a 0x24a438189530992 0x14b400484650cbe 0x12404282151c42)) (q (w 0x14fc02081b7062e 0xe45b58017000a 0x10603780130042 0x1d413e802b0369) (w 0x77c11480430492 0x474665872d0c92 0x24c103846f0a46 0xe45b585e907b6))) (q (q (w 0x2402786c88057 0x95c296812d073a 0x58410a8e210d26 0xc9c18c80cb1172) (w 0x24f448e882704ba 0x9e4469893f020a 0x24c00b80050082 0xe45b585e907b6)) (q (w 0x1bc00980210056 0x1f744f987d08073 0x24c010802b0072 0x1bc2f4801307b6) (w 0x238432888de8027 0x194c4ae4021860e 0x8631580208057 0x233c46a824f01e5))))))))) (q (q (q (q (q (q (q (q (w 0x5c46688d711c2 0x9d4010837f060e 0xe618088c68043 0x1d4c3a48a01015e) (w 0x25a449582ab12aa 0x5c13a802112be 0x254c13781ce8043 0x10630d820f1062)) (q (w 0x1d4c3ab80af01e5 0x131c2c78b5f0192 0x235c46c88cf11aa 0x10e1838017119a) (w 0x8ea024c2750636 0x4c432483b7066e 0x197c02040538a6e 0x156c2c880530083))) (q (q (w 0x8413a8043057a 0x1444c740438092 0x54204807d0012 0x2d8c07d80ff07ee) (w 0x27dc47582cb0286 0x1d4401d81cd0e16 0x2e462a87a90192 0x2a742cb8b5f03ea)) (q (w 0x22cc45d81850446 0x3dc08c82d91456 0x9d429f8017008a 0x125c49980490042) (w 0xbc200ac043144e 0x22b429183030c36 0x235c46988cf11aa 0x9e408988068087)))) (q (q (q (w 0x24fc490894b00f2 0x11613a80171222 0x6bc15483370469 0x1e43dc8649100a) (w 0x24f409281e50a46 0x9d41808043123e 0x2422024c017060e 0x35ec3a780b1014e)) (q (w 0x156c1678b710dc2 0x1e43fa40518b22 0x289c45c88b30226 0x9e4193804900a2) (w 0xc0400a8043008a 0xc1c00b802104ea 0x6541838aaa802b 0x8600a83db0bd2))) (q (q (w 0x2b743ad802512a5 0x1ba437589e306be 0x25744b8820f148e 0x9d401080170cbe) (w 0x9432c88c6804b 0x25e2010c3010042 0x1644456881b069e 0x233c46a83011866)) (q (w 0x235c47088d304ea 0x20ca012c307002e 0x25541818c33039e 0x2524107861b1256) (w 0x9e400b865312be 0x146413a8021004a 0x8413c80250602 0x2b9c06080008043))))) (q (q (q (q (w 0x3a44bc80b10b72 0x2ce41818345059e 0x206c30d85910ab6 0x236446a88cf115a) (w 0x600b819511ae 0xc5c020865f1189 0x474097872c804b 0x186c18181ce8083)) (q (w 0x209c45c8043841e 0x10449f893d123a 0xc044f08001004a 0x541ed802104ea) (w 0x17a40098119060e 0x125c002801700de 0x19e40f485788003 0x584395860d0eae))) (q (q (w 0xcc427b80330de2 0x1607384790196 0x1722009c19101cd 0x33e463689950b6e) (w 0x278c1af8981084a 0x560fa86930d22 0x1eba010c4790e49 0x2c1c320863706a2)) (q (w 0x1e6435c80f1056a 0x1cdc52586990cf2 0x103c64c84f509ce 0x9ac06e861f0a2e) (w 0x1282012c0cb08f2 0x1a444f18981134e 0x53c04d40418d26 0x36ec16e404586da)))) (q (q (q (w 0x1a4c34889e31302 0x134c0a040498252 0x19bc24080b302b6 0x14612186cf0d3a) (w 0x14e167820f13f1 0x39c02a89e70205 0x5541d18d8a80b3 0x14ac02240638b3a)) (q (w 0x196071847e808b 0x2524496824d1239 0x38c2d64067928a 0x71c033406f8ba6) (w 0x40d240678002 0x1f840f1895c80eb 0x8645c3898880f3 0xc4c06180e300de))) (q (q (w 0x130403c8593077a 0xc1c467406f802e 0x1be174806e80f3 0x1bc0d682e90885) (w 0x5c03a892500ce 0x130400082cf0bc2 0x87a037c2b100ea 0x10d4037407580c2)) (q (w 0x202c32d880c80df 0x234a037c18f00de 0x38c1f7847f04f6 0x234a03ec017127e) (w 0x1f445c808185fa 0x4b40308214810b 0x30c08280850082 0x5c49f83bd0c32)))))) (q (q (q (q (q (w 0x234a020c07d1172 0x104281865d19be 0x9e403e88b9128a 0xb34486892d1006) (w 0x10603780670002 0x22e402081ab0101 0x2434496880300fa 0x106000806f059a)) (q (w 0x19e3f1830711b1 0x1be3e783071159 0x235203ec00106a9 0x532040c7df060e) (w 0x1f62042c3db0cb6 0x197c042407980f2 0x9ea020c07d0082 0x269436d898515ce))) (q (q (w 0x186416780e304f2 0x2164698017127e 0x214045c2fd1171 0x4140ee408591a6) (w 0x200c13f8084811f 0x1041668945125a 0x5ec48540418002 0x5c00089371262)) (q (w 0x2660058040810b 0x25c327800d1255 0x248426283bd0b26 0x1b8c4fb80331212) (w 0x38c62e84310db6 0x3619880c3002e 0x22f445a81791175 0x3600b800d1166)))) (q (q (q (w 0x1a5c573806b1221 0x317436d86e3130a 0x1445a406b81c6 0x1841de804901c2) (w 0x22fc45988bd098a 0x52c061859f00d6 0xcc400b8085124a 0x3413d88dc8093)) (q (w 0x10404280990092 0x255401a8a4c801b 0x11e400b821b1296 0x3c05f8bbe806b) (w 0x188447f83f71042 0x1dc010801103f6 0x25ec2ad858d0372 0x244c4888919121e))) (q (q (w 0x1d3c3c7803511c6 0x1c9c4fb89811402 0xcc27b824d0e42 0x40c58479097e) (w 0x602007c119002e 0x233446b88cf09ee 0x2140058017001e 0x3c17e88dc801f)) (q (w 0x1f6a006c041001a 0xd840b8400f803e 0x3546d589dd0a56 0x1f6425e85d88023) (w 0xc1c3eb87cf059e 0x340058001001e 0x31ec40d40218082 0x32ec19b80ed0b8a))))) (q (q (q (q (w 0x26145008ca315ce 0x5e404040358c32 0x8446688cf0093 0x104006800b048e) (w 0x237418387e68043 0x126024820280d7 0x91c18387e90fae 0x2334024827880ef)) (q (w 0x91c035802100ee 0x36020853f001a 0x34010c65d0131 0x245403288c28093) (w 0x4024895b126e 0x5a2032c00d002e 0x11fc06e882f0496 0x2454005801712b6))) (q (q (w 0x40328083126e 0x1782006c00d0082 0x24541678927097a 0x4006800f0092) (w 0x10418088c28083 0x3600680490fce 0x1f42020c4bf0bb1 0xb3c467804104ea)) (q (w 0x413d88d1115a 0x22dc122892e8093 0x19600b80011262 0x83c62e80e303cd) (w 0x49c4434077859e 0xb3c020408383ea 0x1822042c8bd1242 0x22d423c84bf14c2)))) (q (q (q (w 0xcc4061808500ee 0x20203bc017124a 0x1be0378247048a 0x534024806500ee) (w 0x7d409b404987b6 0x246c2ca892f0b62 0x7c24f89310fb6 0x7e10a80170002)) (q (w 0x19600b82fd11ad 0x16d43ab81f3006d 0xb4416985f10bd6 0x176430481610c1a) (w 0x253423c84f7097e 0x30c19888f3123e 0x19404185950c32 0x3341208080806f))) (q (q (w 0x7c01b82470406 0xf6c0a68049042a 0x3604c8331001a 0x9d43f3401f8042) (w 0x230c4938cc3006f 0x34000801f126e 0xd144a84049842a 0x256c4618927019a)) (q (w 0x3404c80170cba 0x12fc214400d8092 0x249c0668951056e 0x256c47e8961126e) (w 0xcc4024800d003e 0x3600b80010132 0xef442e86370119 0x12612281f0803f))))))) (q (q (q (q (q (q (w 0x16c415b86370379 0x12fc13d8595100a 0x1f0c40687ff041a 0x201c0008801060e) (w 0x19640487f9002e 0x202c03280210fed 0x1864708400d801a 0x1f5c18388cc8043)) (q (w 0x11e167804680cb 0x11c6d583071035 0x1f1203bc2cf1386 0x1f2041c81b060e) (w 0xb32042c001031a 0x196c03e40978cb6 0x9ec024808a8133 0x250448e88d319fe))) (q (q (w 0x21404c893f11de 0x25c03e80170232 0x1f432e807d0002 0x1ac009837a810b) (w 0x249c000893711ba 0x251432f8085128a 0x67a042c07d010a 0x22e00b892107de)) (q (w 0x22c484803f1645 0x1e446781d704f6 0x1f400680011236 0x4087408b810a) (w 0x5c13d88d6812f 0x7e065801e8133 0x26400f827b1159 0x85403e808b012e)))) (q (q (q (w 0x9ec466401f939e 0x74470401f803e 0x46403e80998c9e 0x273c042801f04f6) (w 0xa0c17e88bc803f 0x14fc4ab891111ae 0x12fc0c3409b802e 0x27742f18c7a814f)) (q (w 0x76432788c706b2 0x5b445680d501ba 0x1f400b800107de 0x2ae045801f010a) (w 0x26c05583c51165 0x214045801f012e 0x14ac1b68d048157 0x193c17e881b11c2))) (q (q (w 0x5b406a80dd1a2a 0x26c0558389002e 0x21403e800d012e 0x368a04dc01f0116) (w 0x1f3c32780530022 0x91c1de8017060e 0x1fc66c83e68023 0x14ac2ab87090896)) (q (w 0x34646d180a9006a 0x22b43e880770c9e 0xc3c12383bd0022 0x26c0078065097a) (w 0x56400b80010b3e 0x22c042807d001a 0xfc1b54011803e 0x3400088d103ae))))) (q (q (q (q (w 0xd6008808500fa 0x154c2ab84fb0145 0x22f40eb809f0a06 0x14e25f801711ae) (w 0x12401085a90dd1 0x860a580cb08f2 0x22b40eb803f00d9 0x5c49280530042)) (q (w 0x8417e80988043 0x22c03e800d0232 0xd40428011003e 0x44187806e8023) (w 0x1f432e807d003e 0x1fc6de83968023 0xdea00fc1d5023e 0x23f413d818503e2))) (q (q (w 0x32c00b895b12c2 0x8646e814d097e 0x449b89270ca6 0x40a01ac01100fa) (w 0xe8c104858f047a 0x245404689510ab6 0x23f400b895b1666 0x8419384bf0196)) (q (w 0x1f40008937124e 0xddc08c801d0022 0x449b89270042 0x214008803512de) (w 0x74329806a803b 0x2542010c07d0022 0x1ef4398805f00c6 0x2a401f801f122a)))) (q (q (q (w 0x74401b802112de 0x7403587e7064e 0x1f40428011124e 0x448d400d801a) (w 0x24e432980968023 0x16bc0b9401d8002 0x11d436985fb09c6 0x290403887b5034e)) (q (w 0x209434b852b03d6 0x24c465683190dc6 0x60c19380cb002e 0x132c0068939012e) (w 0x74000893b0022 0x7410a88b6803b 0xc1ec401d8002 0x388c3d68073076a))) (q (q (w 0x1c4322854f034e 0x2094201852b0572 0x194c4c2893b1b42 0x22dc0508cad0db6) (w 0x74485846f042a 0x3400b80970306 0xe00880011272 0x17a446882630125)) (q (w 0x760018001001a 0x7e00082630005 0xfb455383691275 0x24bc12b839d0ca6) (w 0x60c00f890b08de 0x32c001801d064e 0x449889390022 0x542001c00d002e)))))) (q (q (q (q (q (w 0x9ec00188d30026 0x84c028401181a6 0x1cbc1d28321065e 0x99404682f50cc6) (w 0x39c1de885d0e7a 0x12fc3e980e30196 0x156200ec479059e 0x23342378c1f04ee)) (q (w 0x3440d8d9d003a 0x236400b88d71192 0x22b416785d90fee 0x7600184bf01ce) (w 0xe940b580b30129 0xbd439786ed0dc6 0x1cf4693817f04ca 0x38c30c80cb077a))) (q (q (w 0x11e416784bf0fa6 0x100c13b8d70803f 0x238400f88cd08de 0x17643fb801d1a1e) (w 0x39c00688ad059e 0x232400184bf0196 0x9ec46c801711ae 0x4610a801101a6)) (q (w 0x2f745708213055d 0x1b6c3ad8381193e 0xf7437586f30d22 0xef40718851192e) (w 0x4200ec2cf04d2 0x130c082401f9bda 0x1b6c0f783808043 0x192201ac3dd0de6)))) (q (q (q (w 0xcdc19f80378586 0x19bc36c801d006a 0x1ec06380bb0892 0x38c16785e904d2) (w 0x761de8923064e 0x17e401ac5db0011 0x53c23a827d026a 0x6cc41187b30a56)) (q (w 0x1ffc495801d0342 0x9e4490847f0ca6 0x5c0a58011001a 0xc071801f0a7e) (w 0x2e005801e803b 0xfe018804d06d1 0x7b4027829907e6 0x1bcc51d8b270702))) (q (q (w 0x1bb44c289e30d2e 0x208c605833f0dd2 0x1ec4958c691836 0x5c49280010ca6) (w 0xc9c00180e3059e 0x2c484846f0022 0x126006801f003a 0x15643298e090ffd)) (q (w 0x11bc02481990356 0x3400e800b1212 0xda00ec01f0022 0xde21888ed066e) (w 0x18443d683eb007d 0x7b414c8c4b0bf2 0x278c3798a3b0702 0x302c19f86e9130a))))) (q (q (q (q (w 0xdc6348c1b1046 0x249400086531256 0x2c19382cf002e 0x1314484846f0022) (w 0x3400f8003003a 0x208c29482de8017 0x315c2ac816f0ffe 0x2c0cc81ab0342)) (q (w 0x74262890908de 0x7c0088003001a 0x23a005c215116a 0x32c45c843106fa) (w 0x4407383270cbe 0x814001401d8006 0x85a00fc00b0022 0x804306872104c2))) (q (q (w 0x39c27b80410066 0x22ea019c14b097e 0x1ea4225805d02ba 0x70c29586d30aaa) (w 0x13ec0b08018806f 0xcc3fa803709c6 0x39c19384bf0196 0x41de8c8503b2)) (q (w 0x12fc0658479001a 0xa446388bd003a 0x440058017124a 0x182200cc01f0006) (w 0x2743fa81a71532 0xce006852b1836 0x11bc0198ae3189d 0x11e400680191166)))) (q (q (q (w 0x39c19384bf0196 0x2c01488c7003a 0x6600f80030022 0x4d404888f90069) (w 0x20643d4852b08ea 0x6ac0d081b30fea 0xa446380190332 0x34001801d003e)) (q (w 0x2e10a800b0022 0x255c45e82831241 0x2e9422782a48023 0x1ccc4e2870f133a) (w 0xfbc00d40198e5e 0x22f400989208037 0xc00d8003002e 0x5c00180110016))) (q (q (w 0x2c001801b0016 0x2c00b80268023 0x6e04982288027 0x46400685e90022) (w 0x7617e80118016 0x7d407c80150255 0x42c0658a78802b 0x4c1de801d119e)) (q (w 0x7632c853f0006 0x24c0018329119d 0x196400685e9003a 0xfdc2d38310803b) (w 0x3c41ad8417160e 0x278c4c08a01056a 0x1d409686930d22 0x7e1de859700c2)))))))) (q (q (q (q (q (w 0x1452680190375 0xef42cb8615033a 0x7c33486ad01ba 0x11e413583a50ce2) (w 0x29c1cf816d01b2 0x29c4a683910196 0x4c0c580cb030a 0xd54008800b07b6)) (q (w 0x160008003003a 0x2b415b80870629 0x94065881b11aa 0x232446788d308de) (w 0x24c466815711ae 0x342f48017000a 0xd5430a863d0016 0x160008003003a))) (q (q (w 0x4e26284bf0149 0xc00685e9000a 0x44000818a800b 0x194c1aa401987b6) (w 0x292002c0050002 0x7600685e90032 0x4641ed82fd06e1 0x101200fc0110016)) (q (w 0x259c66040258a16 0x23542c8855b18ca 0x9440d80910b8a 0x34bc07887ab08e6) (w 0x1a6433c8a010e9e 0x8bc39587210e4e 0x7406580e70016 0x238446688c902ae)))) (q (q (q (w 0x24c46b8619000a 0x5c00685e9003e 0x2a9c1b440258006 0x2354115839d07da) (w 0x235c01288d308de 0x7c04988cd11c2 0x5c000801d0196 0x14005800d0bd2)) (q (w 0xc00685e90026 0xa844b585ee8027 0x80200ec6c50cf2 0x3344642401f89ee) (w 0x144430182d304a2 0x36d453489e50d26 0x11441580dd0342 0x255c4af893f100e))) (q (q (w 0x14008800d002e 0x197c19380cb08f2 0x6400180e7003e 0x96005801300c2) (w 0x2c1ed80050279 0x54c022842c804f 0xf6c008800b001a 0x4c00180e70cbe)) (q (w 0x5b406e80271052 0x32c0c2801f004a 0xc030801901ce 0x41a00cc0130016) (w 0x96009801f8002 0xa6c4f1835f02e9 0x383c34985150a22 0x16440fa8b27002a))))) (q (q (q (q (w 0x560d080dd0ab6 0xfcc3d981d5142d 0x54027805b02fa 0x208c06e81a103a6) (w 0x7d41aa824b064e 0x242448e846f123e 0x1a4012892b11ce 0x2c001800d0002)) (q (w 0x6400980050022 0x241415b8954802b 0x2c00b895f12d2 0x39c19380cb000a) (w 0x9600a80130006 0x250447782b71279 0x2c00b824b127e 0x197c19380cb0022))) (q (q (w 0x54009800301ce 0x2bfc3494025804a 0x9e0d082530472 0x5c4158ba70545) (w 0x20a406e80268053 0x39c19380cb11e6 0xe4441682b6804f 0x9c0fa822b0546)) (q (w 0xc9c012802904d6 0x5407384790196 0x4c00580030032 0xb4c3148c88802b) (w 0xeb437e8acd0902 0x33e409185b700ae 0x2b743a786970906 0x95c17186e10dc6)))) (q (q (q (w 0x16440fa81a10c32 0x242200cc3270ab6 0x5400184c5097e 0xd7c6bc8788804b) (w 0x7d42378017004f 0x2c034891f0b22 0x40108355064e 0xc00a84bf004a)) (q (w 0x36fa014c013001a 0xa6400e8c4b0ea6 0xa435e82370466 0x37400c80c70242) (w 0x208c0fa8591064e 0x248c473891f06aa 0x1a4495824b004a 0x5426284bf0042))) (w 0x2c00880050026 0xe00680010006 0x2e315800580f2 0x46001801f00f1))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(1,434201),(2,5637668917),(3,132503634845736),(4,14631420108),(5,139644486975541),(6,1966133),(7,14362001432),(8,6510247989),(11,231),(13,819738702581923881),(14,39553070141337662845156651472343132544966332579844),(17,123155570753623),(19,38093073975828418881161604783836761211065162080292),(21,126452360855617),(22,52),(24,792724804889280552),(28,139648245415990),(29,1029997548003702126206439948295),(33,255046176605972862762410647583),(34,9408924968809407963293),(35,255042247670882120309450022943),(37,109414159147143),(42,11363757335096324431892),(44,250090185208498724755414097940),(50,109955995140120),(51,7181172760),(52,835668),(56,1148539962448511135),(60,5637668888),(62,1015861),(64,6711410712),(65,86865713807384),(73,12952928328),(104,20771337599837721755763337266649415684),(115,8322211925),(117,846786653429897554816993058823),(128,68009752126687048956575768),(134,255046176753645897292802596905),(136,139646366023745),(146,10268475446),(154,9408924968811823866001),(167,8892344075503711543453),(183,123709756670112),(191,3800484190580992712726),(194,30528623955072463600427028),(216,11437373174605322559519),(223,702645113142878232),(251,1148550411231813792),(255,2194779064769494024968183090964942983619827896044826968130),(258,69824827531329),(266,1499176),(287,257522661737848336671320621092),(291,6845628440),(299,31133566403657354145243156),(300,835684),(301,3691784816289394450800593925906460),(310,6383316631413488566420),(312,232759326963799324054486687775),(313,17614056011622515865813131335651729439),(314,1253416),(315,8302030241949530955840),(316,1015904),(323,126941269622481847775969294),(331,255046176679795873351960272937),(334,1206592551006516622316892866481230650330450252364343786431454161977348),(338,119688268305299409180672066),(339,1445897044649321626122958418473659216257210792251536080773344860880900),(345,2089330852023400122526418786836487),(346,1387177408666705940),(347,144296839433664913013340230195304942870548),(352,864774699728248856),(358,123159664394264),(364,548888),(373,59543397100196222292271124),(375,1085491219885859022),(379,3434459054421676696904829147278699238827016196),(380,123158188253309),(389,123709890871453),(391,12281446424),(401,9408924968810615922841),(409,171523084265777589059811838985334428180521),(435,77077212197062438848536726),(492,1035945575865442438),(513,140203907621071),(522,4888630234908429443690686047658144),(530,13134545706772720951337),(722,35667259745789626152296489),(748,37782178881774034973245469),(776,130306088181958),(787,31133566511758590756855849),(823,1823994134176776196),(851,108203214782563847118823462),(859,262470492295739760873408970758),(864,113260906021007),(869,1783483730447679532),(883,1013430876397346969),(887,3547447),(903,3481929),(908,14610298737421724516418),(922,8892344075504718160017),(924,102762421323925919114084429),(926,103366958002694580072947734),(940,3449191),(941,3481959),(964,126034354072493372836585513),(977,85766269542453),(982,8818579612809165349060),(1001,31133086873891925379137543),(1002,51177427936563469212387987541813526534),(1032,123709823770784),(1142,26296534923593984560586772),(1148,8892344075503711551645),(1205,2150190453584401461496005454520324),(1209,255046177048825345263880806473),(1217,2810185),(1218,3383607),(1239,108203214782563847118823494),(1248,2548021),(1250,3416405),(1255,4295295000),(1261,1085491220020011168),(1265,3416373),(1278,549703410014553401917477978136),(1280,3383655),(1283,126033763704625420093005844),(1285,1148541613997547673),(1290,132507124760773),(1300,5637586968),(1303,232759326963785807757710770198),(1310,309511609325692414004512071709),(1312,1148550411030225055),(1317,3514711),(1318,103366958029716727928602697),(1342,102762421323925919114084425),(1357,8301759996277893087253),(1359,11437553330685045162015),(1363,114362699776135),(1380,1085491219885858916),(1414,1013431976647172249),(1438,886400735498763035596462563366),(1455,107598198429891477224464425),(1464,11363649245956488470569),(1469,14905446628855839596585),(1534,59489605733910268203474826212166672452),(1536,114362698752009),(1544,14647097636781151133702),(1549,9408924968810615922845),(1551,1013423729102028959),(1552,557139212270719285252192338054),(1559,15827720793143261036564),(1573,1085497267669508272),(1578,6715317451105015078933),(1579,1085491220154228896),(1595,126035018231857714196570165),(1642,11363487112520941248532),(1643,8892344074403931463833),(1648,812120101089538250969568321543),(1667,85772108210197),(1676,1013398437112578076),(1679,11363649248705133297709),(1688,1008889885388103765),(1703,1143997876624957464),(1718,54502404685479578232721733377042448425),(1734,900805693085909013),(1735,8486204891529061244949),(1736,702616523155873813),(1745,139646432968728),(1749,711652309847171095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569932 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xc00782970fbd 0xa5c48f40138002 0x5600280691452 0x6600b802b12bd) (w 0x2dc400fc9c10361 0x3c00b894b1056 0x6a010c0010006 0x3a00dc00d0bd2)) (q (w 0x1f6413a8001002a 0x7c41140158006 0x24ac48f832316e2 0xc9c00a89090ca6) (w 0x1f64514827504f2 0x3400882cd00f2 0x460008003001e 0x141c500870f03fd))) (q (q (w 0x25cc39087270a0a 0x2041de858f14fa 0x13bc23c82d9048e 0xc040401f81ce) (w 0x25cc284801e804b 0x342f48247004a 0xc00780e709de 0x39c32f80110002)) (q (w 0x440008003001e 0xa600189ce803f 0x9b4360803d0061 0x52409a81931842) (w 0xd9c0048071000e 0x14ac20188f91482 0x1fac05c8a9b1a0e 0x81402c82731b56)))) (q (q (q (w 0x39c01483270fc6 0x3c3ef817f01aa 0x7c16682750fc2 0xc00b800d0002) (w 0x8543e740078022 0x1e0018275000e 0xae373881105dd 0x1d243a88211054d)) (q (w 0x13d406080cf047e 0xe8c0fa8b5f0ab6 0x165c0408627030a 0x39c03382470c32) (w 0xc003800f0022 0x4c3f040318002 0x2b22009c003002e 0x96c2958a0b161a))) (q (q (w 0x11c32989551052 0xc9c0068259077a 0x11e40738a3d05ca 0x1c0188013001e) (w 0xc00f82cd0022 0x2c3400440338002 0x71429581f7029e 0xa5c0108d8f0032)) (q (w 0x5c0098033030a 0x7c1668007001a 0x440738031064e 0x4e0008003001e) (w 0x173c5bd8089050d 0x19bc3ea82f70eb2 0x25ac15985790d6e 0xad41d2860d05a6))))) (q (q (q (q (w 0x278c50382dd19aa 0xc4193847905b2 0x18643f1801101ce 0x165c000800f077a) (w 0x1c00180170fc2 0x1cd435b8d6c8067 0x3ac281851501ca 0x1c2c3978a4d0e7a)) (q (w 0xef430c83db08f2 0x260c67040358b2e 0xde2cb861901d6 0x183459e822d05b5) (w 0xf7c1f28bfd0866 0x2934399870f0eb6 0x122c01b80d10a2a 0x278c01980c1019e))) (q (q (w 0x6fc02287c5006a 0x11e427184f509ce 0xc9c00f82cd001a 0x1f8c00880e70062) (w 0xef430c80130f9e 0x1f842cb8001001e 0x7e0038003002e 0x1faa019c0030fbd)) (q (w 0xcc3138653003e 0x4407380170fc2 0x1c0008003001e 0xc0445e401f8062) (w 0x7c0098035802e 0x154c28e802a806f 0x7440fb830b03a2 0x7c00981248057)))) (q (q (q (w 0x1c2c3ab829c8027 0x33c3c4803b09ea 0x156c31385a50182 0x4c0c283a303ea) (w 0xdc30c83bd0b2e 0x39c0038031064e 0x4001800f0022 0x446a780e6800f)) (q (w 0x24c3e88001001e 0x3400380030bd2 0x1f4432f82cc8027 0x39c2f480070126) (w 0x4001800f0022 0x1ce438c401f801a 0x1ba460889c5054a 0x6c447685110a2a))) (q (q (w 0x1f0c60d87c504e2 0x1f3c1678a3d0fa6 0xb64009801f042a 0x1f8c00b87e108f2) (w 0x24c3e883270fae 0x39c00685e9000e 0x4001800f0022 0x24c16040138066)) (q (w 0x39c00685e9000e 0xc000800f0022 0x5c0008026803f 0x9e2c881f5001a) (w 0x13c1f9804b07b1 0x1af41c08237066e 0x1e7415480270dea 0x100c080819903aa)))))) (q (q (q (q (q (w 0xb3400d846f1a9e 0x164415b8d07003e 0xc9c019801303ea 0x1f843f187d70fa2) (w 0x4407382d9002e 0x24c0008003001e 0x4e00685e9000e 0x4c011865f0049)) (q (w 0x4001800f01ce 0x9d4009401b8022 0x4417c80e6803f 0x342f480070126) (w 0x960008003001e 0xc6199830f1159 0x19c123801f004a 0x1c049801101ce))) (q (q (w 0xc007800d0bd2 0x8c32f801b0002 0xc007801101ce 0x20a00dc0130002) (w 0x9dc5178c1f01da 0x27f468c8cd70a06 0xb3c10785d90fee 0x194123830f115a)) (q (w 0x3c008847901ce 0x1c04980010006 0x4c13a853f0bd2 0x246200fc01b001a) (w 0x39c00f80070ca6 0x4001800f0022 0x39c329801e8047 0x4001800f0022)))) (q (q (q (w 0x9c460f8832804b 0x5bc27e85030012 0x203c0e88cd718ae 0x11e407388c7147a) (w 0x4001800f0022 0x8c180846f003e 0x94009800d0036 0xc0401088bc8013)) (q (w 0x1c00b89110646 0x39c00f832704ea 0x4001800f0022 0x34009801b0012) (w 0x243c6c682b68047 0x9d400382d91226 0x44073801f064e 0x8c0008003001e))) (q (q (w 0x4c00d80090056 0x10c4024007801a 0xada012ca3d0fda 0x940928c55117e) (w 0xac00383230602 0x7c19380090046 0x11e4009801b04ea 0xb64006801101ce)) (q (w 0x1e0008003001e 0x1f4404984bd00f1 0x4007800d0bd2 0x1e2004c003000e) (w 0x4001800f0976 0x10544ed4011800e 0x5c00081c518ae 0x1902009c00d08de))))) (q (q (q (q (w 0x292c3cd84ab0ae6 0x1ba437686ef18ee 0x145c076834f153e 0x22b410780130106) (w 0x12f430f8065061e 0xb3400280e708f2 0x1c6d180290022 0xc00782470c32)) (q (w 0x1600483070002 0x20403c803101cd 0xc1c002863d04ea 0x3c03382470012) (w 0x1f62002c0010006 0xc00787eb040a 0x9d4004c0050002 0x44400582788023))) (q (q (w 0x3c102800b800a 0x4e00280010006 0x4400c810d12aa 0x2c00280e7064e) (w 0x4001800f000e 0x2c00980388017 0x12f43ec40098012 0xc0038001001e)) (q (w 0x1b8c1ce8c2e8017 0x6fc32280550f5a 0x5c60d852b1a0e 0x11bc23c87e9000a) (w 0x3c00487d91a62 0x2c3eb80070002 0xf62008c00d0006 0x1b2c3088c11005e)))) (q (q (q (w 0x1e7414c829f1896 0x188c0cc81d50702 0x31dc37981011a3e 0x1ba44c28d0713c6) (w 0x1f140d8833f11da 0x1f8c16c82cf0022 0x1f843ef855b0c32 0x1fa41938479002e)) (q (w 0x34c4201846f000a 0x1f5c000800f0fb2 0x3400380030016 0x2a9c1ec40118012) (w 0x300400e401387da 0x1d4c06786a7135e 0x285421282570b8a 0x9c3ab8013073a))) (q (q (w 0x443e782150b22 0x34c4193846f0806 0x2c3eb87d90fd2 0x1f843f187df0c32) (w 0xc00782d9002e 0x1c00480050002 0x43448f400b801a 0x1a403e83271452)) (q (w 0x4001800f0976 0x1c0058275000a 0x3c25e80148023 0x560008003000e) (w 0x247c3ff83250219 0x9d4002800f00d2 0x44166802b000e 0x2c00480010006))))))) (q (q (q (w 0xc8c0104019801a 0x5413a80171222 0xb3401580050f46 0x2400080030022) (w 0x20a200dc00d0016 0x243c6c8832311da 0x643d1801b021a 0x1c13a8005001e)) (q (w 0xc00882cd0056 0x3400580090002 0xc044594007802a 0x3e00a800b000e) (w 0xc040098c5505d5 0xd4007846f0806 0x1c51481250f46 0x9d400882cd0056))) (w 0xc00280090016 0xb40008017001a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  intro h64 h92 h122 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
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
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u128 := (R u124 (R u122 (R u92 Z3091 92) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3951,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R u101 Z1895 101),(R u57 Z2921 57)⟩,⟨⟨Z288,(R Z4026 u114 114),Z288,Z288⟩,(R u21 Z1142 21),(R u57 Z2080 57),Z3372⟩,⟨⟨Z550,(R Z4099 u126 126),Z550,Z550⟩,(R u124 (R u92 Z1430 92) 124),(R (R Z2380 u106 106) u126 126),Z3639⟩,⟨Z753,(R Z1627 u28 28),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3969,(R u1 Z42 1),(R u1 Z42 1)⟩,Z980,(R u101 Z1936 101),(R u57 Z3111 57)⟩,⟨⟨Z396,(R Z4043 u90 90),Z396,Z396⟩,Z1193,Z2191,Z3454⟩,⟨⟨Z580,(R Z4117 u106 106),Z580,Z580⟩,Z1507,Z2413,Z3707⟩,⟨Z783,Z1724,Z2700,Z3897⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1050 21),(R u101 Z1995 101),Z3237⟩,⟨⟨Z469,Z4060,Z469,Z469⟩,Z1224,Z2228,Z3512⟩,⟨⟨(R Z642 u5 5),Z4135,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1560,(R u64 Z2443 64),Z3759⟩,⟨Z806,Z1782,(R (R Z2801 u114 114) u126 126),Z3917⟩⟩,⟨⟨⟨Z161,Z4008,Z161,Z161⟩,(R u21 Z1081 21),Z2047,(R u64 Z3284 64)⟩,⟨⟨Z521,Z4078,Z521,Z521⟩,(R Z1313 u58 58),(R (R Z2325 u105 105) u125 125),Z3568⟩,⟨⟨Z696,Z4154,Z696,Z696⟩,Z1589,Z2547,Z3810⟩,⟨(R u21 (R u1 Z836 1) 21),Z1840,Z2850,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,Z941,Z1905,(R u57 Z2925 57)⟩,⟨⟨Z320,Z4030,Z320,Z320⟩,(R u85 Z1156 85),Z2132,Z3401⟩,⟨⟨Z556,(R Z4103 u106 106),Z556,Z556⟩,(R u124 (R u92 Z1440 92) 124),Z2388,Z3652⟩,⟨Z762,(R u92 Z1643 92),(R (R Z2645 u116 116) u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3973 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u101 Z1941 101),(R u64 Z3160 64)⟩,⟨⟨Z403,(R (R Z4048 u90 90) u126 126),Z403,Z403⟩,Z1199,Z2195,Z3465⟩,⟨⟨(R Z589 u28 28),(R (R Z4122 u106 106) u126 126),(R Z589 u28 28),(R Z589 u28 28)⟩,Z1515,Z2417,Z3713⟩,⟨Z788,Z1729,(R u37 (R u21 Z2720 21) 37),Z3902⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3993,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z474,Z4065,Z474,Z474⟩,Z1229,Z2236,Z3519⟩,⟨⟨Z648,Z4140,Z648,Z648⟩,Z1566,Z2465,Z3775⟩,⟨Z812,Z1797,Z2812,Z3921⟩⟩,⟨⟨⟨Z176,(R Z4014 u126 126),Z176,Z176⟩,(R u85 Z1105 85),Z2051,Z3321⟩,⟨⟨Z529,(R Z4082 u106 106),Z529,Z529⟩,(R Z1362 u28 28),Z2336,Z3574⟩,⟨⟨Z719,Z4160,Z719,Z719⟩,Z1596,(R Z2563 u58 58),Z3821⟩,⟨(R u85 (R u65 Z862 65) 85),Z1844,Z2859,(R Z3938 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,Z946,(R u37 Z1910 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z335,(R Z4035 u90 90),Z335,Z335⟩,(R u85 Z1168 85),(R Z2141 u58 58),Z3432⟩,⟨⟨Z560,Z4107,Z560,Z560⟩,(R u21 Z1452 21),Z2395,Z3658⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),Z2651,Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3979 u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1011 u28 28),(R u37 Z1960 37),Z3168⟩,⟨⟨(R u1 Z421 1),Z4052,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1206,(R (R Z2218 u105 105) u108 108),Z3491⟩,⟨⟨(R u92 Z599 92),Z4126,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1519,Z2424,Z3719⟩,⟨Z793,Z1751,Z2764,Z3906⟩⟩,⟨⟨⟨Z149,Z3997,Z149,Z149⟩,(R u85 Z1068 85),Z2022,(R u64 Z3267 64)⟩,⟨⟨Z481,Z4069,Z481,Z481⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3525⟩,⟨⟨(R Z666 u69 69),(R Z4144 u114 114),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1573,(R Z2483 u108 108),Z3782⟩,⟨Z816,Z1808,Z2829,Z3925⟩⟩,⟨⟨⟨Z183,Z4018,Z183,Z183⟩,(R u85 Z1110 85),Z2055,Z3327⟩,⟨⟨Z534,Z4086,Z534,Z534⟩,(R Z1366 u28 28),Z2342,Z3610⟩,⟨⟨Z724,(R Z4167 u126 126),Z724,Z724⟩,Z1600,Z2604,Z3830⟩,⟨Z896,(R (R Z1868 u108 108) u116 116),(R u64 Z2874 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3965,(R u1 Z36 1),(R u1 Z36 1)⟩,Z959,(R u101 Z1932 101),(R u57 Z3013 57)⟩,⟨⟨Z365,(R (R Z4039 u90 90) u106 106),Z365,Z365⟩,Z1182,Z2177,Z3439⟩,⟨⟨Z565,Z4113,Z565,Z565⟩,(R u85 Z1487 85),Z2406,Z3665⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2659,Z3885⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3983 u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 Z1020 92),(R u101 Z1985 101),Z3178⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,Z1218,(R (R Z2222 u105 105) u123 123),Z3505⟩,⟨⟨Z618,(R Z4131 u126 126),Z618,Z618⟩,Z1554,Z2428,Z3746⟩,⟨Z797,Z1770,Z2771,(R Z3910 u114 114)⟩⟩,⟨⟨⟨Z156,(R Z4001 u114 114),Z156,Z156⟩,(R u21 Z1077 21),Z2042,(R u64 Z3274 64)⟩,⟨⟨Z516,Z4073,Z516,Z516⟩,Z1296,(R u37 Z2296 37),Z3546⟩,⟨⟨Z671,Z4149,Z671,Z671⟩,Z1585,(R (R Z2487 u108 108) u128 128),Z3787⟩,⟨Z821,Z1817,Z2839,(R Z3929 u106 106)⟩⟩,⟨⟨⟨Z188,Z4022,Z188,Z188⟩,(R u21 Z1131 21),(R u57 Z2067 57),Z3339⟩,⟨⟨Z543,Z4090,Z543,Z543⟩,(R u92 Z1375 92),Z2353,Z3619⟩,⟨Z740,Z1608,Z2618,Z3839⟩,⟨Z901,(R u101 Z1889 101),(R (R Z2910 u116 116) u128 128),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z933 u90 90) u114 114),(R u101 Z1896 101),(R u57 Z2922 57)⟩,⟨⟨Z291,Z4027,Z291,Z291⟩,(R u21 Z1143 21),(R u57 Z2083 57),Z3375⟩,⟨⟨Z551,(R Z4100 u126 126),Z551,Z551⟩,(R u92 Z1437 92),Z2382,Z3641⟩,⟨Z756,(R u92 Z1633 92),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3970 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z983,(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨⟨Z400,(R Z4044 u90 90),Z400,Z400⟩,Z1194,Z2192,Z3456⟩,⟨⟨(R Z586 u28 28),(R Z4118 u106 106),(R Z586 u28 28),(R Z586 u28 28)⟩,Z1511,Z2414,Z3708⟩,⟨Z784,Z1726,(R u37 (R u21 Z2710 21) 37),Z3899⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3988,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),Z3257⟩,⟨⟨Z471,Z4061,Z471,Z471⟩,Z1226,Z2230,Z3514⟩,⟨⟨(R Z644 u5 5),Z4136,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1561,(R u64 Z2445 64),Z3763⟩,⟨Z807,Z1785,(R (R Z2804 u114 114) u126 126),Z3918⟩⟩,⟨⟨⟨Z164,Z4009,Z164,Z164⟩,(R u21 Z1082 21),Z2048,Z3317⟩,⟨⟨Z522,Z4079,Z522,Z522⟩,(R (R Z1314 u28 28) u58 58),Z2329,Z3569⟩,⟨⟨Z697,Z4155,Z697,Z697⟩,Z1591,Z2551,Z3813⟩,⟨(R u21 (R u1 Z842 1) 21),Z1841,Z2855,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨⟨(R Z326 u5 5),(R Z4032 u126 126),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1159 85),Z2135,Z3403⟩,⟨⟨Z557,Z4104,Z557,Z557⟩,(R u92 (R Z1441 u90 90) 92),Z2389,Z3653⟩,⟨Z763,(R u92 Z1649 92),(R (R Z2646 u113 113) u123 123),Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,Z990,Z1957,(R u64 Z3161 64)⟩,⟨⟨Z404,(R Z4049 u90 90),Z404,Z404⟩,Z1200,Z2196,Z3467⟩,⟨⟨(R Z590 u28 28),(R Z4123 u106 106),(R Z590 u28 28),(R Z590 u28 28)⟩,Z1516,Z2418,Z3715⟩,⟨Z789,Z1732,(R u101 (R u85 Z2736 85) 101),Z3903⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1064 85),Z2011,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z475,Z4066,Z475,Z475⟩,Z1230,Z2238,Z3521⟩,⟨⟨Z651,(R Z4141 u114 114),Z651,Z651⟩,Z1570,Z2470,Z3776⟩,⟨Z813,Z1799,Z2823,Z3922⟩⟩,⟨⟨⟨Z177,Z4015,Z177,Z177⟩,(R u85 Z1106 85),Z2052,Z3322⟩,⟨⟨Z530,Z4083,Z530,Z530⟩,(R Z1363 u28 28),Z2339,Z3577⟩,⟨⟨Z720,Z4161,Z720,Z720⟩,Z1597,(R Z2565 u58 58),Z3823⟩,⟨(R u85 (R u65 Z868 65) 85),Z1848,(R u64 Z2861 64),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,(R u37 Z1911 37),(R u57 Z3010 57)⟩,⟨⟨(R Z349 u69 69),(R Z4036 u90 90),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R Z2142 u58 58),Z3433⟩,⟨⟨Z561,Z4108,Z561,Z561⟩,(R u21 Z1461 21),Z2399,Z3660⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),Z2653,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3980,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1013 u28 28),(R u37 Z1961 37),(R u64 Z3172 64)⟩,⟨⟨Z429,Z4053,Z429,Z429⟩,Z1215,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3495⟩,⟨⟨(R u92 Z605 92),Z4127,(R u92 Z605 92),(R u92 Z605 92)⟩,Z1529,Z2425,Z3721⟩,⟨Z794,(R (R Z1762 u106 106) u114 114),Z2765,(R Z3907 u106 106)⟩⟩,⟨⟨⟨Z150,Z3998,Z150,Z150⟩,(R u85 Z1073 85),Z2028,(R u64 Z3268 64)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4070,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,(R u57 Z1245 57),(R u37 Z2285 37),Z3539⟩,⟨⟨(R Z668 u69 69),(R (R Z4146 u114 114) u126 126),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1577,(R (R Z2484 u108 108) u128 128),Z3783⟩,⟨Z817,Z1811,Z2830,Z3926⟩⟩,⟨⟨⟨Z185,Z4019,Z185,Z185⟩,(R u85 Z1112 85),Z2056,Z3328⟩,⟨⟨Z539,(R Z4087 u114 114),Z539,Z539⟩,Z1367,Z2345,Z3614⟩,⟨Z725,Z1602,Z2606,Z3833⟩,⟨Z897,(R (R Z1869 u108 108) u116 116),Z2882,(R Z3944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3966,(R u1 Z37 1),(R u1 Z37 1)⟩,Z962,(R u101 Z1933 101),(R u57 Z3014 57)⟩,⟨⟨Z374,(R Z4040 u90 90),Z374,Z374⟩,Z1187,Z2179,Z3445⟩,⟨⟨Z566,(R Z4114 u106 106),Z566,Z566⟩,(R (R Z1496 u89 89) u125 125),Z2409,Z3666⟩,⟨Z778,(R u101 (R u65 Z1698 65) 101),Z2660,Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3984 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1023 92),(R u101 Z1986 101),(R Z3183 u58 58)⟩,⟨⟨Z462,(R Z4057 u114 114),Z462,Z462⟩,Z1221,Z2224,Z3508⟩,⟨⟨Z619,Z4132,Z619,Z619⟩,Z1556,Z2429,Z3749⟩,⟨Z801,Z1771,Z2777,Z3911⟩⟩,⟨⟨⟨Z158,(R Z4002 u114 114),Z158,Z158⟩,(R u21 Z1078 21),Z2043,(R u64 Z3278 64)⟩,⟨⟨Z518,Z4074,Z518,Z518⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2304 101),Z3563⟩,⟨⟨Z675,Z4150,Z675,Z675⟩,Z1586,(R u57 Z2490 57),Z3789⟩,⟨Z822,Z1818,Z2840,Z3930⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4023 u106 106),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1133 21),(R u57 Z2070 57),Z3341⟩,⟨⟨Z545,Z4092,Z545,Z545⟩,(R (R Z1393 u89 89) u123 123),Z2359,Z3620⟩,⟨Z743,Z1609,Z2619,Z3840⟩,⟨Z903,(R u101 Z1890 101),(R (R Z2911 u116 116) u128 128),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3953 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z934 u90 90) u114 114),(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨(R Z298 u69 69),Z4028,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),Z2118,Z3385⟩,⟨⟨Z554,Z4101,Z554,Z554⟩,(R u124 (R u92 Z1438 92) 124),Z2383,Z3645⟩,⟨Z757,(R u92 Z1637 92),(R (R Z2643 u113 113) u116 116),Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3971,(R u1 Z44 1),(R u1 Z44 1)⟩,Z985,(R u101 Z1938 101),(R u57 Z3117 57)⟩,⟨⟨Z401,(R Z4045 u90 90),Z401,Z401⟩,Z1195,Z2193,Z3458⟩,⟨⟨Z587,(R Z4119 u106 106),Z587,Z587⟩,Z1512,Z2415,Z3710⟩,⟨Z785,Z1727,(R u37 (R u21 Z2716 21) 37),Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3991,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u101 Z1997 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z472,(R Z4063 u126 126),Z472,Z472⟩,Z1227,Z2232,Z3515⟩,⟨⟨Z645,Z4137,Z645,Z645⟩,Z1563,Z2457,Z3769⟩,⟨Z810,Z1788,Z2806,Z3919⟩⟩,⟨⟨⟨Z173,Z4010,Z173,Z173⟩,(R u21 Z1085 21),Z2049,Z3318⟩,⟨⟨Z525,Z4080,Z525,Z525⟩,Z1341,Z2330,Z3570⟩,⟨⟨Z701,(R Z4158 u126 126),Z701,Z701⟩,Z1592,Z2557,Z3817⟩,⟨(R u21 (R u1 Z847 1) 21),Z1842,Z2856,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3959 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,(R u37 Z1907 37),(R u57 Z2927 57)⟩,⟨⟨Z331,Z4033,Z331,Z331⟩,(R u85 Z1166 85),(R Z2138 u58 58),Z3412⟩,⟨⟨Z558,Z4105,Z558,Z558⟩,Z1447,Z2392,Z3654⟩,⟨Z767,(R Z1656 u128 128),Z2648,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3975,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,Z1958,Z3166⟩,⟨⟨Z405,Z4050,Z405,Z405⟩,Z1201,Z2214,Z3471⟩,⟨⟨(R Z591 u28 28),Z4124,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1517,Z2420,Z3716⟩,⟨Z790,Z1734,(R u101 (R u85 Z2742 85) 101),Z3904⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3995 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1065 85),Z2016,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z478,Z4067,Z478,Z478⟩,Z1231,Z2241,Z3522⟩,⟨⟨Z657,(R Z4142 u114 114),Z657,Z657⟩,Z1571,Z2476,Z3778⟩,⟨Z814,Z1800,Z2824,(R Z3923 u90 90)⟩⟩,⟨⟨⟨Z180,Z4016,Z180,Z180⟩,(R u85 Z1107 85),Z2053,Z3323⟩,⟨⟨Z531,Z4084,Z531,Z531⟩,(R Z1364 u28 28),Z2340,Z3578⟩,⟨⟨Z721,(R Z4163 u126 126),Z721,Z721⟩,Z1598,(R Z2567 u58 58),Z3828⟩,⟨Z883,(R (R Z1865 u108 108) u116 116),Z2863,Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3963,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z956,(R u37 Z1913 37),(R u57 Z3011 57)⟩,⟨⟨(R Z352 u69 69),(R Z4037 u90 90),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),(R Z2143 u58 58),Z3436⟩,⟨⟨Z562,Z4110,Z562,Z562⟩,(R u21 Z1467 21),Z2400,Z3661⟩,⟨Z773,(R u37 (R u1 Z1677 1) 37),Z2654,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3981,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u28 28),(R u37 Z1969 37),(R u64 Z3173 64)⟩,⟨⟨(R u65 Z443 65),(R Z4054 u106 106),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3500⟩,⟨⟨(R u92 Z608 92),Z4128,(R u92 Z608 92),(R u92 Z608 92)⟩,Z1540,Z2426,Z3722⟩,⟨Z795,(R (R Z1763 u106 106) u114 114),Z2768,Z3908⟩⟩,⟨⟨⟨Z151,Z3999,Z151,Z151⟩,(R u85 (R Z1075 u69 69) 85),Z2029,(R u64 Z3272 64)⟩,⟨⟨Z512,(R Z4071 u114 114),Z512,Z512⟩,(R u57 Z1248 57),(R u37 Z2287 37),Z3540⟩,⟨⟨(R Z669 u69 69),(R Z4147 u114 114),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1582,(R Z2485 u128 128),Z3784⟩,⟨Z818,Z1813,Z2837,Z3927⟩⟩,⟨⟨⟨Z186,Z4020,Z186,Z186⟩,Z1128,Z2057,Z3331⟩,⟨⟨Z541,(R Z4088 u114 114),Z541,Z541⟩,(R u92 Z1372 92),Z2346,Z3615⟩,⟨Z727,Z1604,Z2615,Z3835⟩,⟨Z898,(R (R Z1870 u108 108) u116 116),(R (R Z2906 u116 116) u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3967,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u101 Z1934 101),(R u57 Z3015 57)⟩,⟨⟨Z378,(R Z4041 u90 90),Z378,Z378⟩,Z1189,Z2187,Z3446⟩,⟨⟨Z570,(R Z4115 u106 106),Z570,Z570⟩,Z1500,Z2411,Z3668⟩,⟨Z780,Z1712,Z2663,Z3895⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1032 92),(R u101 Z1987 101),Z3211⟩,⟨⟨Z463,Z4058,Z463,Z463⟩,Z1222,Z2225,Z3509⟩,⟨⟨Z621,(R Z4133 u114 114),Z621,Z621⟩,Z1558,Z2434,Z3752⟩,⟨Z804,Z1773,Z2795,Z3914⟩⟩,⟨⟨⟨Z159,Z4003,Z159,Z159⟩,(R u21 Z1079 21),Z2045,(R u64 Z3279 64)⟩,⟨⟨Z519,Z4075,Z519,Z519⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2311 101),Z3564⟩,⟨⟨Z678,(R Z4152 u126 126),Z678,Z678⟩,Z1587,Z2511,Z3791⟩,⟨Z823,Z1822,Z2841,Z3931⟩⟩,⟨⟨⟨Z284,Z4024,Z284,Z284⟩,(R u21 Z1140 21),(R u57 Z2074 57),Z3351⟩,⟨⟨Z546,Z4095,Z546,Z546⟩,(R u124 (R u92 Z1427 92) 124),Z2370,Z3632⟩,⟨Z747,(R u64 Z1616 64),Z2620,Z3841⟩,⟨Z906,(R u101 Z1891 101),(R u57 Z2919 57),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,Z936,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57)⟩,⟨⟨Z300,Z4029,Z300,Z300⟩,Z1154,Z2128,Z3399⟩,⟨⟨Z555,Z4102,Z555,Z555⟩,(R u124 (R u92 Z1439 92) 124),Z2387,Z3649⟩,⟨Z761,(R u92 Z1638 92),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3972,(R u1 Z45 1),(R u1 Z45 1)⟩,Z988,(R u101 Z1939 101),(R u57 Z3124 57)⟩,⟨⟨Z402,(R Z4046 u90 90),Z402,Z402⟩,Z1196,Z2194,Z3463⟩,⟨⟨(R Z588 u28 28),(R Z4120 u106 106),(R Z588 u28 28),(R Z588 u28 28)⟩,Z1513,Z2416,Z3712⟩,⟨Z787,Z1728,(R u37 (R u21 Z2719 21) 37),(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1061 85),(R u101 Z1998 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z473,Z4064,Z473,Z473⟩,Z1228,Z2234,Z3517⟩,⟨⟨Z647,(R Z4139 u126 126),Z647,Z647⟩,Z1565,Z2463,Z3774⟩,⟨Z811,Z1796,Z2811,Z3920⟩⟩,⟨⟨⟨Z174,(R Z4013 u126 126),Z174,Z174⟩,(R u21 Z1086 21),Z2050,Z3319⟩,⟨⟨Z528,(R Z4081 u106 106),Z528,Z528⟩,Z1358,Z2335,Z3572⟩,⟨⟨Z718,(R Z4159 u126 126),Z718,Z718⟩,Z1595,(R Z2562 u58 58),Z3820⟩,⟨(R u21 (R u1 Z849 1) 21),Z1843,Z2858,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3960,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,(R u37 Z1908 37),(R u57 Z2928 57)⟩,⟨⟨Z334,(R Z4034 u90 90),Z334,Z334⟩,(R u85 Z1167 85),(R Z2140 u58 58),Z3427⟩,⟨⟨Z559,(R Z4106 u114 114),Z559,Z559⟩,(R u21 Z1449 21),Z2394,Z3656⟩,⟨Z770,Z1659,Z2650,Z3878⟩⟩,⟨⟨⟨Z88,Z3977,Z88,Z88⟩,(R Z1010 u28 28),(R u37 Z1959 37),Z3167⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1205,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3488⟩,⟨⟨(R u92 Z597 92),(R Z4125 u114 114),(R u92 Z597 92),(R u92 Z597 92)⟩,Z1518,Z2421,Z3718⟩,⟨Z791,Z1735,Z2753,Z3905⟩⟩,⟨⟨⟨Z141,(R Z3996 u106 106),Z141,Z141⟩,(R u85 Z1066 85),Z2018,(R u64 Z3266 64)⟩,⟨⟨Z479,(R Z4068 u106 106),Z479,Z479⟩,(R u57 Z1239 57),Z2276,Z3524⟩,⟨⟨(R Z665 u69 69),(R Z4143 u114 114),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1572,(R (R Z2482 u108 108) u128 128),Z3780⟩,⟨Z815,Z1801,Z2825,Z3924⟩⟩,⟨⟨⟨Z182,(R Z4017 u90 90),Z182,Z182⟩,(R u85 Z1108 85),Z2054,Z3325⟩,⟨⟨Z532,Z4085,Z532,Z532⟩,(R Z1365 u28 28),Z2341,Z3579⟩,⟨⟨Z723,Z4164,Z723,Z723⟩,Z1599,Z2594,Z3829⟩,⟨Z894,(R Z1867 u116 116),(R u64 Z2868 64),Z3942⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3964 u90 90),Z35,Z35⟩,Z957,(R u37 Z1915 37),(R u57 Z3012 57)⟩,⟨⟨Z353,(R Z4038 u90 90),Z353,Z353⟩,(R u85 Z1171 85),Z2170,Z3437⟩,⟨⟨Z563,(R Z4112 u126 126),Z563,Z563⟩,(R u85 Z1481 85),Z2401,Z3663⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),Z2657,Z3883⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1015 u28 28),(R u37 Z1970 37),(R u64 Z3174 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4055,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1217,(R (R Z2221 u108 108) u123 123),Z3501⟩,⟨⟨(R Z613 u108 108),Z4129,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1553,Z2427,Z3724⟩,⟨Z796,Z1765,Z2770,Z3909⟩⟩,⟨⟨⟨Z155,Z4000,Z155,Z155⟩,Z1076,Z2030,(R u64 Z3273 64)⟩,⟨⟨Z515,Z4072,Z515,Z515⟩,(R u57 Z1251 57),(R u37 Z2291 37),Z3545⟩,⟨⟨(R Z670 u69 69),Z4148,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1583,(R (R Z2486 u108 108) u128 128),Z3786⟩,⟨Z819,Z1814,Z2838,Z3928⟩⟩,⟨⟨⟨Z187,Z4021,Z187,Z187⟩,(R u21 Z1130 21),Z2060,Z3337⟩,⟨⟨Z542,Z4089,Z542,Z542⟩,(R u92 Z1373 92),Z2348,Z3616⟩,⟨Z734,Z1606,Z2616,Z3837⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),(R (R Z2907 u116 116) u128 128),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3968,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R u101 Z1935 101),(R u57 Z3106 57)⟩,⟨⟨Z386,(R (R Z4042 u90 90) u114 114),Z386,Z386⟩,Z1190,Z2188,Z3447⟩,⟨⟨Z574,(R (R Z4116 u106 106) u114 114),Z574,Z574⟩,Z1501,Z2412,Z3670⟩,⟨Z782,Z1723,Z2666,Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1038 u116 116),(R u101 Z1988 101),(R u64 Z3221 64)⟩,⟨⟨Z465,Z4059,Z465,Z465⟩,Z1223,Z2227,Z3510⟩,⟨⟨Z622,Z4134,Z622,Z622⟩,Z1559,Z2435,Z3756⟩,⟨Z805,Z1774,(R (R Z2800 u114 114) u126 126),(R Z3916 u126 126)⟩⟩,⟨⟨⟨Z160,Z4004,Z160,Z160⟩,(R u21 Z1080 21),Z2046,(R u64 Z3280 64)⟩,⟨⟨Z520,(R Z4077 u126 126),Z520,Z520⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),Z3566⟩,⟨⟨Z694,Z4153,Z694,Z694⟩,Z1588,Z2542,Z3792⟩,⟨Z824,Z1839,Z2849,(R Z3932 u114 114)⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,(R u21 Z1141 21),(R u57 Z2076 57),Z3353⟩,⟨⟨Z547,Z4096,Z547,Z547⟩,(R u124 (R u92 Z1429 92) 124),(R (R Z2376 u106 106) u126 126),Z3635⟩,⟨Z751,(R u64 Z1622 64),Z2639,Z3854⟩,⟨Z908,(R u101 Z1894 101),(R u57 Z2920 57),(R Z3950 u106 106)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
