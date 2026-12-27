import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s1399935 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12416622761) (lf 2023609) (lf 141838207991812)) (node (lf 117108525670547) (lf 1044953874766020804) (lf 3244363) (lf 117108525670547)) (node (lf 86441664369572614550765582) (lf 5973401685) (lf 1277980) (lf 86441664369572614550765582)) (node (lf 15906218149) (lf 9076870068535266394278) (lf 15906218149) (lf 15906218149))) (node (node (lf 1543577607) (lf 4094074909) (lf 3227907) (lf 1543577607)) (node (lf 47830433718291) (lf 15906611405) (lf 3408225) (lf 47830433718291)) (node (lf 1351717) (lf 1810525) (lf 1351717) (lf 1351717)) (node (lf 1466419) (lf 15906472108) (lf 1466419) (lf 1466419))) (node (node (lf 10268778629) (lf 12819292319) (lf 3522847) (lf 10268778629)) (node (lf 118209782161559) (lf 1728595) (lf 3162479) (lf 118209782161559)) (node (lf 30239724216359) (lf 778327) (lf 30239724216359) (lf 30239724216359)) (node (lf 93091568007182266614972436) (lf 2007219) (lf 93091568007182266614972436) (lf 93091568007182266614972436))) (node (node (lf 1543675923) (lf 14295867589) (lf 3359031) (lf 1543675923)) (node (lf 7969822186296669536392) (lf 8117540287063797563540) (lf 3539325) (lf 7969822186296669536392)) (node (lf 89464347826477860678582280) (lf 107598678076773038304280644) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9076653869361651925142) (lf 2007253) (lf 9076653869361651925142) (lf 9076653869361651925142)))) (node (node (node (lf 1409359877) (lf 1515689) (lf 1777849) (lf 1409359877)) (node (lf 117108525703317) (lf 1044953874766004360) (lf 3293521) (lf 117108525703317)) (node (lf 2214846493) (lf 14564384981) (lf 100067638165556) (lf 2214846493)) (node (lf 4228243495) (lf 1908841) (lf 4228243495) (lf 4228243495))) (node (node (lf 10134560903) (lf 12685058221) (lf 3350935) (lf 10134560903)) (node (lf 30238247673863) (lf 7449747535) (lf 3539297) (lf 30238247673863)) (node (lf 55528894308389) (lf 761941) (lf 55528894308389) (lf 55528894308389)) (node (lf 3691405331) (lf 1648378493358686254) (lf 3691405331) (lf 3691405331))) (node (node (lf 24740957921293) (lf 1564861) (lf 3522857) (lf 24740957921293)) (node (lf 118209782210711) (lf 6107619411) (lf 3359091) (lf 118209782210711)) (node (lf 56628540203047) (lf 6376054815) (lf 56628540203047) (lf 56628540203047)) (node (lf 9002857885867424759972) (lf 2023603) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 29138736029715) (lf 1026937276964839556) (lf 3506487) (lf 29138736029715)) (node (lf 50029859676187) (lf 1761367) (lf 3441023) (lf 50029859676187)) (node (lf 8560118009301034107016) (lf 9003074085041039229124) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 31339772813353) (lf 16443416757) (lf 31339772813353) (lf 31339772813353)))) (node (node (node (lf 9463472261) (lf 4228358203) (lf 208914994790460) (lf 9463472261)) (node (lf 99516339626117) (lf 1695949) (lf 3490133) (lf 99516339626117)) (node (lf 2214830105) (lf 14564384921) (lf 117661971955796) (lf 2214830105)) (node (lf 16040452263) (lf 1908967) (lf 16040452263) (lf 16040452263))) (node (node (lf 13356032135) (lf 4228341815) (lf 3383707) (lf 13356032135)) (node (lf 47832446984199) (lf 14966989007) (lf 3457381) (lf 47832446984199)) (node (lf 99517413531813) (lf 6241820701) (lf 99517413531813) (lf 99517413531813)) (node (lf 12148170899) (lf 958515) (lf 12148170899) (lf 12148170899))) (node (node (lf 25840603766799) (lf 1548449) (lf 3326251) (lf 25840603766799)) (node (lf 31338296188949) (lf 14698586323) (lf 3449251) (lf 31338296188949)) (node (lf 819750800968704134) (lf 1585318752055590944) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 93694038668630720082395158) (lf 9224480056518695862450) (lf 93694038668630720082395158) (lf 93694038668630720082395158))) (node (node (lf 29138736029701) (lf 1468220762757849094) (lf 3547567) (lf 29138736029701)) (node (lf 85837127663781805736280084) (lf 103367511405016791359471638) (lf 85772107743256) (lf 85837127663781805736280084)) (node (lf 1532079) (lf 9003074085041038983332) (lf 1532079) (lf 1532079)) (node (lf 1405154423310975000) (lf 7986798647) (lf 1405154423310975000) (lf 1405154423310975000)))) (node (node (node (lf 11074117765) (lf 1548349) (lf 210014640652350) (lf 11074117765)) (node (lf 7822122132367603810436) (lf 7315529805) (lf 3490135) (lf 7822122132367603810436)) (node (lf 10805829777) (lf 1777817) (lf 1884262) (lf 10805829777)) (node (lf 11879702673) (lf 1941613) (lf 11879702673) (lf 11879702673))) (node (node (lf 9731907719) (lf 4228243487) (lf 3473689) (lf 9731907719)) (node (lf 87421443301511) (lf 5436448785) (lf 3424615) (lf 87421443301511)) (node (lf 1026915284316102788) (lf 121510666272924) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 33538930286613) (lf 13651122103079349665842) (lf 33538930286613) (lf 33538930286613))) (node (node (lf 113810124972175) (lf 1613893) (lf 3424565) (lf 113810124972175)) (node (lf 84628054252200188107194376) (lf 102762089264516544363790356) (lf 3416479) (lf 84628054252200188107194376)) (node (lf 1384489) (lf 15504023779) (lf 1384489) (lf 1384489)) (node (lf 93696104730989123407757334) (lf 7852564565) (lf 93696104730989123407757334) (lf 93696104730989123407757334))) (node (node (lf 86321931657363) (lf 15503909063) (lf 3342661) (lf 86321931657363)) (node (lf 6936696433977169445004) (lf 9076798002144061571222) (lf 125354526933016) (lf 6936696433977169445004)) (node (lf 7315365933) (lf 108203214755541699262988326) (lf 7315365933) (lf 7315365933)) (node (lf 12416639129) (lf 2023607) (lf 12416639129) (lf 12416639129))))) (node (node (node (node (lf 1204359) (lf 1515701) (lf 2007257) (lf 1204359)) (node (lf 117110136283283) (lf 972891882010476680) (lf 3293515) (lf 117110136283283)) (node (lf 8191210140627843104910) (lf 48934106603545) (lf 117658348077086) (lf 8191210140627843104910)) (node (lf 3288719399) (lf 8781695141208057757862) (lf 3288719399) (lf 3288719399))) (node (node (lf 4764803079) (lf 4094009373) (lf 3252619) (lf 4764803079)) (node (lf 17044108140551) (lf 14832738445) (lf 3440993) (lf 17044108140551)) (node (lf 29140078370853) (lf 6241869909) (lf 29140078370853) (lf 29140078370853)) (node (lf 3691421747) (lf 1957999) (lf 3691421747) (lf 3691421747))) (node (node (lf 11342520453) (lf 12819226783) (lf 3375401) (lf 11342520453)) (node (lf 118208171532435) (lf 5839167571) (lf 3309935) (lf 118208171532435)) (node (lf 30239321546759) (lf 6376054815) (lf 30239321546759) (lf 30239321546759)) (node (lf 93091568025196665124454420) (lf 2056439) (lf 93091568025196665124454420) (lf 93091568025196665124454420))) (node (node (lf 10134659219) (lf 15369674949) (lf 3408183) (lf 10134659219)) (node (lf 7969822190145161576584) (lf 9003002018649834406036) (lf 3359103) (lf 7969822190145161576584)) (node (lf 89464347826477860678565896) (lf 107598678076773038304280612) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9076626847213796245654) (lf 2007221) (lf 9076626847213796245654) (lf 9076626847213796245654)))) (node (node (node (lf 4630585349) (lf 1515673) (lf 1108019664322756792) (lf 4630585349)) (node (lf 99516071190661) (lf 745549) (lf 3375445) (lf 99516071190661)) (node (lf 18144022437905) (lf 14564384981) (lf 117659824472116) (lf 18144022437905)) (node (lf 7449600047) (lf 57731273498665) (lf 7449600047) (lf 7449600047))) (node (node (lf 11208302727) (lf 12685058205) (lf 3416479) (lf 11208302727)) (node (lf 47832447000599) (lf 6375989319) (lf 3375461) (lf 47832447000599)) (node (lf 55528088969221) (lf 761933) (lf 55528088969221) (lf 55528088969221)) (node (lf 3959840787) (lf 16040706222) (lf 3959840787) (lf 3959840787))) (node (node (lf 42333143965709) (lf 1564833) (lf 3162411) (lf 42333143965709)) (node (lf 118209782145159) (lf 5839151123) (lf 3391859) (lf 118209782145159)) (node (lf 56628540137479) (lf 122609976598687) (lf 56628540137479) (lf 56628540137479)) (node (lf 9002857885867424759956) (lf 1859795) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 46730922074131) (lf 1630279) (lf 3522871) (lf 46730922074131)) (node (lf 87421711769747) (lf 103367511432038939215151174) (lf 3506559) (lf 87421711769747)) (node (lf 163831125229612) (lf 9003074085041039229092) (lf 163831125229612) (lf 163831125229612)) (node (lf 31339772813337) (lf 974951) (lf 31339772813337) (lf 31339772813337)))) (node (node (node (lf 10000343173) (lf 4094124083) (lf 208914994659388) (lf 10000343173)) (node (lf 117108525670533) (lf 1794255) (lf 3359063) (lf 117108525670533)) (node (lf 2214797329) (lf 1777877) (lf 1736788) (lf 2214797329)) (node (lf 1450033) (lf 1908965) (lf 1450033) (lf 1450033))) (node (node (lf 22541666164743) (lf 4228341791) (lf 3375385) (lf 22541666164743)) (node (lf 87421443301523) (lf 16040730831) (lf 3506533) (lf 87421443301523)) (node (lf 99517145063557) (lf 121510733455517) (lf 99517145063557) (lf 99517145063557)) (node (lf 12550856883) (lf 974931) (lf 12550856883) (lf 12550856883))) (node (node (lf 43432789811215) (lf 1515681) (lf 3178801) (lf 43432789811215)) (node (lf 84628054252200188107210772) (lf 14295916691) (lf 3187075) (lf 84628054252200188107210772)) (node (lf 1035927981531660455) (lf 1585318751787155488) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 93696104730989123407855654) (lf 958565) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 46730922074117) (lf 1468229558850871302) (lf 3178821) (lf 46730922074117)) (node (lf 85837127663781805736230924) (lf 103367511432038939215052822) (lf 92369177608216) (lf 85837127663781805736230924)) (node (lf 12483674284) (lf 1892455) (lf 12483674284) (lf 12483674284)) (node (lf 12416639157) (lf 7986667575) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 11074183301) (lf 4094124085) (lf 210014640521278) (lf 11074183301)) (node (lf 1237015) (lf 6241755205) (lf 3539287) (lf 1237015)) (node (lf 10805813401) (lf 16846135515) (lf 10805813401) (lf 10805813401)) (node (lf 11879686313) (lf 7315693645) (lf 11879686313) (lf 11879686313))) (node (node (lf 10268778631) (lf 12819325111) (lf 3490073) (lf 10268778631)) (node (lf 100615985504407) (lf 1513254010252525584) (lf 3457383) (lf 100615985504407)) (node (lf 1026919682362613892) (lf 1826911) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 93089501971846011145191444) (lf 2023669) (lf 93089501971846011145191444) (lf 93089501971846011145191444))) (node (node (lf 6493974569610265067656) (lf 55531042086981) (lf 3473717) (lf 6493974569610265067656)) (node (lf 88520954929301) (lf 102762974726248130400632852) (lf 3441021) (lf 88520954929301)) (node (lf 22542605918217) (lf 15436906723) (lf 22542605918217) (lf 22542605918217)) (node (lf 93696104730988573316399126) (lf 7852564533) (lf 93696104730988573316399126) (lf 93696104730988573316399126))) (node (node (lf 99516071190675) (lf 14430036103) (lf 3227975) (lf 99516071190675)) (node (lf 8117414157133615939732) (lf 9076770979996205891734) (lf 1245208) (lf 8117414157133615939732)) (node (lf 11879686309) (lf 128108608413863) (lf 11879686309) (lf 11879686309)) (node (lf 1515703) (lf 16577781975) (lf 1515703) (lf 1515703))))) (node (node (node (node (lf 9798992004) (lf 12416622761) (lf 2007225) (lf 9798992004)) (node (lf 86321931657349) (lf 1044953874094915720) (lf 3342667) (lf 86321931657349)) (node (lf 1318945) (lf 5973401625) (lf 1294366) (lf 1318945)) (node (lf 4228259887) (lf 9076843046387410583718) (lf 4228259887) (lf 4228259887))) (node (node (lf 2617434119) (lf 11658617006051033448476) (lf 3293443) (lf 2617434119)) (node (lf 30238650343447) (lf 1695823) (lf 3490145) (lf 30238650343447)) (node (lf 55528357437477) (lf 761947) (lf 55528357437477) (lf 55528357437477)) (node (lf 3959857203) (lf 7449927759) (lf 3959857203) (lf 3959857203))) (node (node (lf 11342585993) (lf 105015911309471) (lf 3408169) (lf 11342585993)) (node (lf 100615985488007) (lf 6107603027) (lf 3342703) (lf 100615985488007)) (node (lf 56628540153895) (lf 778319) (lf 56628540153895) (lf 56628540153895)) (node (lf 93091568025198314593222676) (lf 2023651) (lf 93091568025198314593222676) (lf 93091568025198314593222676))) (node (node (lf 7748434236364146507923) (lf 14295801989) (lf 3424567) (lf 7748434236364146507923)) (node (lf 7969822190145161560200) (lf 9002984002601856041108) (lf 3383707) (lf 7969822190145161560200)) (node (lf 8560118005452542083208) (lf 107598678058756990325784612) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9076653869361651826838) (lf 16443547861) (lf 9076653869361651826838) (lf 9076653869361651826838)))) (node (node (node (lf 2483200005) (lf 12416524441) (lf 16846110906) (lf 2483200005)) (node (lf 117108257235077) (lf 745551) (lf 3391829) (lf 117108257235077)) (node (lf 2214846489) (lf 1777879) (lf 1474612) (lf 2214846489)) (node (lf 11879702695) (lf 15638257893) (lf 11879702695) (lf 11879702695))) (node (node (lf 11208417415) (lf 12684992669) (lf 3449251) (lf 11208417415)) (node (lf 30238650327047) (lf 7449731143) (lf 3391845) (lf 30238650327047)) (node (lf 55528894341157) (lf 761885) (lf 55528894341157) (lf 55528894341157)) (node (lf 12282405043) (lf 974965) (lf 12282405043) (lf 12282405043))) (node (node (lf 86321394720901) (lf 1548473) (lf 3244331) (lf 86321394720901)) (node (lf 7896026205551422750854) (lf 6107586579) (lf 3539315) (lf 7896026205551422750854)) (node (lf 100617059377319) (lf 1585318752055656528) (lf 100617059377319) (lf 100617059377319)) (node (lf 9002839869819446395028) (lf 1859763) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 29139004497941) (lf 56630687948871) (lf 3227961) (lf 29139004497941)) (node (lf 102815008792731) (lf 103366625961301253300994070) (lf 3539327) (lf 102815008792731)) (node (lf 1433773) (lf 8707908163813707907236) (lf 1433773) (lf 1433773)) (node (lf 31339772715033) (lf 974935) (lf 31339772715033) (lf 31339772715033)))) (node (node (node (lf 11074084997) (lf 16845889723) (lf 1711431637323710524) (lf 11074084997)) (node (lf 117110136348821) (lf 14631420108) (lf 3408215) (lf 117110136348821)) (node (lf 10805829789) (lf 14564368537) (lf 1753174) (lf 10805829789)) (node (lf 1369121227842879504) (lf 15638241449) (lf 1369121227842879504) (lf 1369121227842879504))) (node (node (lf 22541666164741) (lf 4228309039) (lf 3408153) (lf 22541666164741)) (node (lf 100615582834835) (lf 1712209) (lf 3539301) (lf 100615582834835)) (node (lf 125906229469349) (lf 121510330736797) (lf 125906229469349) (lf 125906229469349)) (node (lf 12282388627) (lf 974899) (lf 12282388627) (lf 12282388627))) (node (node (lf 87420906365063) (lf 1450145) (lf 3375413) (lf 87420906365063)) (node (lf 84628054252196339615170568) (lf 14698602707) (lf 3375485) (lf 84628054252196339615170568)) (node (lf 1035923583082487942) (lf 1585317652275527712) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 93696104730989123407855638) (lf 958549) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 46732801155093) (lf 14430101703) (lf 3227973) (lf 46732801155093)) (node (lf 103914386186381) (lf 9076798002144061571270) (lf 98966247473176) (lf 103914386186381)) (node (lf 4094042157) (lf 61029808136231) (lf 4094042157) (lf 4094042157)) (node (lf 12416639157) (lf 2023655) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 13221666949) (lf 4094124061) (lf 3162371) (lf 13221666949)) (node (lf 17044108140563) (lf 7315497029) (lf 3318163) (lf 17044108140563)) (node (lf 10805813393) (lf 14967070931) (lf 10805813393) (lf 10805813393)) (node (lf 11879686289) (lf 7315693613) (lf 11879686289) (lf 11879686289))) (node (node (lf 11342520455) (lf 12819325087) (lf 3522841) (lf 11342520455)) (node (lf 100615582834823) (lf 14027448465) (lf 3539303) (lf 100615582834823)) (node (lf 1026919682631049348) (lf 6376087639) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 93091568025198314593337380) (lf 2007267) (lf 93091568025198314593337380) (lf 93091568025198314593337380))) (node (node (lf 7674638256168252850312) (lf 55531042021381) (lf 3506485) (lf 7674638256168252850312)) (node (lf 88520954929289) (lf 102762974726248130400518164) (lf 3473789) (lf 88520954929289)) (node (lf 89464347826477860678582308) (lf 1876069) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7010591510958326464662) (lf 7852433461) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 117108257235091) (lf 1035945575865442438) (lf 3342663) (lf 117108257235091)) (node (lf 8117414157133615890572) (lf 9076798002144061472918) (lf 98966515908636) (lf 8117414157133615890572)) (node (lf 12684992677) (lf 127008828350631) (lf 12684992677) (lf 12684992677)) (node (lf 12416639145) (lf 16577781943) (lf 12416639145) (lf 12416639145))))) (node (node (node (node (lf 1089541) (lf 12416622745) (lf 1908921) (lf 1089541)) (node (lf 99516339658901) (lf 1044953874766020744) (lf 3178833) (lf 99516339658901)) (node (lf 18144022470673) (lf 5973385241) (lf 1376296) (lf 18144022470673)) (node (lf 7449485359) (lf 9076870068535266164902) (lf 7449485359) (lf 7449485359))) (node (node (lf 4764917767) (lf 12685107357) (lf 3326211) (lf 4764917767)) (node (lf 47830836387863) (lf 6376005711) (lf 3514795) (lf 47830836387863)) (node (lf 29139809902597) (lf 6241869909) (lf 29139809902597) (lf 29139809902597)) (node (lf 3959873587) (lf 7449927727) (lf 3959873587) (lf 3959873587))) (node (node (lf 11342651529) (lf 105015642808479) (lf 3457321) (lf 11342651529)) (node (lf 118208171532423) (lf 5704933395) (lf 3482023) (lf 118208171532423)) (node (lf 56627600613383) (lf 778271) (lf 56627600613383) (lf 56627600613383)) (node (lf 6936804533563976614036) (lf 2023635) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 1220629) (lf 15369543813) (lf 3473719) (lf 1220629)) (node (lf 32437673631771) (lf 9003002018649834291348) (lf 3408255) (lf 32437673631771)) (node (lf 8560118009301034123400) (lf 128108474179749) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1515577) (lf 16443547829) (lf 1515577) (lf 1515577)))) (node (node (node (lf 4630683653) (lf 1531963) (lf 208914994790492) (lf 4630683653)) (node (lf 117110136316053) (lf 181425459019852) (lf 3424597) (lf 117110136316053)) (node (lf 2214846481) (lf 14564384921) (lf 1490998) (lf 2214846481)) (node (lf 12819226791) (lf 15638257893) (lf 12819226791) (lf 12819226791))) (node (node (lf 13355901063) (lf 1564735) (lf 3547567) (lf 13355901063)) (node (lf 47832447049751) (lf 14027448519) (lf 3424613) (lf 47832447049751)) (node (lf 55528894275589) (lf 6241820749) (lf 55528894275589) (lf 55528894275589)) (node (lf 12550840499) (lf 958547) (lf 12550840499) (lf 12550840499))) (node (node (lf 918828891648401540) (lf 1548465) (lf 3309867) (lf 918828891648401540)) (node (lf 1253401) (lf 14430150867) (lf 3252619) (lf 1253401)) (node (lf 127005875314855) (lf 1585318752055656480) (lf 127005875314855) (lf 127005875314855)) (node (lf 9002857885867424645268) (lf 1728691) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 46731190542357) (lf 56630687883271) (lf 3178813) (lf 46731190542357)) (node (lf 120407194837147) (lf 103367511432038939215151126) (lf 1179664) (lf 120407194837147)) (node (lf 1532077) (lf 9003056068993060733092) (lf 1532077) (lf 1532077)) (node (lf 31339638497305) (lf 974903) (lf 31339638497305) (lf 31339638497305)))) (node (node (node (lf 13221568645) (lf 9224227824150620029082) (lf 210014640652382) (lf 13221568645)) (node (lf 117110136283269) (lf 5436448837) (lf 3424599) (lf 117110136283269)) (node (lf 10805829785) (lf 14564368537) (lf 1867876) (lf 10805829785)) (node (lf 11879702697) (lf 1908905) (lf 11879702697) (lf 11879702697))) (node (node (lf 22541666230281) (lf 4228309023) (lf 3424537) (lf 22541666230281)) (node (lf 118207768879251) (lf 5436465169) (lf 3359079) (lf 118207768879251)) (node (lf 810742502202318980) (lf 121510666338508) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1482805) (lf 679987) (lf 1482805) (lf 1482805))) (node (node (lf 96216999387271) (lf 855787295642878112) (lf 3391797) (lf 96216999387271)) (node (lf 84628054252200188107210760) (lf 14430134419) (lf 3391869) (lf 84628054252200188107210760)) (node (lf 1035927981531652230) (lf 6913040483) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 93696104703966975552176150) (lf 958517) (lf 93696104703966975552176150) (lf 93696104703966975552176150))) (node (node (lf 46732801187861) (lf 15503843527) (lf 3293509) (lf 46732801187861)) (node (lf 103914386137229) (lf 8191327264458147414166) (lf 100065759117336) (lf 103914386137229)) (node (lf 7315267629) (lf 108203214782563847118798886) (lf 7315267629) (lf 7315267629)) (node (lf 12416639145) (lf 2023639) (lf 12416639145) (lf 12416639145)))) (node (node (node (lf 13221798021) (lf 4094074925) (lf 3187075) (lf 13221798021)) (node (lf 30238247673875) (lf 14027432133) (lf 3375457) (lf 30238247673875)) (node (lf 10805780625) (lf 14967070875) (lf 10805780625) (lf 10805780625)) (node (lf 11879653521) (lf 1639370194458083372) (lf 11879653521) (lf 11879653521))) (node (node (lf 9731907717) (lf 12819292335) (lf 3522845) (lf 9731907717)) (node (lf 118207768879239) (lf 14027432081) (lf 3342701) (lf 118207768879239)) (node (lf 1368103) (lf 778331) (lf 1368103) (lf 1368103)) (node (lf 93091568025198314593337364) (lf 2007251) (lf 93091568025198314593337364) (lf 93091568025198314593337364))) (node (node (lf 7674638256168252833928) (lf 1459212463857246212) (lf 3522869) (lf 7674638256168252833928)) (node (lf 7969822190145161576596) (lf 9003002018649834406084) (lf 3506557) (lf 7969822190145161576596)) (node (lf 89464347826474012186542088) (lf 59930430971973) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9076653869361651925158) (lf 2007269) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 99516339626131) (lf 15637979273) (lf 3162443) (lf 99516339626131)) (node (lf 86441664369572614550798358) (lf 1777753) (lf 116558702215196) (lf 86441664369572614550798358)) (node (lf 11611185293) (lf 9076870068535266394310) (lf 11611185293) (lf 11611185293)) (node (lf 12416639129) (lf 16577650871) (lf 12416639129) (lf 12416639129))))))
set_option maxRecDepth 65536 in
private def p1399935 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7760ee83c903c9 0xd3c21b84d10945 0xc1c03a832901a6 0x71c1e081ce83cb) (w 0x73e0d681e0838f 0x4ce0488133038d 0x10de1f782370835 0x106a251c2c305dd)) (q (w 0x1364256451b8766 0xbcc1d982ec895b 0xbce1a1830505db 0x68c1ee8075037d) (w 0x147e27284928a3b 0x10cc290c4e508c1 0x1d40d180d303aa 0x14961a384368a47))) (q (q (w 0x128426bc4d909ad 0x14a61a7840f0a4f 0xdc2295c39b0656 0x34a1b6c36d077a) (w 0x10ca1b8c0ab0606 0x13a420d452d8a3e 0xbba297c497085a 0x12298c3b5076e)) (q (w 0xb8c00e85338102 0xefc170453585be 0x139427142e185ce 0x104c20d84d505cf) (w 0x14e61f683490a6f 0xbde17b83c705f9 0xbf604b826505c9 0x5ca179c0a705e5)))) (q (q (q (w 0x122a11ec23d0486 0x127a121c49309ca 0x138e271853b89ca 0x132621884c90771) (w 0x123222cc4d108b1 0x14f6250848d89b2 0x129229dc53b0925 0xffc0f044a5894e)) (q (w 0x10ac22b81c08a7f 0x150613c82fa8857 0x13ce105820909e5 0x11ba2a1c4d1091d) (w 0x66c0b9446f89a6 0x151e13082e08a8b 0x6ea2a4c46103a5 0x144a0ddc1c50762))) (q (q (w 0x120a0e2c50d011e 0x5ac147844f093a 0x15361cb840a8a97 0xb72098c131038d) (w 0x114216cc2d9075e 0x10da16ec16b0852 0xa5221bc35109c6 0xa1a228c333066a)) (q (w 0x115a14fc285053e 0x9ec17d445789b2 0x124625384908a9f 0x5aa2a8c4e5096d) (w 0x146c177444f889e 0x2f405a80048aa7 0x116622c84da8aab 0xcb41108413037e))))) (q (q (q (q (w 0x14d22abc3d700da 0x134426d453588a2 0x156e22c84128ab3 0xb822aec32d0825) (w 0x1419a82610126 0x14d416882d3052a 0x14d613c851485a3 0x122a3c3350a8d)) (q (w 0x102a2afc08d00fa 0xca428945618416 0x1e400245638826 0xc042894565810a) (w 0x21604280e48acf 0x15822b3c5670a69 0xfd417f856707c2 0x98c1b7456986f6))) (q (q (w 0x48409484f90ad7 0xcb42ad81bc89f3 0x13c22b6c3d70442 0x13e40d1856d05a2) (w 0x80c0fd84f509ee 0x79c2b4827709e6 0xc142b383e10816 0xc41fa82ff0a6a)) (q (w 0x102a1bec37d06f6 0x13c61f083130406 0x119627484d108c9 0x1082279c41b03a6) (w 0x422684f5899e 0xdbc0c083a089ef 0x13d424043a186d2 0x104a27ac28f0002)))) (q (q (q (w 0x149e1aa84f98a4e 0x73229ac1a30379 0xd041754567835a 0x74a2b4c3ed05d7) (w 0x138c20d456f8346 0x109e21484268ae3 0x11a4214c4a70931 0x12660d9817288d3)) (q (w 0xfbc1a3823709e5 0x15d616182da8ae7 0xd3a27cc4f9069d 0x11a40eb45778a76) (w 0x2ac0d182ed08d3 0x15ee1f683410af3 0x136a21ec42f0879 0x96420782d90a86))) (q (q (w 0xf541b5836f0732 0x108c21080008afb 0x108e21885488843 0xb6a2a4c3d50ab5) (w 0x136c1db842d091e 0xf542a48413037e 0x156e1ef8368891f 0xfb416d824305d5)) (q (w 0xdc06b42eb8586 0x160616e84c48aff 0x7222c1c29d081d 0x10bc2244585835a) (w 0x11ae217846a8893 0x1d40f581a30381 0x10be217845e8b0f 0x159a22fc4f702d5)))))) (q (q (q (q (q (w 0x15240df44f783ea 0x1136226816a8a93 0x159e1ea84d5081d 0x72a240c481051d) (w 0x5f40e545898036 0xf7403a81c082fb 0x29411b85228b17 0x7d42c2452387de)) (q (w 0x163e0fa81ce8b1b 0x16461f780a503b1 0x22c9c48d0869 0x164220ec41f083a) (w 0x131c223441f846e 0x1646088834e888f 0xbaa2cac46905e1 0x10bc2c5459780ea))) (q (q (w 0xb6c2c980d28b33 0x89423784c08b27 0x8440c582a90752 0x103c20d841702f2) (w 0x1354274834d0826 0x125c218842d093e 0xbac2b4806f0926 0xdcc13583ed0682)) (q (w 0xb0c19483d506fa 0xf541be826b0b2e 0x13ec13c85150652 0x10b605480d6844b) (w 0x15a2237c11904ad 0x15a2260c3410aee 0xed40e845698586 0xfcc2bc41d183b2)))) (q (q (q (w 0xdec1fa84f083b3 0x15de189840a89e3 0x124c17883b703ad 0x144a2bcc3f308c2) (w 0x782278c22509e2 0x144a2cbc3c1080a 0x11840eb4225844a 0x3ac07d44318862)) (q (w 0x9e42bd851488c3 0x9ac09f837d09f6 0xc418982d08af7 0x15ec28742d187c2) (w 0xb4c0da83d08af7 0x167607580648b37 0xcb424f8341069d 0x15e427e84e50222))) (q (q (w 0x142428580ab05a2 0xdf4135813f0af6 0x9e413b84f109f6 0xfd4189840b03ce) (w 0x7ec11283e106f6 0xdec1fa83130816 0x102a0f3c22507c2 0x110a112c31707c2)) (q (w 0x3bc07d42d189ca 0x13c618c8560862f 0x104a27ec3f30b29 0x135424582db0372) (w 0x124c2b441b987ae 0xb0c19481b909ca 0x88403b85488373 0x41406f448b87ae))))) (q (q (q (q (w 0x26c17584c100ce 0xf5c135813f09fa 0x6e416183290346 0x1454201840504d6) (w 0xf8428981e706fa 0x165a0dcc50f04f2 0xbae1fa80bb0482 0x130624e84890575)) (q (w 0x8e415483a90986 0x106c20b8299021e 0x13a4207834f069a 0x139426884d5093e) (w 0xfb41768493092e 0x9ac28a834707ae 0x3f2087c0c10136 0x46c10c80e50022))) (q (q (w 0x124c27284d50ac6 0x13fc288856505da 0x43c1908329065a 0x9ac04d80c10aaa) (w 0x37a008c34707ae 0x13fc087c5650236 0x13e2261c329065a 0x4261eb82210212)) (q (w 0x130c084810f0a01 0xd1c201840507c2 0x10141f083730022 0x6e417585050806) (w 0x460f3837d0062 0x13c2087c3190815 0x440f3837b07ea 0x62c2c083a88023)))) (q (q (q (w 0x106c0bc821b0552 0x103c209834d082e 0x134426a849f09d2 0x15a4249849709ca) (w 0xd0419483d707da 0x83402380e48373 0xf8c20542eb8632 0x442864207840e)) (q (w 0x4418c82068023 0x460f383f506f6 0xb920ecc1eb03b1 0xcc424541e7859e) (w 0x7fc05d81e086e7 0xdf61f0857686f7 0x100e1f0830b0815 0x39e07380e90a95))) (q (q (w 0x1632245c559095d 0xb6a249c1ad0b12 0x5ca121c4a30486 0x722113c227045a) (w 0x5be0b781af0272 0x125e1d283a70a95 0x12ba261c3910815 0x122c1b144af89a2)) (q (w 0xf4c1ce8125082a 0x12ee26384ba89cb 0x12da272c22309c9 0x10404242d185a2) (w 0x14602880e6810b 0x12de09f809b03c5 0x37a258c4c70961 0x102a009c0e30026))))))) (q (q (q (q (q (q (w 0xfd41c684c787be 0x85e0768216871b 0x722278c08f05c9 0xdae1b583bd079a) (w 0x39a1e6c4270001 0x41c07880f30092 0x143c05785048093 0x73c0c781e281cf)) (q (w 0xd5c1bb40f1835a 0x5f60be81cc831f 0x73417282630271 0x13f601681de884f) (w 0x90a25cc4d10971 0x11c422042438586 0x640bf81388883 0x5fe1fc858e8033))) (q (q (w 0x100a268c3e309ed 0x7ac28e440387ee 0xf761ee858689ef 0x124a284c3e50ad5) (w 0xfe41bd449383ea 0x13c61f484f086f7 0x148a285c3ef0a5d 0xf4c295451183d6)) (q (w 0x13ce1f784f28a3b 0x4220dcc3010371 0x10940004109865a 0x5ae225816a8003) (w 0xa3a212c47f051d 0x1214147444b8906 0x11fe26583b8851f 0x11fa1dcc4cd0771)))) (q (q (q (w 0x129c21d447f89b2 0x10fe238843e8877 0x10920b5c4d302d5 0x133c236442589a6) (w 0x11c6267847488db 0x11da23ac4cf08f5 0x12742444477893a 0x624e800088f7)) (q (w 0x124a225c49d0895 0x5409c448387c6 0x75200ac1cd02fa 0x402242c4ed08d6) (w 0x40402980ff00a2 0x6bc00d81c880a3 0x11cc12f405382de 0xb1c16284f48203))) (q (q (w 0x6bc02981ca82df 0x6740cc817280a7 0x67604f84208333 0x192244c145031d) (w 0x3ac0d882d70186 0x2a41e640eb80fe 0x36406b807300d6 0x27c03580d285af)) (q (w 0xd401983cc8927 0xb5e24982d7093b 0xf340d3809f03a9 0x4940a1814105ba) (w 0x4960b181610256 0x58604f81a903a9 0x4960b0849d0249 0x3240b0c24103c1))))) (q (q (q (q (w 0x58e1ff81ad03e6 0x69e191833f069d 0x6a60ae84b701a5 0x1ae035809d01a5) (w 0x1234173851b05b5 0x2761a784a1093e 0x72c09080670351 0xffc0d681f30b0a)) (q (w 0xc8e0a283788353 0x17a249c14303ad 0x35a01fc04d007e 0x67202fc0330146) (w 0xca41aa40a38152 0x31e063854e833b 0xbf210ec21d0825 0x5ac22942fd87d2))) (q (q (w 0x10942434195832a 0xf3423c44538576 0x72a23cc00f04be 0xbe2243c1ad03e6) (w 0x74224ec2cf0612 0xde2253c1850306 0x60c0c74027804e 0x1cc06c4183830e)) (q (w 0x96c0b74187806a 0x9a0c7c2db05b2 0xa2c15d4025804a 0x7c0024027851a) (w 0xa2e019842c84b7 0x109a006c00d02bd 0xfa40d8808302fa 0x32c17d428d85fa)))) (q (q (q (w 0x122213dc3ff04f6 0x5d420a42bb87e2 0x105626b83d302ee 0xe74118823505b9) (w 0x1484223840f024a 0x10d4219843909ae 0x57a092c3ef07a6 0x122c1b042d185a2)) (q (w 0xf4c1cd8297081e 0x4ac1688378852f 0x27c05483cd04e2 0x113a04fc14506ae) (w 0x105425381d10462 0x10d421981250a42 0x112c23a809f01ae 0x5141f78481051e))) (q (q (w 0x12241568378813f 0x5141f883570716 0xde423e82708153 0x10f42a882d70152) (w 0x5141ab84a9093e 0x49421e828a824b 0x119429241258952 0x120c09c412b883e)) (q (w 0x7460fa83e30b0a 0x17c03581870841 0x1ae1a384f880bf 0x61e1a2833f0895) (w 0xd3a145c4230885 0xfc4092428f8652 0xab613a8294824b 0xbf2168c3f10645)))))) (q (q (q (q (q (w 0xd2c17a42d7859e 0x984156427584ea 0xb9424e82fb063e 0x6c404180c300ca) (w 0x9a41424065859e 0xb5c0024261853e 0xf8c1fb830d00ca 0xdfc0c8815080cb)) (q (w 0x5c1404151870a 0x5140954017850e 0x9a61348280855b 0xa061a7853d05b5) (w 0xab628c82ad0a09 0x1217ec0c70009 0xb3c287827b051a 0xc6c206431f85ae))) (q (q (w 0xc7e0ac831e8637 0x106c0c182330899 0x154417381a900be 0x8640bc843d0892) (w 0x13e429484a9093e 0xfac1948347069e 0x146428283d9060e 0x17e0b185170a26)) (q (w 0x6a61a784e3082d 0x102c1c8838900bd 0xc341fb83e30406 0xc34101831f0a1e) (w 0xab414682fc80bf 0xe4416b82cf02b2 0xfdc1f182030816 0xdc2294233861a)))) (q (q (q (w 0x69c1a28297013e 0xca4092834f06aa 0x144c28c830706ae 0xe4402f82330a2e) (w 0xf8c101840b0712 0x19202fc30d07ee 0xc341fb82cf018e 0xafc0cc803e80cb)) (q (w 0x3f407c80ef066e 0xfe1158091009a 0x6409c817b00b5 0x140e480550072) (w 0x3ac01f82fd079e 0x13bc280822b00a6 0x444089810502b2 0x434101850500ca))) (q (q (w 0xf8c1fb830d00be 0x52c0eb40198a2a 0x97403982d8807f 0x14e1f082e4809b) (w 0x156020808b01c9 0x17e1a7853b05dd 0x14da032c3470211 0x131a039c32d0442)) (q (w 0x2e4071408b8726 0x37c01480e4813f 0x7340be81388053 0x3be116825681d7) (w 0x3f61bf80110701 0xa3a084c3ed0835 0xb3c17d4125860e 0xfe427e817e8273))))) (q (q (q (q (w 0xb40aa414b835a 0x69e2b8834e82ff 0x102a0e4c3ed0485 0x130a0e6c393061a) (w 0x66412b422d861a 0x32c09c41198232 0xcf4164805e8273 0x2ac1784233864a)) (q (w 0xb7c00e82e28487 0x110411b80fe851b 0x3fe292834709da 0x71c0e581b104b5) (w 0x24c13282e0838f 0x4de0c0813684b7 0xb920c0c3fb0a81 0x5c134428f84c6))) (q (q (w 0xa5e21784b484d3 0x752156c2030395 0x8dc0d180a503d6 0xac416a8294814b) (w 0xa1c14f82fb05ee 0xac01683f7061a 0xb601682fa850f 0xa3a14fc3e30559)) (q (w 0x4341a7428f87ca 0xac616982e2855b 0xe12164c2d3051d 0x9e41fb8151050e) (w 0xa1e1ac81518722 0xda2169c1ff098d 0xefc1e5836f026e 0x1f603e82c8826f)))) (q (q (q (w 0x2f4164c03b01c5 0x6061df818085ab 0x8961fc81ff0449 0xc641fc839305a5) (w 0xb5e02380e285a7 0x75a178c07506e1 0x65c2a242f78a62 0xbf61fe81de832f)) (q (w 0xc7e1ea83290a51 0x752191c3290351 0x15720eac3b1075a 0x87c20943378442) (w 0xd2e01b80d8867b 0xc261678309051d 0xdaa1aac3cb0a11 0x106209ac135072a))) (q (q (w 0xd0420b436188ca 0xdae194857486d3 0xdbe1fc81fd0815 0x1f20a5c1f50295) (w 0xfd407e407d862a 0x8b61fa822c81fb 0x90a09cc3ff0271 0x7ac178424387e6)) (q (w 0x4d61f3813485e3 0xbda19bc3d7066d 0xfb420b42f787e6 0xe0c1e2838686e3) (w 0xaee1c582ba8703 0x1ca1b4c3ed06d1 0x74130407387ae 0xf6c1b2401d850a)))))))) (q (q (q (q (q (q (q (w 0x117a1c1c3570252 0x6141088061004a 0x75c0ae81c1037a 0x11ac224842f0ade) (w 0x6160a283f10346 0x6140ae81750379 0x5140d18449085e 0x62c145815c82eb)) (q (w 0x5141f8838b0306 0x18400041838576 0xd940eb800f004a 0x115c25685210382) (w 0x68c1ed84450886 0xe2c09483f106ae 0x240e0400f828a 0x1860d1842f02ea))) (q (q (w 0x412f82c70771 0xd941b1800b053a 0x57c0118061096a 0xf6c2278477001e) (w 0xfc40a2838b06f2 0x4a40d1818306ae 0x3e16683b88003 0x11c412f816f0771)) (q (w 0x4020b7c29d0902 0x3c1dc841d058a 0xd941b1829d02de 0x2a41ed8061096a) (w 0xe2c1bc815f0046 0x3e1ab83f1028a 0x57a011c12f0381 0xbda019c1470066)))) (q (q (q (w 0xd92030c5210a3e 0x2a61ed81c1052e 0x4be069852d0945 0x51e108821303a5) (w 0x140a050c0a105dd 0x14620b7c3470682 0xe5c1b74175874a 0xe5c186836e8307)) (q (w 0x8d41b0856e830b 0x7020a4c149074e 0xc0c25141d38252 0x7840a684988423) (w 0x5360fe83f903ba 0x994046831505c1 0x660f68018811b 0x72c0e383cf09e1))) (q (q (w 0x23e1f4808f0052 0x71e240847504e5 0x7f6071806301c9 0x35a109c1450add) (w 0xf7c0e6410b8216 0x5e400041cd87ee 0x68c10981bd0462 0x1544290845707d6)) (q (w 0x111425683630886 0x61c583570252 0x5fe0ef817f03c1 0x1820aec00102b9) (w 0x2ac17642138156 0x4a41ed815c84e7 0x4e20aec38b028a 0x4e60aa81530062))))) (q (q (q (q (w 0x4e2016c0310059 0x61c27941398616 0x86c12b844f045e 0xd041a641538432) (w 0xa5e29884848517 0x6f2139c34104e5 0xe9420b429d834a 0x50c21042c7868a)) (q (w 0xcb42c842cd889a 0x6240c5837685db 0x8ec11f81728313 0x3217bc1e10477) (w 0x8d4226400d8012 0x7e60fc80de862b 0x121a14ec21b0539 0x45428043618456))) (q (q (w 0x8f40cb825686df 0xe1e1ab836286ef 0x5ca1b2c35706c9 0x3ba0b9c247048a) (w 0x53c17e40ef8336 0x3b60768376829f 0x67c02740fb81f6 0x3ec07c82570546)) (q (w 0xb5a027c0ed047a 0x4c402740ed8632 0x164a027c22b0266 0x17a07cc3d50652) (w 0x9f207dc343021a 0x4c61428289055e 0x532099c3a30701 0x6340ab414d82e6)))) (q (q (q (w 0x5320abc16902ca 0x454104824101de 0x9bc13684f481df 0x4ce1358132829b) (w 0x5a202cc05900b9 0x15440074169808a 0x63623482ee82e7 0x12d4255844902e5)) (q (w 0x68c1ab812906c6 0x8f6089857e82e7 0x141a122c1130695 0x18c0f141ef83de) (w 0x50c0c6424782aa 0x12c024426d8162 0x6c09d404981e6 0x3ce1c583868097))) (q (q (w 0x842099c13f0265 0x48c0de42118a5a 0x6f61c583828247 0xcf2076c20d01d9) (w 0xf6c011420d87ae 0x5760f4815c8047 0xb1a139c30504e5 0x7a4000428587d6)) (q (w 0x5261f781488003 0x4ba027c201009d 0xe2c0b9412f8606 0x3e618380f882e7) (w 0x3ea0c6c3f30319 0xfcc13640fb860a 0x63e1ec818e8403 0x142007c129001d)))))) (q (q (q (q (q (w 0xf6c0004051820e 0x13e08a804e8003 0x3ea0b9c3db02e5 0x7a400740fb814e) (w 0x5b40018246801f 0x120c0e581d10132 0xe0d683f903ea 0x2661fc81ff0815)) (q (w 0x5b62a88447001d 0x13ea0e5c1450a31 0x6c1704047808e 0xd641c7850883a3) (w 0x184099837083ff 0x204230413384e6 0x147c1738132848f 0x74a099c3410156))) (q (q (w 0xe441be41d387b6 0xa261f6855284db 0xa8e11a81410add 0x8f2058c0b10925) (w 0x7a4283423d8156 0x10bc00681d2855f 0x5cc07984b50892 0x68c1ed838b0252)) (q (w 0xa5c144400d828a 0x8dc05781738a16 0xa260d98118815f 0x146c20b818b0751) (w 0x4660d78118852f 0xaf402c41af845e 0x13e04a804e80b3 0xf601e80430009)))) (q (q (q (w 0x11ba021c2cb0141 0xd2405740a1833e 0xb1e1df82f4815f 0x3ba0b0c1fb02c1) (w 0x1d406942cb8192 0xe441bf42d7860e 0xbf611084f885eb 0x75a166c1410599)) (q (w 0x1a403882cd0146 0x85a19ec1eb0346 0x29210bc3c30792 0xf141d040a587de) (w 0xdc08543498776 0xb1e1dd82c68217 0x35e06b800901a5 0x34c06c8021031d))) (q (q (w 0x90429f4021809a 0x36610f812281a7 0x1132091c3f902c1 0xcda138c27108ea) (w 0x8c420c434b88b2 0xdc6115829e86b3 0x68c22a816d08b5 0x1c4034845e82db)) (q (w 0xdfc0c883aa86ef 0xc2c0294191870a 0xc2e186854c80a7 0xdfe1c983df0741) (w 0x5fa1c0c31305bd 0x9a20b8c171042a 0x9b20bfc39104ee 0xd9c09d421587ea))))) (q (q (q (q (w 0x98c09d4269803e 0xb82136c2df051a 0x12e13483930096 0x4da0e8c01f03a1) (w 0xf84136804b04c6 0x14a025c1d10276 0xe5c1be4053859e 0x4ee1ab80a8826f)) (q (w 0x6ee03682210375 0x10720e3c2ab038d 0x97c239816b0356 0x4ee094813a82d7) (w 0x55a0d5c311040d 0xce2016c165005a 0x13e20e8c2910526 0xc1c0ce42078682))) (q (q (w 0xa44159817e833b 0x9820bfc2f50322 0x60411641918112 0xf5418081c88303) (w 0xb0c140425f8682 0x102a130c32907aa 0x3f61fa80fd077a 0x5861fc80c902c1)) (q (w 0x4c20b9c3ed02e5 0xd1c21b413184ce 0x98c1e5837e84cf 0xfa134c313051e) (w 0x4341a94025804a 0xb0c07d403f868e 0xd1c15640fb8652 0x6260c4841884db)))) (q (q (q (w 0xbf213bc3e10701 0x12147c32d07ae 0x892048c07f0122 0x7b411e42258722) (w 0x4240c58416847b 0x62e1fb81aa8213 0x34a006c1e90019 0xc340c040d38192)) (q (w 0x6ae1f783588303 0x2c2148c1e90545 0xfb405740b187e6 0x3661eb80d8815f) (w 0x5c2025c3130095 0xc1411e41718366 0x3e0d1800e8367 0x4ea11ec30104c1))) (q (q (w 0xecc14b413b8716 0x961f8802484c3 0x4ca001c3e30005 0x41c0244133860a) (w 0x41e1fa817e8093 0x5fe11d81f7029d 0xc2a0fbc32d0a71 0x8161fb820507c6)) (q (w 0x68c0f583d7037d 0x7cc11d81de8527 0x2c00480a883bf 0x429a815f02da) (w 0x4a41ab81a3028a 0x2e04082b08013 0xcbc1938145038d 0x2c40eb824305de))))))) (q (q (q (q (q (q (w 0x1234290851f05b6 0xc0c16184350866 0x68c1ea80ab07e6 0x67c0b4408180ea) (w 0x74c038800e8153 0x12ec223846308ae 0x7c141400f88ce 0x7d40d684d1002a)) (q (w 0xf7200ac0170726 0x10f421780d502b6 0x1d4251818d0936 0x68c1f982c30156) (w 0x7e12e816c802f 0x2c61fa8391021d 0xb22087c24106f5 0x42205fc0bf061e))) (q (q (w 0x125c0c441098682 0x1094080415b86ae 0x7f401780048203 0xd52017c0e3010a) (w 0x4f2025c2770096 0x59c0b2817b0036 0x6e1cb801d0022 0x103a00ec0d70299)) (q (w 0x35e195834d0532 0xbcc05380430039 0x13ea00ec343021a 0xa7a021c50100de) (w 0x160a037c1b100f6 0xc84136413d8536 0xcb419484fe829b 0x5a6199831682cb)))) (q (q (q (w 0x1920b6c13d0a95 0xe6c0a9417b8602 0x240a4819302ee 0x5741c58145001a) (w 0x54e0f483d70346 0x41c28a826b0371 0x2c428983bd02a2 0x54c28c82150722)) (q (w 0x7a42b685010236 0x68c10581590252 0x59a0acc35d0a1e 0x39408382550022) (w 0x854058801b077a 0x1ca008c3970416 0x14142808347046e 0x6e1f781170236))) (q (q (w 0x48428280b902ad 0x10bc17381c30a4a 0x88419b84e109aa 0x2e61eb850f0346) (w 0x1404042802f0321 0xbac07680670172 0x141c1cb80470022 0x82c067835d02b2)) (q (w 0x143c00d8319036e 0x144c194825e8023 0x3b403380890136 0xec04f402f85d6) (w 0x1e4059859c808f 0x15cc2828047000a 0xbc28382af028a 0x6fa017c1a3010a))))) (q (q (q (q (w 0x37c0768067055e 0x10409840898346 0x11c04480b3000a 0x138411b842f0a0a) (w 0x1404110833700e6 0x146428a8341005e 0xe4c0e683c70792 0x4428b808b071a)) (q (w 0xc6410583d70036 0x12008c50f07de 0x145200dc0470166 0x22605b802f83ee) (w 0x22400280bf005d 0x8dc105850d00aa 0x1454033825e8113 0x1419880bf0052))) (q (q (w 0x154047806f0a26 0x1f4066408f8416 0x71428b83090052 0x6c1ea83d30a26) (w 0x140203ec50d00aa 0x143410c822b0112 0x140404380288113 0x224037808f000a)) (q (w 0x143402a850f00fa 0xa6282809b0416 0x4401d804701c6 0xa201dc20b0632) (w 0x1403d80df0036 0x4428680550076 0x7c200dc20b0632 0xec40ea81db028a)))) (q (q (q (w 0x88c240841308da 0xfbc07f805101d2 0xadc15c8237068e 0x1104235832d04ce) (w 0x149427384d709da 0x139413882d08053 0xf4c1ab83a7043a 0x141c1c485170576)) (q (w 0x1454102818b039a 0x12e401480e7015a 0x139c27482b709ae 0x1404196852504ce) (w 0x45c08d84ef0a0a 0x146400d8105023e 0x4428683e30162 0x4610580cf0a1e))) (q (q (w 0x94414f80db039d 0xfe410581ad0496 0xa0c0e8827c8037 0x144c1128265011a) (w 0x37428a800502f6 0xad406080bd016a 0xcdc26f84a506a2 0x414280832d068e)) (q (w 0x144c13f82e48053 0x19c03b809901c2 0x78402483c1079e 0xee1fc822f0472) (w 0xfac28a81810a31 0xa401d807303ee 0x10fc2528351056e 0x88419b84e109be)))))) (q (q (q (q (q (w 0xcb41a3801b0a1a 0x46c27785050a02 0x82c082811f022e 0x44169851707a6) (w 0x604017401b8632 0x8bc11f822102aa 0x7840f185010a0a 0x140da8079021e)) (q (w 0xfe40fc80ed0026 0xb54169851707a6 0xc6410580110036 0x157c0bd85128027) (w 0x214020850101ca 0x2d42828515000a 0xb5400980bb0182 0xc6410580110036))) (q (q (w 0x3ac03d80048027 0xf8c0d680550306 0x6c16a80130a1a 0x82c18c801105a6) (w 0xc11482f68023 0x80c041806300fe 0xd4a009c1ad07f2 0x4e415a8515060a)) (q (w 0x49412c85130506 0x13ac25684a506ca 0xd1c090841b09ce 0x16340158031021a) (w 0x8bc12481550a0a 0x163c07881e30246 0xf4c1cb8389035a 0x14641f583930a2e)))) (q (q (q (w 0x80c1fc840b0722 0xc140d3401b87c6 0x31428a816f045e 0x44419680cb0296) (w 0x25404b8501000a 0xc10c806a8053 0x32c2828091021a 0xca412f851502c6)) (q (w 0x4c0148513060e 0x145c1e984fb00ce 0xe04d851907d6 0xd440ce833f0201) (w 0x9ac1cd8015056a 0xde414280f306ca 0x154417384af094a 0x104c26a84db09be))) (q (q (w 0x140409f8111065a 0x1c10c822b03be 0x3ac243817d0242 0xd5c00d800309a2) (w 0x146428383d307d6 0xe4c1c883970a2e 0x4420584fb0712 0x6b41fc83e30406)) (q (w 0x19c1b080428007 0x1454289832904be 0x29c0918504800f 0x145400380138136) (w 0xc3418984fb000f 0x4400181ad07c6 0x2ac021825e802b 0xa7a00dc32909f6))))) (q (q (q (q (w 0x19c2778173035e 0x724282811301a2 0xca41a080fb00be 0x2ac1ea83ef0406) (w 0x141a014c2c30606 0x6610281cd0032 0x80c014802b8a2a 0x145c0f68020805f)) (q (w 0xa9c21e85430a0e 0x138426d8205039a 0x104c28a852709f2 0xcc4183801b0222) (w 0x86411585010086 0x143410183d5005e 0xba400c401b89f6 0x8ac08c829e8033))) (q (q (w 0x13bc1768501012a 0x84c219849f0366 0x861828203028a 0x147c109837504e5) (w 0xcb417681a9093e 0x141c02785010222 0x2bc11785050042 0xc1405583f102e6)) (q (w 0x147428b40218682 0x88c1cc854b026a 0xe9427c85290432 0x6a41d782350462) (w 0xcb4119805f034e 0xc1405583f10222 0x2541b8402f8682 0x4dc1e4802f0a02)))) (q (q (q (w 0x145401081ed0a0e 0x80c10a85190032 0x143c00d85130033 0x44286801509f6) (w 0x74c00f813a802b 0xdc0ca401b8346 0x103c03084d4803f 0x14641908399028a)) (q (w 0x98c0ff804b06da 0x74c0e085170242 0x68c28383d7036e 0x4cc0e582128043) (w 0x982017c341060a 0x76427682a504de 0xb3423582950402 0x13140b485470842))) (q (q (w 0x19c0348071067a 0x364010844d05ba 0x8d4118802f08aa 0x5c0b985050a26) (w 0xc141a080af0156 0x155c28083ef0a0e 0x1200bc1ef0346 0x31c228828d048e)) (q (w 0x159a010c2cf04ea 0x135424f80d7073e 0x28c218402f8652 0x162c0e98127005e) (w 0x12fc010851300ea 0x8d4118844d05ba 0xf5c09584f30a0a 0x3642ab850107de))))))))) (q (q (q (q (q (q (q (w 0xbe28381ef0346 0x4a40e9829d06ed 0x50428c82870a2e 0x3641eb81450286) (w 0x141c0f7850f0346 0x135c09e82d88063 0x152c0eb8463091a 0x15f41e582f90136)) (q (w 0xcfc1a2848f0436 0xfbc1eb802f0676 0x162c090832901b2 0x144c03a81d30a2e) (w 0x140409585050042 0x68c28381ef0aae 0xa1c28c8149060e 0x144c03a81d30a2e))) (q (q (w 0xc409585050042 0x68c2ab85010a0e 0x143c00b851503de 0x105c154834c805f) (w 0xb14227854b030e 0x83416d821b027a 0xc1c194848f05b2 0x1414010851300ea)) (q (w 0x129427080a50522 0x10bc29082e70922 0x1454017845508ba 0xfbc2ab8501002e) (w 0x1004202850f0346 0x934203840903f6 0x5e0f7850707ae 0xbe194804d031d)))) (q (q (q (w 0x8416f814d0a09 0x964160802f0a26 0xd5c0de80330992 0x14641c483eb050a) (w 0xb9c1eb822d0816 0x116c258844708aa 0x140422e84a50922 0xfdc21784e1066e)) (q (w 0xc60e685170252 0x143c0a8801b0a31 0xca4136850502c2 0xef41e083e10a26) (w 0x141c0e685170062 0x6e22e84a503de 0x113a018c32905b5 0x424106828b0982))) (q (q (w 0x35c1f6845505ce 0xf5c22e84a50682 0x145a01bc42f09c2 0x85c208808b073a) (w 0x742a58505043e 0x14640ba8037064a 0x83c1b58513042a 0x35c11782570332)) (q (w 0xd0408483690836 0xf5c00d851507da 0x1154173851f002e 0xcdc28084a50922) (w 0x914277842f09c2 0x4427d81ef0a0e 0x6e22e843b002a 0xa54171831d0205))))) (q (q (q (q (w 0xaf407b80f50a0a 0x17402d803f057e 0xa1401c805708a6 0x96c0058519000a) (w 0xca428983e1042a 0x104c19083250656 0x864113824f0492 0xb9c00b83d70036)) (q (w 0xcdc28084a508aa 0x914277842f09c2 0x4427d81ef0a0e 0x6e22e843b002a) (w 0xc4c28a836b0a25 0x8428a401d861a 0x9b401b82190a0a 0x117425283d70826))) (q (q (w 0x10bc27083370a02 0xc940ad854a8043 0x3cc09e839d0042 0x14641c48285037a) (w 0x144c1f0821506fa 0x22c28b81290062 0x68c0d2850f07f2 0x7400d83b5076e)) (q (w 0x7bc28383d7048a 0x5400884fb002e 0x12c422a82e70aa2 0x1174248843b08b6) (w 0x11e200dc42f09c2 0xe2c0de8033027a 0x146413485170252 0x144c18982150a8e)))) (q (q (q (w 0xf5c033807500d2 0x79c0498532803b 0x6f4287825904f6 0xb3c28c851702a6) (w 0x14541f08215039a 0xbfc18383050a26 0xcdc280801d0036 0x10bc22384b109c2)) (q (w 0x5c0f7850708b6 0x6e00a801109f6 0xc6c12d800b0009 0x994029400b82e2) (w 0x2c2cd80050126 0x143c280800584f6 0xd6c09481530376 0x73416785190a2e))) (q (q (w 0x14541f0821507ee 0xbfc18383050a26 0x12005c1ef0a0e 0x22c1ad83e1059e) (w 0x1610a831307f2 0x113c089847b004d 0xd3c06b820d0a96 0x129426e81090516)) (q (w 0x12ac25984b105ce 0x114412c82a5037a 0xf5c17182e50642 0x6f2010c34107d6) (w 0x125416f84ad04b2 0x4c0b885310636 0x19c0e981a107a2 0xd6c28c83e10042)))))) (q (q (q (q (q (w 0x145c094829d042a 0x141c18983f90116 0x4427d81ef07ae 0x8600285150682) (w 0xe7406a803502d5 0xd8c00e80d70212 0x127c2758033037a 0x112425684d708fe)) (q (w 0x125428f8429087a 0xb0400982ef0936 0x14541a08021079e 0xe240948357000a) (w 0xfe4045837d0a2e 0x13ec0f7850707ae 0x14641f583130022 0xd2200ec513042a))) (q (q (w 0x22c131804b066a 0x143c0a985170726 0x2c28381b7003a 0x85428c83130036) (w 0x4427d80170a26 0x34c28a4021802a 0x81c0d085050a1e 0xcb42ab80650526)) (q (w 0xf5c03681110442 0x1234250826c804f 0xedc06980310a0a 0x73428b81d30342) (w 0xc6194807507ae 0x4c120828909dd 0x8f40e485050226 0x14541f6834101f6)))) (q (q (q (w 0x123c10c83d70062 0x722009c0750652 0x73428a83410156 0x143c0d181d30a2e) (w 0x8403a83290026 0x6c00580270a02 0x13ec28381ef002e 0x2e00a801107ae)) (q (w 0x85c097837d0a25 0x95c27781970226 0x82414982190142 0x4e05581eb072e) (w 0x14740d4821f092d 0xd041eb84f90466 0x1140cf8058802f 0x114400b811309de))) (q (q (w 0x9a417185170642 0x85428c8547078e 0x144c1f08313026e 0x8c4009806700ea) (w 0x2ac2828173045e 0x7ac1048341015e 0x28c18a401387de 0x7ac1eb81e5013a)) (q (w 0xb200bc32900ea 0xbe413c80c3007a 0x141400b833b058e 0x2a427781130a22) (w 0x8c090812d0436 0xefc03a83dd09ee 0x100c20585170a26 0x14541fb830d039a))))) (q (q (q (q (w 0x143c0f581a30026 0x1412009c3970412 0xd041a385150596 0x5fc24b8518802f) (w 0xb640cd83c1027a 0x135c12b81850646 0x14541d982c5091a 0x128410c821b045e)) (q (w 0x27411e828102f2 0xf5c18f812509f2 0xdf4289832900ea 0x6e1cb820907f2) (w 0x26c06481c90a29 0x6c086850501de 0x144c03a8329002e 0x8241eb83f906fa))) (q (q (w 0xd7c0124017872e 0xb641ab802f081e 0x14640ba80750652 0x100c07e85170a26) (w 0x7ac1eb830d039a 0x146200dc3a30346 0x4cc109827306ea 0x7ac20b801b0a2a)) (q (w 0x154428f852107de 0x8340b6402185ce 0x1d419482d9046a 0x6c28984190356) (w 0xcfc1a285150806 0x124427080210682 0x10bc290855105ce 0x4c1f7845508ba)))) (q (q (q (w 0x8241eb80170a1e 0x100c28a4013872e 0x5e18383050a26 0x102c28783c102c1) (w 0x10bc1fb830d0526 0x81c27085050a2a 0x88419b832d00ca 0x4c280806d0222)) (q (w 0x2c1048397002e 0x5400884fb07ae 0xa440a3801e8017 0x3c004815f02ee) (w 0xe2c006815d0002 0x5140d183eb0252 0x2604082f08003 0x3e421a83b70855))) (q (q (w 0x8f2006c07505ae 0xebc02f400f8682 0x8641158165040e 0x6428980290682) (w 0x2ac1018397002e 0x8440d9401387e6 0x47428284ef0686 0xb0c07c8043022a)) (q (w 0xfcc05580190a26 0x414009850703da 0xac008800b09f6 0x4e101801109f6) (w 0xc1868313000d 0xf8c009850f035a 0x3a001c01109f6 0x42a003c10500ea))))))) (q (q (q (q (w 0x13bc22e80a70876 0xdbc08e801d0a0a 0x7bc1a0828f0a02 0x1c28981370a0e) (w 0x13ec0058105060a 0x7ec001850d0022 0x166425e400787f2 0x9ac00283790a26)) (q (w 0x4fc2b682fb0a02 0x7741f581a1079e 0xd5c1c5824b03c2 0x4a41fc81810a32) (w 0x7bc0fd81cd0a2e 0x6ea007c30d0a0e 0x144c00285010696 0x4a4007809b001a))) (q (q (w 0xf6c082850703de 0x160fd81cd0a2e 0x147414082c5092d 0xd1c10f821b0352) (w 0x1464282806b07d6 0x53c0b080750652 0x5c12583c10a26 0x141cb8185026e)) (q (w 0x14540e6851707b6 0x4140fd83f9000e 0x143400884fb0016 0x144428240058006) (w 0x100c289837306de 0x5c0d181eb020a 0x1412003c209072e 0xd04057828f06de)))) (q (q (q (w 0x5c0038515020a 0x1e0f58209072e 0xf141a482a10ab5 0xe4c04582630096) (w 0x85428c80010a2e 0xf5c00485130626 0x1c28381eb020a 0xc28680050a1e)) (q (w 0x94c005801109f6 0x94c0e640098016 0xef4129840a801b 0xc341fb839102a2) (w 0x3c0008518801f 0x1454006851707b6 0x7ac00385070012 0xc28680050a1e))) (w 0x8800b09f6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1399935 : (runProg 5 (evenMask 217) (s1399935,get4 s1399935 0) p1399935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h36 h56 h96 h124 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u100 := (R (R (R Z4110 u36 36) u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have u63 := (R (R (R Z4164 u56 56) u120 120) u127 127)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have good : Claims4 f s1399935 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 Z1431 96),(R u128 (R u124 Z3085 124) 128),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z492,(R u100 Z1865 100),Z3665,Z492⟩,⟨Z749,(R u48 Z2224 48),(R (R Z3957 u56 56) u120 120),Z749⟩,⟨(R u85 Z1109 85),Z2642,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u62 Z1519 62),Z3321,(R u1 Z90 1)⟩,⟨Z516,(R u101 Z1939 101),Z3759,Z516⟩,⟨Z883,Z2329,Z883,Z883⟩,⟨Z1235,(R (R (R Z2803 u117 117) u120 120) u126 126),Z1235,Z1235⟩⟩,⟨⟨(R u100 Z182 100),(R u96 Z1585 96),Z3467,(R u100 Z182 100)⟩,⟨Z548,Z2064,Z3818,Z548⟩,⟨Z941,(R u63 (R u48 Z2388 48) 63),Z941,Z941⟩,⟨Z1312,(R u121 Z2934 121),Z1312,Z1312⟩⟩,⟨⟨(R u1 Z408 1),(R u100 Z1749 100),Z3572,(R u1 Z408 1)⟩,⟨Z615,Z2165,Z3879,Z615⟩,⟨Z1014,Z2562,Z1014,Z1014⟩,⟨Z1390,(R u124 (R u121 Z2975 121) 124),Z1390,Z1390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 (R u96 Z1438 96) 124),(R u128 (R u124 Z3097 124) 128),(R u1 Z37 1)⟩,⟨Z498,(R u100 Z1870 100),Z3694,Z498⟩,⟨(R u48 Z781 48),(R u100 Z2251 100),Z4034,(R u48 Z781 48)⟩,⟨(R u21 Z1140 21),Z2647,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1537 96),Z3328,(R u65 Z116 65)⟩,⟨Z520,(R u37 Z1961 37),Z3764,Z520⟩,⟨Z898,(R u62 (R u48 Z2341 48) 62),Z898,Z898⟩,⟨(R u57 Z1251 57),(R (R Z2829 u53 53) u56 56),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z261,(R u128 (R u96 Z1636 96) 128),Z3515,Z261⟩,⟨Z557,(R u57 Z2076 57),Z3833,Z557⟩,⟨Z954,(R u63 Z2401 63),Z954,Z954⟩,⟨Z1336,(R u121 Z2938 121),Z1336,Z1336⟩⟩,⟨⟨Z462,(R Z1763 u97 97),Z3578,Z462⟩,⟨Z622,Z2170,Z3883,Z622⟩,⟨Z1041,Z2588,Z1041,Z1041⟩,⟨Z1396,(R u121 Z2982 121),Z1396,Z1396⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1449 21),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R u65 Z62 65)⟩,⟨Z502,(R u101 Z1889 101),Z3713,Z502⟩,⟨(R u48 Z790 48),(R u124 Z2259 124),Z4114,(R u48 Z790 48)⟩,⟨(R u85 Z1168 85),(R u124 (R u100 Z2681 100) 124),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u63 Z1566 63),Z3341,(R u65 Z130 65)⟩,⟨Z532,(R u101 Z1986 101),Z3780,Z532⟩,⟨Z920,(R u62 Z2348 62),Z920,Z920⟩,⟨(R u121 Z1271 121),(R u57 Z2918 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z308,(R u128 (R u96 Z1648 96) 128),Z3525,Z308⟩,⟨Z577,(R u121 Z2096 121),Z3861,Z577⟩,⟨(R Z983 u81 81),(R (R u48 Z2459 48) u64 64),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1362,(R u121 Z2945 121),Z1362,Z1362⟩⟩,⟨⟨Z473,(R (R Z1787 u33 33) u36 36),Z3620,Z473⟩,⟨Z694,Z2194,Z3918,Z694⟩,⟨(R u85 Z1066 85),Z2593,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R Z1420 u32 32) u60 60),(R u57 Z3014 57),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1500,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R u65 Z67 65)⟩,⟨Z507,(R u37 Z1908 37),Z3722,Z507⟩,⟨(R u96 Z811 96),(R u124 (R u100 Z2269 100) 124),(R (R Z4150 u56 56) u120 120),(R u96 Z811 96)⟩,⟨(R u96 Z1216 96),Z2753,(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R u100 Z174 100),(R u63 Z1573 63),Z3436,(R u100 Z174 100)⟩,⟨Z543,(R u48 Z2026 48),Z3787,Z543⟩,⟨(R Z932 u81 81),(R (R Z2379 u112 112) u126 126),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1300,(R (R u57 Z2929 57) u61 61),Z1300,Z1300⟩⟩,⟨⟨Z335,Z1712,Z3566,Z335⟩,⟨Z591,Z2139,Z3875,Z591⟩,⟨Z989,(R u121 Z2516 121),Z989,Z989⟩,⟨Z1366,(R u57 Z2954 57),Z1366,Z1366⟩⟩,⟨⟨Z486,(R u100 Z1799 100),Z3641,Z486⟩,⟨Z718,Z2219,Z3932,Z718⟩,⟨(R u21 Z1085 21),Z2618,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u96 Z1426 96),(R u124 (R u121 Z3029 121) 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 (R u96 Z1433 96) 124),(R u128 (R u124 Z3090 124) 128),(R u65 Z25 65)⟩,⟨Z495,(R u100 Z1866 100),Z3668,Z495⟩,⟨Z774,Z2227,Z3971,Z774⟩,⟨(R u21 Z1130 21),Z2643,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u62 Z1520 62),Z3322,(R u1 Z92 1)⟩,⟨Z517,(R u101 Z1940 101),Z3760,Z517⟩,⟨Z894,(R u48 Z2330 48),Z894,Z894⟩,⟨(R u57 Z1239 57),Z2806,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u100 Z183 100),(R u96 Z1587 96),Z3508,(R u100 Z183 100)⟩,⟨Z551,(R u57 Z2067 57),Z3824,Z551⟩,⟨Z944,(R u48 Z2389 48),Z944,Z944⟩,⟨Z1313,(R u121 Z2935 121),Z1313,Z1313⟩⟩,⟨⟨(R u65 Z434 65),(R u100 Z1752 100),Z3574,(R u65 Z434 65)⟩,⟨Z616,Z2166,Z3880,Z616⟩,⟨Z1015,Z2563,Z1015,Z1015⟩,⟨Z1391,(R u124 (R u121 Z2976 121) 124),Z1391,Z1391⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 (R u96 Z1439 96) 124),(R u124 Z3102 124),(R u1 Z39 1)⟩,⟨Z499,(R u37 Z1875 37),Z3707,Z499⟩,⟨Z782,(R u124 Z2252 124),Z4040,Z782⟩,⟨(R u21 Z1144 21),Z2651,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1538 96),Z3331,(R u65 Z117 65)⟩,⟨Z522,(R u37 Z1969 37),Z3775,Z522⟩,⟨Z899,(R u62 (R u48 Z2343 48) 62),Z899,Z899⟩,⟨(R u57 Z1254 57),(R (R (R Z2856 u117 117) u120 120) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨Z262,(R u128 (R u96 Z1642 96) 128),Z3517,Z262⟩,⟨Z558,(R u57 Z2080 57),Z3835,Z558⟩,⟨Z956,Z2426,Z956,Z956⟩,⟨Z1337,(R u121 Z2942 121),Z1337,Z1337⟩⟩,⟨⟨Z463,Z1765,Z3579,Z463⟩,⟨Z645,Z2191,Z3885,Z645⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2589,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1397,(R u63 (R u57 Z3010 57) 63),Z1397,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1452 21),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R u65 Z63 65)⟩,⟨Z503,(R u101 Z1895 101),Z3716,Z503⟩,⟨(R u48 Z795 48),(R u124 (R u100 Z2263 100) 124),(R (R Z4120 u56 56) u120 120),(R u48 Z795 48)⟩,⟨Z1182,(R u124 (R u100 Z2687 100) 124),Z1182,Z1182⟩⟩,⟨⟨Z149,(R u63 Z1569 63),Z3432,Z149⟩,⟨Z539,(R u101 Z1987 101),Z3782,Z539⟩,⟨Z923,Z2362,Z923,Z923⟩,⟨(R u121 Z1274 121),(R u57 Z2921 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z309,(R u128 (R u96 Z1651 96) 128),Z3545,Z309⟩,⟨Z588,(R u121 Z2100 121),Z3866,Z588⟩,⟨(R Z984 u81 81),(R (R u48 Z2460 48) u64 64),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1363,(R u62 (R u57 Z2951 57) 62),Z1363,Z1363⟩⟩,⟨⟨Z474,(R (R Z1788 u33 33) u36 36),Z3632,Z474⟩,⟨Z697,Z2195,Z3922,Z697⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2594,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1421 96),(R u57 Z3015 57),(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u62 Z1507 62),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R u65 Z69 65)⟩,⟨Z512,(R u37 Z1910 37),Z3724,Z512⟩,⟨(R u96 Z815 96),(R u101 Z2310 101),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u96 Z1219 96),(R u62 Z2770 62),(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩,⟨⟨(R u100 Z176 100),(R u96 Z1580 96),Z3437,(R u100 Z176 100)⟩,⟨Z544,(R (R Z2034 u36 36) u56 56),Z3789,Z544⟩,⟨(R Z933 u81 81),Z2382,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1309,(R u121 Z2930 121),Z1309,Z1309⟩⟩,⟨⟨Z400,Z1729,Z3568,Z400⟩,⟨Z592,Z2140,Z3876,Z592⟩,⟨Z992,(R (R (R Z2537 u81 81) u97 97) u117 117),Z992,Z992⟩,⟨Z1367,(R u57 Z2955 57),Z1367,Z1367⟩⟩,⟨⟨Z488,(R u100 Z1800 100),Z3645,Z488⟩,⟨Z720,Z2220,(R (R Z3936 u56 56) u120 120),Z720⟩,⟨(R u85 Z1103 85),Z2630,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u124 (R u96 Z1427 96) 124),(R u121 Z3039 121),(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u124 Z1435 124),(R u128 (R u124 Z3091 124) 128),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z496,(R u100 Z1868 100),Z3670,Z496⟩,⟨Z777,(R u48 Z2230 48),(R (R Z3977 u56 56) u120 120),Z777⟩,⟨(R u21 Z1131 21),Z2644,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1521 u32 32),Z3325,(R u1 Z102 1)⟩,⟨Z518,Z1958,Z3762,Z518⟩,⟨Z896,(R u62 (R u48 Z2332 48) 62),Z896,Z896⟩,⟨(R u57 Z1242 57),(R u63 Z2823 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 Z186 100),Z1591,Z3509,(R u100 Z186 100)⟩,⟨Z555,(R u57 Z2070 57),Z3825,Z555⟩,⟨Z945,(R u63 (R u48 Z2390 48) 63),Z945,Z945⟩,⟨Z1314,(R u121 Z2936 121),Z1314,Z1314⟩⟩,⟨⟨Z455,(R u100 Z1753 100),Z3575,Z455⟩,⟨Z617,Z2167,Z3881,Z617⟩,⟨Z1039,Z2565,Z1039,Z1039⟩,⟨Z1392,(R u121 Z2980 121),Z1392,Z1392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z1440 124),(R (R (R Z3155 u117 117) u126 126) u127 127),(R u1 Z43 1)⟩,⟨Z500,(R u37 Z1879 37),Z3708,Z500⟩,⟨(R u48 Z784 48),(R u124 (R u100 Z2257 100) 124),(R (R Z4046 u56 56) u120 120),(R u48 Z784 48)⟩,⟨(R u85 Z1156 85),(R u124 Z2675 124),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1540 96),Z3333,(R u65 Z128 65)⟩,⟨Z529,(R u37 Z1970 37),Z3776,Z529⟩,⟨Z901,(R u62 (R u48 Z2345 48) 62),Z901,Z901⟩,⟨(R u121 Z1265 121),(R u57 Z2914 57),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z284,(R u128 (R u96 Z1645 96) 128),Z3521,Z284⟩,⟨Z564,(R u57 Z2083 57),Z3841,Z564⟩,⟨Z967,(R (R u48 Z2456 48) u64 64),Z967,Z967⟩,⟨Z1338,(R u121 Z2943 121),Z1338,Z1338⟩⟩,⟨⟨Z471,Z1782,Z3583,Z471⟩,⟨Z647,Z2192,Z3886,Z647⟩,⟨(R u85 Z1060 85),Z2590,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1402,(R u63 (R u57 Z3011 57) 63),Z1402,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1488 85),(R u62 (R Z3183 u61 61) 62),(R u65 Z64 65)⟩,⟨Z504,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3718,Z504⟩,⟨(R u96 Z806 96),(R u100 Z2264 100),(R (R Z4129 u56 56) u120 120),(R u96 Z806 96)⟩,⟨(R (R Z1206 u32 32) u56 56),(R u100 Z2689 100),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩⟩,⟨⟨Z155,(R u63 Z1571 63),Z3433,Z155⟩,⟨Z541,Z2011,Z3783,Z541⟩,⟨Z924,Z2373,Z924,Z924⟩,⟨(R u121 Z1277 121),(R u57 Z2922 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z331,(R u128 (R u96 Z1652 96) 128),Z3563,Z331⟩,⟨Z589,(R u121 Z2102 121),Z3873,Z589⟩,⟨(R Z985 u81 81),(R (R u48 Z2461 48) u64 64),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1364,(R u62 (R u57 Z2952 57) 62),Z1364,Z1364⟩⟩,⟨⟨Z475,(R u100 Z1796 100),Z3635,Z475⟩,⟨Z705,Z2217,Z3923,Z705⟩,⟨(R u21 Z1078 21),Z2613,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u124 Z1424 124),(R u124 (R u121 Z3027 121) 124),(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u62 Z1510 62),Z3317,(R u65 Z70 65)⟩,⟨Z513,(R u37 Z1911 37),Z3756,Z513⟩,⟨(R u96 Z817 96),(R u101 Z2313 101),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u96 Z1222 96),(R u62 Z2771 62),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u100 Z177 100),(R u96 Z1582 96),Z3439,(R u100 Z177 100)⟩,⟨Z546,(R u100 Z2044 100),Z3792,Z546⟩,⟨(R Z934 u81 81),(R u48 Z2383 48),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1310,(R u121 Z2932 121),Z1310,Z1310⟩⟩,⟨⟨Z404,Z1732,Z3569,Z404⟩,⟨Z596,Z2143,Z3877,Z596⟩,⟨Z1011,Z2541,Z1011,Z1011⟩,⟨Z1388,(R u57 Z2956 57),Z1388,Z1388⟩⟩,⟨⟨Z489,(R Z1817 u97 97),Z3651,Z489⟩,⟨Z723,Z2221,Z3944,Z723⟩,⟨(R u85 Z1107 85),Z2636,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u124 Z1429 124),(R u121 Z3040 121),(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u124 Z1436 124),(R u128 (R u124 Z3096 124) 128),Z35⟩,⟨Z497,(R u100 Z1869 100),Z3689,Z497⟩,⟨Z779,(R u48 Z2236 48),(R (R Z4030 u56 56) u120 120),Z779⟩,⟨(R u21 Z1133 21),Z2645,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1529 96),Z3327,(R u1 Z103 1)⟩,⟨Z519,(R u37 Z1960 37),Z3763,Z519⟩,⟨Z897,(R u62 Z2335 62),Z897,Z897⟩,⟨(R u57 Z1248 57),(R u63 Z2824 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u100 Z187 100),Z1596,Z3512,(R u100 Z187 100)⟩,⟨Z556,(R u57 Z2074 57),Z3830,Z556⟩,⟨Z946,(R u63 (R u48 Z2392 48) 63),Z946,Z946⟩,⟨Z1335,(R u121 Z2937 121),Z1335,Z1335⟩⟩,⟨⟨Z459,(R u100 Z1754 100),Z3577,Z459⟩,⟨Z621,Z2169,Z3882,Z621⟩,⟨Z1040,Z2583,Z1040,Z1040⟩,⟨Z1394,(R u121 Z2981 121),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1447,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R u1 Z44 1)⟩,⟨Z501,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3710,Z501⟩,⟨(R u48 Z786 48),(R u100 Z2258 100),(R (R Z4061 u56 56) u120 120),(R u48 Z786 48)⟩,⟨(R u85 Z1166 85),(R u100 Z2676 100),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1553,Z3339,(R u65 Z129 65)⟩,⟨Z531,(R u101 Z1985 101),Z3778,Z531⟩,⟨Z903,(R u62 Z2346 62),Z903,Z903⟩,⟨(R u121 Z1268 121),(R u57 Z2917 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R Z296 u69 69),(R u128 (R u96 Z1647 96) 128),Z3524,(R Z296 u69 69)⟩,⟨Z565,(R u121 Z2093 121),Z3854,Z565⟩,⟨Z971,(R (R u48 Z2458 48) u64 64),Z971,Z971⟩,⟨Z1340,(R u121 Z2944 121),Z1340,Z1340⟩⟩,⟨⟨Z472,Z1785,Z3598,Z472⟩,⟨Z648,Z2193,(R (R Z3914 u56 56) u120 120),Z648⟩,⟨(R u85 Z1062 85),Z2591,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1408,(R u63 (R u57 Z3012 57) 63),Z1408,Z1408⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1496,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R u65 Z65 65)⟩,⟨Z505,(R u37 Z1906 37),Z3719,Z505⟩,⟨(R u96 Z809 96),(R u124 Z2265 124),(R (R Z4144 u56 56) u120 120),(R u96 Z809 96)⟩,⟨(R u96 Z1213 96),(R u124 (R u100 Z2693 100) 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z158,(R u63 Z1572 63),Z3434,Z158⟩,⟨Z542,(R u48 Z2020 48),Z3784,Z542⟩,⟨(R Z930 u81 81),(R (R Z2376 u112 112) u126 126),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1288,(R u57 Z2928 57),Z1288,Z1288⟩⟩,⟨⟨Z332,(R u96 Z1653 96),Z3564,Z332⟩,⟨Z590,(R u121 Z2106 121),Z3874,Z590⟩,⟨(R Z988 u81 81),(R u57 Z2490 57),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1365,(R u62 (R u57 Z2953 57) 62),Z1365,Z1365⟩⟩,⟨⟨Z478,(R u100 Z1797 100),Z3639,Z478⟩,⟨Z714,Z2218,Z3924,Z714⟩,⟨(R u21 Z1080 21),Z2616,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u96 Z1425 96),(R u124 (R u121 Z3028 121) 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u62 Z1518 62),Z3318,(R u65 Z71 65)⟩,⟨Z515,(R u101 Z1932 101),Z3758,Z515⟩,⟨(R u96 Z820 96),(R u101 Z2317 101),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u96 Z1225 96),(R (R Z2776 u53 53) u56 56),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u100 Z180 100),(R u96 Z1584 96),Z3458,(R u100 Z180 100)⟩,⟨Z547,(R u100 Z2050 100),Z3817,Z547⟩,⟨Z936,(R u63 (R u48 Z2385 48) 63),Z936,Z936⟩,⟨Z1311,(R u121 Z2933 121),Z1311,Z1311⟩⟩,⟨⟨Z405,(R (R Z1734 u33 33) u36 36),Z3570,Z405⟩,⟨Z614,Z2164,Z3878,Z614⟩,⟨Z1013,Z2553,Z1013,Z1013⟩,⟨Z1389,(R u124 (R u121 Z2974 121) 124),Z1389,Z1389⟩⟩,⟨⟨Z491,(R u100 Z1860 100),Z3661,Z491⟩,⟨Z747,Z2223,Z3950,Z747⟩,⟨(R u85 Z1108 85),Z2641,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u124 Z1430 124),(R u121 Z3041 121),(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1399935 ok1399935)
