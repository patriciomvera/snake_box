import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s2505768 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (lf 4228243495) (lf 121510330671253) (lf 1974385)) (node (node (lf 25840603766799) (lf 126454441230366) (lf 25840603766799) (lf 25840603766799)) (lf 1564735) (lf 53332555767837) (lf 8255135803)) (node (lf 1777813) (lf 127007083520135) (lf 9371954918371161194702) (lf 3162371)) (node (lf 15100813471) (lf 16040730831) (lf 62129454227529) (lf 3211583))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (lf 3288702993) (lf 9076798002144061571270) (lf 9445818464107209818288)) (node (node (lf 44532435656713) (lf 126457259802696) (lf 44532435656713) (lf 44532435656713)) (lf 1564833) (lf 139103322218709) (lf 14020102025499227422780)) (node (lf 51131384569883) (lf 128107132035271) (lf 8302034753247350751392) (lf 3211529)) (node (lf 125905692565637) (lf 62128917192777) (lf 1941613) (lf 3162443))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (lf 4093943829) (lf 123709622509781) (lf 2007267)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 11953868503918762827780) (lf 69825498701915) (lf 115457138711704186097745982)) (node (lf 18144022454295) (lf 5436448837) (lf 9003074085041039229124) (lf 3326241)) (node (lf 1333122667527847944) (lf 114912724066449) (lf 139104396091597) (lf 3424599))) (node (node (node (lf 9731907717) (lf 86871887822876) (lf 9731907717) (lf 9731907717)) (lf 16845856923) (lf 8255135771) (lf 8523800663)) (node (lf 47830836371475) (lf 47834058006599) (lf 123710025195735) (lf 8658083937)) (node (lf 8191210140627843104918) (lf 14832738445) (lf 9076870068535266394278) (lf 3178801)) (node (lf 90673421238059478307602444) (lf 5839151123) (lf 13503521126143398363182) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (lf 91277957943850287122137102) (lf 9002984002601856041108) (lf 111225898279995991999184976)) (node (node (lf 96217938927759) (lf 1638472) (lf 96217938927759) (lf 96217938927759)) (lf 1432213954964701230) (lf 68725718556749) (lf 16980598971)) (node (lf 1269787) (lf 1035941177416278150) (lf 1843297) (lf 3252619)) (node (lf 1319069) (lf 13893165199) (lf 7047258185) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (lf 11879702673) (lf 9076798002144061472918) (lf 974947)) (node (node (lf 82209907429036952849055752) (lf 117661971955796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 2105533) (lf 139103322218653) (lf 139104127525053)) (node (lf 51131384569877) (lf 8560262138234951729288) (lf 9445746396616225063072) (lf 3178773)) (node (lf 3154436103) (lf 101553901350691461298487368) (lf 68727060930637) (lf 3293515))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (lf 169328817504276) (lf 15101272279) (lf 2023635)) (node (node (lf 5704491029) (lf 131956831289446) (lf 5704491029) (lf 5704491029)) (lf 125907840344261) (lf 53332690001951) (lf 140203773386943)) (node (lf 34636831121431) (lf 7315497029) (lf 9003074083391570215076) (lf 3408169)) (node (lf 483375) (lf 132506252353737) (lf 139104127590573) (lf 3440987))) (node (node (node (lf 900799099506311300) (lf 117658213859356) (lf 900799099506311300) (lf 900799099506311300)) (lf 4094009373) (lf 14967070931) (lf 16577781975)) (node (lf 14429642899) (lf 47833655336967) (lf 140202833862871) (lf 8657969249)) (node (lf 18144022470673) (lf 5436465223) (lf 1908841) (lf 3424565)) (node (lf 12684992677) (lf 14698602707) (lf 132507192058063) (lf 3228003)))) (node (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (lf 12819226791) (lf 47834326425623) (lf 111225898279994892218925104)) (node (node (lf 927837190414786694) (lf 1867876) (lf 927837190414786694) (lf 927837190414786694)) (lf 17114325179) (lf 105181121517887267174711324) (lf 70926889607261)) (node (lf 87421711769747) (lf 40136939708425) (lf 70925010313249) (lf 3350935)) (node (lf 1319057) (lf 1712209) (lf 860233) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16174686381) (lf 5973401685) (lf 1007699)) (node (node (lf 7674638256168252850312) (lf 126458199326806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1613893) (lf 139103053652125) (lf 9445872513899808129212)) (node (lf 121506572181645) (lf 745549) (lf 15504023779) (lf 3244315)) (node (lf 11678310534) (lf 123709085573321) (lf 68726792429613) (lf 3211601))) (node (node (node (lf 1122313) (lf 1179664) (lf 1122313) (lf 1122313)) (lf 4228341811) (lf 14564368585) (lf 9224480056518695862450)) (node (node (lf 14295408787) (lf 139654083887216) (lf 14295408787) (lf 14295408787)) (lf 125907571875973) (lf 69825364451415) (lf 9445881521099197104318)) (node (lf 34636696870935) (lf 14027432133) (lf 61029808365607) (lf 3195179)) (node (lf 12483674284) (lf 8855446076609906966728) (lf 1957999) (lf 3211615))) (node (node (node (lf 86321394720901) (lf 131951865233436) (lf 86321394720901) (lf 86321394720901)) (lf 11658900734477227884572) (lf 53332555817045) (lf 206716105719896)) (node (lf 118208171532435) (lf 12027664488512367419398) (lf 140202833862815) (lf 17249067261)) (node (lf 1297054836638056464) (lf 7449731143) (lf 7047274597) (lf 3359035)) (node (lf 15906349229) (lf 51132995624981) (lf 132507191861423) (lf 3424613)))) (node (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 103367511405016791359471638) (lf 132506789224625)) (node (node (lf 26939175854089) (lf 2080894) (lf 26939175854089) (lf 26939175854089)) (lf 140200551866527) (lf 139103053766869) (lf 70926889361469)) (node (lf 981886983818403986) (lf 99135754527523827993837576) (lf 106390194929471084095471648) (lf 3514795)) (node (lf 303109) (lf 53331750412305) (lf 132506789388489) (lf 3211591))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (lf 12483715218) (lf 53332287332425) (lf 679987)) (node (node (lf 3422740499) (lf 126458870415456) (lf 3422740499) (lf 3422740499)) (lf 46734143692805) (lf 9298167940976811278492) (lf 69827243663455)) (node (lf 8117414157133615939724) (lf 1794253) (lf 13134568226422340206660) (lf 3178785)) (node (lf 3288653833) (lf 123709085573265) (lf 13429788191944442740780) (lf 3424597))) (node (node (node (lf 9740205138888510980100) (lf 125353990062096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 94905178124558541550665754) (lf 8255152219) (lf 1040503)) (node (lf 14295408773) (lf 954875284611965060) (lf 52232641437727) (lf 8658083965)) (node (lf 86441664369572614550798350) (lf 14832738501) (lf 108203214782563847118798886) (lf 3326251)) (node (lf 7315267629) (lf 5839167571) (lf 69826572574799) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 109961766567966) (lf 112710479126669) (lf 112710479126669)) (lf 12684992669) (lf 51133398294557) (lf 8389615707)) (node (lf 14563860617) (lf 127007486189767) (lf 140202699579599) (lf 141304224686305)) (node (lf 88521357631633) (lf 7449731087) (lf 7047274569) (lf 3244349)) (node (lf 3288719399) (lf 12544200349672429731860) (lf 1144046262788341966) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (lf 3154436111) (lf 9003002018649834406084) (lf 62129856946257)) (node (node (lf 9961593105863934074886) (lf 131951999451166) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 69823216705567) (lf 68725987057741) (lf 13946306041455445753914)) (node (lf 1777825) (lf 127008023109831) (lf 8265145767599913156766) (lf 3187075)) (node (lf 10805829777) (lf 14027448463) (lf 7584161893) (lf 3244351))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (lf 7583703085) (lf 8191327264458147414166) (lf 9445818464106941382832)) (node (node (lf 82209907356971112272592904) (lf 131954818023496) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 2105535) (lf 123709890928797) (lf 14020088513050138345532)) (node (lf 33537319477269) (lf 8560262142083443769540) (lf 9445746397716005191840) (lf 3244301)) (node (lf 11544076420) (lf 53331750363153) (lf 68727060930661) (lf 3195211))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (lf 169328817618980) (lf 119311441764553) (lf 2007251)) (node (node (lf 1946329107) (lf 131956697071716) (lf 1946329107) (lf 1946329107)) (lf 11953940561512800755716) (lf 53332690034719) (lf 115457138711701987074490430)) (node (lf 34636831121435) (lf 6241787981) (lf 9003074085041039229092) (lf 3211559)) (node (lf 1333122667527831560) (lf 132506252353741) (lf 139104396091565) (lf 3473751))) (node (node (node (lf 110510650499205) (lf 1277980) (lf 110510650499205) (lf 110510650499205)) (lf 1548349) (lf 104576584825608357357961242) (lf 7986798679)) (node (lf 47830836371463) (lf 56630151028807) (lf 140202833862875) (lf 70927023743073)) (node (lf 8191210140627843104910) (lf 15906480269) (lf 9076843046387410583718) (lf 3211569)) (node (lf 11879686309) (lf 14430150867) (lf 13503584177088541343790) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 9003002017000365523092) (lf 111225898279995991999184944)) (node (node (lf 113810124972175) (lf 1736788) (lf 113810124972175) (lf 113810124972175)) (lf 1432213954964701214) (lf 68725718556701) (lf 17114816731)) (node (lf 50031738740763) (lf 1035945575865442438) (lf 53332690051153) (lf 3260675)) (node (lf 15100813469) (lf 16040845519) (lf 7584161865) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (lf 16174686383) (lf 9076798001593970114710) (lf 974931)) (node (node (lf 6493974569610265067656) (lf 123159530176596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 2105521) (lf 139103053717709) (lf 9445872513900345131228)) (node (lf 85835946946058649289785356) (lf 8560262142083443769480) (lf 1859683) (lf 3211543)) (node (lf 6912598055) (lf 101553310987325458780586000) (lf 68727060930605) (lf 3342667))) (node (node (node (lf 11208417415) (lf 3342721) (lf 11208417415) (lf 11208417415)) (lf 4228358203) (lf 14564384969) (lf 2056419)) (node (node (lf 5704425477) (lf 138553901154406) (lf 5704425477) (lf 5704425477)) (lf 112713432342661) (lf 69825498701903) (lf 9445881521099734106334)) (node (lf 52229017165847) (lf 5167947789) (lf 9003074085041038983332) (lf 3457321)) (node (lf 163831125229612) (lf 123709085524113) (lf 1080994217999302828) (lf 3178845))) (node (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (lf 8389107757) (lf 14967070875) (lf 1693423836555182168)) (node (lf 10671546503) (lf 56629748359175) (lf 123710025162911) (lf 14167680482238421401696)) (node (lf 53328528793629) (lf 6376005711) (lf 62129454243941) (lf 3473717)) (node (lf 11611185293) (lf 14430134419) (lf 132507192058031) (lf 3309923)))) (node (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 103367511432038939215151174) (lf 132507192107185)) (node (node (lf 927837191354310790) (lf 1884262) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226783) (lf 123709890978005) (lf 68727732019293)) (node (lf 102815008792731) (lf 44535120453641) (lf 106390194929471084095537232) (lf 3391749)) (node (lf 1843361) (lf 53331750412361) (lf 132506789404901) (lf 3260741))) (node (node (node (lf 1105927) (lf 3277179) (lf 1105927) (lf 1105927)) (lf 16174686353) (lf 53332287348809) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 138552827412566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 46734412161093) (lf 9298167940976811344076) (lf 9335178535360133824700)) (node (lf 6936696433977169445004) (lf 745551) (lf 15436906723) (lf 3326235)) (node (lf 15436406918) (lf 132505178595529) (lf 13429788193594314358860) (lf 3293521))) (node (node (node (lf 4899020807) (lf 109960827043856) (lf 4899020807) (lf 4899020807)) (lf 4228341787) (lf 15101272265) (lf 16980549861)) (node (node (lf 117108525670547) (lf 139654889193596) (lf 117108525670547) (lf 117108525670547)) (lf 125908377247941) (lf 52232909938719) (lf 9445881518900173848766)) (node (lf 34636696838159) (lf 14832771277) (lf 56631493189671) (lf 3244331)) (node (lf 1417261) (lf 8855378520966094717072) (lf 69826572574823) (lf 3318163))) (node (node (node (lf 95117487743109) (lf 138548935098396) (lf 95117487743109) (lf 95117487743109)) (lf 12685107357) (lf 68725987057755) (lf 206716776808536)) (node (lf 118208171532423) (lf 12027736546106405347334) (lf 140202699612375) (lf 141304358904033)) (node (lf 1297089471455674396) (lf 5302181903) (lf 7584161895) (lf 3391803)) (node (lf 15906218125) (lf 46734814781461) (lf 140203773452495) (lf 3457381)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391859) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1450033) (lf 103367511432038939215052822) (lf 9445818464107210014928)) (node (node (lf 44531361898505) (lf 116561655005256) (lf 44531361898505) (lf 44531361898505)) (lf 140200551768223) (lf 121510733455517) (lf 68726792364093)) (node (lf 981886983952621714) (lf 99135754527527676485877768) (lf 106390194929471083827036192) (lf 3547567)) (node (lf 827429) (lf 53331750395977) (lf 131957033582820) (lf 3227975))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (lf 4094058533) (lf 6510288981) (lf 13651140118577370775602)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (lf 55530236715013) (lf 9298167940976408625308) (lf 115457138711704186634747998)) (node (lf 8117414155484147122316) (lf 1794255) (lf 13134568226422340206628) (lf 3211553)) (node (lf 3288637449) (lf 132505178595473) (lf 139104396091621) (lf 3473749))) (node (node (node (lf 9731907719) (lf 131951059927056) (lf 9731907719) (lf 9731907719)) (lf 12819341499) (lf 6241869851) (lf 974951)) (node (lf 117108525670533) (lf 1026932878649892996) (lf 69825364418591) (lf 70927023841393)) (node (lf 122606352326811) (lf 15906480325) (lf 108203214755541699262988326) (lf 3391789)) (node (lf 4094009381) (lf 6107603027) (lf 69826572574767) (lf 3440993))) (node (node (node (lf 112711552966797) (lf 117658348077086) (lf 112711552966797) (lf 112711552966797)) (lf 16980091053) (lf 68725718605853) (lf 8389615675)) (node (lf 1777815) (lf 113812943986823) (lf 122609976598687) (lf 17249050865)) (node (lf 10805829789) (lf 100949364644900102929432590) (lf 860263) (lf 3277117)) (node (lf 4228259887) (lf 12544182333624451366932) (lf 1080995317645164718) (lf 3457383))))) (node (node (node (node (node (lf 141838207991812) (lf 3162479) (lf 141838207991812) (lf 141838207991812)) (lf 7449468967) (lf 8117540287063797563540) (lf 70926084186161)) (node (node (lf 87420906365063) (lf 138549069316126) (lf 87420906365063) (lf 87420906365063)) (lf 69823216607263) (lf 53332555702301) (lf 17114833147)) (node (lf 1777801) (lf 127008023044231) (lf 9371954918371161129118) (lf 3195139)) (node (lf 123705863954577) (lf 14966972615) (lf 7047258185) (lf 3277119))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (lf 7583703057) (lf 9076798002144061571222) (lf 9445818463007429755056)) (node (node (lf 82209907429028706310520840) (lf 138551887888456) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 17248542881) (lf 139103322218701) (lf 14020102025498287898684)) (node (lf 51129505521685) (lf 7969930299079227113608) (lf 9445746397716005126304) (lf 3244303)) (node (lf 15302230181) (lf 62127843385361) (lf 62129722662989) (lf 3244363))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (lf 169328817618964) (lf 14564384981) (lf 2056439)) (node (node (lf 5704425491) (lf 138553766936676) (lf 5704425491) (lf 5704425491)) (lf 11953940565911115702276) (lf 53332690001999) (lf 115457101795695841518534718)) (node (lf 52229017165851) (lf 7315529805) (lf 8707908163813707907236) (lf 3227943)) (node (lf 385069) (lf 123709085556881) (lf 132507057627309) (lf 3359067))) (node (node (node (lf 13490004101) (lf 109961632350236) (lf 13490004101) (lf 13490004101)) (lf 4094124061) (lf 14967087323) (lf 17114783975)) (node (lf 1252017190627065862) (lf 43435608825863) (lf 123710025195679) (lf 8658067569)) (node (lf 8191210140627843072142) (lf 8707854109071898083468) (lf 9076870068535266164902) (lf 3244337)) (node (lf 11879686285) (lf 14698586323) (lf 13503584176538181550126) (lf 3162467)))) (node (node (node (node (lf 9798992004) (lf 3309935) (lf 9798992004) (lf 9798992004)) (lf 12819243183) (lf 9003002018649834291348) (lf 111225344864161882050265136)) (node (node (lf 113811198713999) (lf 1753174) (lf 113811198713999) (lf 113811198713999)) (lf 1432213954964602910) (lf 105180088500219139439820828) (lf 17114816699)) (node (lf 10404368998033204142098) (lf 1646665) (lf 53332689952801) (lf 3293443)) (node (lf 10805813393) (lf 14966972559) (lf 925801) (lf 3178821))) (node (node (node (lf 13221666949) (lf 3162491) (lf 13221666949) (lf 13221666949)) (lf 132503030849681) (lf 1777753) (lf 974899)) (node (node (lf 7674566190327676371080) (lf 138552693194836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 2105505) (lf 121510330736797) (lf 9445872513900345131196)) (node (lf 103914386186381) (lf 8560262142083443753096) (lf 6913040483) (lf 3277079)) (node (lf 6912532487) (lf 101553901283135817486237712) (lf 62129722466349) (lf 3359055))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 4094124059) (lf 123709622493385) (lf 2056403)) (node (node (lf 10182981046450943836164) (lf 139653412798566) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 125908377215173) (lf 53332689936415) (lf 9445881521099734106302)) (node (lf 52231030448159) (lf 7315628109) (lf 1892455) (lf 3522857)) (node (lf 1433773) (lf 132505178546321) (lf 1135039063399170220) (lf 3277149))) (node (node (node (lf 24740957888517) (lf 125354795368476) (lf 24740957888517) (lf 24740957888517)) (lf 8389107741) (lf 9224371956933029675162) (lf 206716776923240)) (node (lf 14429708439) (lf 56630687948871) (lf 140202833862863) (lf 141304359002353)) (node (lf 53328528793617) (lf 7449747535) (lf 7047274597) (lf 3506485)) (node (lf 15906218149) (lf 1744981) (lf 140203907735759) (lf 3342691)))) (node (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (lf 12819226767) (lf 103366625961301253300994070) (lf 132507057856721)) (node (node (lf 1187857) (lf 1966192) (lf 1187857) (lf 1187857)) (lf 17114325167) (lf 139103322218715) (lf 68727732019261)) (node (lf 120407194837147) (lf 44535120437257) (lf 106389051217826615441096736) (lf 3416479)) (node (lf 1351717) (lf 62127843434569) (lf 128108608659657) (lf 3293509))) (node (node (node (lf 1543577607) (lf 3309947) (lf 1543577607) (lf 1543577607)) (lf 483379) (lf 6510288983) (lf 811091)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (lf 55530505183301) (lf 8265136760400524181660) (lf 9445872510601273245884)) (node (lf 8117288054694580748428) (lf 181425459019852) (lf 1876069) (lf 3522845)) (node (lf 3288653861) (lf 114912858284177) (lf 13429734148748914294828) (lf 3342673))) (node (node (node (lf 4899020805) (lf 117657408552976) (lf 4899020805) (lf 4899020805)) (lf 8254906427) (lf 1794139) (lf 16980549845)) (node (lf 10537312389) (lf 117111747289221) (lf 69825364451359) (lf 9408965512754617893054)) (node (lf 52228882882575) (lf 15906513101) (lf 61029808136231) (lf 3260715)) (node (lf 3288703013) (lf 8855446076609906966672) (lf 62129856897103) (lf 3342687))) (node (node (node (lf 112709673787525) (lf 139648446742556) (lf 112709673787525) (lf 112709673787525)) (lf 16980091067) (lf 53332555816989) (lf 2056315)) (node (lf 963857191810515078) (lf 12027736550504854511622) (lf 122610245099679) (lf 17249067249)) (node (lf 1297089471455658000) (lf 7449862223) (lf 62129454243913) (lf 3440955)) (node (lf 8707709976289488437388) (lf 51132995510293) (lf 140203773452463) (lf 3539301)))) (node (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (lf 3288719377) (lf 103367511432038389123694614) (lf 9445818464107210014896)) (node (node (lf 18143082815497) (lf 123158724870216) (lf 18143082815497) (lf 18143082815497)) (lf 1564861) (lf 139103053766813) (lf 14020102025499227553884)) (node (lf 1286173) (lf 99135754527527676485861384) (lf 106390194929469984315408416) (lf 3383707)) (node (lf 6778298373) (lf 62127843418185) (lf 128108541542600) (lf 3342663))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (lf 4094058517) (lf 5973385289) (lf 2023669)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (lf 55531042086981) (lf 1826911) (lf 115457138711704186634747966)) (node (lf 8117414157133615890572) (lf 14631420108) (lf 13134550210374361710628) (lf 3244321)) (node (lf 1333122667527847972) (lf 123709085556937) (lf 132507057823949) (lf 3490133))) (node (node (node (lf 110510650499207) (lf 138548129792016) (lf 110510650499207) (lf 110510650499207)) (lf 12819325083) (lf 6376087635) (lf 974935)) (node (lf 954848892909928580) (lf 1026937276964839556) (lf 69825364353055) (lf 70927023841377)) (node (lf 7010483411371519295630) (lf 13758931085) (lf 108203214782563847118569510) (lf 3522861)) (node (lf 7315234853) (lf 5704933395) (lf 69826438291535) (lf 3473761))) (node (node (node (lf 918828891648401540) (lf 123155906297886) (lf 918828891648401540) (lf 918828891648401540)) (lf 16980091037) (lf 53332555767885) (lf 8523833435)) (node (lf 1319061) (lf 127008023060679) (lf 140202699579551) (lf 17249050849)) (node (lf 10805829777) (lf 14027448519) (lf 7047274569) (lf 3326269)) (node (lf 3288719375) (lf 12544200349672429617172) (lf 1144046262788145326) (lf 3178861))))) (node (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 9003002018649834406036) (lf 62129722499121)) (node (node (lf 96216999387271) (lf 139648580960286) (lf 96216999387271) (lf 96216999387271)) (lf 1432179320012783646) (lf 68725987057693) (lf 16980599003)) (node (lf 972865490509791368) (lf 963883583378350214) (lf 9371950412022486253726) (lf 3227907)) (node (lf 10805813393) (lf 16040714439) (lf 860261) (lf 3326271))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (lf 11216124826914795126800) (lf 9076770979996205891734) (lf 1007735)) (node (node (lf 82209907429036952849072140) (lf 139651399532616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1548465) (lf 123709890863261) (lf 141304224653533)) (node (lf 51131384602653) (lf 8560226109437932765320) (lf 9445746397715736690848) (lf 3522833)) (node (lf 1368103) (lf 62128917192721) (lf 62129722662957) (lf 3260747))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (lf 169328146415636) (lf 123709622509769) (lf 2023651)) (node (node (lf 1946329093) (lf 139653278580836) (lf 1946329093) (lf 1946329093)) (lf 117111747322053) (lf 69825498701911) (lf 141304358756543)) (node (lf 18144022421519) (lf 6241755205) (lf 9003056068993060733092) (lf 3326247)) (node (lf 483373) (lf 132505178579089) (lf 139104127590605) (lf 3391835))) (node (node (node (lf 13490069641) (lf 116558702215196) (lf 13490069641) (lf 13490069641)) (lf 8389107771) (lf 14832853147) (lf 17114783959)) (node (lf 10671546515) (lf 56630687899719) (lf 123710025162959) (lf 8658067553)) (node (lf 1318945) (lf 1695823) (lf 9076870067985174806694) (lf 3391797)) (node (lf 15906250925) (lf 14295916691) (lf 140203907735783) (lf 3195235)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 11879702671) (lf 1761367) (lf 111225898279995991730552880)) (node (node (lf 113810124955783) (lf 1835104) (lf 113810124955783) (lf 113810124955783)) (lf 12819325087) (lf 105181121531399715726917660) (lf 2072701)) (node (lf 10404369013426366930962) (lf 44535120453701) (lf 53332555735073) (lf 3326211)) (node (lf 15100813469) (lf 16040714383) (lf 7584161865) (lf 3195205))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 11879686289) (lf 53332287348821) (lf 1007715)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1153025970829394080) (lf 139103053717661) (lf 9445872513900345000124)) (node (lf 121508719730843) (lf 647245) (lf 194620404039779) (lf 3326231)) (node (lf 1324114368627269638) (lf 101553901350691461298487312) (lf 68726792429645) (lf 3178833))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 8254890043) (lf 15101272277) (lf 1859795)) (node (node (lf 10537312403) (lf 138554572243056) (lf 10537312403) (lf 10537312403)) (lf 117111478853765) (lf 69825498701855) (lf 9445881521099733975230)) (node (lf 17044242358287) (lf 6241755149) (lf 61029808365639) (lf 3162411)) (node (lf 1532077) (lf 132506252353681) (lf 1135037413527748780) (lf 3342685))) (node (node (node (lf 9887797121271134789636) (lf 126454307012636) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 68723570745373) (lf 1810525) (lf 206716776923224)) (node (lf 14429642887) (lf 56630687883271) (lf 123710025097375) (lf 141304359002337)) (node (lf 53328528777233) (lf 6375989319) (lf 57731273498697) (lf 3522869)) (node (lf 12684992653) (lf 51132995625029) (lf 140203907735727) (lf 3391845)))) (node (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 103367511432038939215151126) (lf 141303419314385)) (node (node (lf 9346855575561) (lf 2064508) (lf 9346855575561) (lf 9346855575561)) (lf 17114325151) (lf 123709890977949) (lf 68727731888189)) (node (lf 120407194820755) (lf 99135754527527676485877828) (lf 106390194929471084095537184) (lf 3449251)) (node (lf 368677) (lf 62128917192783) (lf 132506789404873) (lf 3342661))) (node (node (node (lf 2617319431) (lf 3342715) (lf 2617319431) (lf 2617319431)) (lf 417811) (lf 5973401673) (lf 811059)) (node (node (lf 3422724115) (lf 125359358771296) (lf 3422724115) (lf 3422724115)) (lf 55531042054213) (lf 9298167940976811344028) (lf 2089087)) (node (lf 8117414157133615939732) (lf 1695949) (lf 59930430971973) (lf 3522847)) (node (lf 2617548809) (lf 132506252353743) (lf 13429788193594314162220) (lf 3391829))) (node (node (node (lf 4899086345) (lf 123154966773776) (lf 4899086345) (lf 4899086345)) (lf 8254873627) (lf 6376104027) (lf 16443547861)) (node (lf 14295474325) (lf 125908377182341) (lf 69825364418639) (lf 2105473)) (node (lf 86440483642843358226989070) (lf 14027432077) (lf 108203214782563847118798918) (lf 3309867)) (node (lf 4094042157) (lf 1728595) (lf 62129856897071) (lf 3375457))) (node (node (node (lf 95118293082253) (lf 1294366) (lf 95118293082253) (lf 95118293082253)) (lf 139100906021021) (lf 68725718605909) (lf 8523849851)) (node (lf 1237141) (lf 118211393167559) (lf 140202699612319) (lf 17249067233)) (node (lf 10805829789) (lf 6375989263) (lf 7584161895) (lf 3178813)) (node (lf 1433647) (lf 12544200349672429731908) (lf 140203773255855) (lf 3359079)))) (node (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (lf 7583703087) (lf 122609976533143) (lf 8892402629997261095088)) (node (node (lf 26940249612297) (lf 125357748158536) (lf 26940249612297) (lf 26940249612297)) (lf 1564849) (lf 123709890928845) (lf 14020102025499227553852)) (node (lf 33537319477275) (lf 128106595147973) (lf 9445746397716005191888) (lf 3178761)) (node (lf 6778363941) (lf 62128917192781) (lf 131957033582792) (lf 3490121))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (lf 3422855189) (lf 6510288969) (lf 2056437)) (node (node (lf 10403111059) (lf 139653010145376) (lf 10403111059) (lf 10403111059)) (lf 55531042021381) (lf 53332690034775) (lf 115457138711704186634616894)) (node (lf 1302559) (lf 1679437) (lf 13134568226422339960868) (lf 3293473)) (node (lf 1333122666856742920) (lf 132505178579145) (lf 132507057823917) (lf 3359063))) (node (node (node (lf 13490004103) (lf 139647641436176) (lf 13490004103) (lf 13490004103)) (lf 12550824091) (lf 8255168603) (lf 8523800679)) (node (lf 1237015) (lf 1630279) (lf 105785658228184424664121374) (lf 8658083953)) (node (lf 8191075032088930599054) (lf 15906611405) (lf 9076870068535266394310) (lf 3522863)) (node (lf 7315365933) (lf 6107619411) (lf 69826438291503) (lf 3490145))) (node (node (node (lf 918828892453707908) (lf 125354929586206) (lf 918828892453707908) (lf 918828892453707908)) (lf 139100905906333) (lf 68725987057749) (lf 8523833403)) (node (lf 1220745) (lf 118210990497927) (lf 140202699514015) (lf 17248952545)) (node (lf 1319071) (lf 14966989007) (lf 7584161893) (lf 3162431)) (node (lf 7449485359) (lf 121510330785941) (lf 1144045712428351662) (lf 3244397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235621f843b1135 0x235e17384330825 0x223446cc435111d 0x2376262841291b7) (w 0x15cc44a48df85da 0x10d445548e19126 0x10c445748a99152 0x1afa454c8a90876)) (q (w 0xf6420b48ab8cee 0x1a7431883f691c7 0xa4414a81d091cb 0x18ac31886be8523) (w 0x17c032800c91cf 0x23ae37b852891d3 0x1052476c83d0fdd 0x1ac220ac41b0c56))) (q (q (w 0x108220dc6b50c7e 0x1efa358c66709f2 0x20f441d46b5908e 0x1a74478c7d911df) (w 0x1514320854a91e7 0x152e2e986bc8a8b 0x23d6324864d0d95 0x101c2dd802d05b5)) (q (w 0x195434386ab0806 0x18e420b48f787ca 0x138c19e48f98c5a 0x1034321840491f7) (w 0x1aac3268406880b 0x1a14355440d8caa 0x199c21248fd8caa 0x2112480c0ed11ff)))) (q (q (q (w 0x3ac0064903908e 0x1924214490581ce 0x139c17b84238846 0x241e32286aa8853) (w 0x2426147829303a1 0x207a485c52d0aad 0x19bc486c845108e 0x1a1437886ae921f)) (q (w 0x64c0bf887c9223 0x245634286ae9227 0x1c7638e88190c75 0x1da240cc6f70a45) (w 0x15cc3074917904a 0x1fec40b87c29233 0x246e31a853c8f87 0x1f6448ec83d0f6d))) (q (q (w 0x1f7e3f087de923f 0x1ee2490c2fd084d 0x18c435d47b9904a 0x100a492c4131247) (w 0x1a143564927858e 0x24ae17f84229253 0x24b644484511115 0x1012395c72b01c9)) (q (w 0x5dc0af492f858e 0x24ce1e485289263 0x106a408c8471021 0x1f4c3d449358b76) (w 0x24de0e583350eae 0x9d413d85ef03a1 0xdcc1bc89249273 0x72c388875886f3))))) (q (q (q (q (w 0x249631b853c8eb3 0x240249dc68903a1 0x5dc083490189fa 0x126c256833c927b) (w 0xca41a8832a927f 0x1cbe388872e9283 0x106a4a1c83d0ecd 0x1db24a2c4b10b82)) (q (w 0x251e12387bd0fc2 0x205c3dd494987f6 0x1eee29e83fb0fe6 0x21f24a5c7e10f79) (w 0x106a4a6c18b02ee 0x2094411494f8b42 0x254e48e882092a3 0xcf24aac18b020d))) (q (q (w 0x256624f89578926 0x1fda4adc4eb0845 0x19f435f47f7908e 0x257e2dd861c92bb) (w 0x72a4b0c63907f5 0x204442247578eae 0x21161ac833c9023 0x1b3c10bc2170bf5)) (q (w 0x324b1c68b0d96 0x10524b2c0ef01d2 0x245c41f4967886a 0x25a6412883e922f) (w 0x1a8248bc9170d41 0x12b4497496b890e 0x25be068800c92db 0x5bc28c497181b2)))) (q (q (q (w 0x25d631386a092e7 0x25de06a80cf0019 0x90a4bcc2cd0a8d 0x245e1368487122e) (w 0x1f024bdc6390489 0x25f62098849104a 0x1c1a4bfc6850d95 0x143a98981903a)) (q (w 0x151c0f685cc9307 0x26043d249858a82 0x144a4c0c335000a 0x23c435048f391e6) (w 0x261e40e87a491e3 0x104a4c4c62f0a75 0x11b24c5c661098e 0x15024c6c115093a))) (q (q (w 0x9fc0e8498f8b8e 0x1c44387427784ee 0x1c3e31a853884ff 0x1c543db87ef07ee) (w 0xa0433a86be8e23 0x26460cd81bc8fdf 0x3241fc49938b06 0x162429e49958902)) (q (w 0x247c28b49978336 0x266613182ae923f 0x266e44885a31129 0x186a478c8f10a2d) (w 0x186c2e7862303ce 0x267e34681d0933b 0x24223cfc7e10f3d 0xe9c28d47e184f2)))))) (q (q (q (q (q (w 0x268e15b83f69343 0xfe23dcc7b9107d 0x20fc3de86a10c62 0x1da43b687170e32) (w 0x1c2438380048e2f 0x91c31c83f88e0f 0x188c1aa85ce8e13 0x44c0b045cf8c3a)) (q (w 0x1da613186a08e33 0x1db644f85a31145 0x22223dec759101d 0x1a724d2c891056e) (w 0x1c6c3a649a78692 0xe842c7831a8e9b 0x26ae08981389353 0x72a38dc71b0edd))) (q (q (w 0x168434e476f9306 0x1c5e38b82449307 0xfe23a9c7530395 0x189c315869d0f72) (w 0xfe4318869c935b 0x26c63178538935f 0x1a823d2c7a50669 0x1edc41d83f70c62)) (q (w 0x205c40a49b38e2a 0x13dc08a846c902b 0x258412349b58d16 0x1ede41e87670f6e) (w 0x26de1d083a710a5 0x1afa4dcc0710279 0x11f41fb49bb8c66 0x1c0c3808004937b)))) (q (q (q (w 0x1c0e08881608e03 0x1d2a4dfc48107f1 0x120428b474b902e 0x270e15883f69383) (w 0x262a4e2c6850d99 0x120443149c787b2 0x272e08881369393 0x9144e6c6330d41)) (q (w 0x1c543b3883b139f 0x1d9e16b84048e2b 0x101a41dc0610159 0x32438b49d1895e) (w 0x168c34e471784da 0x27563de85e093a7 0x180c133836d040e 0x144c35d88ab03be))) (q (q (w 0x1f5c424869d0d42 0x1f0442388251072 0x19dc33089c70f7e 0x97c32847bf88fe) (w 0x131c3df425f84c2 0x16ac135869e84c3 0x1f06038883a8f7f 0x5940b180e70231)) (q (w 0x1aec408860a8faf 0x1012408c5db043e 0xf8c20448398562 0x1c5e24587169077) (w 0x14ea4e3c6290a71 0x276612389d78c6e 0x276e31183550c39 0x10644eec6350aad))))) (q (q (q (q (w 0x278604480b093bf 0xfe24f1c5d30d75 0x14c42b149e58916 0x27a603b813c93cf) (w 0x27ae34f89690fe1 0x10824f6c4e70841 0x7424f7c3e909c2 0x1e3a139c27304f2)) (q (w 0x177c49b478f9062 0x18d42ad49f18bba 0x204e412881293e7 0x14a24fac62f0aad) (w 0x1fc24fbc4a5077a 0x205c3fd47f1904a 0xedc27385268ff7 0x14a24fdc33d13f3))) (q (q (w 0x148a4fec3c3094e 0x27f44fd84e1092e 0x27f616f856693f7 0x10123f9c8170fe5) (w 0x25a4411481788de 0x19ac4ffc6a112d3 0x280e33b86d91403 0x1054502c6b5103d)) (q (w 0x281e21b82e70cd6 0x105a504c90d0cd5 0xf64505c66b140a 0x28244554a0d8862) (w 0x14f2507c6590db2 0x17442af4a118562 0x285608981369427 0x285e2c8857b1141)))) (q (q (q (w 0x2866108804b0361 0x283a50dc5bb0d59 0x11c2b14a1d89b6 0x283632e8a0c943f) (w 0x2222510c5670b3d 0x19942b14a23886e 0x289e158831c944b 0x14a2514c3a50639)) (q (w 0x9fc0024a2b86aa 0x28b6270842284ff 0x21da517c0570639 0xa444848899143a) (w 0x161c4614a1d8502 0xb9c2ae4a318b1a 0x28d629685589467 0x208a51bc3010655))) (q (q (w 0x13a447f48139026 0x2400380f49047 0x3d6296855a8013 0x1b3247fc66305ce) (w 0x165c1954a39933e 0x20943fc4a3b8792 0x209625084068ff3 0x28f613d827503a1)) (q (w 0x2792509c2df1425 0x14c42af4a3f8192 0x290e17384129483 0x28ea39bc78b0e6d) (w 0x17bc4cf4a3b8602 0x1e424cfc6d30d9e 0x261e1618335130e 0x29162c8858d1145))))))) (q (q (q (q (q (q (w 0x1aac523c64b0a91 0x1b9436f88d29493 0x1b4432286d29497 0x10a622384288da3) (w 0x1f02369c65712f1 0x15bc47f47c1830e 0x235e33188d691ff 0x292246fc66311bd)) (q (w 0x196450149798ca6 0xde626b83789407 0x281a130c42f04c1 0x1c340024a078cc6) (w 0x1c1638280048e1b 0x6a002c70b0009 0x1d3c0e5401b8e26 0x1c4e3a881ca8e17))) (q (q (w 0x7820e5c7550395 0x1d740f0474f8eb6 0x8263af820883c3 0x9623a8c77104b1) (w 0x1dd412c47558ee6 0x1d6e3d0833484b3 0xcd23aec7a30669 0x1ea419a475f8f4e)) (q (w 0xcd63d583348ee3 0x118a1bdc7ad06f5 0x1f1c23147738f8a 0x118e3e484628eeb) (w 0x14ba3d0c7e90a5d 0x1f9c29747a38fda 0x1ea63f5852e8f4f 0x18ea297c7e50a5d)))) (q (q (q (w 0x20cc341463b9036 0x1eb641b86828f57 0x1a0a3e2c8350d05 0x211c3a84683905a) (w 0xdee423837a8ea3 0x6a3b9c8470ee5 0x20f43a7401b907a 0x1d5641e87548e9f)) (q (w 0x18ea3bac83d0ee9 0x1e2c39a463b907a 0x1c9e3c587268e6b 0x8220f0c78b03c1) (w 0x20bc3bf42098f16 0x1e2e41788048eff 0x1d6a385c82f0e15 0x20bc297475b905e))) (q (q (w 0x1a0e41786828a5f 0x1c4a382c8310e09 0x20c43ae47139062 0x1e9e41887a68ebb) (w 0x1e423a2c81d0e89 0x20743cd4791903a 0x1e8640e87a08f37 0x123c9c80b0f25)) (q (w 0x202c0e540059016 0x1d7e405875e8397 0x1e5239fc7d30e7d 0x1f4c3d947958fa6) (w 0x1c363e9870c8f67 0x1e1a3b8c7d30ee1 0x1e2439947878f12 0x1d1e3c487468e67))))) (q (q (q (q (w 0x1d023bec7890ef9 0xce447b47418f12 0xde633083788f13 0x281a130c6dd04c1) (w 0x66c4ec47c78af2 0x1f4e0cd853e8f93 0x1f960cd89250485 0x323f3c05f1475)) (q (w 0x161c44f47e9859e 0x8d43b747eb8b22 0x9140cc87ed846e 0x23b43f248058492) (w 0x275c12147e59286 0x20fc38d87f11017 0x160c2d1869f1086 0x7c4357481b8336))) (q (q (w 0x1934416c5cb103b 0x1954203840506b6 0x24da206c4a1081a 0xba4383482f8692) (w 0x20c620b841507c2 0x20ce32e843111c5 0x32416c82d0d55 0xd6c416483587ce)) (q (w 0x204c30848378806 0x204e2c583a50cd6 0x18bc3b587f30a75 0x66c2c1881b0486) (w 0xac4205476b8b46 0x206c319876a907b 0x14ec317869c8ed7 0x260240dc8ed11de)))) (q (q (q (w 0xc72421c3dd07b6 0x258412248478742 0x24ea471c943123a 0x23de20d86af03ce) (w 0x1dbe0d581ad0edd 0x6f2492c6850d9d 0x74249dc195034e 0x25724b0c22f0452)) (q (w 0xe7c19a49d78982 0x193421349d9872e 0x28ee2618516940f 0x1a1c27a83e91319) (w 0x29264b08850931b 0x2936428818d10c5 0x293e3b888010b71 0x209a528c3db07f1))) (q (q (w 0x11c41fb4a538e96 0x295e260851694ab 0x199c4924a5988e2 0x2976237894e94b7) (w 0xa2e14581c90519 0xa3644c829710ed 0x172a51dc4711475 0xcf252fc6ad06be)) (q (w 0x2140b24a6189e6 0x13f414b8a5a94c7 0x11d452b4a658de2 0x299e1ae807e94af) (w 0x1aba534c2fb0649 0xbdc3584a6b86be 0x29be255892694db 0xaba538c6f11249)))))) (q (q (q (q (q (w 0xe7c28e4a73852e 0x29de14186be94eb 0x24aa53cc5d30c11 0xa0415740f381e6) (w 0xd7401482da9257 0x29f627d842294f7 0x1af253fc67b0d41 0x1b0a540c1fb03fe)) (q (w 0x24a2541c1fb03fe 0x1ff42db4a858de2 0x1bd45394a878eb6 0x89c385876094e7) (w 0x2a2600b853e8ec3 0x10823d7c75b0f5d 0x16da545c66905fa 0x9fc3cb4a8d83b2))) (q (q (w 0x1092547c0170582 0x25fa548c3e30886 0x1bb452d4a938dda 0x2a5e0eb86a4952b) (w 0x2a662d782bd0e21 0x28d254dc03f0ab5 0x209a54ec1ff03f2 0x14b4338853b0fe6)) (q (w 0xdd42ab47f38cb6 0x2a6a550c36f153f 0x18ac3384a9b807a 0x2a9627e88849547) (w 0x2a32160c3410581 0x2a944694aa7868a 0x2aa62f38622954b 0x56229cc52d0a71)))) (q (q (q (w 0x6745444aab821e 0x2a261c987a4833b 0x225c556c6fb1129 0xd1c1a6853e955f) (w 0x2ace3ac88029563 0x1bec4684ab5951a 0x1bd44694ab78de2 0x1b4255bcab7119e)) (q (w 0xbf42af4ab98bce 0x2af62f385971577 0x21da55fc3e30815 0x196c07a4ac189fa) (w 0x146c1b686ba81eb 0x75c34f4ac38996 0x26c434f4ac58b62 0x2b065608898958f))) (q (q (w 0x1c72564c3930635 0x7f45554acb8a5a 0x16c44c48ac49557 0x2a5e0ec8a969313) (w 0x2b161f184431241 0x20a2529ca530385 0x2142566c31d0f3e 0x1782567c8950466)) (q (w 0x132c35f4ad19012 0x2b5633f86bc95a7 0x2b5e20483590971 0x24a23fdc7fb104d) (w 0x12bc42e4ad98b86 0xd144724adb909a 0x8c41574add8682 0x1bd414b817b133e))))) (q (q (q (q (w 0x1dc440085b495bf 0x1a82571c1df15c3 0xf6c1fb4ae58cf2 0x1b0c31386c095cf) (w 0x12c424e833c8d83 0x1bd4148899e8963 0x14ec31786a28d87 0x23b40ec81d503ae)) (q (w 0xa4451c4ae991de 0x28e637a82310456 0x28e42cb85e713b5 0x2a2a4edc6f50bce) (w 0x1ab2545c44307c6 0x170c3564aeb8d12 0x101c422840895db 0x132c2608770908b))) (q (q (w 0x132c26087a495df 0x29561ed8a5495e3 0x742579c4ab0679 0x10aa57ac2310456) (w 0x11fc44b4af785be 0x11fc2d1871095f3 0x2bf617b833c95f7 0xca257fc6790d39)) (q (w 0x6c2580c94105ba 0x2c0e2b1855f0426 0x17602e83cd0655 0x2c1619580230645) (w 0x25fa583c2dd0645 0xc9210bca5b042e 0xf041924b098086 0x32031c0630596)))) (q (q (q (w 0x19dc35d42cb87d6 0x2c3603c813c9617 0x17062e084ab11f9 0xfda3b4c6750ed1) (w 0xb8c54f4b0f8a6e 0x2a86550851a953f 0x2002588c04105e1 0x2c4e2da82c30f2a)) (q (w 0x2c561fc81df002e 0x24742d782bd11c9 0xda42ab4b1791de 0x2a865508b1986da) (w 0x2c6e058801d015d 0x2af258ec4f30841 0x17442ac4abd8cce 0x1a8433a862f0daa))) (q (q (w 0x208440f88ef0fee 0x280258fc65b0cd6 0x19aa500c62b0c62 0x1f6c3138b2192a2) (w 0xc22478c51711e2 0x2fc08d4b23870e 0x12ec19c84b6964b 0x12ee3ef8828896f)) (q (w 0x1fa593c3a30a35 0x2ca605780b1003a 0x2ca4e0c43b1381 0x149a595c06700fe) (w 0x8540484b2d8762 0x1fa048c16102be 0x79401283610262 0x3203fc0ad0162)))))))) (q (q (q (q (q (q (q (w 0x15e4335413180be 0xd8625e841283cb 0x1aaa597c4a10809 0x21044ba4b318b76) (w 0x2474410894b0cd6 0x252e21e866a9083 0x25d633285e71471 0x24da599c0470611)) (q (w 0xf0c19e4b358b56 0x1160228a1e966f 0x23c250fc49f0679 0x146a59cc48704da) (w 0x2cf63358b3b8976 0x19aa59fc6f11389 0x2240ae4b418b16 0x175417185569687))) (q (q (w 0x2d1e2e986c0968b 0x2d26380878d0585 0xdc42ed867f126d 0x240c20986c10d7e) (w 0x27cc46b4b4b8d6a 0x2d36298854293e7 0x109a5a7c6611155 0xe443104b5187c6)) (q (w 0x2d56173841496a7 0x2d5e13e84af1221 0x17445acc21b0c15 0x2d762ec86ba96b7) (w 0xb841bcc37906f5 0xdee48186b50bb2 0x278a3e1c7c30aad 0xb3420149e38cbe)))) (q (q (q (w 0x1fdc4ef4b5f889a 0xadc1fe49df8d6a 0x15ac29d4b618872 0x243c35e4b638a5a) (w 0x149a487c6770cb2 0x2d9e2238b658792 0x117622b845d07f1 0x101a4a9c9530cdd)) (q (w 0x26825b4c403005a 0xf3c2924b6b82da 0x17cc17c855e879f 0x179c36542f98cca) (w 0x11144804b6d8cca 0x13b43684b6f87c6 0x109a5b9c5ed16e3 0x20843364b758cd2))) (q (q (w 0x2de60f681a296ef 0x24825bdc27d0835 0x9f435749218cd2 0x2dfe166840896fb) (w 0x2e062f684ff0da1 0x2e0e32a84af0d65 0x1ab2583cb05160d 0x1724329868504f6)) (q (w 0x209632a8824970b 0x35409e801d020d 0x2e1e1dc8526803b 0x109a3fac71b0fe9) (w 0x10225c4c425070a 0x101a5c5c40706b2 0xc0c3584ad795ae 0x2e3e24f8404971b))))) (q (q (q (q (w 0x10925c8c1850a4d 0x2dfa5c9c421009a 0x19545374b7f8cae 0x2e561f1844314df) (w 0x274632a80d713a1 0x41a5cbc3e3088a 0x164433842ad855a 0xc0618083289733)) (q (w 0x155a598c6531661 0x106a3fdc66d0ff6 0x64c2914a2b9456 0x3740834b9b8dfa) (w 0x2e7e1de8520973b 0x1882575c5bb15d5 0x10c4338420d841a 0x2e8e1f38b7e9743))) (q (q (w 0x2d5a50dc6531435 0xe043684b578caa 0x19343554ba586fe 0x19541a883550806) (w 0x2ea60328324974f 0x141a5d5c1930a4d 0x13c45c845078302 0x2eb61f48b929723)) (q (w 0xc925d7c3eb1241 0x3bc211805f06fe 0x2e965d286209763 0x15025d9c3e90849) (w 0x190c327854716f2 0x2e8e0688ba296f3 0x24d25dac8210ce1 0x1bb43554bb78df2)))) (q (q (q (w 0x2ee632986850b76 0x2eee25086550805 0x2ef625086ef11f9 0x2ed25dfc3390a09) (w 0x7ac0d14bb591da 0x2c141ad82dc9783 0xc141654bc38646 0xb2e3348423084a)) (q (w 0x12044ca816b123d 0x2f16332855e923f 0x2f1e1a684570669 0x1592562c6691589) (w 0x26822b2c5e70cca 0xbc0d149a18dc6 0x2d162ba8b449793 0x2f2e13e86fb0835))) (q (q (w 0x2f3606280cb04fd 0x4624d9c47f1365 0xef419e411984ba 0x96c0e8425d8762) (w 0xec63f6824484b7 0x1fb633383e91639 0x57a49ec0eb1279 0x9b44b541198232)) (q (w 0x9ac350496b8cee 0xe8c0b6851a963b 0x232417e89e6979f 0x15a45228a310af6) (w 0x192c13e86ac93cf 0x127c4934bd18c82 0x8641c785fa924f 0xe3e1b482f28433)))))) (q (q (q (q (q (w 0x14ea5e9c4cf0a2d 0xadc29e4bd58b46 0x2f6640d882097af 0x2712491c923082d) (w 0x27625edc5e70cca 0x14c455d472f8e5e 0x2f761a483169577 0x2f7e2e884bd0da1)) (q (w 0x2f8633b84c70d75 0x19b25f1c30f0a25 0xcd25f2c6e50b1a 0x114c4994be78f0e) (w 0x253e131894e9267 0xd8e1b181f30b95 0x1dea53ac47d14e9 0x2fa613882c30f26))) (q (q (w 0x14a241cc0c11071 0xd0c2484beb86fe 0x29761318a5c97db 0x17fa5d7c0e9175d) (w 0x2fbe30e86250702 0x24825f8c02f05b1 0x129451549218896 0x251613e89449457)) (q (w 0x4f4202865714f5 0x181c5534bf3880e 0x2e163788b84954f 0x2e8a5edc6ed17b5) (w 0x112c5d74ba388a2 0x251637d8944975f 0x3d23f3c4530fcd 0x19745d040f58ada)))) (q (q (q (w 0x2d7e32b8b5e9743 0x2baa5d3c353174d 0x12643c44aeb8ca6 0x1fce2b687f28f13) (w 0x243a58bc489162d 0x16344f3490f8db2 0x2f8636e8be093cf 0x85a4edc66513b5)) (q (w 0x198c4ef42178cce 0x26260ea898893bf 0xdea59cc6e71671 0x1984491437b89ae) (w 0x1b7636e896a9247 0x2a624b5c66117c1 0x122456e4a998912 0xdee1ca837a95bb))) (q (q (w 0x2302478c6e711e1 0xcd25f0c57b0b0e 0x14f25fac47108fa 0x2ed45fbc52d0336) (w 0x1f4a2b6c65b0ada 0x23b43f289a314ba 0x16143388821123a 0xd8e1b1813c976b)) (q (w 0x169c2f14bf98836 0x25fa5fdc8090ea6 0x1bcc1e74bfd8dde 0x2ffe1ad841a879f) (w 0x2fd25f8c35917e1 0x14f2600c3fb179a 0x27923fac2470fea 0x18cc31c86a10f72))))) (q (q (q (q (w 0x279617385568f73 0xf5c41e4c038a5a 0x207c35a8413062e 0x2342602c8290f3e) (w 0x292e52588cf0db2 0x174c20c803d0ab9 0x1dc413f87a905d2 0x18d4314837b066a)) (q (w 0x2fe2603c7f70d6a 0x231445b827d0952 0x1b5c37286e90312 0x63c2944c098c02) (w 0x1bfc1e4844d0946 0x42c0a982589817 0x12ec28e410b8d02 0x372606c66b04b3))) (q (q (w 0x137a06ec00b000e 0x1b7c3054c0f8fa2 0x11dc1fb4c118ba6 0x9fc5a48c13866a) (w 0x12244d383f6982b 0x179260bc8ef123a 0x28145d04c19840a 0x13dc19e4a059066)) (q (w 0x132445a4c1b89fe 0x131c4434c1d899e 0x226260ecc1d10f6 0x121c4784c1f8cb2) (w 0x197444648f182d6 0x2b36566866a9843 0x2c8628b8b210fb5 0x2262579c49915e5)))) (q (q (q (w 0x1ba44674c238dc2 0x1b3c60e4c258dce 0x309e3268649097a 0x2182505c4351415) (w 0x2132614c84f02de 0x30a6614816b02da 0x30ae1d383a31145 0x10aa5f5cbeb0a45)) (q (w 0x183a616c66709d2 0x2d72617c1f9040a 0x1f22618c6310c56 0x7645274c3391da) (w 0x19ba61ac6090c1e 0x7bc12d49ff93fe 0x24c409a8137042a 0x11c211421582c2))) (q (q (w 0x243433640438086 0xd242d38936808f 0x27ba12dc53d0a76 0x1aea486c66905fa) (w 0xbca498c67d09a2 0x135c49b49ef8f3a 0xee419e4c3789a2 0x17243554c39878a)) (q (w 0x162c3394c3b905a 0x146c1a18516987b 0x31063888820987f 0x24da621c4650a05) (w 0x18b44dd4c458726 0x311e3af87cc9377 0x11942824bed97da 0x2aee2ca8aba9893))))))) (q (q (q (q (q (q (w 0x16da625c08302b1 0x14b45fb853b0692 0x78c30f4c4d8336 0x1c0438f41e383da) (w 0x1d5c3988aaa989f 0x1b02555c70d0e0e 0xe843074c5189ae 0x1eac26386c098a7)) (q (w 0x2d023d5c9030e3a 0x10d44c54b418dca 0x315e0c682ae98ab 0x4ee09d815b0279) (w 0x91a0adc35917fd 0x24e459f4bff8336 0x316e21b841298b3 0x233632c865b1199))) (q (q (w 0x31760c984490a51 0x1844b080730155 0x7c40f382ae98bf 0x135c1708c5a83e3) (w 0x2f343d14c618cb2 0x1caa631c2e705d2 0x12fc3d2472b8e0a 0x19844eb4c65898a)) (q (w 0x122c06489ce98cf 0x26024e7c8ef1286 0x11442024c698566 0x31b616780d918d7) (w 0x1c224fec1a713f9 0x20ac410871b123a 0x31be0d885668e13 0xbca638c5930ac1)))) (q (q (q (w 0x152a639c7a50f36 0x5bc606454b8cee 0x31de133875698eb 0x27ba63cc6650d99) (w 0x1b6434e49ef84fe 0x2f242a04c7b8cee 0xf8431d4c7d8a86 0x2cfe3328b3e98ff)) (q (w 0xb601680bb0019 0x2ee0c38977020d 0x128432a83e316d1 0x2846508840a9903) (w 0x320e0ed81df0a75 0x321611a82370edd 0x2fda643c27f0f39 0x6640e14c89856e))) (q (q (w 0x27ce17389f29917 0x1a72627cc4f00b1 0x108a646c67908ee 0x2ccc0834c8f81da) (w 0x1fdc4f94b33884e 0x19dc34f49f38d6a 0x324e23989f09923 0x144a64ac1950491)) (q (w 0xe842198c97898e 0x169c2d289369933 0x197c4be89e28b4b 0x18d43fc89e492fb) (w 0x197c4f1897d1092 0x90a3fcc2e70ba6 0x12418448498336 0x14b40cd8bd49937))))) (q (q (q (q (w 0x327611a824297ab 0x327e26585dd0d75 0x3d23d7c7af075d 0x702650c1ad05de) (w 0x9f43594ca38402 0x19e422b869c994b 0x19ec133869e994f 0x32ae2ed87529953)) (q (w 0x22aa656c67713c5 0x1822657c659008e 0x2764658c60f03b2 0x436086875093b3) (w 0x18423aac2350ea9 0xd0c3044cb38686 0x208447785a90d3a 0x157265ac827102a))) (q (q (w 0xf6460b4cb78ba6 0xf642188c169973 0x8e01184049977 0x1f9265ec0290279) (w 0x18bc2ac4cbf856e 0x330e2e989e31983 0x1562662c0670161 0x144a663c201040e)) (q (w 0xadc48d4cc98742 0x332e024815e9237 0x1c1a666c2ff0649 0xdc43074ccf8196) (w 0xe402081c099a3 0xdac3074cd385e6 0xe3c6684cd586ea 0xfc13f879d19a6)))) (q (q (q (w 0xf6432e8a050826 0x1ad4415874d0862 0x2e844138815103e 0x334e1b7841899a3) (w 0x28d407a83710bc5 0x203c54687f3036a 0x304a07aca9d1006 0x2c2a54ec7970586)) (q (w 0x304e26b841306e2 0x335e3af87cd091d 0x33662f3866512fd 0x104a66dc333091d) (w 0x13c41e74cdd871e 0x11dc33c89fe879f 0xfda278c4310cba 0x244444c4cdf857a))) (q (q (w 0x338e36c8b0a99c3 0x6fc0e181f9035d 0x339e02081be99cb 0x1acc36b86750d75) (w 0x1d1c6724ce98836 0x1f163e2871c99d7 0x33b600983111691 0x27ba677c11302b9)) (q (w 0x1b7c53c4cf193c6 0x33ce10281c094f3 0x1dee13881cb0ef5 0x24da67ac6df0c11) (w 0x267a67bcce306e2 0xcd24cfcadf04f2 0x134426b86771972 0x339256fc4310db2)))))) (q (q (q (q (q (w 0x1c4c1ba87430aae 0x6fc0e181f9126e 0x283c1038cf69973 0x1a145984cf799c6) (w 0x154c67587a299f3 0x16542b24ceb837e 0x227445f88b91176 0xb844c04cfb916e)) (q (w 0x8941d54cfd8572 0x16542988a248757 0xbb40d58936944b 0x3406127871c99ff) (w 0x230c4518a251191 0x4400a81c2944b 0x21c40c083ce9a07 0x34164358861109a))) (q (q (w 0x24cc43c83cf10a5 0xdc430443cf8de6 0x8743a94d0786d2 0x65c0eb82489a13) (w 0x29de33f8a769a17 0x34366858a830ea5 0x1afc1b8867d0669 0x320c6764d0f8d82)) (q (w 0x91c12481c30c6e 0x343c1428753032e 0x70a686ca771a1a 0x24c44c34d1183b2) (w 0x344e17382ed0ba6 0x14fc3f281df04e1 0xa144dd4d1591da 0x1de413887530486)))) (q (q (q (w 0x318c33e871c9a2f 0xf6415b82b319fa 0x2a9c0e14d19818a 0xf242cc8322954f) (w 0x77c2db4d1b88a6 0x34760cd87c90492 0xa1436281ff19e5 0x65c38e82350ea6)) (q (w 0x33f467287a308b2 0x34745a48ced05ce 0x1c6c3a68d0d0dbe 0xd1c48188ed1056) (w 0x208448e83f907f6 0x1d0c13f88030e0e 0x1ad4209803f0e0a 0x19742188ba1103e))) (q (q (w 0xfc3958a0507b2 0x2e8440f86b50826 0x28141ec865d0862 0x22445db88948d8b) (w 0x1e841258752976f 0x19d438e88110d7e 0x344c44886530d5e 0x106c2d08bb70dbe)) (q (w 0x9140cd819704c6 0x1c6c3628237048e 0x1a3c35a84131056 0xfec1a3846f0dfa) (w 0x24741ec843107f2 0x2e8440f89031042 0x278c0d748118cba 0x1c4c5db87430dbe))))) (q (q (q (q (w 0x8d413181d703f2 0x9240e181bf0c66 0x66415f8013048e 0x20ac38d874d1022) (w 0x1ad4209803f1206 0xfec502865d103e 0xf6421883f908de 0x20465d08821123a)) (q (w 0x64c08384531349 0x2a3436f893099e7 0xbb43f98555066a 0x14467281c3037e) (w 0x10c432e82bd19e6 0x207c481882b0e9a 0x2a3629a88031742 0xfdc3e98a5d0fc9))) (q (q (w 0xf640cd8a8d14bb 0x2084476891d0862 0x2a3637e868f1742 0x344e4328d1b10e1) (w 0x344c13e84a9176d 0x27bc53c8d139122 0xb0c19783410692 0xb7c32e82b11a32)) (q (w 0x1e5c06280cb0192 0x9f44314a79979a 0x1b025dbcbb71a33 0x29dc3a982850bb6) (w 0xfdc2378bb70dbe 0x24740cb823f14f2 0x32441388151042 0x1d0c4818a8d0e0e)))) (q (q (q (w 0x2f3406280cb0e0a 0x1ad4209803f0182 0x19742188ba1103e 0x347e50280df07b2) (w 0x348618882e719c9 0x344c19786df19e1 0x29e43198d210586 0x2054415874d0562)) (q (w 0x1e5c06482df104e 0x1c143a18903151a 0x3045e680c50196 0x207c35a8413007e) (w 0xf6432e84311742 0x123a53cca0501be 0x15546088931069a 0x71411181bd035e))) (q (q (w 0x2edc36f8a771a2e 0x347c53c83f708de 0x1d3406f872b151a 0x208448e882b0e36) (w 0x1a3c41388151206 0x1f3c38380c90182 0x32c3828743179a 0x207c35a8413007e)) (q (w 0xf6432e84311742 0x204640880c5140a 0x1b1253cc0a7189d 0x66c15f8247046e) (w 0xf641fd882b0e36 0x10c45d08821123a 0x2046408888e951b 0x1c1c39586d91a19))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c3a686c504fe 0xfc48188ed1056 0x197440f86b50826 0xfe41fd8347140a) (w 0x208448e83d90862 0x99c67b46c59742 0x8dc122889708ee 0x104c481882b0e36)) (q (w 0xd1c32e881f0d6a 0xf6421883f907f6 0x2ede5d08821123a 0x338c678c47904e1) (w 0x1ddc672855519fe 0x342c3a9870b0e8a 0x6fc0e1823503f2 0x66400982470492))) (q (q (w 0x240c415871b0e9a 0x207c35a8413007e 0xfec1a38a050cba 0x24741ec843107f2) (w 0x2eda67bcba11042 0x1b1411b8247032e 0x2e84415871b19ee 0x1e9423b8774976f)) (q (w 0x338c60b815106e2 0x225c36c8677141e 0x32c06287070e56 0x104c01f8821176e) (w 0x28141ec84310d6a 0x19745d0881f1206 0x1d1467248119022 0x2ede0df875319fe)))) (q (q (q (w 0x343c1b481490a35 0x237c46b89869a1b 0x19fc12586be9a27 0x2fd43be82709a2f) (w 0x2fa268fcd1708fe 0x91468b8d1f05c2 0x6640cb86c5046e 0x1ad4209882b0e36)) (q (w 0x2a3423e83fb132a 0x24741ec83f908fe 0x19ac40f89031042 0x2a36370865d0862) (w 0x91c11b8cf70d89 0x19ac415871b151a 0x1b16370865d0862 0x2a3623e8d0d17e9))) (q (q (w 0x144c0a483411a1d 0x1cac54683f70a2e 0x1b1406580c5179a 0x20a43ef8821123a) (w 0x1ad4209803f1206 0x1974218866b103e 0x20443708a0d07b2 0x204667c88948d8b)) (q (w 0x1832546c899134a 0x2fa610f81c1040a 0x164c2f385311789 0x1d5c5f486ea978b) (w 0x11dc38e85b9046a 0x33f418787a908b2 0x65c6768b4905ce 0x207c1ec865d0336))))) (q (q (q (q (w 0x209c40a882b0e9a 0x200c38683471742 0x56267bc27f1096 0x80c10081270242) (w 0x18144c9875704e2 0x2d243e48d1d1906 0x348431b82350d32 0x1d0c67b82470492)) (q (w 0x1c1438688030ef2 0x1d34395827f0e0e 0x23b4415871b0e6e 0x24741fc83fb068e) (w 0x1ad4209803f1042 0x19742188ba1103e 0x2262090ca0507b2 0x224432986af0d0a))) (q (q (w 0x1a6444b86d71327 0x91c122819b04c6 0x33c267bc46f046e 0x7e43858bb70eee) (w 0x70c11a86991a16 0x4c1238249037e 0xfc1a381210332 0x207c35a841319ee)) (q (w 0x24741fc83fb0cba 0x1c6c1ec84311042 0x28145d0882b0e9a 0x2adc54688968243) (w 0x16e411a875317d2 0x1ea422c84770e3a 0xc341738cfd061e 0x1c346768b491006)))) (q (q (q (w 0x66c0cb827f0e0e 0xd1c23783d90332 0x6f467f8cd08d33 0x1d4c138821f08f2) (w 0x1f24641869b0b6e 0x1de43a18d211692 0x9fc38387051006 0xfec1a388ed0e9a)) (q (w 0xfc410891d07f2 0x10c440f86b50826 0x92450283d90cba 0x1c6c12382350c6e) (w 0x9c2546cba11056 0x2edc3bb847908ee 0x70c68581f90e16 0x8d45468013037e))) (q (q (w 0x1d3434c82470492 0x209c40a882b0e36 0x24741fc83fb068e 0x1ad4209803f1042) (w 0x19742188ba1103e 0x4860908a0507b2 0x1d6c3c982e10585 0xd1c24787cb0f9a)) (q (w 0x1dde3b887a88d33 0x14ba3c9c2e105ce 0xb0c4c3878d05da 0x1a6434b871d0f26) (w 0xea40534699868e 0x1f360e0860b00b2 0x225c448865319c1 0x11bc1ec869908ee)))))) (q (q (q (q (q (w 0x1dc43e24a8d84c6 0x1c723e2c2e10f26 0x1e5417686830f52 0x1f1416189870f1a) (w 0x2a3451f847904ca 0x8dc12382450336 0x20ac38d81210006 0x24741fc83fb068e)) (q (w 0x207c35a84131042 0xf6432e84311742 0x114c29441218d8a 0x216c45188bb0796) (w 0x11e60c589328797 0x18322b2c5930ac9 0x72418e85e50376 0x123c3d6834d0686))) (q (q (w 0x1c7434884590dd6 0xf6417082e718c6 0x212c40787cf0192 0x1ea2341c23f07ea) (w 0x1a4454e871d05da 0x21b2546c3d90912 0x34643574c099812 0x225c3298cf18d0a)) (q (w 0x1bac604889919ef 0x197411f8683151a 0x32436b80c10862 0x1e7c410891d103e) (w 0x2e8441388151052 0x212c06580c50e1a 0x1d4a341c46f179a 0x16e267cc223043e)))) (q (q (q (w 0x7143068cff869a 0x33e40de81af1832 0x11dc3d2460d8dd6 0x34041214c198912) (w 0xc4c60c860d046a 0xb841738c6319ca 0x203c401870707b2 0x1c143a18bcd1096)) (q (w 0x3022306c0c50196 0x226436b86eb19ee 0x34261108d0899ef 0x69c44985651129) (w 0x313c4488d09037a 0x1b9454e82ed19ca 0xf6411a8cf70912 0x208448e80c90862))) (q (q (w 0x2f34425870705be 0x31406587050e86 0x1a0c306889908de 0x1d3438d8827102a) (w 0x19745d0881f1056 0x194c48a45658182 0x98c3758c09112e 0x22642b28243151a)) (q (w 0x10c432e86830c1a 0x207c06486d70182 0x2474415871b0e9a 0x2e8441388151042) (w 0x212c06580c50e1a 0x225a2b2c46f179a 0x168434d82630836 0x15940cd853f0fca))))) (q (q (q (q (w 0x23b436b846f07ea 0x159601f8ba11042 0x183645b84a910d9 0x1524298827710dd) (w 0x9de32985bb1436 0x1a0e44e84a910c9 0x1bac2dc8be90ea5 0x1e9438e86790d02)) (q (w 0xc441878c630566 0x8fc0cb83d905c2 0x2a3667988b6922b 0x104c16f8d1b111d) (w 0xac432e881f0d6a 0xf64410891d07ee 0x2a3444488950862 0x15640ff81c100a2))) (q (q (w 0x19ec31787530ede 0x1d3406f86eb0d46 0x1c1c3fb88ef1056 0x2d2419789ef0692) (w 0xfc410891d07ee 0x207c35a8413140a 0xf6432e84311742 0x223c2548862951b)) (q (w 0x2fa644b865319e2 0x226454686e51812 0x3040cb8241122a 0x2054415874d0dae) (w 0x32c0628707104e 0xfc5e6884b1006 0x1ad4209856507ee 0x2474502865d103e)))) (q (q (q (w 0x10c41ec8ba11042 0x99c3b749158192 0x2d2419789ef151a 0xfc410891d07ee) (w 0x207c35a8413140a 0xf6432e84311742 0x9ac0f04c098dd6 0xd2c1a481bd1812)) (q (w 0x1c143a18d211692 0x104c01f882b0e9a 0x281432e881f0d6a 0x2e84410891d07ee) (w 0x33c6375843107b2 0x99c0df8d09189d 0x34843838a8d1812 0x24741fb87050e86))) (q (q (w 0x104c502803f1042 0x1974218881f0d6a 0x2e84415874d07b2 0x312a546ccf10dd6) (w 0x43c1448c0982ea 0x2a340e381c50442 0x1e0c395873719e2 0x1c1c39e87310e4a)) (q (w 0x34845a48331065e 0x20ac3a687050e86 0x207c35a8413007e 0x24741fb8a050cba) (w 0x10c41ec8ba11042 0x8843728be88443 0x30448a88991122 0xfc5e6884b0dae))))))) (q (q (q (q (q (q (w 0x104c2b280c50196 0x281432e881f0d6a 0x32421883d91742 0x144679888e8443) (w 0x1d34546c1c3122b 0x2fa60cd85351056 0x24742b283f70442 0x104c06080df1042)) (q (w 0x10c45d0881f0d6a 0x48450283d90cba 0x313c0df4cf18d8a 0x1c1c3a98d0903f2) (w 0x32761338c9c99e7 0x1bac6788ae919e6 0x1c6c3a680c50196 0xfc5e6884b1056))) (q (q (w 0xfdc11082b70336 0x207c35a84130aca 0x1b140908a050cba 0xf645d08821123a) (w 0x2b2c0d746eb8862 0xfda425c1c9049e 0x2e84410891d17d2 0x281406f843107b2)) (q (w 0x3392565c1210182 0x8945b18ae9989e 0xadc3758acb0c0a 0x15941fb82210336) (w 0x104c01f87050e86 0x1d3448e88ed0d6a 0x28144158821103e 0x197406580c51742)))) (q (q (q (w 0x484362843107b2 0x15961978cda8443 0xd0c18e80571811 0x95c24781c904aa) (w 0x18163e784590f5a 0x1bae100820302b1 0x6f40fe81fb02b1 0x2b2e39b874d0dd6)) (q (w 0x1cdc56582891895 0x2fa422d810e97d3 0x8fc672805702ea 0x3064302871d046a) (w 0x1d3417082e718c6 0xf6435a84130e6e 0x1cc43928783179a 0x1c143a187070e7a))) (q (q (w 0x18161fa80c90196 0x2043e681490411 0x1c9c3a681c1189e 0x562625c7050e42) (w 0x34240fe81fb02ea 0x1cdc3a98c4b03fb 0x1c1c391806f0e7a 0xea405182269897)) (q (w 0xea41d586088753 0x1d440a487cd0376 0x153c62581c90216 0x116422d871d0aa6) (w 0x1d3424785b900de 0x1c1c3b287230e4e 0x15944f787050e42 0x524053410b807e))))) (q (q (q (q (w 0x70462780810412 0x7f4040c7270e9a 0x1d4c087871d0a9e 0x1cc439b87ad0ede) (w 0xea601f87070e7a 0x5041d5ca790381 0x1c743a88553029e 0x51c0524721807e)) (q (w 0x2a404140a582ea 0x15640db80a502b2 0x1fdc390862f04ae 0x27bc383873d0e4a) (w 0x702041c1c9007e 0x29c38e8c4f0aa6 0x20c0a4815304aa 0xfc4f786110bc6))) (q (q (w 0x89460440838392 0x156412b82550bc6 0x2a60e487f70e3a 0x5060a481410ea1) (w 0x28c0a9814f0ea1 0x153c30482270282 0x6d40dd80a90c5e 0x20e1d481c90106)) (q (w 0xcc41a7834d0686 0x65c11f82410216 0x1ed439387370e9a 0x1cf4392880f1006) (w 0x15944f787070eca 0x2a605a803f0f9e 0x42e3b78cf30379 0x50630785b30e9d)))) (q (q (q (w 0x50204ec0a1013a 0x2740ac80970136 0x70c0de8c4f0aaa 0x34240ba8be8812f) (w 0x71414480970137 0x1d3411a823d0216 0x1cf439287830e6e 0x56204bc9ef0e0e)) (q (w 0x27c04c8d090496 0x33ac2a98c4f037a 0x116c04b82430e3a 0x1cdc3a6848f08b2) (w 0x15944f787070e36 0x42c04d81e0812f 0x1d3411a823d021e 0x1cf439887250f06))) (q (q (w 0x154c0de409b8e0e 0x9c43d681d70e3a 0x27c04c8158813b 0x154c62781bd0133) (w 0x92c126871d19d6 0x90c04e809f849e 0xcc41a7834d0136 0x15944f780a9012e)) (q (w 0x1cac38d87370e9a 0x1c1c3bc88030f9e 0x1baa04bc03f016a 0x2040db80a5814a) (w 0x1c1c39e87270e6e 0x7ec0ba8aaa8103 0x43c3a980811a12 0x8fc037871d0cf6)))))) (q (q (q (q (q (w 0x1cc43918737032e 0x20605a87070e7a 0x59c37989331111 0x6bc3758cfb144a) (w 0x34240de8cd1034e 0x1cac16f8737021e 0x313c44c87070e62 0x1d34382874319ca)) (q (w 0x1ad4209803f1056 0x1974218866b103e 0x20464e8a0d07b2 0xda41b882ed0f52) (w 0x25c24484771832 0x2544410846f0c0a 0x20a43cf882b0e36 0x1cac5e68827102a))) (q (q (w 0x2d4065870d0e0e 0x207c35a8413007e 0xf6432e84310cd6 0x702040c0c9141a) (w 0x1a043a981fd014a 0x8fc037871d08c2 0xacc6908cfd032e 0xf64188830f18c6)) (q (w 0x1cf4391872b0192 0x32c38287430e0e 0x20a04bc0b5007e 0x65c11f82410d4a) (w 0x203c39387370e9a 0x1c1c3b2873d0e4a 0x20e05a803f13de 0x1de4085826b0139)))) (q (q (q (w 0x90c04f809d8e0e 0xd2c4f780830136 0xcbc19883410692 0x2041fb80971692) (w 0x1c9c38d87370e9a 0x2084477891d1056 0x1cac5e68827102a 0x104c05a803f0196)) (q (w 0x10c4335881f0d6a 0x32450683d90cba 0x7241258c088103 0x123c68a805708b6) (w 0x32fc60c8ce51562 0xb8417382b71346 0x1c94476891d07b2 0x20e0cd87790e7a))) (q (q (w 0x1f944f7869b0ac9 0x23b41fa87d317ee 0x2f343e780cb0192 0x14d448a8ce4812f) (w 0xfdc06080df0336 0x1c143a18083012e 0x1cac3838bcd0f9e 0x1d3439b80c90196)) (q (w 0xfc36280811056 0x2d440f86b50826 0x208448e8121141a 0xf6432e82210cd6) (w 0x764546409b8862 0x66c29a87f30216 0x25c1fb80c101be 0x1f3c38287430106))))) (q (q (q (q (w 0x32c3958707179a 0x20ac3a687370192 0x104c01f86c50102 0x283405a881f0d6a) (w 0x19ac410891d0242 0x10c41ec865d0442 0x26462740978136 0x92c1268991037e)) (q (w 0x25c11a82431096 0x1d0c040819b0106 0x1cac38387050f9e 0x1b1406480cb179a) (w 0x1d3409080b51042 0xfc415871b0e6e 0x19ac40f86b50826 0x28341ec865d0862))) (q (q (w 0x182411340818442 0x33941128c4e8107 0xcd43a381ae812f 0x1a9204cc2e105ce) (w 0x30541fb809b8692 0xf2a04fc7071832 0x1f12052c913079e 0x33f404c82370392)) (q (w 0x2a601f82b307b2 0x224444b82771129 0x1a043a9812183ee 0x1ba4383871d0cea) (w 0x2d4631823f0dae 0x2a423883f90a26 0x7040e18195032e 0xac415c8311061e)))) (q (q (q (w 0x20a43ef882b0e9a 0xfc410891d132a 0x281432e84310826 0x2e8440f86b511ae) (w 0x30041fb40a987b2 0xfc410891d0152 0x1ad420982e1140a 0x19742188ba1103e)) (q (w 0x2f8c1fb40a987b2 0x1f1468082448283 0xf643c98cfd046e 0x2fd45e683fb028f) (w 0xb841ec847108fa 0x89c33a8120829f 0x65c11f816d0e3a 0x1d0c672872b032a))) (q (q (w 0x1ba405a87050ec6 0xc3c28985150dae 0x32c63182b10622 0x2a40a783f907ee) (w 0x1f7c415871b0e9a 0x208448e89951052 0x19742188413007e 0x207c35a88d7140a)) (q (w 0x502054c3d91742 0x2474054847f0dce 0x104c41487df1042 0x10c45d0881f0d6a) (w 0x322a054c3d90cba 0x1ea2090cb4919da 0x9c4127871d1a26 0x1e5c3ca81970efa)))))))) (q (q (q (q (q (q (q (w 0x8dc1618245048e 0x2eda001c6b50006 0x91c0df823503f2 0x33b409081991a16) (w 0x1d341fa80031692 0x24744ca882b0e36 0x1ad4209803f1042 0x19742188ba1103e)) (q (w 0x11c40548a0507b2 0x2b2c0d7400388fa 0x8d411f810f037a 0x9540ac41218e9a) (w 0x48438e87ad04ae 0x7243d541218e6e 0x7040e181af047e 0x14440a4816d189e))) (q (q (w 0x143a6872b0242 0x1c143a187070e62 0xdc41b987a9016a 0xfc05a870d11be) (w 0x48632e86b50826 0x8d411f8d0915d1 0x50638287430e0e 0x33fc288816d0105)) (q (w 0x9540e381c902b2 0x50438e87ad04ae 0x1c1c3b288030e56 0x48405a870d0f52) (w 0x237c1b4837106e6 0xfec0658bcd17ea 0x1cdc3a684710006 0x265441388151056)))) (q (q (q (w 0x104c01f8821123a 0x10c45d0881f0d6a 0x2a450283d90cba 0x225468c8a1a8007) (w 0x225c44c88910d0a 0x2e84410891d132a 0x1ba436b83d90862 0x32c5a483410a26)) (q (w 0xc1fc83f7016a 0x208448e88290fbe 0x207c35a8413007e 0xf6432e84311742) (w 0x1b1404080a9140a 0xda41a08a9c8007 0xfdc28980cb179a 0xc23f86e707f2))) (q (q (w 0x1f7c209803f0152 0x207c414891d0d6a 0x19745d08a051042 0x204362843107b2) (w 0x1c1c3bc82708007 0xafc0ef8237046a 0x1f24123824908fe 0x66c4ca83f907f6)) (q (w 0x1ba404b860e8107 0xdc417081df0b6e 0x1f4c5fb87e506d2 0x200c23e83f517ea) (w 0x3143828743179a 0x281401f80830196 0x197440f86b50826 0x1c6c48e8827102a))))) (q (q (q (q (w 0xf64218882b0e9a 0x66c5d0882111da 0x70c07a8ce4812f 0xa442f686cc8153) (w 0x2514356863d067a 0x1a1443188951a32 0x16840e98899112e 0xcd43f98c4d08aa)) (q (w 0x5b428a8369071e 0x1d3439580a9189e 0x1d0c401879d0336 0x1b1455b803f0e0a) (w 0x265441487df0fee 0x20c06580c5179a 0x1ad42098a05007e 0x20ac38d865d103e))) (q (q (w 0xfdc15e89a311da 0x208448e8081012e 0xc21883d91742 0x313c55387f28153) (w 0x1ba428983a7071e 0x66c04b89a30152 0x31406588290fbe 0x20c5e688030f3a)) (q (w 0x1c6c410891d11da 0x204001882b0e9a 0x207c35a8413007e 0xf6432e84311742) (w 0x99c2784097940a 0xda41c7810b066a 0x206c4d185130b62 0x25c23f86e7162e)))) (q (q (q (w 0x32c5e680c50f3a 0x1f7c209803f0106 0x1c6c48e88ed0d6a 0x208440f88290e9a) (w 0x66c5d08a051056 0x20421883d90cba 0x1bb445d40038006 0xba40a340818dde)) (q (w 0x204437688948107 0x32544bc40979122 0x2a62dd893504c6 0x3d615982e919f9) (w 0xcd420c80e31799 0x3141ec82b301ea 0x5062298b648243 0x48626c84d30241))) (q (q (w 0x21820a3c4a908f1 0x5040a3814f8302 0x339a0a3c889111e 0x38c20c81538072) (w 0x13642698335179a 0xaf40a3815987b2 0x3240cd84bd056e 0x23b448e8a5c828f)) (q (w 0x6d40a38894836b 0x224a040c3d90102 0x31943838ca119b2 0xf6437681b5057a) (w 0x207c3fb84bd0862 0x20444a8ba11042 0x1d3441084310cba 0x2e8440f86b51056)))))) (q (q (q (q (q (w 0x6fa040c0c50196 0x54c20c803d006a 0x1a1c1db833c828f 0x227c3418b310a4a) (w 0x53a0a9c6f90282 0xacc44781530316 0x2ac466f4153867e 0x2a4448418b866a)) (q (w 0x230c40888d0836b 0x25c46341c9919e 0xac40e488970152 0xf641fc83fb08de) (w 0x34644944097956e 0x224444c86530b76 0x225455b88970192 0x1bec0da4097812e))) (q (q (w 0x11bc1588897112a 0x24d20dac3f907f6 0x21ba0e4c8911a32 0x14ac2988bd11536) (w 0x10640a381950a92 0xcd44c380f5179a 0x72430686530b76 0x31406580c907b2)) (q (w 0x11bc1fb81530562 0x3241ec86fb0392 0x135c0da8897112a 0x25c26384db09a2) (w 0x1fdc35a84bd07b2 0x347438387fe812f 0x91c55882bf046e 0x54e0cd83f907f6)))) (q (q (q (w 0x54c44c8081112d 0x25c35a819b028e 0x1974001881f0e9a 0x1c6c410891d11da) (w 0xf642188ba11056 0x134426b818a8103 0x51c0a98bcd0102 0xf6432e80970336)) (q (w 0x1c6c3a680030862 0x2084476891d1056 0x2065d0881f0d6a 0x25e66b834d1965) (w 0x1524013c0271781 0x335422b809682a7 0x20c0718418812f 0x66411b898704fe))) (q (q (w 0x1ad41ec8249048a 0x194c3574083866a 0x225a0c5c6851122 0x136404182631326) (w 0x1562041c34708de 0x18dc11b82350ede 0x9144498199032e 0x98c33285d10492)) (q (w 0x22640c58a710da2 0x20c44b84bd051a 0x22fa041c46f0fee 0x22f20dac6f10dfa) (w 0x20c0da88d30dee 0xf641fc83fb08ba 0x218c254818a8107 0x6d444788991a32))))) (q (q (q (q (w 0x20e04180c9112e 0x2d620c5c6f11131 0x5fc54282af0b42 0x1b442e888771a32) (w 0x224432986f1051a 0x1ba444b84bd1132 0x197404184c9132a 0x207c001843107b2)) (q (w 0x208448e882b0e36 0x2045d08827102a 0x3d4029831a8107 0x1e8438e823704fe) (w 0xae461a86b90ba6 0x149422983911112 0x1e9444789131736 0x131c25e83d9066a))) (q (q (w 0x6d626b84d109b6 0x7260cb82690491 0xd1c0da86fd111d 0x19741fc83fb08de) (w 0x247440f843107b2 0x2054414879f1042 0xc2638ba1104e 0x6d604080830dbe)) (q (w 0x1c7410f867f186d 0xf40cb823f0382 0x2f3420c814700a6 0x261c603833501ea) (w 0x135c26886b507b2 0x2e6a0f0c0c50196 0x218c44484a908a6 0x12f40f082b3111e)))) (q (q (q (w 0xcf20f0c0c9098e 0x149409b83b9022a 0x346443188510dfa 0xcfc112888f10ee) (w 0xfdc2378cd7012e 0x304064891303c2 0x10c41ec865d036a 0x2474415874d097a)) (q (w 0x209c40a881f1042 0x134426d84c71742 0x20c36f800309ae 0x9fa041c8970102) (w 0xafc5e38097846e 0xfe41fd87c9048e 0x1cac20c41b58336 0x8dc1b781e189b2))) (q (q (w 0xfec12381b5057e 0x42a0dac19b07b2 0x1c742d381fd846a 0xcd429687f308be) (w 0x1cac20c836f13de 0x32c15b82bd02b2 0x23b40da8bcd018a 0x51c38d8821123a)) (q (w 0x1d3440f86b50336 0xf642188ba11056 0x319424742218cba 0x8841fb8ab108ae) (w 0x3145e687070f9e 0x51c0da80c90196 0x197404080830336 0x1d34001843107b2))))))) (q (q (q (q (q (w 0x23b448e882b0e36 0x2e8440f86b51042 0x20e2f38c788103 0x9fc67e81e10669) (w 0xf6432e82371692 0x27c42ae41e18862 0x1f4407081ab09be 0x1d7449b827f0f42)) (q (w 0xc6a110c3350f4a 0x1e8c161855d036e 0x1e7c40f87f70f2e 0x6dc10442279052) (w 0x6ac2ae41b78376 0xc6c161878d0a5e 0x1e1c3ac828b036e 0xdd426b84d9044e))) (q (q (w 0x1064110836b06ee 0x99c34b86990e3a 0x7841238245032e 0x20a43cf87f70cba) (w 0xfe4244847f147e 0x1ad448e83fb08ba 0x20ac38d8821103e 0x6de1ec84311742)) (q (w 0x70410f821d075d 0x14c3d881a90636 0x261c3ae893705d2 0x6241e7888e8353) (w 0x342444a88991a0a 0x704161879119f2 0x106401a803d0636 0xdbc1b584d709b2)))) (q (q (q (w 0x51c0cb82350352 0x1e543d441e18cba 0xf418d855d0586 0x10641b58375006a) (w 0x1a5c34c81a90e3a 0x65c0f0824504ce 0x1fdc32e81b7028e 0x11bc51f88290f3e)) (q (w 0x11741fc848908fe 0x207c35a891d07f6 0x20ac3a6871b1042 0x6a61ec84311742) (w 0x9ac0fc8bb71971 0x6fc0e18637046a 0x66400982470492 0x117424481a90002))) (q (q (w 0x1d3432e83f907f6 0x207c3fb882b0e36 0x2e84410891d0862 0x348420c41a987b2) (w 0xd240ac8b490e56 0x8f431983f50d46 0x8fc0a387050e86 0x6de06280cb07b2)) (q (w 0x56460c872b19a5 0x32c1ec81470e0e 0xfdc0f0c489018a 0x1d3432e823f036e) (w 0x207c35a88ef1056 0x2e84410891d0862 0x1c720dbc1a907b2 0x106407a8c6308be))))) (q (q (q (q (w 0x32c35a81210e56 0x152207ac3d9018a 0x287431e86470b7e 0x15642e886d10d96) (w 0x82632e89ef0ede 0x31c2110c1890281 0x89e33285310bce 0x8fe0d3876f1126)) (q (w 0x223c4448a4d0281 0x55411f83ab1a12 0x225410484190296 0x19d4317867b1132) (w 0x1a9435186d70dca 0x19740ca81970482 0x5564488707097a 0x1064101814b014d))) (q (q (w 0x339417981bd00b2 0x9ac3ab810b19e6 0x137c0aa824304ce 0x1c0438f870d0cba) (w 0x27ba02cc7050e86 0x10641208267013a 0x1324373872b013e 0xd041a4834b00b2)) (q (w 0x3d4161832f0662 0x1e5c3ce87d515be 0x1c9c38d874d179a 0x1fdc35a88ef1056) (w 0x208448e8431147e 0x207c0db80c50196 0xac432e83d91742 0x1b3a02cc1a907ea)))) (q (q (w 0x152431e863f051a 0x1b5c29585a11132 0x117c278871d0d46 0x12f41ec865d09a6) (w 0x1d740908c0e813b 0x224a04fc0cb130e 0x29e14686cf0cca 0x33e42da86a50dae)) (q (w 0x200438e86750cf6 0x1e343ca87910a5e 0x7042ae82c31132 0x106401a803d0636) (w 0xdbc1b5837509b2 0x32c3fb84bd013e 0x51c120819707ea 0x4fc3d90d6a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,57180913590357),(2,220453289377796),(4,117658348609669),(13,126033025614159698469126149),(14,66498889919009148548333701),(17,8117540287059636330629),(19,1351821),(22,108312298430598),(33,999917878961578119),(34,9076843046387410083975),(35,210565067620456),(44,309516445582431753624294563846),(46,72846340893919642727358599),(49,7969916788280344584325),(63,66800826099900788803485832),(64,68176700956757),(65,9445881521099398504638),(72,549707643026093256057979797638),(75,224853550481412),(76,222855504012178968678792224774),(77,114852675792873177366437948),(78,309078003441032150275137889677387091009708819116163122),(79,93413094992371217874551226084442342956786565072493930895196851525085055590407),(82,5192928275965057597641957818220560),(83,77380661420835820142379038),(84,762648444787387580321118060564),(93,7969700587457127448710),(110,116558702747783),(121,8191327264457543114887),(134,562193327914918579519153949902667639914514),(140,4503234731599910820776388678795406),(152,110510717608068),(157,67405731857672160349945996),(160,9445818456959444656288),(163,6937316980619277227876193929560071),(167,1013398437313626140),(169,9003074083391570215053),(172,3813830342879393492004844401583404334677483541),(173,1153060606586691772),(197,17249050750),(206,13134568226422339575813),(212,37782769236136688674840596),(218,32522225320876735350485074995008874867135397134342),(219,37782769236136688674840627),(228,169327810813972),(229,220455974060076),(240,3813830344042751964336133462455787057179820053),(241,8892402627796626940069),(242,13872528069059985211465),(248,1153051809486839968),(254,49183545469678077710472425393266671620),(262,77380144857966262831538351),(266,549711874266461908909627195540),(267,633902378470248625024578281678),(268,131957436235919),(272,9445818456959444656285),(275,1148550411634647206),(300,113945981302061416657322016),(301,59152937982236026147248892085931458596),(302,123709689569481),(303,9076897086833086128283),(304,38388006918203397829730374),(313,12685000861),(319,224851335888900),(325,174830805049374),(326,12818825246),(328,17114325164),(342,1157543861557559432),(352,11953868506667541897220),(357,8523395679932774531204),(380,9408884439714182586569),(384,70126220906298579530875015),(410,224306412503116),(432,103371385356380809277882438),(433,594282856124500891624589729940),(444,4605623891780322155403737747064302053372846150),(445,1022577162761933725064736923721),(472,93089501926805065055649796),(514,990910679573102740),(518,633901773527669425848832401556),(522,12617996333166656798742),(525,1153060608667254972),(529,999917878962077846),(532,1013428127551529110),(561,126941712488478997090025498),(600,139103053660317),(603,1135030266232471708),(605,3088737),(632,4722929482856684757052),(643,76775091584784699926102177),(668,13134568226422474448964),(674,1062977070777794724),(677,945824880326294207710939111486),(694,56631627546692),(722,34156176249234388490338350),(736,9445881522748665798861),(743,633901471333153050184327233708),(797,15385134061506068627506),(856,9408812373322977894598),(858,3383639),(864,14093889002892771967038),(865,1148553161084747948),(872,1153061708313116862),(873,8560320698775009566884),(878,1711437685778554909),(896,213856219611140),(897,67102393472023290916814995),(898,216055242866692),(899,218254266122244),(900,13909259411126936174612),(901,213858904293420),(902,222652312633348),(903,13134568226422340083780),(904,1032474637598514425730978979908),(905,216057927548972),(906,15385161086951720714260),(907,4722929481207282810909),(908,67102393593621030745907350),(909,3547445),(910,15237560108916392214578),(915,3547409),(917,135120634412843012),(919,1256566424953634897),(921,3350811),(922,3547421),(923,3547423),(927,3318049),(928,3350817),(930,3252519),(933,3481897),(934,3547433),(937,217707194990636),(938,15385134030717192724506),(939,222105241501740),(940,224854020571180),(941,213861052039244),(942,216060075294796),(943,220458121805900),(944,4132331908230449299472),(947,8449599696438547349637),(948,14020656003438169006172),(949,576529479364288572),(950,8855464086055177527368),(951,3800290512154428325892),(952,222657145061452),(953,124826092304153396034289690),(954,126035018123768025208995866),(955,3763586205431351590988),(957,4575067281746162974748),(959,3187007),(964,77380587593325485431103688),(965,3187055),(967,3219781),(968,3252549),(970,3318085),(973,3252551),(975,3514697),(976,218259904036963),(977,224307217989731),(978,217709342736460),(979,216060880781411),(983,33853465129440271045066768),(985,3318097),(987,15384980920974782529556),(988,2596457942085776020266373943107604),(989,2109620692289638961272484285153300),(990,201764276387884),(991,14020102025499227594797),(992,936835043887792261),(993,103669742959008987713650758),(995,4722830405314149949462),(996,13135468948547038912532),(1001,1603340847951945796),(1003,549711270910478344857154977934),(1007,3514721),(1008,105016045330589),(1010,1878058225996693564),(1011,1085494518890438791),(1012,959377234770149510),(1013,15302459497),(1014,1148538315999994054),(1015,115461676898979994475085918),(1016,3449189),(1017,486445391383560228),(1018,31435797993673398105178132),(1019,3383655),(1020,21270224100669843306028344391129292873),(1021,38689980154722669573193798),(1026,11363464590674446417926),(1029,107605761626497342771789860),(1033,316948317538186579736355274769),(1034,3481969),(1035,972894630654935133),(1036,9408852909568586088608),(1037,1032480683002407281767987511332),(1038,77380587633871627382128813),(1041,9408852906269715611798),(1042,9335065929974743187604),(1046,633901773896676373164203933900),(1047,32946549349750620708782124),(1048,8052963399303364421297108674592772),(1049,1540282755446382614),(1050,117112149426308),(1051,348491185633614272747359012979740235178194),(1052,990910679572062229),(1053,9002984003701568995476),(1054,9003002017000365129797),(1056,103065649051637140989607996),(1057,3136320334185749331972),(1058,73752518749803148616515732),(1059,812122821762973238486863740936),(1060,169331569164338),(1108,123159665344601),(1109,115457138711705835902058558),(1126,17047535735),(1130,116561655111769),(1131,103366958043230825345597513),(1132,15033114711),(1133,15034138713),(1134,846786653761943454492775800902),(1135,103366958043227526810714191),(1136,16108011625),(1137,15384980920974782726164),(1138,7708157487304587219812791068827716),(1139,14093889002891698135102),(1140,13490077833),(1141,9408852908468805959840),(1142,3416421),(1143,3416445),(1144,309516445471746786130487664669),(1145,2596457951153457591200931113533520),(1146,1153061708313116883),(1147,77380587606836832189685934),(1148,12617996333166656643094),(1149,1148541615004565708),(1150,9445881522748330311893),(1151,13208332683068834390054),(1152,1148536666665402527),(1153,3383679),(1154,10671546500),(1155,9445872512251077689564),(1156,12819202207),(1157,108203214782563847118823494),(1158,8523409192380991725769),(1159,572025879535484990),(1160,1148557009576755388),(1163,38690238463179045187387421),(1164,111225898279995991663444016),(1165,107598235323379625314820132),(1166,3416405),(1167,316941969976567254491014094877),(1168,1040449725517078678),(1169,7748727258272121498166378772488214),(1170,9445881522749001416894),(1171,73752777004220180550230217),(1172,9445881522748867313852),(1173,1153024870512328767),(1174,14563311688),(1175,8117540287063462060180),(1176,115457138711701987074465879),(1177,9445818456959310438560),(1178,9445872508951536042172),(1179,3320765255823988736044),(1180,1148557009375584445),(1181,1333157309996400688),(1182,7969709598504874213511),(1183,121510330744989),(1184,8560262140434176327816),(1185,3416373),(1186,139104395829405),(1187,187470088273940),(1188,26599504347346928662773780),(1189,13872528069060052295753),(1190,88521222914078),(1191,1153060607592603709),(1192,3449209),(1193,187475323437144),(1194,8302007697010540576904),(1195,1013431426489106636),(1196,123709890928846),(1197,8302007728899599098006),(1198,115457138711701986000724030),(1199,77380587593335931865440432),(1200,12483698833),(1201,633902378211994207992644591822),(1202,14429642884),(1203,12618009847264073793558),(1204,3121529),(1205,14093884498193632993367),(1206,7969952819276588228756),(1207,117107988676740),(1208,14295408774),(1209,871548476862227120910103715857),(1210,140203907670193),(1211,10537312390),(1213,169330361204756),(1214,21270224100669843269094320548461822022),(1215,9445881522749001547998),(1216,3320765255821304053764),(1217,14020592919508079820892),(1218,623995533130310267332200071364),(1219,30226466255621554296102916),(1220,940942028977764200924332826669),(1221,103367843486943064869191750),(1222,1139531116677685405),(1223,76473561146694288360972484),(1224,1333122671084699686),(1226,12544222867670566584349),(1227,1603336999258366020),(1228,1153025970023956541),(1229,131956697178221),(1230,633901471333153050184327495884),(1231,633902378211998707192077475997),(1232,871548175221081539510446325777),(1233,102762421323925919114084425),(1234,125357748035653),(1235,114852675792889671047553093),(1236,99136086609457797950652424),(1237,66497856896837421320347788),(1238,316950433379731836421955821588),(1239,7708157487304587219812791068827668),(1240,13134635782615975370820),(1241,1032480683002357733374919475260),(1242,9408830389920510238877),(1243,900799097895395409),(1244,66497856775238581375606917),(1245,14093889002891697963059),(1246,102762273731957281459380292),(1247,102762273731957281458987028),(1248,106390194929471083625316381),(1249,12544673229832528240722),(1250,9445881522749001547966),(1251,13134617768217465888836),(1252,85768417288277),(1253,66497856775239681491239059),(1254,14020102025497213894707),(1255,15385161086951250952221),(1256,1139529467276443805),(1257,114852675792889672457035868),(1258,33854018585804027250196524),(1259,115457138711701986202050622),(1260,8276134280848591260134736355082285),(1261,1148550411634450633),(1262,108203214782563847118676038),(1263,1022571721747150195846537592854),(1264,62870636662092569238446216),(1265,115457138711704186299146334),(1266,886400735498763035597200875593),(1267,1108017464158240873),(1268,66497856833787026402869393),(1269,13171551798108588179516),(1270,74357239914028594649227462),(1271,30830486416546749686530052),(1272,38387490413869084560539692),(1273,8376927351593283010995480424947750),(1274,108203399286036679835312198),(1275,77380587521266241387438240),(1276,77380144799408473029337248),(1277,77380144799408473028952221),(1278,9076870067985173766183),(1279,38690238463190592878477372),(1280,38690238382111505666170940),(1281,4686036001856426803260),(1283,9261373529272213880982),(1284,1724949033946775640),(1285,316948317206095650113156956182),(1287,4686036001856561020990),(1288,59155595265130047685563758155202838564),(1289,9076843046387409870919),(1290,66497856896837421320347796),(1291,15436677225),(1292,12819161239),(1293,9445872513900143747260),(1295,1013431426824708302),(1296,609139043659283615058012717222),(1297,13422501975),(1299,99139185693987379016704008),(1300,812122821762932697843544236040),(1301,77380587521266241387331744),(1302,8302021240249378193558),(1303,99135754527527676485861393),(1304,16107995241),(1305,886400735498763035596462563366),(1306,108203214782563847118823462),(1307,70126220906302428157116551),(1308,1148553161084879025),(1309,871548476862213607912533917727),(1310,16980091054),(1311,12544348968460132958237),(1312,9076870068535266418886),(1313,846786653983331405525146026057),(1314,16107765865),(1315,9261364533069014925476),(1316,12483698704),(1317,139654890127489),(1318,10804756496),(1319,37480722248671019093557292),(1320,12544200351321898524692),(1321,1697914237344841736),(1322,12544222869320035377220),(1323,871548477969045275582340005917),(1324,871548477969045275582340440096),(1325,9445881522747390746814),(1327,5192923331761572848961158693486764),(1328,1148540514956067020),(1329,67102393472023290447011975),(1330,140204712845471),(1331,887303695062114436),(1332,65289669037080275546341511),(1333,77380587633871627382005948),(1334,9408812373322977894601),(1335,9335025395928628043977),(1336,1148557009710989502),(1337,9408924948467973095583),(1338,871548477452536439869004161056),(1339,115457138711701986000461855),(1341,125357748953229),(1342,7969961827575153287318),(1343,14020102025497213894715),(1344,115457138711704186634248239),(1345,115457138711701986000379951),(1346,1148557009576886460),(1347,37480832969667857997201452),(1348,14610258205025279508553),(1349,1040453574143418569),(1351,25390246441303524251942918),(1352,9076798001594171465878),(1353,9408979023553701462238),(1354,9408979020803647135934),(1355,14020102025497213804589),(1356,126035128849273411341033549),(1359,886400735277397600364078424137),(1360,487342838059039030530517150028707184369696),(1361,206715166064723),(1362,9298163434072474353694),(1364,77380661380308928101482672),(1366,17249050736),(1367,17247993968),(1368,13134550210374026240036),(1369,200664764760108),(1370,307042983687456031321362907180),(1371,141295700902000),(1372,9445881516150925017278),(1373,9076870067985376272585),(1374,9408924972110828986569),(1375,9003002018100078477460),(1376,122609975935006),(1377,63477776523861256272513163484692340768),(1378,1040449725718405270),(1379,7708197101385844351988185782845500),(1380,812120101421584151194838286344),(1382,316948317206055110018989588488),(1383,11879186448),(1384,14610325770565971460142),(1385,945824880326280696910983061566),(1386,115457138711701987074228283),(1387,5111771402567281864138860839272596),(1388,77380661434358721370620077),(1389,8154420226473410658320),(1390,940937193274485733610467500109),(1392,33853944789827131569438764),(1393,33853944789827131569438781),(1394,14020102025497214148668),(1395,12544200351321898524740),(1397,9445872508951535780027),(1398,77380587633871627650302125),(1399,1824027674583752780),(1400,1783495277937418316),(1401,139103053717710),(1402,16174760113),(1403,9076798001593969721415),(1404,138544975421525),(1405,8458074323888559693652228924153924),(1406,981902929958609095),(1407,14020102025498287898715),(1408,574473094970082794893887996036),(1409,9076843046387410583686),(1410,8560262142083443769477),(1411,574473094970082798742581878982),(1412,65289669010057028514799751),(1413,115457138711705835902189662),(1414,66498484090639526938181777),(1415,841832173816914255201226629202),(1416,12027664488512367419431),(1417,277331515718200808123054522372),(1418,3791279148363346425830114366388438719248506941),(1420,108203214755541699263078479),(1421,7674638256168252850309),(1422,14020102025499227422765),(1423,2843679887551635511800394157144571064988696614),(1424,316948317206095650113492549664),(1425,1076486768202145926),(1426,981886983952621719),(1427,871548476862227118710610722833),(1428,515044718053547161499015979150),(1429,4219246337850592347589356209447044),(1430,77379554490087314904653984),(1431,9335065929974743072916),(1432,9445872513900143747292),(1433,40878426359450087458638502489129926804),(1434,309519165997544756920166334510),(1435,1085491219885859022),(1436,37782769222625340103589917),(1437,113945981302062516168949792),(1438,316948317206095650113224048672),(1439,1148557009174192318),(1440,13872514558261774188617),(1441,57430433512784046031290513),(1442,108203214796074095909396553),(1443,115457138711699237825658942),(1444,30225949719762040749342724),(1445,37726438434179688336933285123080506211584929415212),(1446,9003074085041173471396),(1447,115457138711705834291388478),(1448,9076770979996407218326),(1449,9445818464107209556049),(1450,103366958029716727928528918),(1451,140204712829085),(1453,111229993745420627611582568),(1454,945824880326280696912056926287),(1455,8449622216635707965641),(1456,102762421346446116274118676),(1457,13134590746619634556964),(1459,77380144799411771564171424),(1460,9003002018649834406021),(1461,871548477452536443167739994129),(1462,9445881521099398504670),(1463,140202162692255),(1464,9445881514501254799550),(1465,9445881516150522241214),(1466,8523368657784919343254),(1467,228707009478760),(1468,1044961021792911492),(1469,1153060608667254941),(1470,9445872513900345000093),(1471,8449581680390569533588),(1472,9445881516149314142367),(1473,9335178530960543547549),(1474,140204712960173),(1475,77379554490087314904318097),(1476,9076770979996205965462),(1477,9002984002601856114836),(1478,9408879927867479834831),(1479,8302007727800557535380),(1480,77380661308242536426627217),(1481,9076798002144061571207),(1482,1139528917520589001),(1483,139102651064477),(1484,206716105588809),(1485,1139534415682830552),(1486,534854175943384601704778498180),(1487,68010268698602297154412704),(1488,206715166056533),(1489,125908377215123),(1490,633902378027517763353822347440),(1491,9445872495206566863053),(1492,7969930299079227113605),(1493,1153045214564909264),(1494,9076798003793396162695),(1495,127008023060627),(1496,65289927291497307614773383),(1497,9076798003793396162710),(1498,5192923291861744348247547225645124),(1500,1148557009375502556),(1501,9335065929974743187652),(1502,1148557009039925461),(1503,9371954918370355814558),(1505,586853704731496090487578239174),(1506,1148550411634647238),(1508,13221855397),(1509,1139543212715376797),(1510,224855832305670),(1511,871548476862227118710610714641),(1513,871548477969045276132095819807),(1514,13134644792564009197669),(1515,107598235323386772274618404),(1516,933445479859576859776057573412),(1517,1148557009375518910),(1518,812121612837113087063264665670),(1519,1153061705090981983),(1520,15436906601),(1522,206716575596657),(1523,175378145067084),(1525,9445746396616225054880),(1526,307037240588872628475169177628),(1527,633902075796053850299794063534),(1528,995412079304810661),(1529,4462664967283387205360403575185556),(1530,1837521980522930254),(1531,1603338648861581380),(1532,5192923328738667914020240177209492),(1533,980486596373007170792585642030),(1534,9408979023553500029150),(1535,169331569082388),(1537,886400735498763035597402202185),(1538,34439353320007497334100019086650666873569285840966),(1541,1085491219550249117),(1542,316948317206095649013712420896),(1544,111225861386506744800010288),(1545,63477573699765219866489383506567381071),(1547,1032480683002470323365603852365),(1548,1783494178157273166),(1549,140202699489439),(1550,1144031963700273247),(1551,2080887),(1552,1753207),(1553,17046708321),(1554,138554572284001),(1555,77379148612163800453095519),(1556,711654512695975969),(1557,1080973868241920017),(1558,9408852905719624155286),(1559,111225898279992691584786471),(1560,115457138711699237221589071),(1561,15385971725539604209684),(1562,500916914270852575423036924143193675120716),(1563,38386900045993434027507756),(1564,123709689569425),(1565,633901773896676373163666931885),(1566,1693423836219506761),(1567,106390194929471083827011616),(1568,933439434455684003739049041988),(1569,8265145769249180598430),(1570,240187571441019956135555612716),(1571,191870819483724),(1572,9371954918371362455710),(1576,115457138711697587484352574),(1577,911162558709727164257830248496),(1578,12618144956902162448454),(1579,9445588753034396278929),(1580,9408979023553701068989),(1581,103367511432038389123719238),(1582,1153045214430683344),(1583,6862968006126150467717),(1584,12618144951404268740681),(1586,1783478785128718412),(1587,115457138711690440927273022),(1588,222854899623056136557652131844),(1589,990909029500354708),(1590,120960574890117),(1591,74357719596934552016502918),(1593,30830929165428868883472390),(1594,2596440614552335556720332151955473),(1595,1819522973028433964),(1597,1711437685778645084),(1598,9003074085041039229100),(1599,126035018231857714532073491),(1600,9335065929974877429893),(1601,13134550210374361653293),(1602,463898802118778884),(1603,179771359150084),(1604,13134550211474074804297),(1606,14020102025498287890517),(1607,999917878962077855),(1608,14020102026598940508220),(1609,2576175538225075449395465706487852),(1611,871548477969045276132096270416),(1612,871548477969117336475181703241),(1613,1035941177416278159),(1614,169333179768868),(1615,945824880326280696911385862223),(1616,1612345298226176007),(1617,10920940900635138973704),(1618,9335178535360133824669),(1619,14020102025498287923291),(1620,1711438235534458939),(1621,14610393325660497461292),(1622,115457138711705835566587998),(1623,4722938508748778094654),(1624,111225898279995991730552877),(1626,933445479859639915119247163469),(1627,886403455877045606638934343718),(1629,126035239624324990578106445),(1630,66498188942734347585355909),(1632,108203399286036679835312166),(1633,63477898218318878034939240429684244518),(1634,7674750854956036792462),(1635,108203214755541699262930991),(1636,871548477452536443168008896585),(1637,67102725513416617487417479),(1638,65289927296000907107434631),(1639,1787975782719700998),(1642,111225898279992692591681584),(1646,465560446382248954751632400465231891464198),(1648,1139544860908814462),(1649,14093884498194169970782),(1650,89471357805428338900140038),(1652,63475768852545530715811022044098576478),(1654,30225949715258441121996806),(1655,57430876234641815261855886),(1658,111225861386507844580081744),(1660,217710886076465),(1665,1333122667527708677),(1667,111225898279994892218916935),(1669,169328079380500),(1672,10920963441173062778888),(1675,115457138711701986000478267),(1676,16980090908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505768,get4 s2505768 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505768 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c44782211111 0x1a9436b86e5112a 0x27404f82b30692 0x1e7c47784bd1122) (w 0x208448e8a3f1052 0x90450181950562 0x20ac3a686b5028e 0x6dc1fa80590862)) (q (w 0x19741ec8ba1103e 0x27600180810352 0x14c40089a90b69 0xd244c3877105d2) (w 0x131425f86e70d4a 0x51c0cb8241013a 0x1d3421883f500b2 0x1ad441088ef1056))) (q (q (w 0x6a406588290f3e 0x2e8440f80030102 0x106202cc65d07b2 0x1cb41b784d901ca) (w 0xf645e68005066a 0xc62002c0c50196 0x1ffa04ec2e900a6 0x55a04fc5b50f42)) (q (w 0x43c10e81fb02ea 0x1e8438e867b126e 0x104177803b0382 0x1ad407184190072) (w 0xee19a87410e66 0x16d40d682ef196d 0x19dc38e869f0f42 0x1f4401d84df0db2)))) (q (q (q (w 0x30643b8875d1002 0x20ac39b874d0862 0x207c3fb882111de 0x11fc32e83d91742) (w 0x22e201dc48908ae 0x5cc2f380a3014a 0x1c8c39e86d100de 0x225438e87a1051a)) (q (w 0x11bc36b86e50d22 0x1c7404f869e80df 0x223c37980a6813f 0x27e44a809f0cea) (w 0x1cc43a9828b0219 0x1a4c38e87a10f06 0x1bc04f8609043e 0xf444c81c10aba))) (q (q (w 0x135c26c8419006a 0xdbc1b5837706ea 0x904002809d0076 0x115c24481e1032e) (w 0x6dc02c83f708fe 0x19740d480cb018a 0x1c9c3a68003097a 0x1fdc35a88ef1056)) (q (w 0x2054414879f103e 0x10c40408a3f104e 0xf645d08821123a 0x1c742d881fc8077) (w 0x10644f7852d0fe6 0x1cac4d1833308be 0x3140ac81e1000a 0x2a640a381b50196))))) (q (q (q (q (w 0xf6432e803b0336 0x1c6c3a680030862 0x2084476891d1056 0x2045d0881f0d6a) (w 0x162c985408007 0x1201dc5c90345 0x2d439540058a62 0x179410f8610807b)) (q (w 0x32443140598c12 0x25340a7886a80df 0x27e296853a8103 0x3ac047811902c9) (w 0x28e0388030811f 0x29635086330485 0x29e30485d10da1 0x2aa07ac5a30a7d))) (q (q (w 0x32c01e410b8112 0xe141c386ca821b 0x1b9c44b410f8616 0x48608882148233) (w 0x183a0a7c6790ee9 0x39c09041558bae 0x4862d08ce881cf 0x1af20abc2b918d1)) (q (w 0xd418c41598bb6 0x207c35a82e90832 0x90a01ac8290f3e 0xd0c18b417383ba) (w 0x6a657a82ae82eb 0xcf20dac3c50679 0x17c431041b7894e 0x7ee2e989f483c3)))) (q (q (q (w 0x147a0fec9b113a5 0xce41aa85290a0e 0x80e41686ab066e 0x6da104c5a91669) (w 0x18bc12d41b7892e 0x8760268cca842b 0x8862de82c90a89 0xcf211fc4650969)) (q (w 0x129419e424d85f6 0xb7c209424f892a 0x59410c86d484af 0x9de00c88e284e3) (w 0x24da144c3890649 0x16d2145c48908ee 0x1cfc3ab42bd9566 0x131c44c42f382e2))) (q (q (w 0xc4631787c2861f 0x144a14cc2990e31 0xf0c294433399ba 0xbbc17689808673) (w 0x92c0ed877a85df 0x25f4188841283b7 0xc4633085d305ce 0xd0e0cd894707f1)) (q (w 0xd2e20d85a10fa5 0xa421a7c0571451 0xdde3678373970a 0x24921c7c0571351) (w 0xea634286cd0716 0x1b8c4c5893105dd 0x1a2452f88f685df 0xabc4b08229045e)))))) (q (q (q (q (q (w 0xebe232833c8757 0x1f221e5c1c91009 0x27921e7c249129e 0x170c14844578cc6) (w 0x116e5ed892908b3 0x56a22ec5e90c35 0xbc5e482d904f6 0x16ec2c985410a86)) (q (w 0x85222fc5310ca6 0x1b0435f85db0bb2 0xec2a3421594ee 0x187201dc6530a82) (w 0x25d42f38bdb08b2 0xccc5e6879c88b3 0xcce32e83d907f2 0x184c31e86410abd))) (q (q (w 0x19d40b382af0d5e 0x314435d851b0502 0x106c639837106d2 0xccc237847d08e2) (w 0x262c41982df007e 0x247435a89030fbe 0x19bc410881f1052 0x19741ec84c70dc2)) (q (w 0xcf41d986248667 0x15043438af50592 0xcf42dd845c88c3 0xf2425284951122) (w 0x223c2c381931266 0x117c3f5445d8ad2 0x15a4199845c88bf 0xcce1f6800308be)))) (q (q (q (w 0x28f443685eb12bd 0x117613e85690b0e 0x11e637089531329 0x16ec247c587116d) (w 0x15a4311861d0792 0x13662f58a3c89a7 0xa9c22e847909a6 0x117c32e83d90666)) (q (w 0x2252199c3ed0006 0xc199845d8b1a 0x2bac32584608667 0x11862dd86531436) (w 0x231a199c3331125 0x118422c84798b0e 0x234222fc56908be 0xea41d744d38b1a))) (q (q (w 0x24a41af8373124a 0x194c26986651222 0x231a1d7c45f1462 0x17ac2c3861d0b76) (w 0x15a457a8459147a 0x17d459f445984ea 0x134c1b98a3d08bf 0xfb41d784591462)) (q (w 0x164400183331126 0x163455643338006 0x11662c688c8875f 0xcce19983af0005) (w 0xebe3fb89031985 0xcce199857b0005 0x28f413d829108bd 0x11862cc846088bf))))) (q (q (q (q (w 0x18720d4c9090351 0x2bac57a44d389b2 0x137e164898e89b3 0x2782283c5c303a1) (w 0x15c404f422d845a 0x14462c98b4c813f 0x20b2297c03f0079 0x198c521454f86aa)) (q (w 0x153e2a786aa8aab 0x148a2b2c0531351 0x65c12145b391f6 0x172606a89b88b6f) (w 0xb44083802b0a8d 0xa4533454780ca 0x17ae223890c8bc7 0x32022f8c6691575))) (q (q (w 0x166411045f58882 0x18162b88bf68443 0x338a306c6611261 0x1b6c65646818cb2) (w 0x1a460ec8ab48d07 0x3042349c6631805 0x197c2a546998ae6 0x1a8e2c48c888a97)) (q (w 0x316a35cc6e31931 0x1b6465746c58cba 0x15ae2b58bd48dc7 0xd3a375c65f193d) (w 0x122c3dc434f8b1e 0x1c6633189f28ddf 0xeba047c00b011d 0x197450543af8cbe)))) (q (q (q (w 0x1c8614b899e8e3f 0xc42391c5750ff1 0xba404c43118aea 0x15d66108b208133) (w 0x1a4a392c6611695 0x1b6c2a5456f8ade 0x1a4e01c8cec8a97 0x273a36dc19118bd)) (q (w 0xcec047472784da 0x39e06780e6811f 0x2ed2390c6f50e41 0xadc1fd472d856e) (w 0xe7402a89808e63 0x106c34485068e67 0x125410145078d5e 0x77c30542038d0e))) (q (q (w 0xc5c39983188e6f 0x29ac49447338b1e 0x1d1e3de85e48e87 0x21c23a7c11502c1) (w 0x32443247518742 0x1d962c3887e8ec7 0x31f23bcc5871121 0x7a6298851103d2)) (q (w 0xf3a199c4310665 0xf3e0cd894311da 0x6ba3bec9431865 0xf9419e41af806e) (w 0xec0158b2e8f07 0x165416686d3089a 0xee4290402b8a62 0x1e4e2578b7a8f0f))))))) (q (q (q (q (q (q (w 0x23da3cec45f1221 0x23f23d4c2af0452 0x1eae32a8685103a 0xda4561863118a9) (w 0x16843018ce88f5b 0x1ed60a3872a8f63 0x33923dcc5870ef9 0x22c0b247bd8332)) (q (w 0x14c42ca86d28f87 0xf7c33e84628da7 0x9a43ab446389a2 0x12ac60d47c584ca) (w 0xa34332879d14e2 0x1f2643b86551132 0x272a3e6c2350489 0x162c67a47cf81a6))) (q (q (w 0x1f56169833c8fa3 0x2b423fcc2b10fc9 0x1054491883106e2 0x1e3416247ff8cc2) (w 0x30f41d08b3a901f 0x105c10388e69023 0x240c33087ff1246 0x14bc20947ff8d6a)) (q (w 0x198426883df0ffe 0x1ca4066452f8d6a 0x16b465540cd8e02 0x33e41ce86110c1e) (w 0x38c41845ad8f4a 0x295c54440e38e0e 0x24da380cc3f0a36 0x20c42d64729890a)))) (q (q (q (w 0x2aa3ffc41707be 0x178c1e98087810e 0x2eec0158a3d054e 0xf9410186af1876) (w 0x2fac5d3833d0d0e 0x3f400686fd0a52 0x128432a840f01fe 0x35c06c80d1089e)) (q (w 0x10345f587d48057 0xf9459784a10dfa 0xac0c9844f104a 0x98c3f2402b911e) (w 0x2fac3c48b3681fb 0x113c25089330a52 0x10360c982a78df2 0x66c405402b8056))) (q (q (w 0x1aac45b85a10df3 0x30441e480b9662 0x19541e787e5103b 0x31840a38980907b) (w 0x8dc00b82b50a5e 0x21243f282490c72 0x1c6c3a688210336 0x19bc40f86b51056)) (q (w 0x20e4124452f8b22 0x170c0d448398fca 0x6a6357841b0d12 0x222a015c02b111d) (w 0x194c288484b8666 0xae015884a8a23 0x2a3a464c6e91129 0x100a471c249046e))))) (q (q (q (q (w 0x23de32a849907ca 0x1b4222dc45f08b5 0x2bcc27b89111272 0x2e042e08655067a) (w 0x2d4c28a490d852e 0x14e2489c46f0d52 0x100c44885a10562 0x1f7c4898bb911fa)) (q (w 0x19c4410882911da 0x2e9428145398caa 0x140e36884990d52 0x17bc62c86490a71) (w 0x9d451e829115ea 0x66c3f9453984f6 0x2a1444885a10d53 0x5ac2bd85391436))) (q (q (w 0x195443b88630992 0x224c5ab865d0d0a 0x1b5c22d8539921a 0x232646484350caa) (w 0x5840ae838d0a01 0x16ec2c981e882bb 0x12bc0bd81a883d3 0x23c63745018caa)) (q (w 0x1914325837f06fa 0xa4c2e186ad0c42 0x17a40bf82af1212 0x245606083ce9227) (w 0x2242464c8c91845 0x102c15888930ada 0x140c3248bb90202 0xa4457a85ef18b2)))) (q (q (q (w 0x103c13d8275147a 0xaba281c6550a12 0x2a142e182910206 0x21441d1892c8207) (w 0x30a436884bd0a2a 0xa4408182330c26 0x2444542846f0b86 0x2d5c32a83330a06)) (q (w 0x285c33888290fbe 0x40e44a865d08a2 0x1954081845b1129 0x40c48688948207) (w 0x232421a86d70dd2 0x20743e945039846 0xf5c31a8a108a2b 0x9ec1488c588c27))) (q (q (w 0x23261d38858903b 0x194420580bd0471 0x8e60fc8760817b 0x2df2328c2630d59) (w 0x22e2488c655095e 0x202a354c8b70d52 0x1c6c32a883d0c9a 0x202e41088ed1056)) (q (w 0x102c492c2b10fa5 0x1abc20d864d0b42 0xf3c060880b04c6 0x202e32a882111da) (w 0x2272281c503111d 0x10342814931886e 0x251e32684029273 0x195420580c10151)))))) (q (q (q (q (q (w 0x28f457a81e08153 0x138c5b641e184ea 0x141e51e8506929b 0x29ba4a7c2971701) (w 0x18d422b495388a2 0x2f7c4ef495f8aaa 0x23ae0c988ea92f3 0x1a142a7897d889e)) (q (w 0x24e42a7c4a10caa 0x2e6a4c0c5030dae 0x171c250844f11f6 0x23ee2818981177a) (w 0x14a41018ba70679 0x128432a844f0326 0x24e436b840f0407 0x21a47dc8fb0a06))) (q (q (w 0x3444b0800d00b6 0x178c13a8a3d07a6 0x30ec5af8b69080e 0xf9447b86af1222) (w 0x2e9c32a833d0d0e 0x113c25081930a52 0x24e447d86d7010f 0x64c5f545e38a06)) (q (w 0x128436b88fb889e 0x23ea281c5e30a06 0x23ec10145e38942 0x140c42542038942) (w 0xad46418a868a07 0x66c30288490fe6 0x149a3f9c52d0b0a 0x14e247dc3b709de)))) (q (q (q (w 0x24e648684330206 0x14e4081c90d0205 0x22e449c88a0921b 0x260632a845b0c02) (w 0x15541028a9f17f5 0x1c1c21b856f11fe 0x2dc11a8017151e 0x98c42482490c72)) (q (w 0x14ec1a485a1150a 0x14b40cd8ca10c0a 0x20ac38d86b70666 0x1fdc35a882111da) (w 0x1974281866d103e 0x22dc49c889e816f 0x285c3008981016e 0x24c205bc65508b6))) (q (q (w 0x9f428048b7886a 0xf7c2ee87f28a03 0x15be2aa856f0c72 0x1a3c44c84c71112) (w 0x1ad4415871b0c02 0x2084476881f0fee 0x23fe281865d0cde 0xf3c06180c701c5)) (q (w 0x5ac28b870108de 0x1fbc48847018a06 0x64468c8863055e 0x1c043f7cacf10a2) (w 0x21dc3008503179e 0x240c44c840f183a 0x20842c3881f0d6a 0x197433788290fbe))))) (q (q (q (q (w 0x244a380c8890a06 0x144c19e83a3159e 0x6a423784990956 0x224c0bf852f04c6) (w 0x1f7c30086550a02 0x1974337813f1052 0x222444c84c70a06 0x1fca0d4c70111fe)) (q (w 0xaec2688335012e 0x15b4650856f0692 0xac1b388b90d52 0x22744058af3117e) (w 0x180434781a9091e 0x23b4415871b016e 0x207c3fb86b51042 0x22dc281865d0cde))) (q (q (w 0xf9c098402b9122 0xd2a04bc407020e 0x30fc28b8a8f08de 0x243205bc5030666) (w 0x6a6300865508b6 0x2d405b8a8f01f9 0x304309871f028e 0x30fc28b846f079e)) (q (w 0x20ac3a686550666 0x207c35a882111da 0x161c33588290fbe 0x2de0cd85030cba) (w 0x25a07ec1a91131 0x195404bc45118da 0x184c38f80df02ce 0x195428183cf0182)))) (q (q (q (w 0x6a60cd88ed0b0e 0x18043f7816b10ed 0x6a42578c29012a 0x19ac40f89031042) (w 0x2dc281865d0b0e 0x141a0d4c30d098e 0x2c4045808915e6 0x2b3c42883cd00ce)) (q (w 0x180432a886302de 0x131c05b850102ce 0xac07e81a9061a 0x1eb2015c88f1122) (w 0x236401540b78cba 0x10d430081028057 0x195449481e90a72 0x3f644c84350b76))) (q (q (w 0x146c0b387d71851 0xe441c183bb06fe 0x2a43ea879303c2 0x20a43ef882b0e36) (w 0x1a1c344864d0b76 0x19d435f8281126a 0x207c481865d1662 0x131c28184350ce6)) (q (w 0x78457940a981fa 0x174426c86208207 0x6a650d86750d76 0x131c2dd85030206) (w 0x2bc0f78b288207 0x40e32e8102815f 0x16ec0d481e10679 0x144c1c884ab0932)))))))) (q (q (q (q (q (q (q (w 0x240c3ef80a908de 0x140c339881f1052 0x3f426384350cba 0x192c13d8c7c8153) (w 0x6a62dd8b31126a 0x1f7c28983910205 0x19bc40f88291206 0x131c21a865d0a06)) (q (w 0x2a42b481a908de 0x223c015865501fa 0x98c37c88908057 0x2084476882b0e36) (w 0x140c51884350ce6 0x3f60d781bc8153 0x2242054c5a10151 0x1aac3268263107a))) (q (q (w 0x19cc41086550152 0xac2818a31086a 0x25840468b288153 0xa442fb86d0811b) (w 0x96a081c27b147a 0x28f431b823503ee 0x231c468819b1092 0x12fc131833d0206)) (q (w 0x1c6c25e84c7098a 0x19cc41088ed1056 0x2ca20d4c503086a 0x13fc1c68c2912c2) (w 0x9ec13a81670206 0x23e406387b4835f 0x5ac1248639046e 0x231c43a819b1092)))) (q (q (q (w 0x98c32e833d035e 0x1ad4415871b0e9a 0x140c21a8673103e 0x51c0a4872a835f) (w 0x26ec11b88f9002e 0x66c42482490c72 0x23451e41e18fca 0x2324046c27b04ea)) (q (w 0x6bc19e81e11186 0x145c28981670722 0x1d34131865d0352 0x1ad4410882b0e36) (w 0x20a43ef881f1206 0x12ac28184350ce6 0x2a423784af0932 0x1ea2054c02b1462))) (q (q (w 0xa7c05841a98322 0xeac0458067035f 0x195428a83ce83c3 0x195467041e991da) (w 0xb6c41a840883df 0x19c02d810501fe 0xa5c61480b300c2 0x172c0f381f303e2)) (q (w 0x4160b386551252 0x217c45381e1110d 0xcf41d383a102d6 0xe4408288d110ea) (w 0x195428b851302ce 0xb040618750820b 0xcd40a3879104fe 0x6741a0863518ca))))) (q (q (q (q (w 0x66c3dc87d30a76 0x131447684350cba 0x5fc157419d897e 0x67443f41e1852e) (w 0x172c0f381e10992 0x208419989290b42 0x207c35a882b0e9a 0x197451884350cd6)) (q (w 0x1440d741e78a06 0x22c0c181c30756 0xe9c0ce885f0c0e 0x234419e8c1d0336) (w 0x103c1c881e7118e 0x1ad4415874d0666 0x10d43358821103e 0x6be51885030cba))) (q (q (w 0x24a42e5828d03e1 0xa341d541e782ce 0x79c43a816f10be 0x10d40d78c0d02ce) (w 0x1324281865d1462 0x19ac41487df020a 0x10d432e86550a06 0x12ac24c84af08de)) (q (w 0x1472082ca3103de 0x1ee40918517033a 0x20ac38d874d0df2 0x207c35a882111da) (w 0x10d433588290fbe 0x6a442c419d8cba 0x7a426388c31342 0x2084326841b0b42)))) (q (q (q (w 0x1afc14088290fbe 0x10d4335881f1206 0x131c281865d1462 0x6be32a86af0cea) (w 0x56c20581010805 0x6bc0b381f10b96 0x207c48186bf0502 0x10d432e85030cd6)) (q (w 0x193420d84c71462 0x41432a86af0cea 0x172a080c02b0152 0x28452441af83e2) (w 0x20ac3a6819b0386 0x86c32e84350cd6 0x230c1d588c88143 0x6bc35686890142))) (q (q (w 0x2860b38503055e 0x1c920d7c19b0a75 0x74c0d788c3073e 0x18bc35685a10b96) (w 0x1afc4eb88e70cea 0x6be28184c71206 0x144c0d782810141 0x20a447687df0a2e)) (q (w 0x140c3358821103e 0x12ac26384350cba 0x28c432a810108de 0x28601580a9020a) (w 0x19c1eb82570649 0x2252054c95308a2 0x114420141018056 0xb344e28649020b)))))) (q (q (q (q (q (w 0x182c2e888890522 0x204441388150caa 0x19cc47e85a10f56 0x6be281858d086a) (w 0x22240c88c6d1655 0x171c3d581d390a2 0x6bc08e821b11fa 0x146c1d383911022)) (q (w 0x10d433988290fbe 0x226468c85030b1a 0x17441b986d0835f 0x2ba0f3c58d0c12) (w 0x864057c9610306 0x214443b82750da2 0xe441d3828d0f92 0x19cc413881503ce))) (q (q (w 0x1324281858d086a 0x16842e384bd023a 0x6bc68c889911fa 0x6be01580a10202) (w 0x12f40f3c1030679 0x19cc41487df0a2e 0x7a628184350b1a 0x217c13a808b015d)) (q (w 0xe9c0f48c1d067a 0x1f7c28b851d0722 0x140c20786731052 0x1264255858d086a) (w 0x4040d7846f095e 0x201401f8412815f 0x7240ff863911f2 0x4943048611048a)))) (q (q (q (w 0x29240e941af8a1e 0x144c1c883a103a7 0x1eac281816f035e 0x98c68c88fd0b42) (w 0x29a0f4c27504fa 0x12f4264850d051a 0x23f42d0850303d2 0x1ad4415871b0cba)) (q (w 0x205441487df103e 0x163421a8673104e 0x226447e85c70a06 0x310c046884e814f) (w 0x12bc1c8810309fe 0x12f42898af30956 0x103c0b7816b03ce 0x126423781670a06))) (q (q (w 0x20a43ef8d190956 0x140c2c684350ce6 0xa4c1bf87d68207 0x217c4438089011a) (w 0x9d451e816f02d6 0x12ac0818875067a 0x28405384af0932 0x23608080af02ce)) (q (w 0x1744305821b03c1 0x205443b82970da2 0x145c26484bd104e 0xc92053c8290fbe) (w 0xb3422880af80ce 0x310c4278879070a 0xe440b5816f081e 0x306c23784bd0a26))))) (q (q (q (q (w 0x11bc25e85130742 0xabc5ad86d08207 0x1684281810306e6 0x1a1435789290b8e) (w 0x12bc43181670caa 0x40e32a86850d5e 0x10d428180a70ce5 0x1abc23789290b42)) (q (w 0x4042c686550d0a 0x205408140a7811a 0x19cc41488270fbe 0x4042c684350a06) (w 0x23605380a1011a 0x2262053c3a1144d 0x19c196408d811a 0xb4c054410188a2))) (q (q (w 0x40e0e988511112 0x2d1c4f18255050d 0x145c237810283a7 0x207c35a851b0722) (w 0x20a43ef89a11022 0x131c281865d0cde 0x9ec13a827d086a 0x5ac68c4103912a)) (q (w 0x293c3198b5c83c3 0x6bc23a81c9048a 0x6be2638485024a 0x144c44483911989) (w 0x292404481af0d72 0x59c263816f10a2 0x140c34788771a32 0x78451e827504c6)))) (q (q (q (w 0x205444a858d112a 0x1c6c35a89030fbe 0x20ac40f8829104e 0x10d432e85030cde) (w 0x28404681030a6a 0x18c418841038056 0xb3408241e18e46 0x6a442d8c2b020b)) (q (w 0x193433a86bf0502 0x145c28d846f0d5e 0x207c41489030fbe 0x1974281866f0caa) (w 0x23408184c7086a 0x214a0f3c02b0142 0x1abc32681050352 0x19d435f82810caa))) (q (q (w 0x145c4d0846f0d5e 0x207c41489030fbe 0x79c2c688110ce6 0x10d432e86550a06) (w 0x40c04684c70142 0x19544a386ae8353 0x2dfc1eb8c5483cf 0x22c192807f05be)) (q (w 0x86c49541e980ce 0x168433a86110d7e 0x1ae4237841b0d5e 0x7be26385030742) (w 0x5ac42881e910ed 0x218c19e8391074e 0x11bc25784ab0a26 0x222416688f703ce))))))) (q (q (q (q (q (q (w 0x10d42818333125a 0x16340f78167098e 0x1ad448187df102a 0x19bc40f8829104e) (w 0x10d432e86550a06 0x284015889502ce 0x2360d48103011a 0x34050c24d0649)) (q (w 0x31b403380a911ee 0x2a616684511746 0x223a081c45116fd 0x114453d408d811a) (w 0x2e0c32689d10816 0x35c0c48363027a 0x6a613e84af0caa 0x38a053c051014d))) (q (q (w 0xb02071c83101c2 0x311c24841e7818e 0x142437d808c83d3 0x1f940f3824883df) (w 0xaac05841e78336 0x1ec43dc41f1810a 0x1e440f382630252 0x195419988990f4a)) (q (w 0x20ac38d88210cba 0x28c4339881f1206 0x2244378846f0a06 0x23444a8811072e) (w 0x145c23a8c3f0a12 0x19cc41487df0a36 0x140c21a81ef1462 0x79e0f788948253)))) (q (q (q (w 0x49609381250491 0x66c42488e30fc9 0x3943b9872e83ef 0x18cc31c823711f2) (w 0x7dc091811f17fe 0x181c4c881c3006e 0x144c0ce839f0742 0x1c6c3a6819b024a)) (q (w 0x207c35a88211056 0x10d433988290fbe 0x140c199816b023a 0x79c09481ef1462) (w 0x131c0c540379122 0x1424046803701cb 0x7bc0d48862806f 0x12142894037806e))) (q (q (w 0x2dc28d411f873e 0x207c48186b5086a 0x74a05bc8290fbe 0x240c1d78b470402) (w 0xb34636803a8247 0xee29885410d4e 0x2a645380a910bd 0x1a6468181df0255)) (q (w 0xbbc3ab822300da 0x18c433f80e102a2 0x278c09189230356 0x19742e983af168e) (w 0x1ad441587350e9a 0x209c40a881f1206 0xe5c3af87850ee2 0x1f7c28b84750a36))))) (q (q (q (q (w 0x1b621a86731052 0x104c20b803f18e5 0x10d4408888881c3 0x3841eb81050a06) (w 0xe5c37880a900da 0xe4444a8811074e 0x145c28d846f08ea 0x207c35a865d0caa)) (q (w 0x10d433988290fbe 0x154162406d8a06 0xe844d48125862e 0x17940e28a4e8253) (w 0x201c09482e700b2 0x30d43ad875d0f1a 0x39403641298742 0xe241558b1a80db))) (q (q (w 0x7c4192800d0616 0xb342288ba300ce 0x3074453885f02fe 0xb34080412b8de2) (w 0x4ac453885f0b2a 0x1654196412b8de2 0xe441d3812a82a3 0x20a43cf81288317)) (q (w 0x10d43398827102a 0xe9c37880a88253 0x140c3478ab71022 0xe44237865d086a) (w 0x146c1d08aae8153 0x142404688290fbe 0x140c21a86730d1e 0x35c0c48096833b)))) (q (q (q (w 0x37c32a88711146 0x165406b886e812f 0x114419184050353 0x25c4f18889059a) (w 0x104c20b82df033a 0x2dc5f683df0cfa 0x146c23783910152 0x1974199868f0a2e)) (q (w 0x1f7c40f89030d6a 0x140c21a86731052 0x23401b81ef00da 0x62c28e40978a12) (w 0x140c199840f03d2 0x1a3c55b84bf098a 0x12fc55b8129098e 0x1b404b84c7098a))) (q (q (w 0x234199868f03de 0x1f7c01b85350a12 0x140c21a86731052 0x140c0728c3e80db) (w 0x2a606b8404812f 0x20a43ef809700d9 0x23421a85030ce6 0xb3401d406d8a12)) (q (w 0x15a432a8a4508b2 0x1b401dc57b0df6 0x1b601b8509011a 0x20ac38d865d035d) (w 0x205440f89030d6a 0x49c21a8673104e 0xe84289868f012f 0x10d433988290fbe)))))) (q (q (q (q (q (w 0x1cf40b840b78a06 0x10443ff870714ee 0x211c1a7831700aa 0xf840f48347013a) (w 0x18ea04ec3a107be 0x1e9c3bf828704a2 0x19740b8873b0e72 0x14c42cf40e58292)) (q (w 0x16840ca85490a8a 0x28bc30881c30562 0x49e186822500ae 0x4a653b80e30b59) (w 0x1cec3898d170491 0x1540948171007a 0x211c2ed82230376 0xd341a38cf50c22))) (q (q (w 0xba4415871b03d2 0xdec04e84170d8a 0x20543ef83a10a26 0x240c414879f104e) (w 0x1ad432e868f0666 0x140c21a8673103e 0x183410380e4807b 0x49c01e867d18ce)) (q (w 0x78405b809d082e 0xe84289889906f6 0x1954199868f155a 0x1b401b85350cba) (w 0x1ad4415874d1042 0x1f7c3cf881f1206 0x19cc41388151052 0x1bec3788503086a)))) (q (q (q (w 0x1bc41878509011a 0xcf201ec509011a 0x2de1e0809d876a 0x105406c80df0559) (w 0xc940f882df001a 0x2e8c03388f7016e 0x217c44382cd08a2 0x572072c6f1114e)) (q (w 0x319c23182810212 0x144c1cb80e108aa 0x105c06f8509081e 0x3043e282448253) (w 0x1aec2048771040e 0xf5c1ef8c3111ce 0x197432a86390c62 0xb342818435023e))) (q (q (w 0x2f9c091415d88a2 0x1ad42e988df0c1a 0x25c09441239206 0x4145bc85951102) (w 0x59c29a865d18da 0x207c48186b512a2 0x20a43ef811f02d6 0x25e16684350ce6)) (q (w 0x4a41c880af109d 0x48c04b846f0a26 0x11440ae841305be 0x47c0728889059a) (w 0x59c32e86550d1e 0x240c415871b12a2 0xf40f388290fbe 0x10d4339881f0d6a))))) (q (q (q (q (w 0x23437880370a06 0x1b40b5816f0a12 0x114447b80b6812f 0x4ac453885f059a) (w 0x103c0b78097098e 0x1bc401e806d006e 0x2a2036c509011a 0x21d41668451095e)) (q (w 0x35c4314097914e 0x2be22882cd080a 0x21bc62a863113c5 0xcb4192859505be) (w 0x2b6c5798067076a 0x140c34780af095e 0x114416689030d6a 0x10140d48b78815f))) (q (q (w 0x11bc2e98c6d020a 0xe9c11285130c1e 0x22241668451015e 0x205441487df0caa) (w 0x19cc40f81e7104e 0x1b404b8503086a 0xf4284808d0de2 0x1b404b84c7006e)) (q (w 0xdc284808d0de2 0xec046403d807a 0xde01b803d0a12 0x1b0201dc2cd18d5) (w 0x49418d403d850a 0x23625d867280db 0x25e036879118c9 0xae37d840d0055)))) (q (q (q (w 0x2a201bc037111d 0x153c10140a988a2 0x2de06c8b78815f 0x2ba072c3e51369) (w 0xac01b840f0dfa 0x1bf42f18086815f 0xae0158037015e 0x85201bc0b50199)) (q (w 0x119c259408792ba 0x1fd431c87ba815f 0x2d60cd8589056e 0x1fea08fc9690cd9) (w 0x17a452041238af6 0x4a63218420824b 0x19ba095cb050019 0x25ec1fc415d8cb2))) (q (q (w 0xefc2ff81e28317 0x3320cec1cd066e 0x1c1c3d28c1908f6 0x101405b84028353) (w 0x6be2778786816f 0x104a0ddc58f18a5 0x71658c836b0c6a 0x74e2d185830c15)) (q (w 0x15842af804f0361 0x79e24a8b9a83c7 0x7a62e1827b0835 0x18820f7c2f70841) (w 0x196445a41f1870e 0x139c22381ee8407 0xb7c2e88a2083df 0x4dc012807c842b))))))))) (q (q (q (q (q (q (q (q (w 0x2a8c1fc40258272 0x1d243a5891d104e 0x4de142815880fb 0x86622384e71659) (w 0x159a126c653024d 0x94633484210c9e 0x2ff212ac43d1111 0x3bc00642578cce)) (q (w 0x9ee1be833c84b7 0x246212ac2551731 0x174c1128827102a 0x225446682550dbe) (w 0x222444c889310a2 0x149c1c8824f13f2 0x95622481930dfa 0xe043218ad90bf5))) (q (q (w 0x10841488295053a 0x1bf43338a5b04ae 0x95c12a888a84af 0x64c37e852704f6) (w 0x95624a84a50892 0x95412bc4e7049d 0x89403e81c084ab 0x2254037843d00ae)) (q (w 0x15a4445888910a2 0x3bc1288b03034e 0x108421183810c9e 0x27e427383030a4e) (w 0x12a412a8669049e 0x11240c986fd08de 0x2054126889080fb 0x209c1e7874d0f3e)))) (q (q (q (w 0x1b7c41588211052 0x9f444a867100de 0xf0c60f843d0b22 0x222444c88511456) (w 0x31741c88beb067a 0x112429184e909c2 0x1f444586fd0326 0x317419e83c500fb)) (q (w 0x112429184e117d6 0x9361f686fd0326 0x149a12ac3b9049d 0x95403e425784ae) (w 0x93412b824d07da 0x93622481930dfa 0x93c2738b8700f9 0x11240c986fd0942))) (q (q (w 0xa9c5d383d280fb 0x2fac27081b51116 0x93403e8c5d0a46 0x1f622481930dfa) (w 0x241a0daca2d0679 0x13840f3424d8c7a 0x4a631e812883cf 0x1f44fb82190679)) (q (w 0x1bf40c9844903ce 0x79e3228a0680fb 0x108c21384690a09 0x39624d80e4849f) (w 0x13e5e2804f044d 0x19ba12ac26b0b6d 0x24744a883f70c56 0x19b212bc7d90fb6))))) (q (q (q (q (w 0xa9e4a887f1138e 0x1a7c476862716ed 0xa9e153883f158e 0x49a160c84b1119) (w 0x200c2dc42e9874a 0x19e410442ef8eb2 0x13442aa430f8cf6 0x13e4530431187be)) (q (w 0xd062dd85108647 0x1af21a5c4490a4d 0x19dc32c8047808e 0x5d61a38174869f) (w 0x286a1b1c43b137d 0x2e7a1c6c6850dda 0xdbc49b439f894e 0xeae0628cce8747))) (q (q (w 0x57a1dcc3dd07f1 0x24621180910712 0x2c9a1ddc57b0ce1 0x53460643cf82de) (w 0x28041fc414d8a26 0x102e266851287cf 0xd2e37b84e90695 0x103615985a911c9)) (q (w 0x10462ac8b110aad 0x26ba20ac47315fd 0x19bc410891d11de 0x128c2024417935a) (w 0x115624985228837 0x3b44ad445989c2 0x11dc350445b8892 0x1036244840c88c7)))) (q (q (q (w 0x11a63d2879b0821 0x205a242c47f0a25 0x90456344898182 0x23b447787310a7e) (w 0x30da247c2b7123a 0x15742a58cb50402 0xf7c65384128923 0x128625f8512892b)) (q (w 0x113c20d44a58742 0x129e2738b928837 0x2062254c4e11725 0x8419344af8326) (w 0x15040f683550346 0x9bc34f4021930a 0x10220f6c7590412 0x2734424426f81b2))) (q (q (w 0x292193c94311de 0xfda052c94311de 0x12ce48e88ed1236 0x12ee1cd84830a39) (w 0x63405983830155 0x140627a8bb289df 0x149c249849f04f5 0x13bc19e427b8a46)) (q (w 0x27b2286c4ad0936 0xce2287c6690606 0x116419e4339893e 0x46a22cc9f90672) (w 0x294c336451188ce 0x39e0bb80e68a2b 0x6a63d281a915c9 0x9ba297c4e11765)))))) (q (q (q (q (q (w 0x126c203426f859e 0x106e06b841a8937 0x1c03281510615 0x14e63798aa882a3) (w 0xd2433786270d39 0x14743ed825712a2 0x12e212bc47f15ba 0xcf22a7c3370676)) (q (w 0xb4c5c7455586a6 0x148c1db89568aaf 0x15be06a81068abf 0x1f02145c5d90515) (w 0xa2603283b50512 0x11a653a8aa108d1 0x17fa22cc44108b1 0x2d8a2c1c61b0456))) (q (q (w 0x7562d3869903aa 0x18422c1c5830c49 0x104a2d3c58f0446 0x16de32e86811426) (w 0x13661158a3d09b1 0x1f542dcc5bd0009 0x1fb45d683088b87 0x178e32b82da8b97)) (q (w 0x10822f2c08d0a39 0xc1a2f4c3e3088a 0xcf2183cbc5009e 0xaa409945f78a1e) (w 0x57e042815e8bff 0xe041be88f50d61 0xf9e42083e68c0f 0x1362305c3a712e5)))) (q (q (q (w 0x5c4c344d98df6 0x199c1b983a8802f 0x1bc4333837686e7 0xfdc00b83f886ef) (w 0xdce3788372802f 0x14c42ca82130ac5 0x17e42fe866905fa 0xea602f83248427)) (q (w 0x2da2234ca5908d1 0xcdc5df456395e6 0x17f63338a928bf3 0x17f2306c23318ad) (w 0x26f22fec5ed09f2 0xdc418b46138566 0x1a2626583930d76 0xc5c18e803905e9))) (q (q (w 0x132c1c9851285eb 0x1aa633386c28d4f 0x2dd235cc29714c5 0x62425c4305860a) (w 0x8e06c80228d7f 0x8ce0c882330165 0x1092360c0d712a9 0x1bfc19c46f98cd2)) (q (w 0x100c016846c8e03 0x258413989aa805b 0x1bd455c42298452 0x170637685c08e3f) (w 0x1bb6014835d05b1 0xadc2d1870f0e61 0x712387c8ed123a 0xf8439941c586d2))))) (q (q (q (q (w 0xa3c677436987be 0x19ca147c17912c2 0x54c1b243e18b22 0x80e32e820282a7) (w 0x31ea391c4371599 0x324377472592d2 0x310433946ef8e2e 0x53a38bc43d056e)) (q (w 0x19ba0a7c3db08ee 0xefc196472b92a2 0x145f88340877f 0x11cc62243418b76) (w 0x1cbe61f85170a36 0x5d463d834517b9 0x20a43cf882111de 0x5d636c86590cd6))) (q (q (w 0x1cc65a782071615 0x253a399c11302c5 0x73c36d47358dea 0x17260c385c88db7) (w 0x41226fc65309bd 0x113449341058cae 0xd2e0c9834a8e7b 0x572092c5930249)) (q (w 0xfa425447498db2 0x181e27c86068953 0x3242360c44f0d81 0x1bec230474b8db2) (w 0x141e37d850688c3 0xd3a1ddc65b0775 0x10e4309434f8db2 0x1bbe13686ee8c27)))) (q (q (q (w 0x7123a8c6e91021 0xadc25941c58cc6 0x8a60c682288967 0x48a05bc657016d) (w 0x10f439641238cb6 0x1d7e5c48b328e5b 0x7da12bc6e704ad 0x163c2d641f79286)) (q (w 0x49e2c781268b5b 0x2cc056820f0125 0x83e22e8002815b 0x117637f81930281) (w 0x142437f80810a49 0x32342d080048103 0x15a42db80e10c7a 0x304c298854d0006))) (q (q (w 0x19741ec84310db2 0x11bc24580808a4b 0x12f426884db002e 0x11dc4e1408187b2) (w 0x304c04080e10a4a 0x247447786b51206 0x19dc410881f1976 0xf6432e86d90e92)) (q (w 0x83c1e4830d0862 0xccc44b854d0a6a 0x149616485b88103 0x2b9a2c7c333112d) (w 0x11dc2788c8d162a 0x23bc48e83d90662 0x10c432e866f1042 0xcf417c88988663))))))) (q (q (q (q (q (q (w 0x20429880030ad2 0x158410581e285f3 0x179c44c41e38c3e 0x16f4292863d03c6) (w 0xf24001856905f2 0x78e0408531041e 0x82e379868b1299 0x83c04081e31132)) (q (w 0x78e2bd88928103 0x20604082f98006 0x3234198853715cd 0x23bc48e800308ee) (w 0x10c432e866f1042 0x24745878c7a8663 0x1484237801711de 0x12f426d87650302))) (q (q (w 0x19dc6098cbb01c2 0xc341ec80030662 0x20410783c90c02 0x208448e82f90a9a) (w 0x19bc40f89030d6a 0x5e22984310cba 0x147a070c5871189 0x2f0c1af82df06c2)) (q (w 0x179c379899d0c36 0x114c070801708f2 0x1974337881f0d6a 0x10c41ec833307da) (w 0x83c1e480030ad2 0x14e200bc2f90102 0xf242b4847912ea 0x60436c80e08303)))) (q (q (q (w 0x83c0018333002e 0x18ea00bc2f90102 0x164444440818eee 0x5e001801701c3) (w 0x31ea0c0c6d91131 0x1b6410481ed091a 0x1d6c3e583350cee 0x11fc21d89fe83db)) (q (w 0x180c1b689d4841f 0x1a0428989f1040e 0x286a17cc6e7141e 0x194c37d85bb148e) (w 0x199c2748b928663 0xdbc1b8868086c3 0xdb41b5868086df 0x5b42648b3c86d7))) (q (q (w 0xdb632e8435074e 0xdc610082070ab9 0x10c627b81770e9d 0xc62229c4e508a9) (w 0x138c50f431985be 0x15ba22ac52909da 0x18dc3dd447780ca 0xe7c57e44799292)) (q (w 0x45424b846c873f 0xf942498b5e822b 0x1b4c1668020891b 0x252a010c6570a62) (w 0x55a24bc6590dc2 0xff41fc83db07ba 0x3a41f5882289e3 0x307428b43eb8892))))) (q (q (q (q (w 0x148626387308a3f 0x14961d3816d0a39 0x14c4369893b0ac1 0x6ac2ac45378b2a) (w 0xb8456445398bae 0xb5616a84048ac3 0x2ea2b7c63f0d95 0x2ee21182ff00ce)) (q (w 0x79632d843d03c9 0xcd205dc44b0175 0x7fc2ae41c5838a 0xd1434e455d83f2) (w 0x14521a2c4830a26 0x169a009c0130032 0x165401045b78b56 0x16e626082088043))) (q (q (w 0x258a1a8c3510809 0x111c1cf45bd8676 0xe261c48c9a873f 0xd5c1e8837f011d) (w 0x21402d80b10156 0x2c627184ae811f 0xcf21a3c347134d 0x1b3a1abc4a9094e)) (q (w 0x22b21e8c6650d16 0x8a408544a78902 0x2d0c139410b84e6 0x2b820bcc179025a) (w 0x1af41ba893702b2 0x242439944a99156 0x19aa30dc961045e 0x278a30fc65d086e)))) (q (q (q (w 0x17d44b741fb83f6 0xb522fac3e3104a 0x3bc182469d893e 0x1b3e27985bc860b) (w 0x1812369c47f07f1 0x16fc5f747338562 0xa4e14f89090526 0x148a08ac4e50229)) (q (w 0x2c4a0c7c18f0946 0x2494202429f8692 0x32272c46f0d36 0x112c5d782fd0752) (w 0x11dc09881068753 0x1dce24f892e8ecb 0x247c3ed862b0e55 0x31fa395c43b1382))) (q (q (w 0x1b6408f4777846e 0x47c63d477f8e96 0x196c458411f8db2 0x119429447878cba) (w 0x11343b9478d8a4e 0xf9e13683e6889b 0xd1417c8143029d 0x133c5078d170a2e)) (q (w 0x1f7c40f89030cee 0x23bc63d81df1052 0x10ec32c866b1042 0x32a449b42f988fe) (w 0x1e4e32b8abe8ee7 0x8ac57a82731429 0xa1449b422b82f6 0x121c43347a78506)))))) (q (q (q (q (q (w 0x1b8435e47a988fe 0x7e00f800c8f57 0xa1a3d6c4831925 0x1d3a3c0c7130f02) (w 0x138c1e844f789ee 0x1df406084e48e9f 0x13960cd88ed1036 0x1df60cd89431071)) (q (w 0x1df63be846f064d 0x2d605a863508f1 0x2d223cc5110265 0x2d615b85890336) (w 0x1b4a01fc03f0219 0xccc44b83d9085e 0x2be0578132821b 0x168c47688ef03f9))) (q (q (w 0xcf449f82d483fb 0xf663df877285ab 0x7f438783f1091d 0x2dc20fec5810b46) (w 0x96c165442f8be6 0x123c07482ca891f 0x14460768a7c891f 0x28da24dc3e50935)) (q (w 0xa6c0b14045808a 0x97458241638112 0x17cc27c897e8537 0x1c3e615885a8b03) (w 0x12fc239867911e5 0x1ec6579879c8ee7 0x1a7a3adc75b101d 0x24da0b9c26b02e6)))) (q (q (q (w 0x138419e47b587b6 0x1eee33385bc8f73 0x126432a802d080d 0x23ec19e402d8d0e) (w 0x100a343c4530e02 0x87418547018faa 0x1ac41c3897e843b 0x31b2358c66709f2)) (q (w 0x131428947c186a6 0x19d44c14397872e 0x25b23e2c6cb0c42 0x3c438147c981ae) (w 0x1c0e0bd829709fa 0x102227fc4ff0f85 0x149a3e5c63f0c9a 0x2564058445588aa))) (q (q (w 0x25642d940b1867a 0x115619c8455076e 0x1b8423f82f91405 0xbdc28842f98876) (w 0xdac0a789368b67 0xd140ef82850286 0x22ac4ff85170a26 0x23bc23f867718f6)) (q (w 0x29dc41487df1042 0x10ec0ae881f1206 0x50e32c84cf0dc2 0x53e4a2898d0679) (w 0xa6a0aec2f71761 0x2a0c307429b8bd6 0x2b8c08f47d78bb6 0x19dc23f8175041e))))) (q (q (q (q (w 0x132c26086e10cb2 0x114416680b68fb3 0x17bc10686cc816f 0xcf457e8a7c841b) (w 0x13cc2e545ef8a02 0x18e40b9433b8676 0x172e31f8a4682e7 0x1a722e1c6570b85)) (q (w 0x183a34ec44f01b2 0x7a2366c5db1502 0x77434c41e98df6 0x7b41d085b683bb) (w 0xe7418e41ed926e 0x2e420c4699868e 0x1c1c1b883690102 0x32d40e98313062a))) (q (q (w 0x2a040ac86cd0b5a 0x208433b85910bb6 0xdec48187f70d6a 0x2054414879f103e) (w 0x196421b8b41104e 0x1dda05cc05500a6 0x169c3ac87d30f46 0xd1c65a839d0ba6)) (q (w 0x8242d681ed0e0e 0x23b433b85910172 0x207c1bd882111de 0x10dc5a08827102a) (w 0x2e602a80530cb2 0x72c0718785050d 0x1cc418985b70ea6 0xf7c26886c5169e)))) (q (q (q (w 0x207c48186b50172 0x10dc5a08827102a 0x181a05cc0550cb2 0x2b120e5c34b0dee) (w 0x112419d41ed81de 0x16341128514850f 0xda624583e68627 0xdc626e84d50f4d)) (q (w 0x208406582770491 0x151213bc82b0e36 0xc6c32081a7042a 0xac40ca85a10c1e) (w 0x204c1d282e90382 0x89402b8a290626 0x1d342c5830d0c02 0x2054414879f1056))) (q (q (w 0xc6a0d3cc3d104e 0x28a10ac1c113fa 0x65c12440a381aa 0x19645048b0a8627) (w 0x17ac3dd439d8db2 0x13a42938b6704ba 0xf7e32b8700874b 0xea21f3c6271981)) (q (w 0x323a1d4c2fd1752 0x286436a441989fa 0x193421185f304a2 0x94617e86690842) (w 0x122e1f1844314d9 0x2d42268c0d90ecd 0x25ba293c2ff1612 0x18f4293844d18da)))))))) (q (q (q (q (q (q (w 0xef416383e30e7a 0x10a40da43bd888e 0x3407782ff088e 0x6d61de8c6d01a2) (w 0x18f41ab87e90809 0xef41f181b5080e 0x2fc2364357888e 0xd5c19e84e11766)) (q (w 0x101c31e863f03de 0xf8c22383bd036a 0x19b438a8820817f 0xcf40748428836b) (w 0x7be05f849f0926 0x10041928043003d 0x1024167825a803f 0x10a42738129003e))) (q (q (w 0x111c19e825d15fa 0x2fc24f849307c6 0x294410401f83de 0x1b2a021c26d0cda) (w 0x2fe333868b09e6 0x9ac0de81d90e95 0x15cc1a74129832e 0x7be01582c083b3)) (q (w 0x12ca09bc659026d 0x11e409e425b8b12 0x62a0e7c1cf04f2 0x34420c5c943123a) (w 0xd4c2574357832e 0x2c921dec4e90696 0x97e12f842b01da 0x17c22580ef020d)))) (q (q (q (w 0xd361a685b48803 0x183c3c385d10a6d 0x163411283a70cda 0x1f6c4a887e30e9a) (w 0x16e2204c7dd102a 0x66c1a644298d9a 0x1c6c0e38c9d1952 0xd3641088ef1056)) (q (w 0x22081c0d70205 0xc2226c2ad052e 0x7ce0d0854903e6 0x43e087844d0da9) (w 0x1242226c02b1119 0x174c33b8c9d163a 0x22344498897083a 0x2084477882b0e36))) (q (q (w 0x207c48187f70d6a 0xf8c1eb8a4b0cda 0x41c0c986be883b 0x65444c841d01be) (w 0x11bc1f285cd0a92 0x308432b864f03e6 0x15a444a844d07c6 0x19341f1810f05be)) (q (w 0x25c4006803b0c92 0xc941c3838505f6 0xcb42cc8595066e 0xb345d188e908a2) (w 0x7ec613888e821f 0x19b440f87f71206 0x310c36888990dbe 0x3084156817f0542))))) (q (q (q (q (w 0x11441ff810707c6 0x232c37380428543 0x308415088b910de 0x65423783e3112a) (w 0x15240d181cd0bf6 0x12b4255849f06be 0x54416f85990ad2 0x16541f1830b009a)) (q (w 0x11441668325065a 0x43c19e865711d2 0x1363278ba307ca 0x91444b86330d3d) (w 0x218c136889682a3 0x1c6c06081510543 0x19b441088ef1056 0x22f20a8c3e30f0e))) (q (q (w 0x309452586e511d6 0x171c44a845102a2 0xec0a980a90b42 0x1654087833d009a) (w 0x195c19685690b32 0xf943278451059a 0x12e2026cba311d2 0xa940e7410f86a6)) (q (w 0x130436a88b482a3 0x243ba8909097e 0x42461786950412 0x1d9409981bd0c22) (w 0x98c2288189044a 0x327442880a5112a 0x209c3a6871b102a 0x1b9c336882b1042)))) (q (q (q (w 0x9c0ca87870ad2 0x154434a863a8013 0x9ac308860f190a 0x1d340528815037a) (w 0x2f944158821104e 0x22ec42b82250dca 0x1e1c2b480091172 0x234a004c195001e)) (q (w 0x221464b89090daa 0x10d4612836d0812 0x22cc467885d117a 0x7cc2e685490012) (w 0x23a41eb864d0c92 0x43c1ff846f0722 0xed41c0836704ba 0x193c4c2856906fe))) (q (q (w 0xdf40108657059a 0xf941a9833d0766 0x261f1804d1746 0x22f44428c2506d9) (w 0x3e45988cf10ba 0x307436582a30da9 0x3272084c4350a26 0x130c2a48937032a)) (q (w 0x16842d585a90bae 0x5b4308860f0a32 0x424458887b044a 0x20a43ef882b0e36) (w 0x1e1c3368827102a 0x144a084c8950dce 0x215442784350992 0x19b441487df0212)))))) (q (q (q (q (q (w 0x1b52084c7870dce 0x9c0d186cb02a2 0x16842e985491132 0x209c40a86110c1e) (w 0x215c11286e517ca 0x3c08488b91176 0x1e1c004800d127a 0xdfc4c280210ad2)) (q (w 0xecc1c083b506fa 0xd4c087833d06ce 0xb3432b846f07fe 0x193c326864908a2) (w 0x9741c888e907c6 0x265d183e5009a 0x91440286370a71 0x207c38d87f70392))) (q (q (w 0x21ac5f2826d1056 0xec2007c8b91176 0x65c0cc86370a72 0x552010c249048a) (w 0x12841044027843e 0xcfc04e41098d36 0x1dcc1128937109a 0x237c01381090c22)) (q (w 0x99c1358869086a 0xe441eb802104da 0x1fdc35a882b0e36 0x205441487df103e) (w 0x276373866d104e 0x54613684870e29 0x544437809d10e1 0x3c373866d1042)))) (q (q (q (w 0x3ac35c409d8f0e 0x12f4469885d110a 0x325c0b3816f02d6 0x54e21a85e50a26) (w 0x54c0aac4750e51 0x237c010802704ca 0x1fdc3ef88150392 0x20a4413871b0d6a)) (q (w 0x3094337882b103e 0x232c43988bd086a 0x1e1c04e88b3119e 0x15a42cc85950066) (w 0x2dc054800d0182 0xb340048c6d0076 0x9741c883e307ae 0x11345d183e5009a))) (q (q (w 0x11342a7400987c6 0x22ca010c35307aa 0xee457886902a2 0x89401381090c21) (w 0x21c44268397074e 0x1c540a8826710de 0x21cc1d38c74809b 0x10d402688cf10ba)) (q (w 0x205441487df1042 0x22f2026c66d104e 0xec026800f801e 0x8419282fb15e6) (w 0x19b4410803308de 0x97405040218f0e 0x414166848d093e 0x9bc5d1800d00be))))) (q (q (q (q (w 0x13632b84510012 0x218204ec3b514d1 0x145c264888502a2 0x1fa050c16702fa) (w 0xbca024c3250092 0x9ac4378871004e 0x1fe38a815104ce 0x1fc44280eb02bd)) (q (w 0x144c23284670992 0x1241c8810f181a 0xec00784350142 0x1f7c40a809d15e6) (w 0x2544108829104e 0x11443c380210cda 0x17c019846f0182 0x1262ca83008043))) (q (q (w 0xc945798465021d 0x3bc17f815d0846 0x3a03fc05f08a2 0x84446802b184a) (w 0x1e1c01980c111c2 0x17c0248b7f00fe 0x9bc5d1800d009a 0x40c082865708a2)) (q (w 0xcb2007c2cd0012 0x96433740218262 0x59c10e8c28809b 0xec2bd8b7680ff) (w 0x1e1c02684351162 0xbfc447807f0232 0xca423284670932 0x40c02f833d0092)))) (q (q (q (w 0xe442378b7f0182 0xf341e4810506a6 0x9bc2cc80210766 0x240078ba30cae) (w 0x9bc00682cd08a2 0x195c5d184510012 0x3e39287488013 0x104a010c4c70d05)) (q (w 0xbb435a87f713ba 0x2dca01dc4c50baa 0xe413f40498de6 0x275c1038680809b) (w 0x2004570870b15de 0x1a6c2da86a70ffa 0x133c53b407f8cb2 0x2762568b0c812b))) (q (q (w 0x1fa050c16b17a5 0x3c1a2824b03be 0x19dc455820f08fe 0x3b42f7407f887a) (w 0xe8424240b78896 0x40e1d087d081d7 0x416159839b062d 0xf74008870d18ed)) (q (w 0xacc1cd8c17063a 0xbac0ef84f115c2 0x11fc10787d9001e 0x15e432f84c10996) (w 0x1e7c410891d087a 0x3e33b81e51052 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,9003096605238333579460),(4,15369674953),(7,174245675893532108991518515909970610429998),(9,4722897964804910481413),(11,15100207189),(13,126033025614159698469126149),(14,66498889919009148548333701),(15,123709488275657),(16,115457101809203891151839319),(17,990910679572619397),(18,544755279439118145865691381904),(19,111225898279992693128560687),(21,16980287575),(22,76472749431401102286930054),(26,7646760605861269428368573809065991),(27,3099179117818564100100),(29,8376927354313403025639790586028111),(30,115457138711697587953852447),(31,382845003002732565),(33,38690238445168497787174941),(34,609136625549358438073316745351),(35,38690312250166888924774462),(36,1148550411231813822),(38,1842011281465352196),(39,1148550411634647175),(44,61151911484971802054776107259610660942),(46,72846340893919642727358599),(49,7969916788280344584325),(54,54504919585414888494128214616442478662),(55,10469679125),(62,16980386007),(63,34897589212001870839299322718998657087258300686409),(64,69288484026445065948406766295503700018),(65,9445881521099398504638),(67,4259926916280068527171617027253114876511682591),(70,194072393089112),(71,4868332962466785707419261637632135),(72,4503229787093308596941964618891398),(74,115457138711701986201788447),(75,3657463786640978881890868226245323291840028742),(76,27204041017111690512547879),(77,114852675792873177366437948),(78,64382863906313925882445969),(79,1603340847884836900),(80,871548477969045276132095811613),(81,7231862353554427674757),(82,15385161086951720714276),(83,812148210422742320956104704073),(84,990909029500354717),(86,515045321926098099812703469702),(87,41875225674209645930340890209701494924),(88,9408852906269581361356),(90,454911946580893716),(91,1108003719524982943),(92,2596462903820493519832244579418121),(93,8191322753158381486225),(94,5071211541165059928804789669363898),(95,1153061708313092311),(102,3099179116718851145732),(110,116558702747783),(112,1638505),(113,8052963399303364421297108674666500),(114,1148538315798208669),(115,999920074226901139),(117,7139725130918546310598473504432201),(121,8191327264457543114887),(122,107599010140684363212816420),(126,732949363142068958869567340553),(128,8560248631284561641617),(129,111225861386507844580024393),(130,812120101421584154493641629766),(133,544750744934218374433322664072),(134,1531277205459083284),(135,9298167940976811319452),(138,9224385467181551575197),(143,4686036009554082070620),(144,63475768852540693831666218284379643998),(145,576521232355967046),(146,9076883578784258318534),(147,4103783616181420275572248997707460839930929169),(148,114858873907907286784122918),(149,70125667467947571359662214),(155,115457138711704186298687519),(157,67405731857672160349945996),(160,9445818456959444656288),(161,572025878663045151),(163,6937316980619277227876193929560071),(166,58488628255150850743324230984487395359),(167,9335137987018555121821),(168,15385161086952056004628),(170,29319882571365127322697757),(171,27203967239142594794635270),(172,945824880326280696912056664111),(173,1153060606586691772),(174,7969961827575354916999),(177,77077212143019243320066193),(185,114859316634268656649003053),(186,38388006927205648610959430),(188,57430950017113410491261069),(192,17046708349),(197,15384998937023700500500),(199,9445746397715736731805),(206,628946386297930151885490462885),(211,609135715054478002524609126417),(212,539070410129024247484041126153253589925892),(215,68010194893606652984156305),(218,38690238445168497787371540),(219,123709890871453),(221,111225898279995991260733488),(226,67797889734451239559050673114783031372),(228,169327810813972),(229,1148541614534877391),(233,111225898334040836929265712),(234,111234310058345647269781549),(236,4686036006805437210686),(237,4575076290594685100060),(238,111225861386503992262369317),(240,316951037621258197953403347017),(241,1884265),(243,1130522268155822230),(244,139104395952301),(246,1040449725718405255),(247,16980295767),(248,77380144848943670346965168),(251,1032473428561937776668714696710),(253,63477898218318878034939240429684244550),(254,8458081755155904906166144611196996),(257,17047404663),(260,37783101318059662709833774),(261,1148550411634614491),(262,633902378359595188228338614447),(263,38690238463190593213997116),(265,76775645059170552631640265),(266,3657725147760045242221036917575538685895901192),(267,633902378470248625024578281678),(268,9445746393866841956512),(272,1085493418036633764),(275,1148550411634647206),(276,8117364616987958976652),(277,8892321532763476041876),(278,72845455265533977341075592),(281,1085481869137510536),(284,4132331908230315040784),(287,8265145769249046364316),(294,1153060609405583580),(295,5152341173534668555024111376777366),(296,77077544396112542662516937),(298,169333179695149),(299,940937193163679168378643783712),(301,126034243351507530727104548),(302,123709689569481),(303,4990076945549982334363380362035355),(304,38388006918203397829730374),(311,9002984002601856082053),(312,42374213577184149730500987348122329238),(313,12685000861),(315,1697905443735044101),(317,77379554490087315307290784),(323,77078097834468499038855368),(324,65289632116567778966773893),(325,2576175538829833489089161882615852),(326,12818825246),(327,6530863560755663478926),(328,17114325164),(329,633902075796035834801705967775),(332,77077212197062438848536726),(333,574474001996506921287833665669),(335,33853944789817235360546820),(336,16912711741),(339,38690238400132502117711932),(342,1157543861557559432),(350,33853944789819433645621292),(352,16980295892),(357,8523395679932774531204),(362,65894427121817113412665477),(372,4103783616181420275572248997707469636560822289),(375,37480722248663321169739820),(377,17531121683043431871643664),(378,54504960150234700260387877024921362500),(380,4686036001856762322975),(386,1040450275608510599),(387,77077913371533560258347208),(391,4612240023311276949550),(392,103367843513966311968006217),(393,169328817578004),(396,99139259480963673385107464),(401,140202699579596),(403,15385161086952324956220),(408,9335137994714465665188),(409,16979255381),(410,224306412503116),(412,77380144799408472895103136),(413,77078097834465200302645448),(416,626471413245770012429454573768),(417,30528771542542451174948884),(418,7708187197865530131992532612743245),(419,14020102025499227299909),(421,140202833797328),(422,113954688304893939566747707),(423,572025879535616062),(424,8117540287063730528404),(427,1333125420065071112),(432,9408852906269715611783),(433,12544222866021097381908),(436,38690238382109306441146388),(437,1720444885033164879),(439,1720444885033148487),(440,4685900878472496381983),(441,1148557008570081487),(443,9408979025751919280343),(444,4605623891780322155403737747064302053372846150),(445,1022577162761933725064736923721),(452,126457260597391),(454,1148557009375502524),(455,99136086609457797950652433),(462,4686036005155767042136),(463,557140121105158536195325821085),(465,28715308972093318854197292),(466,77380661308242536896733344),(468,8523368657784785150148),(469,218258762539014),(471,1022577162761933733861903810598),(476,12544200349672429223955),(477,25233776728),(478,1148541614534877389),(479,72846340893921841952358536),(485,11363464590673439784966),(487,871548476862227118710610698257),(488,9445881510652762874046),(492,63140926257734657605039014427463614510),(495,69219120722233432773116110),(496,206716776677449),(499,13208422760010325221414),(501,140202833797267),(512,968384431541878919),(514,990910679573102740),(517,871548476862218111511826128927),(518,7708157487304587242328589981032521),(520,59489565169092874325779411905010057288),(522,14020102025498287939675),(523,38690238400125904175669268),(524,1148536666665304223),(525,123709353918621),(529,999917878962077846),(532,2341928568429006881104577144175172009182079107914510483514),(535,9445881510652964102334),(536,9408825870374541697174),(553,77379554476576516424859807),(554,77380661380305078804193440),(555,108202919607636519910301769),(556,9445818456958974992544),(557,123709488152735),(558,132506252460233),(559,140204712976573),(560,1139543212245459132),(561,114852675792889670980509756),(564,17979777219661566168400429772140512419037894644128220097085472),(571,7969898751339095310469),(580,972894630654484501),(581,1148536116775346377),(583,1040453574210543748),(586,63145266700818386177054173048037105734),(587,13872523557763373768777),(589,9002997515050206601364),(594,7139725127291178533424579870384201),(595,9298113844446847803421),(596,34894779011852227190011070858672609295656741716012),(600,139103053660317),(601,1032473428561973812063675949092),(603,1135030266232471708),(605,871548477895258297637496496160),(616,1031445275444158597),(617,633901773564598946642567602352),(620,139104396026033),(623,9335097462319832735945),(626,8458299659199740675035967435612221),(631,7637744766371566289032),(632,841827035254919529229482885126),(635,77077101530108795473338518),(639,77076658808251026444042385),(640,9076784491345179041942),(641,16979599447),(643,1139544862318362798),(646,66801010639403517983424648),(647,8523409190731657134287),(648,972895730905170079),(650,4722897964803501096968),(655,7140037118708706059433119064981536),(656,945824880326294207709865238575),(658,871548477452536442068228366353),(663,9076811514592278274198),(668,108203214796074646000910383),(675,4949482416688578074037550645952645),(677,14093884498193834369086),(682,121510666313934),(683,8449622214436684669076),(686,108203214755541697383768111),(687,5192893613644031862409247353045152),(688,812120101421584155593287475208),(689,76473561074627897156288645),(690,99136086609457797950652423),(693,1603350194404778085),(694,56631627546692),(695,9445881518900643741918),(698,529877026277730093969078681632),(704,77380661434359820211380431),(705,633902075796053850299794325710),(711,8322211925),(722,34156176249234388490338350),(726,8032745365605287737384534232604730),(729,972895730905194655),(731,111225898334040834915770413),(734,77380661402831324217852123),(736,1148557009375371469),(737,72846304058987637320040653),(740,990895282651799685),(741,1130533264211607716),(743,633901471333153050184327233708),(753,9039863975001919627396),(754,38689463587335212473384992),(756,1108007568553976006),(757,1040455223679312073),(760,1071983720276877513),(762,9335065929974877429894),(763,69823768099481484590203084),(764,1144037465621373086),(766,1148557009375387855),(767,9482347116149087568012),(770,195719982784580),(771,9445881502405955821775),(773,871548477452536443168008413201),(774,9445818437715709108369),(777,12544222866021097775177),(781,67101913856677374468432014),(783,1693423835615518793),(797,15385134061506068627506),(808,9445872513900345131069),(832,1720444885033402462),(833,14093884498193834369118),(835,77380144799408472894734495),(836,4259888804654973391968740600836625308230164548),(840,37480832969660160073408558),(841,3689691127350883926025),(844,517283698664111597168760549549325234544648),(846,123709353992325),(849,1603338098971418697),(851,871548477969045276132096204873),(852,1148550411030552748),(856,77380661434343326463181007),(858,3383639),(864,1013427024684040328),(865,1148553161084747948),(870,63478101042414914699239955437879689263),(871,77380661402831324217827543),(872,1153061708313116862),(873,102763306790159455309414420),(877,95117487751301),(878,1711437685778554909),(881,572025879132880958),(885,115457138711704185628008527),(886,116561655931021),(887,576529477686435869),(892,8523395679932775022742),(897,1148536113151058067),(898,216055242866692),(899,218254266122244),(900,13909259411126936174612),(903,8855337954478413062225),(904,1032474637598514425730978979908),(905,216057927548972),(907,38689611192817947612192841),(908,1022569908321500267456127115302),(909,3547445),(910,15237560108916392214578),(911,1148550411634589886),(912,9408947495606255083677),(913,316948317206050606419362217992),(915,1878071421746978845),(917,38689205319403529608355869),(918,77380587039317851286159433),(919,479138842808155304447481791639051177394208),(920,945824880326294207709663911983),(921,195726291034213),(922,140203907473567),(923,911162558709727164255414124589),(927,3318049),(928,3350817),(929,77380661434362020106969276),(930,3252519),(931,38085258954455229361668140),(932,206716709871704),(933,1711437685778645052),(934,3547433),(935,9445881510652964200638),(936,4169401061505166286880),(937,217707194990636),(938,15385134030717192724506),(939,222105241501740),(940,224854020571180),(941,30226466282644251840389124),(942,216060075294796),(943,4990042280206309504225031604060308),(944,4132331908230449299472),(945,900805693085909013),(946,65289410570969868783485074),(948,14020656003438169006172),(949,576529479364288572),(950,8855464086055177527368),(951,3800290512154428325892),(952,222657145061452),(954,126035018123768025208995866),(956,1867881),(957,4575067281746162974748),(958,1032507282617155844120333033532),(959,4686036009554082070588),(960,283758665448914974),(961,117112150016204),(964,77380587593325485431103688),(965,3187055),(966,9445746396066469249184),(967,3219781),(968,3252549),(969,8449599695888791928980),(970,3318085),(973,3252551),(974,1148557009576845532),(975,3514697),(976,218259904036963),(978,217709342736460),(980,954848891298914397),(981,115457101795695841518559294),(982,314474553005990655443782287404),(983,33853465129440271045066768),(984,9408979022453518541006),(985,3318097),(986,25692736177649662017519660),(987,15384980920974782529556),(988,1013432526134952140),(990,89471357805428337021075461),(991,14020102025499227594797),(992,959381633353982085),(993,67103020796430335752716433),(994,4237490079238677873044102940245917039458230364),(995,4722830405314149949462),(996,972894631259349149),(997,1130522268021588116),(998,169328817692692),(999,66498779238544706425299091),(1002,1031444175731146949),(1003,63478101042414914551643479901593010223),(1004,172884213855158276113791455746304131014726),(1007,3514721),(1008,105016045330589),(1010,1878058225996693564),(1011,1085494518890438791),(1013,15302459497),(1014,1148538315999994054),(1019,3383655),(1020,1878109353488982076),(1026,11363464590674446417926),(1034,3481969),(1037,1032480683002407281767987511332),(1038,1148557009711145149),(1046,633901773896676373164203933900),(1047,32946549349750620708782124),(1049,1540282755446382614),(1051,348491185633614272747359012979740235178194),(1053,9002984003701568995476),(1057,3136320334185749331972),(1058,73752518749803148616515732),(1059,812122821762973238486863740936),(1060,169331569164338),(1108,123159665344601),(1126,17047535735),(1130,116561655111769),(1131,103366958043230825345597513),(1133,15034138713),(1134,846786653761943454492775800902),(1136,16108011625),(1140,13490077833),(1142,3416421),(1143,3416445),(1144,309516445471746786130487664669),(1146,1153061708313116883),(1147,1139531116745236676),(1148,12617996333166656643094),(1150,9445881522748330311893),(1152,1148536666665402527),(1153,3383679),(1154,10671546500),(1156,12819202207),(1157,108203214782563847118823494),(1159,572025879535484990),(1162,126039962567322492757409893),(1163,38690238463179045187387421),(1165,107598235323379625314820132),(1166,3416405),(1168,1040449725517078678),(1170,1603389776487841893),(1174,14563311688),(1177,9445818456959310438560),(1178,9445872508951536042172),(1179,3320765255823988736044),(1183,121510330744989),(1184,8560262140434176327816),(1186,139104395829405),(1199,7261949422343466637973225424478281),(1202,14429642884),(1203,12618009847264073793558),(1205,14093884498193632993367),(1207,117107988676740),(1208,14295408774),(1210,140203907670193),(1211,10537312390),(1212,562189010621740356531403943064112462348310),(1214,1148541614803296464),(1215,9445881522749001547998),(1220,940942028977764200924332826669),(1222,1139531116677685405),(1224,1333122671084699686),(1226,12544222867670566584349),(1227,1603336999258366020),(1228,1153025970023956541),(1229,131956697178221),(1234,125357748035653),(1236,99136086609457797950652424),(1241,1032480683002357733374919475260),(1243,900799097895395409),(1252,85768417288277),(1258,33854018585804027250196524),(1259,115457138711701986202050622),(1260,8276134280848591260134736355082285),(1261,1148550411634450633),(1265,115457138711704186299146334),(1267,1108017464158240873),(1268,66497856833787026402869393),(1269,13171551798108588179516),(1272,38387490413869084560539692),(1277,77380144799408473028952221),(1279,38690238463190592878477372),(1280,38690238382111505666170940),(1287,4686036001856561020990),(1291,15436677225),(1297,13422501975),(1305,886400735498763035596462563366),(1306,108203214782563847118823462),(1308,1148553161084879025),(1309,871548476862213607912533917727),(1314,16107765865),(1318,10804756496),(1319,37480722248671019093557292),(1320,12544200351321898524692),(1322,12544222869320035377220),(1330,140204712845471),(1334,9408812373322977894601),(1337,9408924948467973095583),(1339,115457138711701986000461855),(1343,14020102025497213894715),(1344,115457138711704186634248239),(1347,37480832969667857997201452),(1349,1040453574143418569),(1352,9076798001594171465878),(1354,9408979020803647135934),(1355,14020102025497213804589),(1362,9298163434072474353694),(1367,17247993968),(1368,13134550210374026240036),(1374,9408924972110828986569),(1376,122609975935006),(1378,1040449725718405270),(1383,11879186448),(1385,945824880326280696910983061566),(1386,115457138711701987074228283),(1387,5111771402567281864138860839272596),(1392,33853944789827131569438764),(1395,12544200351321898524740),(1398,77380587633871627650302125),(1399,1824027674583752780),(1400,1783495277937418316),(1401,139103053717710),(1403,9076798001593969721415),(1404,138544975421525),(1405,8458074323888559693652228924153924),(1406,981902929958609095),(1408,574473094970082794893887996036),(1411,574473094970082798742581878982),(1413,115457138711705835902189662),(1414,66498484090639526938181777),(1422,14020102025499227422765),(1423,2843679887551635511800394157144571064988696614),(1425,1076486768202145926),(1426,981886983952621719),(1432,9445872513900143747292),(1436,37782769222625340103589917),(1442,108203214796074095909396553),(1443,115457138711699237825658942),(1444,30225949719762040749342724),(1447,115457138711705834291388478),(1448,9076770979996407218326),(1450,103366958029716727928528918),(1456,102762421346446116274118676),(1461,871548477452536443167739994129),(1462,9445881521099398504670),(1463,140202162692255),(1476,9076770979996205965462),(1477,9002984002601856114836),(1478,9408879927867479834831),(1480,77380661308242536426627217),(1481,9076798002144061571207),(1482,1139528917520589001),(1483,139102651064477),(1486,534854175943384601704778498180),(1493,1153045214564909264),(1495,127008023060627),(1506,1148550411634647238),(1509,1139543212715376797),(1510,224855832305670),(1511,871548476862227118710610714641),(1515,107598235323386772274618404),(1516,933445479859576859776057573412),(1519,1153061705090981983),(1520,15436906601),(1522,206716575596657),(1529,4462664967283387205360403575185556),(1530,1837521980522930254),(1532,5192923328738667914020240177209492),(1538,34439353320007497334100019086650666873569285840966),(1541,1085491219550249117),(1547,1032480683002470323365603852365),(1551,2080887),(1552,1753207),(1556,711654512695975969),(1558,9408852905719624155286),(1563,38386900045993434027507756),(1564,123709689569425),(1572,9371954918371362455710),(1578,12618144956902162448454),(1584,12618144951404268740681),(1590,120960574890117),(1591,74357719596934552016502918),(1597,1711437685778645084),(1602,463898802118778884),(1603,179771359150084),(1614,169333179768868),(1617,10920940900635138973704),(1618,9335178535360133824669),(1620,1711438235534458939),(1624,111225898279995991730552877),(1626,933445479859639915119247163469),(1630,66498188942734347585355909),(1635,108203214755541699262930991),(1636,871548477452536443168008896585),(1638,65289927296000907107434631),(1642,111225898279992692591681584),(1667,111225898279994892218916935),(1669,169328079380500),(1676,16980090908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2505768 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42626a84dd0669 0x1c4c31787990821 0x46632f8ad50d7a 0x197c54081f907cd) (w 0xc841b28afc8263 0x196433b89fe82a7 0x1bb41ac80ae82bf 0x32c64340af896e)) (q (w 0x211c17a83dd0072 0xacc309810507fa 0x13c201cc3a10872 0x1f7c23441058756) (w 0x174c40f88290fee 0x18bc344416f8cbe 0x73e29f853d150e 0x23a0f2c5c70679))) (q (q (w 0x3ec215408f82fa 0x21408d41f38842 0x69a08dc1390156 0x1b2093c1270c7a) (w 0x81e3d287af0f22 0xdac2ee84d706f1 0x283a10ec9030d6a 0x118a12cc4cf087e)) (q (w 0x44026427f8cf2 0x105a008c31d062e 0x2be4445404d88fe 0x1ea42538872854b) (w 0xbee4e4888a859b 0xc0644b8c7b1131 0x2232057c0af0279 0xc86445830b802e)))) (q (q (q (w 0x9b43504359911e 0x16243be436588de 0xde60c5882086db 0x18842b485d1008d) (w 0x5f43e140478c4a 0x1b945ec8be4872f 0xf442de43a78b46 0xc921d8c6670d52)) (q (w 0x321aac35b06aa 0x196c44943b5975e 0x218c0b58ac0879b 0xf764db870e87a3) (w 0xf9631583f91115 0xffe44d848110c9 0x283a204cb230da9 0x2142208c435098e))) (q (q (w 0x104e44788770a4a 0x21f4435816910ad 0x163400141699852 0x10762b98002882f) (w 0x1b6c05983830125 0x1840c881cd045e 0x73641b86aa8127 0x8be44880091111)) (q (w 0xe0e13684870d49 0x1882215c5c1112d 0xdf431144358b7e 0x2f142f3830712ea) (w 0x2b52183c5930dea 0xb457e424b8496 0xb617f83e3172a 0x13bc05984670aa9))))) (q (q (q (q (w 0xaa4155813d0266 0x8c40fa40b380e2 0x1bd414882ae8267 0x72e22481ca83eb) (w 0x1452155c37513a9 0x5401b40fd81fa 0xde3428742802b 0x24220f7c1ef1119)) (q (w 0xa3c0b280ab00ee 0x1724006805b010a 0x3b4073818704fa 0x2ae2e586b280b7) (w 0x25dc08980ff0235 0x8a409d8139019e 0x13ec19e807904fa 0x7bc02d898d030e))) (q (q (w 0x33e22585b280b7 0xb52073c6670d9d 0xcdc2e140db81b6 0x46e33285808227) (w 0xcea09dc44b02b9 0x6140d7415d8cce 0x6be27c8250830b 0x28a114c45104dd)) (q (w 0x111c1d240a380c2 0x9be22483bc84a3 0x1d42130c2610b1d 0x1b943b5428f887e) (w 0xcee329834085ab 0x1cc21a0c68506ed 0x10cc2b043758cc2 0xe96330852086ef)))) (q (q (q (w 0x1eaa1dec5770a71 0x113c2fa44338cb2 0xa1e3338286889b 0x57a1d4c44b0751) (w 0x1b7c09b415f8db2 0x9e2bb8026826f 0x1c5a049c0070125 0x1b9c10744518b0a)) (q (w 0x47e32c811e841f 0x186a231c0710a19 0x1f840bc446582f6 0x119e32c877e82f3) (w 0x3aa01dc6630075 0x7fc09840eb8872 0xec614883b08263 0x1c8a12bc43b04ad))) (q (q (w 0x60c08544398cba 0x60e32f81fa8217 0x54a0fdc16b0e55 0xbb410e4153863e) (w 0xbb62bf83a6843b 0x2e20e6c6550399 0x13943be40b98dca 0x11e32c8046863f)) (q (w 0x49a174c60105d1 0x1b9c03f41278c02 0x9ac1ab874a80ff 0x177c663843286af) (w 0xe9e32c89030fee 0x2d820d8c2110361 0x247425989b30482 0x132108c2b708fe)))))) (q (q (q (q (q (w 0x262411c404d8dce 0x51a11cc1c3037e 0x7de12181f70c72 0x2db42f3864b18dd) (w 0x10ce36689368487 0x15b41f783f30e11 0x18ac0cd85710ce2 0x19341c4825e87df)) (q (w 0x5940b0863f0c96 0x199c27e84f704e2 0x22220bbc17701da 0x97e446889316aa) (w 0xb6c38e85350f41 0x1d4c1ae802907ae 0x98c133813d17e6 0x6c02886c085b7))) (q (q (w 0x8f411d806b01be 0x98c16d813d11f2 0x35c25186b5089e 0x10e200dc41b0562) (w 0x6c3a586030172 0x64c00b841b0562 0x207c21b839d03c2 0x187c41088ef0f7e)) (q (w 0x226433b8889148a 0x225437e88970dee 0x82200dc6d70dfe 0xa843a586a108f6) (w 0x1d4c071801b10c6 0x176447786b50f7e 0x208440f82850506 0x136c30f8a0f073a)))) (q (q (q (w 0x21dc52284370cee 0x225c44c8359112a 0x1424610888d1112 0x1bdc37e86ff0dae) (w 0x1ae3df87528037 0x38c00080550f79 0x19f403540df8e8a 0xdd426d80df0b5a)) (q (w 0x136c53b81ef112e 0x240c1bd881510ee 0x209c3a688ef0d6a 0x19ac4158821103e) (w 0x1b7c32c84370b16 0x226a035c889081e 0xe740f088a50056 0x10742b985d30dbe))) (q (q (w 0x1ac43b84db1446 0x1ae2e981d88057 0x4aa071c5a3063d 0x14c41098381008a) (w 0xbf433485f10b2a 0x4ae1d98324808b 0x2f9209ec0e31041 0x161c37280e31042)) (q (w 0x786326827083b3 0x84e25682d30809 0x20ea11dcb950679 0x8c2f1427185ae) (w 0x17e46248407080a 0x108c1c481648047 0x6760ce81a285af 0xb6e1648599077d))))) (q (q (q (q (w 0x2642022cbaf0089 0x8144c8435d8b0e 0x24a0e9c21f03a6 0x99c3e6407380e6) (w 0x2c2c66383a28127 0x14b44f886bd1216 0x14ea1bdc6770cbe 0x16c44f585b1033e)) (q (w 0x46c3d8419f84d6 0x7c61be81f08747 0xeea1bec6671039 0xdf41c6437986f2) (w 0x18b4315834286fb 0x32424087090ce2 0xd0e21d819b0b0e 0x218a1c6c94510c5))) (q (q (w 0x25141dfc88b0686 0x12641df43f38b82 0x13cc35481e9093a 0x17f444883f3067a) (w 0x223c281888d06fa 0xefe44786e7112e 0x1e642ad832f05e1 0x1c1431a876f1692)) (q (w 0x6644ca83fd0772 0x207c384891d0fee 0xeec13482651042 0x196c21d80c906f2) (w 0x181c31142698af6 0x118419d42f18bda 0xcee2dd84d3126a 0xde60cd891b0e59)))) (q (q (q (w 0x223c37083bf1131 0x13642c9833a8777 0x1ba41dd88948677 0x79447e43bb911e) (w 0xdcc1a08af309e6 0xd6c13a80bc83cb 0x1a1441688fd0d5e 0x19541d140bd8caa)) (q (w 0x140c03e888c84eb 0x18f42b743a38776 0x39c137833c877f 0xec414b807287e7) (w 0x123c19e83d30e9e 0x72c224834b04de 0x72c1f9429789d2 0xec61d188968697))) (q (q (w 0xec61d886e51129 0x72e0e582870679 0xa1e1dd826f0776 0xa1c1e9c3210775) (w 0xfce345833c850f 0x17b431184350b39 0xce4058441b876e 0x124058c44f0326)) (q (w 0xeec14383b10dae 0x8c420d80b08093 0xeec36b80490522 0xd62024c2870762) (w 0x124284871f09d2 0x30b2143c3bb0762 0x199412185670096 0x2db432585e711ea))))))) (q (q (q (q (q (q (w 0x1714310404b89d2 0xcf420dc3c30487 0x8c41e9804b0606 0x1b5c1438291052a) (w 0x1242f383bb0416 0xf0c4be404b8762 0x82c217833d093e 0xa562278baa850f)) (q (w 0xcf41db83c389da 0xeec024804b0416 0x8c420d83b10dae 0x179c02582870522) (w 0xec41dd86d70092 0xa5419c855e8093 0x225a025c44f0326 0x1240c0c3a30302))) (q (q (w 0xa1e0c989fa8093 0x12436b82510641 0x13b405842958776 0x225c37288950282) (w 0x1241dd86d70746 0xd7c19e4049852a 0x111c10c878d0a52 0x64c02481808163)) (q (w 0x190c57b40498776 0x222c001888c8283 0x3141fa80108303 0x21dc258805a8023) (w 0x2ba10cc86310a2 0x26cc1fe82630182 0x11fc48e82b10dda 0xa561c9840a815f)))) (q (q (q (w 0xc8602480c906d1 0x223a19cc6f70695 0x13fc19e434b8876 0x85a0bec17d0862) (w 0x145c3788a6d097a 0x26540b5889707ae 0x223c17d88770642 0x24741a5804910c6)) (q (w 0xd7e41487df1042 0x194c07380370679 0x6021b4c6f106e6 0x1144448437391c2) (w 0x222423f80491336 0x13cc25884b48727 0x194c1a0879d006e 0xde378811b08be))) (q (q (w 0x22420fec2b703f9 0x346444483690d46 0x15921d1c4bd03f6 0xde444842eb85d6) (w 0x23b437888890682 0x163402486731042 0x208447683a30cb6 0xe8e024858d0ce6)) (q (w 0xbdc1c0844b160d 0x85c4bf859b066e 0x85e37886670682 0x19c1e0859b0659) (w 0x3464428836902b6 0x39c19e844b0de2 0x13e40fd8b6b0de2 0x1f7c1d18217097a))))) (q (q (q (q (w 0x1242c686731052 0x22344498a6510ee 0x1e920adc8950666 0xbac14a84c3020a) (w 0x225c23f80eb081a 0x20a43ef879f11de 0x16343398821123a 0x85e0ad88890092)) (q (w 0x39c19e83c10159 0x2cc168828900e2 0x3a407780f7001a 0x63403380bb1122) (w 0x225c1af84130ad6 0x2084476815b054a 0x163433988290fbe 0x85c225813f0092))) (q (q (w 0x2b41648ccc81cf 0x19c03c83c11122 0xd7c4288a4d0ad6 0x2084476858d112e) (w 0x2dac19e81fb0896 0x39c25e84f909e6 0x19cc41487df02b6 0x85c09f80490b1a)) (q (w 0x1bbc0bb886280f3 0x1adc146889710ee 0x39e03c804902b6 0x5fc07681e11201) (w 0x1adc146866710ee 0x39c35b8ac10896 0x1e6449837300f2 0x2252073c0c50771)))) (q (q (q (w 0xce403cc88f00f2 0xd2a03cc0790616 0xd2c18580790672 0x24545fc407980f2) (w 0xd0c43181890962 0xdc37888910236 0x19cc410807908be 0x223c024834b0b1a)) (q (w 0xc3c1338754806f 0x1040e0821f0412 0x41402c80531352 0x5143b887a5101a) (w 0x1d3414a814d0986 0x209c40a879f1056 0x2084477891d081a 0x19cc41487df01d6))) (q (q (w 0x1242c683a10bca 0x340d080a281ef 0x594044808503a2 0x21dc38180ed0532) (w 0x69c42880f7051a 0x1adc4448393015e 0x163433988210a9a 0x199444782a50312)) (q (w 0x225c377886300f2 0x2161a58049006e 0x106419e80630825 0x112c3f681af091e) (w 0x87c0e1406385fa 0x1e94082893700a6 0x1d1a051c2950986 0x6ec66a81bd040a)))))) (q (q (q (q (q (w 0x87c11282f281ef 0x99c12080a301ee 0xf942db85e50d42 0xe8420680eb0c4e) (w 0x1adc0318889010a 0x2474415874d0a9a 0x20a43ef882111de 0x16343398827102a)) (q (w 0xd2c02488970dde 0x1e401b888f054a 0xb2457d889080c7 0x22241c883a90562) (w 0x13cc0758513067a 0xa9403184bd09f2 0x1e44478037112e 0x19cc41487df1042))) (q (q (w 0xde024834b0b1a 0xc6a031c1871619 0x2161ca805305ca 0x28e133867b041d) (w 0xa5a01bc0371129 0x3de37b819304a2 0x105c446803700f2 0xde43148bd6806f)) (q (w 0xdc44a40798336 0x193434585f6806f 0x46e32d81b4820b 0xf6201bc0371115) (w 0x5160e985a31a0e 0x66406580130f6d 0x4e024866f1042 0x13cc0fd838d0679)))) (q (q (q (w 0x12454a85fd097a 0x225c2c78037111a 0x1da4157415b911e 0x2b820bbc9750106) (w 0xd240cb829f052a 0x26cc13f86a5014a 0x2084477847f04ee 0x218a0c3c8290fbe)) (q (w 0x1adc43b8ac10e42 0x5c428e418d8cce 0xff20d0c31500ae 0x13623f804d053e) (w 0x2a5435b815b1581 0x156a0adc037112e 0x18c431a83470d26 0x2c7c12083f907fa))) (q (q (w 0x1dbc1ae81bd0382 0x11fc07380130146 0x23bc48e882b0e9a 0x19ac40f87f71042) (w 0x1c7c44980490cb6 0x199c1a5888f006e 0xc5402641a782b6 0x7040c3824107fa)) (q (w 0x28c3b7835d037a 0x20ac3a6865b0026 0x19cc410891d01ce 0x2b04026c47f0092) (w 0x20a43ef85131126 0x12425e847f0ce6 0x5dc01b86010d6e 0x23bc3ef851702ce))))) (q (q (q (q (w 0x12433988211052 0x11fc01b86f5097a 0xd2c0ad81a7111e 0x218c25881e882ef) (w 0xdf444883430d52 0x218a0d3c0370bfa 0xcf4146894503f6 0x1240d384bd09e6)) (q (w 0xdc44b85fd0d6e 0x5dc0d7c88f034f 0x16fc03b8132836b 0x5b4448819510a2) (w 0x1dbc28e835d037a 0x224c00980a3009a 0x20ac3a68601079a 0x247407388290fbe))) (q (q (w 0x9e423f86731042 0x4e02486ef10c6 0xc5c10a805302ad 0xb7c44484cd0986) (w 0xe440f98abd0a26 0x2db43e288f50c96 0xa3411880130bce 0x1f7c07386f50d52)) (q (w 0x1d3448e88ef0f3e 0x19cc41588211052 0x199c01b86b70092 0x28e4121401388fe) (w 0x12428983910522 0x1b1c25e8667006e 0x13cc27c833d0d92 0x12423f8013011a)))) (q (q (q (w 0x5dc1a581b5111e 0x89c02781b08027 0xc009888c809b 0x22340d3815a8027) (w 0x9ac052404f8006 0x20840cb804f08fe 0x223c1a580490ce6 0x9440e540138026)) (q (w 0xdc379826f0326 0x11241378104809f 0x13c37984e916da 0xc027c88d006e) (w 0xe141f940138026 0x1c7c4ed8bc50106 0x14e44488910dea 0x14e029804d1121))) (q (q (w 0x161c2c8803703c6 0x6244cc40138026 0x218c0c686f5030e 0x86c01b86010092) (w 0x99c53f40838026 0x90434981be811b 0x18d43698c1707ee 0x196c2ac83e70aba)) (q (w 0x207c3fb882b0e9a 0x19cc410891d01ce 0x7fc0fc847f0092 0x28ec1cc877081cf) (w 0x1d840b682570a3a 0x6340c380e70eae 0xc8401b86011126 0x2a5c48e88290fbe)))))))) (q (q (q (q (q (q (q (w 0x2084477808d0026 0x39e024847f0ce6 0x18ea082c1af02b5 0xf34449852d07de) (w 0x2943848695047a 0x19cc0cd88211036 0x223c23f804901ce 0xc446834b020a)) (q (w 0x41444640a583c6 0x14d404140e78006 0xc84339804d0696 0xd2c073888d0092) (w 0x13601b80a50006 0x1bd430e85971111 0x8440cd881b0b42 0x12433988211122))) (q (q (w 0x11fc05285e70436 0xdc009834b01ce 0xda009c88f009a 0x161c2c880a500a6) (w 0x5c02740138026 0x66c0fb40138026 0x4e009888a802f 0x199c2f48b930811)) (q (w 0x108201bc44507c6 0x199c5ca8323005a 0x1ac2016c44307c6 0xf8c44b84450de2) (w 0x123c5c68562809b 0x13e32a83e3088a 0x123a029c6f104e9 0x2b846544083888a)))) (q (q (q (w 0x13418440a5838e 0x199c2228b930bd2 0x17fa026c01307c6 0x2b5c59280290312) (w 0x1b4431f868d0f96 0x3406c8b6f006e 0xe1c0ae842501d2 0xf8c2228b930612)) (q (w 0xe3a014c6670bd2 0x22544448851087e 0xb7c01482910db6 0x1e7c21280e9001a) (w 0x6cc4f3866d1052 0x1241f184451726 0x4c2f48389079a 0x223c026868f0cce))) (q (q (w 0x225c4cd86088053 0x1cc14886d50ba2 0x22541c8835307aa 0x1942cd863f065a) (w 0x246368229059e 0x2054014848b005a 0x344f3866d104e 0x10945c980e90366)) (q (w 0x199c0248b6f088a 0xa61e6801307c6 0xf82016c65704e1 0x2224448843f027a) (w 0xde5228049112a 0x364016804f112e 0xa45458445091e 0xbc2014c88f0026))))) (q (q (q (q (w 0x2112026c3090b3a 0x179c5c683bf017e 0x1bd43618231009a 0x3a400680d9005a) (w 0x11142f484251726 0xa400983e30cce 0x224c4858890809b 0x1bd411483bf0ba2)) (q (w 0x207c3fb80e9001a 0xf345f082df0cda 0x245488b930842 0x12402684431516) (w 0x4c01483e30cce 0xd8422688968053 0x4c014844107c6 0xa84379818e809b))) (q (q (w 0x2244071836d112a 0xfac00680d9005a 0x1a3c22083e306c2 0xcf410580f6809f) (w 0x19b434e83cd0a1e 0x13c1f58821001a 0x11041f183610092 0x164402680130052)) (q (w 0x4c014801f1112 0x1360f281cc8053 0x18a027c4450025 0x1bc4026406381ae) (w 0xf8c34285c10956 0x4c0278897009b 0xa427c84f3067a 0x79429980bc809f)))) (q (q (q (w 0x170425586f100a6 0x1e4a029c3e30cce 0x13a444740bd8faa 0x14c46740bf8052) (w 0xcf425e8013051e 0x14e01484f909e6 0x101413187f91189 0x24fc06b8063017a)) (q (w 0x2f3c0b5885d10e6 0x1adc222804d154a 0x13e4279833d097a 0x2084014801300a6) (w 0x164433988290fbe 0x230a029c43f0092 0x2f420282630ff2 0x21c422280d700c6))) (q (q (w 0x145c59c83dd08de 0x12f4009828f0a36 0xa427c84f3067a 0x20a43ef8821061a) (w 0x10fc02485910ce6 0x2f401b406380a6 0x13cc27c893f01ae 0x1114029830d0052)) (q (w 0x11bc1ef40378026 0xe84071851310da 0x332444140e790e2 0x39a074c16b090e) (w 0x4c1f18445006e 0x3a441084f309f2 0x20a43ef805300c6 0x13f421f85910ce6)))))) (q (q (q (q (q (w 0xde0248029097a 0x13e4279842b0679 0x14e01b80130052 0xd6c31f820d04e5) (w 0x6242028b8b17e6 0x218c031c6f501ae 0x4c1f18667088a 0xc3427c84f3067a)) (q (w 0x11bc28d83911672 0x19cc41487df0a2e 0x12f4024843f0b22 0x14e02980370052) (w 0x12b406b835100c5 0x1adc22283d100c7 0xcf400983e30cce 0xc3401484f909e6))) (q (q (w 0x13a44478053006e 0x121c08d40378052 0x109c17f88651142 0x364006830501de) (w 0x199c02480c101a2 0x10b401b801307c6 0x227c3b682a680a7 0x2f420282b1058e)) (q (w 0x13cc19e80130092 0x2f601b802909f2 0x245a068c0371111 0x1faa073c62d0c4e) (w 0x32074ca170226 0xc145d783a90f82 0x3de163844507c6 0x1f7c080860b10b1)))) (q (q (q (w 0x19b405e8829021e 0x121c59c865b00a6 0x12416a886d1182 0x1f2416384e9097a) (w 0xcf407b859b088a 0x2401484f909e6 0x196c0ec40bd8026 0x2f4136886d10de)) (q (w 0x34400487c901ee 0xcf4222804d112a 0x4c01484f909e6 0x66c0738042817b) (w 0x14c5c58657113e 0x219413684871672 0xf8c333804900c6 0x13e4279833d097a))) (q (q (w 0x4c22280370052 0x1df44484037817a 0x1241e6866d1042 0x243e489db0542) (w 0x13402780bd006e 0x13e4279833d088a 0x2f8201bc0130052 0x2254074800913b6)) (q (w 0xcf400980370b1a 0xde01484f909e6 0x2b4083807512dd 0xf0419282ff083e) (w 0xb1c3e48c2900ce 0x13f4009844501a2 0xa427c84f3067a 0xa605f803702ce))))) (q (q (q (q (w 0xde63d8b1d15c1 0xda021c0291131 0x23bc02486770422 0x130426584971042) (w 0x225c02d8850806f 0x207c48187d6809b 0xcea027c827102a 0xfea029c897155e)) (q (w 0x210c19a83f70022 0xc7419f82e300aa 0xac416c8a55062e 0xbe2a18541005e) (w 0x94c26084710ee9 0x293c421867f15aa 0xc7415982b905de 0x14ac5a285590372))) (q (q (w 0x40c65885a1005e 0xbac2e980270376 0x240c3fb8821123a 0x2054414879f103e) (w 0x23540248673104e 0x233444983a10a6a 0x167c44a86530052 0x9e44b88890086)) (q (w 0x19dc1d0842901d5 0x207c48186a7112a 0x209c40a88290fbe 0x28c08f80490ce6) (w 0x9c444802f88fe 0xa446688d50086 0x22444d2856c804f 0x92c3bd40559126)))) (q (q (q (w 0x2354013805480b7 0x240c0908102804f 0x19644138815103e 0x88c0cb80fc80c7) (w 0x17642d689370e8a 0x11bc238847d00c6 0x133c04a8513009e 0x207c481882b0e9a)) (q (w 0x209c40a88290fbe 0xe8432c80490ce6 0x5c43a08334809f 0x147401c89d700c7) (w 0x13ec1cb846f0502 0x86402680ed06ce 0x214413e804f10ee 0x207c4818821123a))) (q (q (w 0x19cc41487df0f3e 0x153420788d50092 0x10c32c811d004e 0x49c329868f0742) (w 0x1d3441388150742 0x19cc414879f1056 0x124021865911aa 0x1340178896809b)) (q (w 0x2254021865911aa 0x1a245fa402f9112 0x265c12d80110c5e 0x22444d2819b016a) (w 0x10c32c83a111da 0xbc410881f1206 0x235433988290f3e 0x77c0e740118092))))))) (q (q (q (q (q (q (w 0x2ac429f8a550fca 0x8440cd82b704b6 0x23b448e80111186 0x1e7c40f89031042) (w 0x235402486731052 0x222401780430cb2 0xe413284328023 0x1a9c0c5863107b6)) (q (w 0x120406481c9132a 0x196443183a1123a 0x20ac38d80291132 0x1e7c40f89031042) (w 0x209c40a88290fbe 0x103c46a80490ce6 0x225400880270a9a 0xdfc0f940119112))) (q (q (w 0x19d414081f1008e 0xabc25886450c9a 0x16ec32989350d5a 0x225c557827d09b2) (w 0x9e0c486010092 0x3c3098635074d 0x19dc23f807f006e 0x224c02a86a3004e)) (q (w 0x208447788ed123a 0x20a43ef881f1206 0x12432c86010ce6 0x2abc03c8890801f) (w 0x9e300889700a6 0x1f6407681410009 0x21dc44885a1097a 0x84408f807f015e)))) (q (q (q (w 0x9c347847f05f2 0x14240c4800f0cd2 0x240c41088ef11da 0x19cc41487df103e) (w 0x4430088d50092 0x12ca002c0430cb2 0x18bc091400f8336 0x12437585dd05c6)) (q (w 0x160028888804f 0x98c198402f85f6 0x225c01bc2b1032a 0xc841fe87090316) (w 0x2474431806f1122 0x3c02486731042 0xbc02486731042 0x3e46a8011000a))) (q (q (w 0x62c44f80371149 0xd0c19083fd0e12 0x3c43283ff0ec6 0x208448e8011000a) (w 0x1646a80490ce6 0x3e12281db048d 0x2b843ca82c50d11 0x327442488010332)) (q (w 0x8d46548267069a 0x23bc415871b038e 0x1e7c40f89031042 0x11cc24186771052) (w 0x14bc32281148023 0x9ac189402f87d2 0x6600c82c4806f 0x4443e781790269))))) (q (q (q (q (w 0xa2a01cc17b01a6 0x1bfc22c40478bb6 0x112437f8286809b 0x148c154801c809f) (w 0x112427580ed091e 0x9ac3a9401d8326 0xbf414d405384ce 0xb606c802c80ab)) (q (w 0xb6c11080650339 0xecc58340758b32 0x1e62cb8337024a 0x1fe0d581310381) (w 0x27a2051c28105ad 0x1c62056c291053a 0x24fc11540af8afa 0x25f205aca730e6a))) (q (q (w 0x30e205ec49f078a 0x2fe291852909c6 0x2122064c783080d 0x142c04b40d1990a) (w 0x34e21f888e812f 0x1aea06cc1d70e6d 0x562073c5d90996 0x62074c21f1946)) (q (w 0xf6417a8c9d0b46 0x11fc3c8879b0eae 0x2bc457784c1098e 0x12425d828f0a3a) (w 0x23200cc6770742 0x1c6c02480930912 0x3ae41088ef1056 0xb9c02489790f8d)))) (q (q (q (w 0x3f623984a481ef 0x1cec02c85a90eb9 0x1b202cc7390f16 0x1e3c02c832f05c2) (w 0x77412440598e76 0x201206cc0d91a16 0x20ac38d804900b6 0x362080c81f1206)) (q (w 0x243a06cc5d30092 0x40e3c08a0f0556 0x4160a4814b141d 0x17640238a51126d) (w 0x24c3ac8109073a 0x137411a80808213 0x240c0248a0f0952 0xe72040c6770cb2))) (q (q (w 0x2041418371008e 0x57c233827f07e2 0x12447786770f7e 0x2143da863a808f) (w 0x14c11e83ab0f42 0x4dc084804704ce 0x207c481882b0e36 0x1efc32c88290f3e)) (q (w 0x2474477840d0cee 0x1241f0882103fa 0x30dc3c08a0e808f 0x1d3405c869901d2) (w 0x1e7c40f89031056 0x19dc3df865d1052 0x1241f0882111de 0x216021888c8103)))))) (q (q (q (q (q (w 0x2e613585b10e95 0x8e2002c0051115 0x243a074c0490336 0x225a084c5df050a) (w 0x14b40cf410f83de 0x26c18b41138092 0x315204dc39b0906 0x456024867702e6)) (q (w 0xd741028201069d 0x240c415874d1502 0x12432c866d103e 0x44046411b8cee) (w 0x1964336882111de 0x5c2008c5910092 0x1cec4b38057020a 0x2754389836f06ee))) (q (q (w 0x131c4b580110e5e 0xc21b83a50dba 0x240c35a882111de 0x20a43ef879f103e) (w 0x41602485910c3e 0x10dc1d280110ead 0x187c40f89030006 0x24da008c0490b22)) (q (w 0x81c052805700fe 0x1fe2c881750092 0x1fc0cd8c9d06f5 0x8740ba87710022) (w 0x1d3400184370622 0x2084477882b0e36 0x207c48187f70d6a 0x164430f88290f3e)))) (q (q (q (w 0x712008c2e70092 0x197415e806d092a 0x20844778003086e 0x1e7c40f87f70d6a) (w 0xb9c024861f1052 0x682036c7590f2e 0xc6c289826d0992 0xe6c241809b062e)) (q (w 0x10dc3ab873f00da 0x1f7c3cf882111de 0x1242c8861f1052 0x6b438c406d85ce) (w 0x120c2438097002a 0x10dc049808d193a 0x20ac38d881f0006 0x20a43cf882111de))) (q (q (w 0xb9c02485910c3e 0x28cc5ef80ae802b 0x15c103407f8fee 0x440898357022a) (w 0x19dc188821d02ea 0x1c6c3a68003086e 0x1ad441088ef1056 0x187c414879f103e)) (q (w 0xe17380490b22 0x912008c4cf0079 0x100a01ec23504ca 0xcbc16140578e66) (w 0x1d5c3c087950232 0x6ac1f386ba812f 0x364080409b8bbe 0x2054415871b0cb6))))) (q (q (q (q (w 0xe7a052c5d3104e 0x7c445402f805e 0xdc44f1401f911a 0x32d447789030f7e) (w 0x1ac3368821103e 0x196402485d30ae6 0x2b4c3b841018cee 0x1e043ab85af13ae)) (q (w 0x66c08d831f193a 0x19dc32c80491122 0x240c415871b1042 0x44e3bc8443103e) (w 0x181404f89d7105d 0x327408187810dd6 0x66c2c3811b0172 0x1c6c33b86590092))) (q (q (w 0x208447788ed1056 0x40e3a4881f1206 0x12412a86330f7d 0xc9c55880168233) (w 0x23b4415871b0e9a 0x19bc40f86b51042 0x161c0cd80490cba 0x4440788090802f)) (q (w 0x16e02d80d08123 0x225a068c1930099 0x1bfc34340f180fa 0xf8c37c41118326) (w 0xfc419411b888a 0x207c48e86b5021a 0x12433781431042 0x4c1018897098e)))) (q (q (q (w 0x222c13085091152 0x1324478403f8582 0x3122086c88f11b6 0xb3c636832506fe) (w 0xed2090c2fd1516 0x1541da412380ca 0x16840f5854280ab 0x98c08f8139004a)) (q (w 0x24c01b88050f5a 0x240c415871b0d02 0x9f42304025903e 0x10040608025112e) (w 0x166402e80330312 0x207c3fb89030136 0x12f40148c1f0cda 0x112c17f80ef0846))) (q (q (w 0x2cc416640258092 0x3740b482ad0a32 0x94449411f8092 0x20a43ef811f0086) (w 0x19b425e85f903ce 0x1740048c1f0092 0x191c31e8c490722 0xdfc282846b049e)) (q (w 0xa402f85990656 0x112c17f80ef0846 0x59c0608764804b 0x10ec0b7800f10c6) (w 0x222c2a9863303f6 0x1a0c4f18b4710ee 0x103c0c183af0136 0x2c3fb882b0e36))))))))) (q (q (q (q (q (q (q (w 0xbfc0778423097a 0x19b440f89030896 0x22540148c1f0092 0x224c2078085061a) (w 0x3e4478009004a 0xdc14089991009 0x31245e588970dc6 0x4ec30b86190c2a)) (q (w 0x35c58082dd064a 0x1c6c0c484010182 0x17c01980071056 0x3bc21184bd0bf2) (w 0x124336844b05fe 0x960078029183e 0xac401bc6051121 0x17622580439076))) (q (q (w 0x168444b8aaf0ca1 0x66c04f86dd0796 0x174060889110c6 0x23b438d8b510c7a) (w 0x20ac447882111de 0x26c00781e70066 0x19b440f87f71206 0x108c25e8029183e)) (q (w 0x12422582ff01de 0x146412682cc8067 0x59c1c88615049e 0x8fc192813b055a) (w 0x2c0416e80dd173a 0x1fdc04d80250066 0x20a43ef881f1206 0x12460f866d111e)))) (q (q (q (w 0x12f402f80070016 0xbfc07784230bf2 0x180400780290896 0x2e449840f010a) (w 0xca415880371125 0xbfc007800b0b36 0x2084476844b00be 0x1240148c1f0cda)) (q (w 0x225c68c84608017 0x2443b888b05f2 0x133c0fd400f823a 0x3c43b888b10c6) (w 0x2592007c0490012 0xecc5c4832500ca 0x20ec49f863d05ee 0x112c1f189710152))) (q (q (w 0x14457e812a804b 0x2f2c28a849d0962 0xbe444b8691128a 0x180422580251116) (w 0x207c4818877012a 0xa460f80490cda 0x25c441d40258b42 0xd0c44b888b0caa)) (q (w 0xd2401288630dba 0x181404f809b0562 0x21dc44884cf0336 0x23bc476844b001e) (w 0x207c48187f71042 0x1240148c1f0cda 0x2f344ec876e801f 0x7ec05280cb018a))))) (q (q (q (q (w 0x440808827102a 0x1fdc0c180410ba6 0x133c4f1867d075e 0x46024881f1206) (w 0x25c400486550085 0x40444b80111116 0x3c44a8877012a 0x240c41088ed0896)) (q (w 0xa460f866d103e 0x224c20780850092 0xb72005c88f0016 0x17e41c5813b0be2) (w 0x3bc0f682cb049e 0xbf4334844b000e 0xca42588cbc800f 0x1692007c59700f2))) (q (q (w 0xac4573871106ce 0xc423784b1050a 0x1c42e48087034a 0x2244428819b00e6) (w 0x3c44a804516d6 0x218c68c818901aa 0x10ec17c81fb112e 0x223c44584cf012a)) (q (w 0x2084476891d10ee 0x20a43ef881f1206 0x19a40248c1f0cda 0x2ebc006812105fa) (w 0x112c00580070246 0x2e20780850052 0x1bfc499836510c5 0x19b441088ef009e)))) (q (q (q (w 0x64c0248029183e 0x404449400f8016 0x19dc007889510ee 0x214005807d112e) (w 0x266c4924011881e 0x3c02283a91122 0x23b422580f10cee 0xa460f866d1042)) (q (w 0x442f5825d0092 0x2e20780850016 0xb44448400f83c6 0x1c00681230652) (w 0xa40078baf05fa 0x2c2c385690896 0x160c3f38054800f 0x1bfc1e484e70162))) (q (q (w 0x1c225819308ba 0x2c2b4858d112a 0x33c0a740078052 0xa8c149400b800e) (w 0x3cc006811702c2 0x18f432384f50a8e 0x1d42cc80b7067a 0x5fc076844b0052)) (q (w 0x8ea007c007019e 0x218c1a1888b11ee 0x1c067844b0016 0x10ec089888a8017) (w 0x2c44b81030172 0x224444986050562 0x18044778007027e 0x19b441088ed001e)))))) (q (q (q (q (q (w 0x223c0248029183e 0x137c03d81528017 0x2ac32581e70346 0xcf42e382c90d66) (w 0x9f423b898d0962 0x33c0bf80ed0896 0x15a008c653000e 0xf8c1178af30caa)) (q (w 0x1c067844b061a 0x41d38096804b 0xf41fe86310c6a 0x1bc1b1826901b2) (w 0x14d4008886305f6 0x1c6c003813f081e 0x240c3fb891d1056 0x174c4138815103e))) (q (q (w 0x222c21d830d112a 0x19b441088ed004a 0x60248029183e 0xd0c51a83bd00b5) (w 0x181429681d5057e 0x9444580011122 0x23b4415871b112e 0x207c48187f71042)) (q (w 0x307c3368827102a 0x22542e980490052 0x2ec048800c8003 0x218c25e847701e6) (w 0x223c00086dd0d06 0x112c00588951126 0x23bc003817f01da 0x19b440f89031042)))) (q (q (q (w 0x2140248029183e 0x32941524001881e 0x26541fc886308de 0x304447888b0876) (w 0xf5c474810706aa 0x2b1405b81e70c86 0x19a45d782fd1242 0x5fc076844b0002)) (q (w 0x19b4410891d000e 0x60248029183e 0x7a005c4eb005d 0x2c43180f10e4e) (w 0x19b4410800108b6 0x3b4225840f0092 0xa460f800702fe 0x22540078be08003))) (q (q (w 0x23a44a0400b8b1a 0x19a45d782fd016e 0x1c22585690016 0x3040e440018002) (w 0x2842378155080e 0xf8c5cb865510c6 0x1e01488990092 0x1a002c0010009)) (q (w 0x25404d8005088a 0x34c4478027099e 0x20ac38d80f1112e 0x1f7c40f89030fee) (w 0x12460f866d1052 0x444480291132 0xc02003c8771126 0xd5c07487ad057a))))) (q (q (q (q (w 0x1a3c476882b0e9a 0x224c08480950202 0x2f3c40f89030d02 0x1f7c43b84cf068a) (w 0x19b441088ef1052 0x22640038677183e 0x222421f80490052 0x16742e7400b8002)) (q (w 0x259401680b300e6 0x2b3c0058051020e 0x62406b85d110a2 0x133c4318681179e) (w 0x208447786dd087e 0x20a43ef881f1206 0x22240248c1f0cda 0x40444a868f0002))) (q (q (w 0x21dc0148899000e 0x344447400b9126 0x1c08088950016 0x224c43b80291132) (w 0x223c02788628017 0x208444580050e4e 0x1240148c1f0cda 0x3c222800a801f)) (q (w 0x21dc0038101112a 0x1e44980291132 0xa74484864515d9 0x2e37d82d7084a) (w 0x141c1e380ff0459 0x2bcc19e8851080e 0x2c25e84fb079e 0x222402486fb0f12)))) (q (q (q (w 0xf8c0bf80ed0002 0x2e5cb88630caa 0x25c408380a71075 0x86c1128851011e) (w 0x2c44a85d30376 0x223c0028b970caa 0x1e7c078889701a6 0x209c40a88290fbe)) (q (w 0x22640248c1f0cda 0x224c00088890052 0x2e003817f01da 0xcf415883190a21) (w 0x18f424d8b8b1076 0x35c083875f00a2 0x23bc36e843f10c6 0x19b4414879f1042))) (q (q (w 0xa444c8049183e 0x5fc07680011112 0x461f1800b000e 0x1bfc140806b1129) (w 0x116c275827b05ae 0x22640008011111e 0x5fc07688930052 0x152a008c00b000e)) (q (w 0x223c44a84eb0146 0x2c0088005001e 0x19b440f89030002 0xa444c8049183e) (w 0x1c0bf80ed1126 0x1114002888e800f 0x41a003c0070892 0x19a45c4811b0046))))))) (q (q (q (q (q (q (w 0x11141f1830512e2 0x3401c80688017 0x1442006c0db127e 0x6dc00e40118606) (w 0x1404008833c803b 0x21da00fc0ed0cd2 0x101c00f846f0142 0xc1443189711716)) (q (w 0x11141f18b970caa 0x225c44780d3000a 0x19b441487df01e2 0x22640038049183e) (w 0x7e00088890052 0x1df444a82630c19 0x18444880b303b2 0x35c0058965005a))) (q (q (w 0x218c1408851149a 0x9642678bcf088a 0x142400286dd087e 0x20a43ef882111de) (w 0x1c0248c1f0cda 0x444480291132 0x3a005c877003e 0x3e0c9801f009a)) (q (w 0xb42ab87b90105 0xc14287889112e2 0x19b441083e301c6 0x1c0248029183e) (w 0x3c44a8449003e 0x222c21e80468047 0x223c00788950046 0x1c2a688770016)))) (q (q (q (w 0x444480291132 0x34083400b803e 0x1404008830501ae 0x1b7422283e310c6) (w 0x20844778001000a 0x19a40248c1f0cda 0x7c0148899000e 0x16005817f01da)) (q (w 0x222c00e872710c5 0x223c22480230022 0x1c00f800b000a 0x12460f866d1042) (w 0x600080e10052 0x43a002c44f0221 0x51c06640078002 0x92431c82370576))) (q (q (w 0x20840cd88490fca 0x1ad4415871b0e9a 0x2e024866d103e 0x6a2006c0d70425) (w 0x262007c7070092 0x4540948b1d08e6 0x1c6c3a68003020a 0x1ad441088ef1056)) (q (w 0x207c48183a50cee 0x5b41d640118092 0x53428f87b306d6 0x327434d813f0eae) (w 0x5c05c831f0206 0x44117892d0336 0xe9420884c7068a 0x20ac38d888f11b6))))) (q (q (q (q (w 0x207c481882111de 0x308433688290fbe 0x444683ed0092 0x4600386770d6e) (w 0x178412a863918c1 0xc06f88090ea6 0x20ac38d874d086e 0xa0c34083750d6a)) (q (w 0x19b440f8903169e 0xa843be40038092 0xc444822f1816 0x12c00284bd10ee) (w 0x2084008844f0dfe 0x1a3c0248c210cda 0x2254000888d000e 0x18e412a806c8007))) (q (q (w 0x235c0578205002a 0x20ac38d895f04be 0x19b440f87f70d6a 0x223400380491842) (w 0x224c11788db111e 0xc44c8001060e 0x1644a88910012 0x1b422b863704a9)) (q (w 0x1b440d580150ba2 0x1324146807f01ee 0xc1c4498005097a 0x1c6c448822f0012) (w 0x19b440f87f71056 0x223400380491842 0x225400188990dea 0x1600088db111e)))) (q (q (q (w 0x19c0fa80770465 0xe440b68851159e 0x21dc26485130aea 0x1a6c0c480d7016a) (w 0x5c18f82630542 0x1f7c4108889125a 0x124610866d1052 0x2234003868f07da)) (q (w 0x223c0018899112a 0x46002800111b6 0x7d405680770a19 0x2c06b8263055e) (w 0x1bd444683ed10c6 0x236c44a80031132 0x21440c88acf0022 0x66c64e80e900a2))) (q (q (w 0x1d3447680050e36 0x19b441088ef1056 0x1c02480011842 0x5e136810c802b) (w 0x1f7c2648bcf002a 0x124610866d1052 0x236c447888d000e 0x2d200ac0110002)) (q (w 0x5fc13182a101ae 0x2c2438326803b 0x4400a8877003a 0x208444788db000a) (w 0xfb40248c210cda 0x444680070d1e 0x160018899112a 0x140c9844f08a9)))))) (q (q (q (q (q (w 0x225400188990dea 0xb8406f87a48007 0x11bc2418c0505ce 0x195c1d080fd1992) (w 0x20ac3a68891045e 0x20a43ef881f0d6a 0xc0248c210cda 0x35c44784c911b6)) (q (w 0x2234003801710c6 0x37c02940058002 0x15ac3b581d3125a 0x1d34264800503b2) (w 0x1ad441088ed1056 0x19b44138815103e 0x1c1f680491842 0x236c4478003111a))) (q (q (w 0x18c00c40058002 0x131c01080e7068a 0x240c33b86dd074a 0x1c6c08c879f103e) (w 0x3f441088ef1056 0x12433688290fbe 0x16401d875c8017 0x120c24381710e76)) (q (w 0x1e7c40f8cc9051e 0x3f41d08827102a 0x4602488290fbe 0x1194030846309a1) (w 0xcf40be808b120a 0xd2006c0e5001a 0x28042d4800f0eb6 0x121c1c180c3018e)))) (q (q (q (w 0x23bc43182a102a2 0x1f7c07e868f1042 0xba40058011098a 0x20a43cf882b0e9a) (w 0x209c40a88910cae 0xc46d8005045e 0x308433683ed000e 0x4446888f0092)) (q (w 0x27407d817c801f 0x42a00ac0d702fe 0x594097812d01f2 0x54139808902c6) (w 0x4425e800f001a 0x21440058899051a 0x2244117865705d2 0x20a43cf882b0e9a))) (q (q (w 0x30843368827102a 0x223400383ed0092 0x446d888f0006 0x16002887702fe) (w 0x51431a88dd126d 0x105429d82b50d2e 0x3d41768c9d125a 0x7643b585a303a6)) (q (w 0x223c46d80050336 0x207c35a88ed0e9a 0x22341f68827102a 0x20ac38d80030232) (w 0x19b441088ef000e 0x1602480011842 0x124c19e8c390785 0x6c44c80bf017a))))) (q (q (q (w 0x64c000888d0056 0x614064400b889e 0x3ac060846f05a6 0x1c6c0248093011a) (w 0x113c41088ef1056 0x114c61c400d8cae 0x20444c86f71722 0x2144005813f001a)) (q (w 0x2432b843705d2 0x113c0718891045e 0x223400180050326 0x1d3441083ed000e) (w 0x2054414879f1056 0x4610866d104e 0xe00081810092 0xc2c38591045d))) (q (w 0x1e000888c800b 0x14001857b007d 0x4c44c80070002 0x140008359000a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h12 h27 h32 h91 h92
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3924 u12 12) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u96 := (R (R (R Z4050 u27 27) u32 32) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u20 := (R (R (R Z4018 u27 27) u84 84) u91 91)
  have u26 := (R (R (R Z4034 u27 27) u90 90) u91 91)
  have u60 := (R (R (R Z4062 u27 27) u91 91) u124 124)
  have u58 := (R u60 (R u57 (R u26 Z2950 26) 57) 60)
  have good : Claims4 f s2505768 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),Z2161,Z2859⟩,⟨⟨Z308,Z3974,Z308,Z308⟩,Z1553,Z2342,(R u57 Z3124 57)⟩,⟨(R u92 (R u76 Z607 76) 92),Z1801,Z2429,Z3317⟩,⟨(R u76 Z810 76),(R u101 Z1987 101),Z2659,Z3608⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z1194 20),Z2217,Z2909⟩,⟨⟨Z371,Z4107,Z371,Z371⟩,(R u96 (R u92 Z1638 92) 96),Z2367,(R Z3181 u58 58)⟩,⟨Z681,Z1850,Z2483,Z3352⟩,⟨Z928,Z2028,Z2753,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u26 Z1305 26),Z2250,(R u121 Z2932 121)⟩,⟨⟨Z459,Z4141,Z459,Z459⟩,(R Z1734 u33 33),Z2385,Z3235⟩,⟨Z725,(R u37 Z1906 37),Z2588,Z3475⟩,⟨(R (R u20 Z1014 20) u28 28),Z2050,Z2793,Z3719⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3940,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1493 85),(R u37 Z2296 37),(R u57 Z3011 57)⟩,⟨Z525,Z1770,Z2409,(R u60 Z3270 60)⟩,⟨Z773,(R u101 Z1940 101),Z2642,Z3545⟩,⟨Z1102,(R u57 Z2080 57),(R Z2829 u53 53),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1154,Z2167,Z2880⟩,⟨⟨Z334,(R (R Z4053 u27 27) u91 91),Z334,Z334⟩,(R (R Z1575 u27 27) u32 32),Z2346,(R u121 Z3138 121)⟩,⟨Z618,(R Z1814 u97 97),Z2435,Z3322⟩,⟨(R u96 (R u76 Z815 76) 96),(R u101 Z1997 101),(R u20 Z2663 20),Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1216 96),Z2221,(R u57 Z2920 57)⟩,⟨⟨Z379,Z4114,Z379,Z379⟩,(R u96 (R u92 Z1645 92) 96),Z2371,Z3204⟩,⟨Z690,Z1868,Z2487,Z3412⟩,⟨(R u20 Z942 20),Z2032,Z2767,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),(R u76 Z2256 76),(R u121 Z2937 121)⟩,⟨⟨(R u26 Z478 26),Z4150,(R u26 Z478 26),(R u26 Z478 26)⟩,Z1750,Z2389,Z3257⟩,⟨Z730,(R u37 Z1911 37),Z2592,Z3509⟩,⟨(R u21 Z1050 21),Z2054,Z2797,Z3737⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3951,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u26 Z1517 26),(R u101 Z2313 101),(R u121 Z3039 121)⟩,⟨(R u76 Z542 76),Z1774,Z2414,(R u60 Z3281 60)⟩,⟨Z779,(R u37 Z1959 37),Z2647,Z3566⟩,⟨(R u85 Z1107 85),(R u121 Z2102 121),Z2838,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1166 85),Z2185,Z2885⟩,⟨⟨(R Z349 u69 69),(R (R Z4057 u27 27) u91 91),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1583 96),Z2354,Z3161⟩,⟨Z645,Z1822,Z2451,Z3328⟩,⟨(R u96 (R u76 Z820 76) 96),Z2011,(R u60 (R u20 Z2667 20) 60),Z3635⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,(R u96 Z1223 96),(R u60 Z2226 60),(R u57 Z2924 57)⟩,⟨⟨Z404,Z4126,Z404,Z404⟩,Z1712,Z2375,Z3208⟩,⟨Z715,(R u37 Z1875 37),(R u121 Z2516 121),Z3445⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),Z2042,Z2771,Z3690⟩⟩,⟨⟨⟨Z141,(R (R Z3902 u27 27) u91 91),Z141,Z141⟩,(R u21 Z1458 21),(R u76 Z2264 76),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z489 76),Z4164,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1754,Z2394,Z3261⟩,⟨Z736,(R u101 Z1932 101),Z2607,Z3519⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2058,Z2806,Z3752⟩⟩,⟨⟨⟨Z284,Z3957,Z284,Z284⟩,(R Z1524 u32 32),Z2330,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨Z551,(R Z1787 u33 33),Z2418,(R u96 Z3294 96)⟩,⟨(R (R Z798 u12 12) u32 32),(R u37 Z1970 37),(R u20 Z2651 20),Z3589⟩,⟨(R u85 Z1111 85),Z2124,Z2842,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),Z2194,Z2904⟩,⟨⟨Z359,(R (R Z4064 u27 27) u91 91),Z359,Z359⟩,Z1595,Z2361,Z3174⟩,⟨(R Z669 u69 69),Z1842,Z2459,Z3337⟩,⟨(R u26 (R u20 Z897 20) 26),Z2020,Z2685,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1282 u81 81) u90 90) u91 91),Z2234,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z420 1),Z4134,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1727,Z2379,Z3225⟩,⟨Z721,(R u101 Z1891 101),(R Z2562 u58 58),Z3469⟩,⟨(R u20 Z995 20),Z2046,(R Z2778 u53 53),Z3710⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3910,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1470,(R u37 Z2284 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u76 Z500 76),(R Z1760 u97 97),Z2400,(R u60 Z3265 60)⟩,⟨Z748,(R u101 Z1936 101),Z2616,Z3525⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),Z2814,Z3759⟩⟩,⟨⟨⟨Z288,Z3969,Z288,Z288⟩,(R u96 Z1540 96),Z2336,(R u57 Z3111 57)⟩,⟨(R u76 Z600 76),Z1797,Z2425,Z3304⟩,⟨Z805,(R u37 Z1974 37),(R u60 Z2655 60),Z3601⟩,⟨(R u21 Z1130 21),(R Z2140 u58 58),(R Z2853 u117 117),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1141 21),Z2164,Z2862⟩,⟨⟨(R Z323 u5 5),Z3977,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1569,Z2343,(R Z3129 u53 53)⟩,⟨(R u92 (R u76 Z610 76) 92),Z1808,Z2430,Z3318⟩,⟨(R u96 Z811 96),(R u101 Z1988 101),(R u20 Z2660 20),Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1195 20),Z2218,Z2910⟩,⟨⟨Z375,Z4110,Z375,Z375⟩,(R u96 (R u92 Z1639 92) 96),Z2368,(R Z3183 u58 58)⟩,⟨Z683,Z1865,Z2484,Z3375⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),Z2029,Z2764,Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2251,(R u121 Z2933 121)⟩,⟨⟨(R u26 Z465 26),Z4144,(R u26 Z465 26),(R u26 Z465 26)⟩,(R Z1735 u33 33),Z2386,Z3236⟩,⟨Z727,(R u37 Z1907 37),Z2589,Z3500⟩,⟨(R (R u20 Z1015 20) u28 28),Z2051,Z2794,Z3721⟩⟩,⟨⟨⟨Z180,(R (R Z3945 u27 27) u91 91),Z180,Z180⟩,Z1500,Z2299,(R u57 Z3013 57)⟩,⟨Z530,Z1771,Z2411,Z3272⟩,⟨Z774,(R u101 Z1941 101),Z2644,Z3546⟩,⟨(R u85 Z1103 85),(R u121 Z2093 121),(R Z2830 u53 53),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),Z2168,Z2881⟩,⟨⟨Z335,(R (R Z4054 u27 27) u91 91),Z335,Z335⟩,(R (R Z1576 u27 27) u32 32),Z2348,(R u121 Z3143 121)⟩,⟨Z634,(R Z1817 u97 97),Z2437,Z3323⟩,⟨(R u76 Z816 76),(R u101 Z1998 101),(R u60 Z2664 60),Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1217 96),Z2222,(R u57 Z2921 57)⟩,⟨⟨Z400,Z4115,Z400,Z400⟩,(R u96 (R u92 Z1650 92) 96),Z2372,Z3205⟩,⟨Z692,Z1869,Z2488,Z3424⟩,⟨(R u20 Z943 20),Z2033,Z2768,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3892,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1449 21),(R u76 Z2258 76),(R u121 Z2939 121)⟩,⟨⟨(R u26 Z479 26),Z4152,(R u26 Z479 26),(R u26 Z479 26)⟩,Z1751,Z2390,Z3258⟩,⟨Z731,(R u37 Z1912 37),Z2593,Z3512⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2055,(R Z2802 u117 117),Z3742⟩⟩,⟨⟨⟨Z247,Z3952,Z247,Z247⟩,(R u26 Z1518 26),(R u101 Z2317 101),(R u60 (R Z3073 u58 58) 60)⟩,⟨(R u76 Z543 76),Z1775,Z2415,(R Z3288 u32 32)⟩,⟨Z781,(R u37 Z1960 37),Z2648,Z3568⟩,⟨(R u85 Z1108 85),(R u121 Z2106 121),Z2839,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),Z2191,Z2889⟩,⟨⟨(R Z352 u69 69),(R (R Z4058 u27 27) u91 91),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1587 96),Z2356,Z3166⟩,⟨Z647,Z1825,Z2456,Z3330⟩,⟨(R u96 (R u76 Z822 76) 96),Z2016,Z2674,Z3637⟩⟩,⟨⟨⟨Z88,Z3870,Z88,Z88⟩,(R u96 Z1228 96),Z2228,(R u57 Z2925 57)⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,Z1723,Z2376,Z3209⟩,⟨Z718,(R u37 Z1879 37),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3449⟩,⟨(R (R (R Z986 u81 81) u84 84) u91 91),Z2043,(R Z2774 u53 53),Z3694⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3906,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1461 21),(R u76 Z2267 76),(R u121 Z2977 121)⟩,⟨⟨Z492,Z4167,Z492,Z492⟩,Z1755,Z2395,Z3262⟩,⟨Z741,(R u101 Z1933 101),Z2610,Z3521⟩,⟨Z1076,Z2060,Z2811,Z3756⟩⟩,⟨⟨⟨Z285,Z3959,Z285,Z285⟩,(R u96 Z1529 96),Z2332,(R u60 (R (R Z3078 u28 28) u58 58) 60)⟩,⟨Z556,(R Z1788 u33 33),Z2420,Z3298⟩,⟨(R (R Z800 u12 12) u32 32),(R u37 Z1971 37),(R u60 Z2652 60),Z3591⟩,⟨(R u85 Z1112 85),Z2126,Z2849,Z3780⟩⟩⟩,⟨⟨⟨⟨Z61,Z3835,Z61,Z61⟩,Z1182,Z2195,Z2906⟩,⟨⟨Z360,Z4103,Z360,Z360⟩,Z1599,Z2362,Z3178⟩,⟨(R Z670 u69 69),Z1843,Z2460,Z3339⟩,⟨(R u26 (R u20 Z898 20) 26),Z2022,(R (R Z2695 u84 84) u124 124),Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u26 Z1293 26),(R u60 Z2235 60),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z437 65),Z4137,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1728,Z2381,Z3232⟩,⟨Z722,(R u101 Z1895 101),(R Z2563 u58 58),Z3470⟩,⟨(R u20 Z1001 20),Z2047,Z2790,Z3712⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3914,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1475 85),(R u37 Z2285 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z503,(R Z1761 u97 97),Z2401,Z3266⟩,⟨Z754,(R u101 Z1937 101),Z2618,Z3528⟩,⟨(R u21 Z1081 21),(R u57 Z2070 57),Z2815,Z3760⟩⟩,⟨⟨⟨Z293,Z3971,Z293,Z293⟩,(R u96 Z1541 96),Z2339,(R u57 Z3112 57)⟩,⟨(R u92 (R u76 Z601 76) 92),Z1798,Z2426,(R u96 Z3305 96)⟩,⟨(R u96 Z806 96),Z1983,(R u60 (R u20 Z2656 20) 60),Z3602⟩,⟨(R u21 Z1131 21),(R Z2141 u58 58),(R Z2855 u117 117),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3818,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1142 21),Z2165,Z2874⟩,⟨⟨Z331,Z3979,Z331,Z331⟩,Z1573,Z2344,(R u121 Z3132 121)⟩,⟨(R u92 (R u76 Z611 76) 92),Z1811,Z2432,Z3319⟩,⟨Z812,(R u101 Z1995 101),(R u60 Z2661 60),Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1201 20),Z2219,Z2911⟩,⟨⟨Z376,Z4112,Z376,Z376⟩,(R u96 Z1642 96),Z2369,(R Z3184 u58 58)⟩,⟨Z684,Z1866,Z2485,Z3385⟩,⟨(R (R (R Z931 u81 81) u84 84) u90 90),Z2030,Z2765,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),(R u76 Z2253 76),(R u121 Z2935 121)⟩,⟨⟨(R u26 Z469 26),Z4146,(R u26 Z469 26),(R u26 Z469 26)⟩,(R Z1737 u33 33),Z2387,Z3237⟩,⟨Z728,(R u37 Z1908 37),Z2590,Z3501⟩,⟨(R u21 Z1044 21),Z2052,Z2795,Z3733⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3949,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u26 Z1506 26),(R u101 Z2304 101),(R u121 Z3036 121)⟩,⟨(R (R Z533 u12 12) u27 27),Z1772,Z2412,(R u60 Z3275 60)⟩,⟨Z775,Z1957,Z2645,Z3547⟩,⟨(R u85 Z1105 85),(R u121 Z2096 121),(R Z2832 u53 53),Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3824,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1157 85),Z2169,Z2882⟩,⟨⟨Z336,(R (R Z4055 u27 27) u91 91),Z336,Z336⟩,(R (R Z1578 u27 27) u32 32),Z2351,(R u121 Z3144 121)⟩,⟨(R Z640 u5 5),Z1818,Z2444,Z3325⟩,⟨(R u96 Z817 96),(R u101 Z1999 101),(R u60 (R u20 Z2665 20) 60),Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3865,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1218,Z2223,(R u57 Z2922 57)⟩,⟨⟨Z401,Z4122,Z401,Z401⟩,(R u96 (R u92 Z1651 92) 96),Z2373,Z3206⟩,⟨Z705,Z1870,(R u57 Z2490 57),Z3427⟩,⟨(R u20 Z946 20),Z2034,Z2769,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1455 21),Z2260,(R u121 Z2940 121)⟩,⟨⟨(R Z481 u12 12),Z4153,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1752,Z2391,Z3259⟩,⟨Z734,(R u37 Z1913 37),Z2594,Z3515⟩,⟨(R u85 Z1060 85),Z2056,(R Z2803 u117 117),Z3746⟩⟩,⟨⟨⟨Z264,Z3953,Z264,Z264⟩,(R u26 Z1519 26),Z2325,(R u60 (R (R Z3074 u28 28) u58 58) 60)⟩,⟨(R u76 Z545 76),Z1782,Z2416,Z3292⟩,⟨Z786,(R u37 Z1961 37),(R u60 Z2649 60),Z3569⟩,⟨(R u85 Z1109 85),Z2117,Z2840,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1169 85),Z2192,Z2897⟩,⟨⟨Z353,(R (R Z4061 u27 27) u91 91),Z353,Z353⟩,(R u96 Z1588 96),Z2358,Z3167⟩,⟨Z648,Z1831,Z2457,Z3331⟩,⟨Z883,Z2017,Z2676,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3871,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 (R u26 Z1242 26) 57),(R u60 Z2229 60),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1724,Z2377,Z3210⟩,⟨Z719,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2541,Z3458⟩,⟨(R u20 Z990 20),Z2044,(R Z2776 u53 53),Z3696⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3908,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1462 21),Z2276,(R u121 Z2978 121)⟩,⟨(R u76 Z496 76),Z1756,Z2398,Z3263⟩,⟨Z742,(R u101 Z1934 101),Z2613,Z3522⟩,⟨(R u21 Z1077 21),Z2061,Z2812,Z3757⟩⟩,⟨⟨⟨Z286,Z3960,Z286,Z286⟩,(R u96 Z1530 96),Z2333,Z3105⟩,⟨(R Z564 u91 91),(R Z1791 u33 33),Z2421,(R u96 Z3299 96)⟩,⟨(R (R Z803 u12 12) u32 32),(R u37 Z1972 37),Z2653,Z3593⟩,⟨Z1128,Z2135,Z2850,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1188 20),Z2196,Z2907⟩,⟨⟨Z364,Z4105,Z364,Z364⟩,(R u96 (R u92 Z1633 92) 96),Z2365,(R Z3179 u58 58)⟩,⟨Z671,Z1844,Z2461,Z3341⟩,⟨(R u20 Z899 20),Z2023,(R (R Z2697 u84 84) u124 124),Z3651⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u26 Z1294 26),(R u60 Z2237 60),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z440 65),Z4139,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1729,Z2382,Z3233⟩,⟨Z723,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2565 u58 58),Z3471⟩,⟨(R (R u20 Z1011 20) u28 28),Z2048,Z2791,Z3713⟩⟩,⟨⟨⟨Z174,Z3916,Z174,Z174⟩,(R u85 Z1487 85),(R u37 Z2287 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z510 u90 90),(R Z1763 u97 97),Z2402,Z3267⟩,⟨Z771,(R u101 Z1938 101),Z2619,Z3534⟩,⟨(R u21 Z1083 21),(R u57 Z2074 57),Z2823,Z3761⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3972,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1542 96),Z2340,(R u57 Z3117 57)⟩,⟨(R u92 (R u76 Z603 76) 92),Z1799,Z2427,(R u96 Z3306 96)⟩,⟨(R u76 Z808 76),(R u101 Z1985 101),(R u20 Z2657 20),Z3604⟩,⟨(R u21 Z1132 21),(R Z2143 u58 58),(R Z2856 u117 117),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),Z2166,Z2875⟩,⟨⟨Z332,Z3980,Z332,Z332⟩,(R (R Z1574 u27 27) u32 32),Z2345,(R u121 Z3137 121)⟩,⟨(R u76 Z613 76),(R Z1813 u97 97),Z2434,Z3321⟩,⟨(R u76 Z814 76),(R u101 Z1996 101),(R u60 (R u20 Z2662 20) 60),Z3612⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1206 u32 32),Z2220,(R u57 Z2919 57)⟩,⟨⟨Z377,Z4113,Z377,Z377⟩,(R u96 (R u92 Z1643 92) 96),Z2370,Z3198⟩,⟨Z687,Z1867,Z2486,Z3399⟩,⟨Z936,Z2031,Z2766,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2254,(R u121 Z2936 121)⟩,⟨⟨(R u26 Z476 26),Z4147,(R u26 Z476 26),(R u26 Z476 26)⟩,Z1749,Z2388,Z3247⟩,⟨Z729,(R u37 Z1910 37),Z2591,Z3506⟩,⟨(R u21 Z1046 21),Z2053,Z2796,Z3735⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3950,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u26 Z1507 26),(R u101 Z2311 101),(R u121 Z3037 121)⟩,⟨(R u76 Z539 76),Z1773,Z2413,(R u60 Z3276 60)⟩,⟨Z777,Z1958,Z2646,Z3564⟩,⟨(R u85 Z1106 85),(R u121 Z2100 121),Z2837,Z3767⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,(R u85 Z1158 85),Z2170,Z2884⟩,⟨⟨Z344,(R (R Z4056 u27 27) u91 91),Z344,Z344⟩,(R u96 Z1582 96),Z2353,Z3158⟩,⟨(R Z643 u5 5),Z1819,Z2450,Z3327⟩,⟨(R u96 Z819 96),(R u101 Z2000 101),(R u20 Z2666 20),Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1222 96),Z2224,(R u57 Z2923 57)⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,(R u96 Z1656 96),Z2374,Z3207⟩,⟨Z707,(R u37 Z1873 37),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3430⟩,⟨(R (R Z962 u17 17) u27 27),Z2035,Z2770,Z3689⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1456 21),(R u76 Z2262 76),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z486 76),Z4163,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1753,Z2392,Z3260⟩,⟨Z735,(R u37 Z1914 37),Z2606,Z3517⟩,⟨(R u85 Z1062 85),Z2057,(R Z2804 u117 117),Z3749⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3954,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1520,Z2329,(R u60 (R (R Z3075 u28 28) u58 58) 60)⟩,⟨(R u76 Z547 76),Z1785,Z2417,Z3293⟩,⟨Z792,(R u37 Z1969 37),Z2650,Z3570⟩,⟨(R u85 Z1110 85),Z2122,Z2841,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),Z2193,Z2902⟩,⟨⟨Z354,(R (R Z4063 u27 27) u91 91),Z354,Z354⟩,(R u96 Z1589 96),Z2359,Z3168⟩,⟨Z657,Z1839,Z2458,Z3333⟩,⟨(R u26 (R u20 Z894 20) 26),Z2019,Z2679,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3872,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 (R u26 Z1245 26) 57),(R u60 Z2231 60),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z414 1),Z4133,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1726,Z2378,Z3211⟩,⟨Z720,(R u101 Z1889 101),Z2553,Z3467⟩,⟨(R u20 Z992 20),Z2045,(R Z2777 u53 53),Z3708⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3909,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u21 Z1467 21),(R u37 Z2278 37),(R u121 Z2980 121)⟩,⟨(R u76 Z498 76),Z1758,Z2399,Z3264⟩,⟨Z745,(R u101 Z1935 101),Z2615,Z3524⟩,⟨(R u21 Z1078 21),Z2064,Z2813,Z3758⟩⟩,⟨⟨⟨Z287,(R (R Z3965 u27 27) u91 91),Z287,Z287⟩,Z1536,Z2335,(R u57 Z3106 57)⟩,⟨(R u92 (R u76 Z594 76) 92),Z1796,Z2424,(R u96 Z3300 96)⟩,⟨(R u76 Z804 76),(R u37 Z1973 37),(R u20 Z2654 20),Z3598⟩,⟨Z1129,(R Z2138 u58 58),Z2852,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z1189 20),Z2214,Z2908⟩,⟨⟨Z370,Z4106,Z370,Z370⟩,(R u96 (R u92 Z1637 92) 96),Z2366,(R Z3180 u58 58)⟩,⟨Z674,Z1847,Z2482,Z3351⟩,⟨(R u26 Z901 26),Z2025,(R (R Z2698 u84 84) u124 124),Z3658⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u26 Z1296 26),(R u60 Z2240 60),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1732,Z2383,Z3234⟩,⟨Z724,Z1905,(R Z2567 u58 58),Z3473⟩,⟨(R (R u20 Z1013 20) u28 28),Z2049,Z2792,Z3716⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3917,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1490 85),(R u37 Z2290 37),(R u57 Z3010 57)⟩,⟨Z512,Z1765,Z2406,(R u60 Z3269 60)⟩,⟨Z772,(R u101 Z1939 101),Z2641,Z3543⟩,⟨(R u21 Z1085 21),(R u57 Z2076 57),Z2824,Z3762⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3973,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1546,Z2341,(R u57 Z3118 57)⟩,⟨(R u92 (R u76 Z605 76) 92),Z1800,Z2428,(R u96 Z3310 96)⟩,⟨(R u96 (R u76 Z809 76) 96),(R u101 Z1986 101),(R u60 Z2658 60),Z3606⟩,⟨(R u21 Z1133 21),Z2150,(R Z2858 u117 117),Z3813⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
