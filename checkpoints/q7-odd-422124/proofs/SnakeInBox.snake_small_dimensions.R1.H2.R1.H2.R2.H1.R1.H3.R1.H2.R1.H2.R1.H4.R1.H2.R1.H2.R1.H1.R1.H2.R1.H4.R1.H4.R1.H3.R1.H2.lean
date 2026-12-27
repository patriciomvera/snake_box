import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s2361855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772418144) (lf 57349) (lf 57349)) (lf 132503030833321) (lf 123709622509781) (lf 68727731888189)) (node (lf 113811198828687) (lf 1432213954964701214) (lf 140202699612319) (lf 3244337)) (node (lf 8117414157133615939724) (lf 44535120453701) (lf 132506789388457) (lf 3187075)) (node (lf 26940786647049) (lf 101553901350691461298487312) (lf 1007667) (lf 15033720928))) (node (node (node (lf 10000343173) (lf 16644923512) (lf 10000343173) (lf 10000343173)) (lf 11363716799950764785684) (lf 6376087635) (lf 1148555360443547838)) (node (lf 1220629) (lf 1548465) (lf 1859683) (lf 3342661)) (node (lf 1297089471455658000) (lf 745551) (lf 68726792429613) (lf 138548129792016)) (node (lf 1925293) (lf 5839167571) (lf 2056371) (lf 138549740404776))) (node (node (lf 10134560903) (lf 1482905) (lf 123709890977949) (lf 3260675)) (node (lf 100615582834835) (lf 46734143692805) (lf 1892455) (lf 3178845)) (node (lf 811043) (lf 7315497029) (lf 110621361578709332567638062) (lf 1245291)) (node (lf 15906218149) (lf 102762974726248130400518164) (lf 16980549845) (lf 15033876576))) (node (node (lf 110511187370117) (lf 33538661785629) (lf 69825498701911) (lf 3244321)) (node (lf 10404369013426366930962) (lf 1630279) (lf 66527500755045) (lf 3408231)) (node (lf 8412526037914533249156) (lf 7449747535) (lf 111225344864161882050265136) (lf 12215107614)) (node (lf 12819226791) (lf 119311441649815) (lf 2039929) (lf 17047249022)))) (node (node (node (node (lf 1204357) (lf 139653010145376) (lf 1204357) (lf 1204357)) (lf 16174686353) (lf 123709622509721) (lf 114852565098911132447113276)) (node (lf 44531361898505) (lf 12819292335) (lf 8265145767599913156766) (lf 3522875)) (node (lf 86440483642843358226989070) (lf 99135754527523827993837576) (lf 9150666052578913616040) (lf 3391869)) (node (lf 10920940892388331913224) (lf 123709085573265) (lf 111830139851395718072385586) (lf 16107462768))) (node (node (node (lf 13221601413) (lf 136355548954736) (lf 13221601413) (lf 13221601413)) (lf 9002857884217955877012) (lf 1810525) (lf 8523849849)) (node (lf 117108257235091) (lf 104466222547104) (lf 8634112179769926238370) (lf 3490121)) (node (lf 123705863954585) (lf 1679555) (lf 132507057823949) (lf 1335448)) (node (lf 1053944579064430754) (lf 14698586323) (lf 9224480056518695862450) (lf 109963242962996))) (node (node (lf 11208351879) (lf 8254890043) (lf 139103322218709) (lf 3416479)) (node (lf 118207768879239) (lf 97926681079912863791333380) (lf 108203214782563847118798886) (lf 3318163)) (node (lf 1859747) (lf 14832771277) (lf 132507192058031) (lf 16912679036)) (node (lf 8707709976289488437388) (lf 9003002018649834406036) (lf 9298276040562678857908) (lf 1925302))) (node (node (lf 7379454317793767399556) (lf 16980091067) (lf 52232909938719) (lf 3326247)) (node (lf 120409073885339) (lf 56630687948871) (lf 66528037642341) (lf 3342701)) (node (lf 56627600613383) (lf 7449862223) (lf 132507057856721) (lf 126454441230366)) (node (lf 16040583343) (lf 8191327264458147414166) (lf 8389615675) (lf 126457259802696)))) (node (node (node (node (lf 1335431) (lf 131956697071716) (lf 1335431) (lf 1335431)) (lf 12550856883) (lf 123709622395033) (lf 1139548161054572732)) (node (lf 6493974569610265067656) (lf 17114325151) (lf 106389051217826615441096736) (lf 3244351)) (node (lf 8191075032088930599054) (lf 8560262142083443769540) (lf 1007723) (lf 3211649)) (node (lf 8560081976655523119240) (lf 132506252353741) (lf 2007251) (lf 12215189544))) (node (node (node (lf 7231862348606289805445) (lf 139654889193596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16577388711) (lf 53332555767885) (lf 8389599329)) (node (lf 6641530511650192507012) (lf 811075) (lf 107598678058756990325784612) (lf 3293515)) (node (lf 10805813393) (lf 1925327) (lf 132507057627309) (lf 1245251)) (node (lf 7315267629) (lf 14698569875) (lf 8121131061) (lf 131953475846196))) (node (node (lf 13356032135) (lf 12819341499) (lf 139103322218653) (lf 3244301)) (node (lf 6715326495144419672198) (lf 125908377215173) (lf 9076870068535266394310) (lf 3162467)) (node (lf 55528894308389) (lf 13758931085) (lf 140203773452495) (lf 109961632350236)) (node (lf 3288719375) (lf 1761367) (lf 8523800663) (lf 17047142526))) (node (node (lf 918820095555379332) (lf 16980091061) (lf 105785658228184424664121374) (lf 3162411)) (node (lf 981871590655615122) (lf 127007486189767) (lf 66528037642313) (lf 3482023)) (node (lf 100617059360903) (lf 16040730831) (lf 1085498367919390896) (lf 11275624488)) (node (lf 62125695688745) (lf 9076798001593970114710) (lf 17114833147) (lf 139651399532616)))) (node (node (node (node (lf 873787397950718084) (lf 131956831289446) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140480991253) (lf 1794139) (lf 2089087)) (node (lf 1543675923) (lf 140200551833759) (lf 1013431976714764448) (lf 3178821)) (node (lf 53328528793629) (lf 8560262142083443769480) (lf 2056427) (lf 86871082516496)) (node (lf 10994736881380318609442) (lf 132505178546321) (lf 2023635) (lf 125355600674856))) (node (node (lf 4764852231) (lf 1499289) (lf 68725718556701) (lf 3187075)) (node (lf 1237015) (lf 1859779) (lf 8707908163813707907236) (lf 3473749)) (node (lf 15100813465) (lf 1679437) (lf 8855504637150434525356) (lf 14362542166)) (node (lf 11879686309) (lf 102762089264516544363790356) (lf 7852564533) (lf 1597622))) (node (node (lf 40134926016521) (lf 9224227824150620029082) (lf 9298154428528259072156) (lf 3277079)) (node (lf 14563942553) (lf 125908377182341) (lf 9076870068535266164902) (lf 3391845)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 9372026984762365821102) (lf 10469859356)) (node (lf 7449468967) (lf 103367511432038939215151126) (lf 17114783927) (lf 15302418532))) (node (node (lf 9961593105863934074886) (lf 139100905906333) (lf 140202833862871) (lf 3326251)) (node (lf 103914654638235) (lf 7896134315035445444742) (lf 132506789404901) (lf 3408249)) (node (lf 8486322024707295297670) (lf 14966972559) (lf 958515) (lf 1597603)) (node (lf 11216124826914795126800) (lf 66526963769431) (lf 17114816699) (lf 126458199326806))))) (node (node (node (node (node (lf 155653) (lf 131956428636256) (lf 155653) (lf 155653)) (lf 11879686289) (lf 119311441764553) (lf 8389500989)) (node (lf 927837190414786694) (lf 1432213954964602910) (lf 140202699579599) (lf 3391797)) (node (lf 8117414157133615890572) (lf 40136939708425) (lf 132506789159081) (lf 3219847)) (node (lf 10920940892388331929636) (lf 123709085573321) (lf 811091) (lf 15302156388))) (node (node (node (lf 13221568645) (lf 16912449643) (lf 13221568645) (lf 13221568645)) (lf 11363716796102272647188) (lf 8255168603) (lf 1148555359906676926)) (node (lf 46732801122323) (lf 1548449) (lf 6913040483) (lf 3293511)) (node (lf 88521357631641) (lf 876635) (lf 110016824881924623630434348) (lf 10470227996)) (node (lf 1433763) (lf 6107603027) (lf 1859795) (lf 139649252048936))) (node (node (lf 11208302727) (lf 1384601) (lf 139103053766869) (lf 3293443)) (node (lf 118207768879251) (lf 55531042086981) (lf 61029808365639) (lf 3277149)) (node (lf 1351843) (lf 5167947789) (lf 110621361574202983892762670) (lf 1925272)) (node (lf 12684992653) (lf 121510599237781) (lf 16980549813) (lf 15302312036))) (node (node (lf 110511187435657) (lf 68723570810925) (lf 53332690001951) (lf 3326241)) (node (lf 102815008792731) (lf 47834058006599) (lf 57731273498665) (lf 3539303)) (node (lf 1368103) (lf 6375989319) (lf 132507192107241) (lf 109961766567966)) (node (lf 11745419407) (lf 122609976631495) (lf 13872496543863466164312) (lf 116561655005256)))) (node (node (node (node (lf 1335429) (lf 126459138850916) (lf 1335429) (lf 1335429)) (lf 1466419) (lf 123709622493385) (lf 139104127525053)) (node (lf 44533509398537) (lf 12819292319) (lf 9371950412022486253726) (lf 3178813)) (node (lf 86441664369572614550798350) (lf 99135754527527676485877768) (lf 893035) (lf 3416479)) (node (lf 97318121824421) (lf 123709085556937) (lf 2023669) (lf 16644333688))) (node (node (node (lf 11074183301) (lf 138554572243056) (lf 11074183301) (lf 11074183301)) (lf 12282388647) (lf 53332555817045) (lf 8523817073)) (node (lf 117108525670547) (lf 565315) (lf 1876069) (lf 3162443)) (node (lf 15100813471) (lf 1794253) (lf 132507057823917) (lf 11275534376)) (node (lf 1417261) (lf 14295916691) (lf 8389599349) (lf 123157382692916))) (node (node (lf 13355835527) (lf 8254906427) (lf 123709890928797) (lf 3547567)) (node (lf 118209782145171) (lf 117111747322053) (lf 108203214755541699262988326) (lf 3342687)) (node (lf 1351717) (lf 15906513101) (lf 140203907735759) (lf 17046896766)) (node (lf 1433647) (lf 9002984002601856041108) (lf 8523817079) (lf 16107618416))) (node (node (lf 9887797121271134789636) (lf 139100906021045) (lf 69825364418639) (lf 3408169)) (node (lf 120409073901723) (lf 56630687883271) (lf 62129454227497) (lf 3285391)) (node (lf 10847144907794593103878) (lf 6375989263) (lf 1085498367919587536) (lf 131951999451166)) (node (lf 16040452239) (lf 9076798002144061571222) (lf 8523833435) (lf 131954818023496)))) (node (node (node (node (lf 1597575) (lf 138553766936676) (lf 1597575) (lf 1597575)) (lf 12282388627) (lf 9150593986187843240088) (lf 1139548160517701820)) (node (lf 7674638247921714299016) (lf 140200551866551) (lf 123710025212113) (lf 3326271)) (node (lf 8191210140627843104918) (lf 7969930299079227113608) (lf 1941739) (lf 3342721)) (node (lf 385069) (lf 123709085556881) (lf 2007219) (lf 13087604776))) (node (node (lf 1105927) (lf 9076653868811560468630) (lf 68725987057749) (lf 8121098337)) (node (lf 7822230220957885309074) (lf 1614019) (lf 107598678076773038304034852) (lf 3342667)) (node (lf 123705863938193) (lf 1794243) (lf 139104127590605) (lf 1597592)) (node (lf 4094009381) (lf 1744981) (lf 8389566565) (lf 136351522422836))) (node (node (lf 1122313) (lf 12685107355) (lf 139103053717709) (lf 3244303)) (node (lf 7895918115861830975622) (lf 117111478853765) (lf 9076870068535266394278) (lf 3228003)) (node (lf 55528894275589) (lf 15906611405) (lf 140203773452463) (lf 123155772080156)) (node (lf 7449485359) (lf 52232641372183) (lf 7986798679) (lf 13423370312))) (node (node (lf 918828891648401540) (lf 16980091053) (lf 123710025195735) (lf 3195179)) (node (lf 981886983952621714) (lf 127008023060679) (lf 66528037642281) (lf 3359091)) (node (lf 127005875364007) (lf 14966972615) (lf 1085498367650955440) (lf 12080930868)) (node (lf 26941055115281) (lf 1777753) (lf 16980599003) (lf 123159530176596)))) (node (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 33538661720085) (lf 6376104027) (lf 115457101795695841518534718)) (node (lf 10134659219) (lf 140200551768223) (lf 1013431976714698912) (lf 3227973)) (node (lf 53328528793617) (lf 8560262142083443753096) (lf 1941613) (lf 12214992912)) (node (lf 1433773) (lf 132506252353681) (lf 2023603) (lf 126455112319016))) (node (node (lf 2617434119) (lf 2039991) (lf 105181121531399715726917660) (lf 3195139)) (node (lf 47830836371475) (lf 1613893) (lf 9003056068993060733092) (lf 3490133)) (node (lf 15100813457) (lf 5436448837) (lf 1957999) (lf 15033630816)) (node (lf 15906250925) (lf 102762974726248130400632852) (lf 7852433461) (lf 13423263816))) (node (node (lf 9740205138888510980100) (lf 1548349) (lf 1826911) (lf 3244315)) (node (lf 14563877001) (lf 8412670172896167502018) (lf 9076870067985174806694) (lf 3457381)) (node (lf 125906229436549) (lf 1695823) (lf 9372022478413690945710) (lf 131951865233436)) (node (lf 91277957943850287122137102) (lf 103367511405016791359471638) (lf 16577781975) (lf 15436636262))) (node (node (lf 96216999387271) (lf 1564735) (lf 140202833862863) (lf 3522861)) (node (lf 6936696433977169445004) (lf 8486430125394151096454) (lf 132506789404873) (lf 3473785)) (node (lf 1384489) (lf 16040714383) (lf 974931) (lf 13423108168)) (node (lf 132503030849705) (lf 66526426882121) (lf 9372081034554964132026) (lf 125359358771296))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136354475212896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16174686381) (lf 123709622509769) (lf 8389369917)) (node (lf 927837191354310790) (lf 12819325111) (lf 140202699579551) (lf 3506485)) (node (lf 52229017165847) (lf 44535120453641) (lf 9150666052579048063144) (lf 3309947)) (node (lf 10920940888539839889416) (lf 132505178595529) (lf 811059) (lf 15436374118))) (node (node (node (lf 10000375941) (lf 17046683755) (lf 10000375941) (lf 10000375941)) (lf 11363716799950764670996) (lf 14967087323) (lf 1148553160883421374)) (node (lf 46732801187861) (lf 12685025441) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 110016824868412175078228012) (lf 10604445726)) (node (lf 1532079) (lf 5704933395) (lf 1859763) (lf 12215287860))) (node (node (lf 13355786375) (lf 2039961) (lf 139103053766813) (lf 3326211)) (node (lf 100615985504407) (lf 55531042021381) (lf 56631493189671) (lf 3342685)) (node (lf 1368227) (lf 7315628109) (lf 140203907735783) (lf 16107372656)) (node (lf 15906349229) (lf 9003002018649834406084) (lf 16443547861) (lf 15436529766))) (node (node (lf 110512261243017) (lf 68723570810909) (lf 53332689936415) (lf 3211559)) (node (lf 120407194837147) (lf 56630687899719) (lf 66527500755017) (lf 3195245)) (node (lf 25841275035655) (lf 7449731143) (lf 132507192107217) (lf 123155906297886)) (node (lf 16040452263) (lf 122609976533143) (lf 2056315) (lf 123158724870216)))) (node (node (node (node (lf 1597573) (lf 15301697636) (lf 1597573) (lf 1597573)) (lf 3959857203) (lf 123709622493337) (lf 1139548161054703836)) (node (lf 82209907356971112272592904) (lf 17114325175) (lf 1843297) (lf 3244349)) (node (lf 88521357615255) (lf 99135754527527676485861384) (lf 909419) (lf 3359103)) (node (lf 11342766217) (lf 132505178579145) (lf 2056437) (lf 17046986878))) (node (node (node (lf 13221666949) (lf 139654083887216) (lf 13221666949) (lf 13221666949)) (lf 12819292327) (lf 68725718605909) (lf 8523817057)) (node (lf 117108257235077) (lf 581699) (lf 107598678076773038304280644) (lf 3195211)) (node (lf 10805813401) (lf 1925325) (lf 139104396091597) (lf 12080840756)) (node (lf 3288703013) (lf 14698602707) (lf 8121131109) (lf 125356405981236))) (node (node (lf 11208417415) (lf 8254873627) (lf 139103322218701) (lf 3383707)) (node (lf 118209782210711) (lf 125907840344261) (lf 108203214782563847118569510) (lf 3490145)) (node (lf 29140078370853) (lf 14832738501) (lf 140203907735727) (lf 86871887822876)) (node (lf 3288719399) (lf 9003002017000365523092) (lf 8121147495) (lf 16644489336))) (node (node (lf 95118293082253) (lf 139100906021021) (lf 52232641437727) (lf 3457321)) (node (lf 120409073868947) (lf 98531217785703672605851654) (lf 66527500738633) (lf 3342703)) (node (lf 127005338443943) (lf 14027448519) (lf 1085498367919587504) (lf 138549069316126)) (node (lf 1450033) (lf 9076770979996205891734) (lf 8255135803) (lf 136352864600136)))) (node (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (lf 1482805) (lf 9150562459341049888920) (lf 9335178535360133824700)) (node (lf 7674638256168252850312) (lf 105015642808479) (lf 123710025179297) (lf 3350935)) (node (lf 8191210140627843072142) (lf 8560226109437932765320) (lf 1958123) (lf 10201726992)) (node (lf 483373) (lf 132506252353737) (lf 2056439) (lf 109962437656616))) (node (node (lf 1543577607) (lf 1499317) (lf 53332555767837) (lf 1729451534465237088)) (node (lf 7822230218758660702340) (lf 1630403) (lf 9003074085041039229124) (lf 3211601)) (node (lf 15100813469) (lf 1925339) (lf 139104127590573) (lf 13423018056)) (node (lf 7315365933) (lf 51132995510293) (lf 8389566549) (lf 139650057355316))) (node (node (lf 40134925950983) (lf 12819325083) (lf 139103053717661) (lf 3522833)) (node (lf 119307817394327) (lf 125908377247941) (lf 8781695141208057757862) (lf 3309923)) (node (lf 125905692598437) (lf 14832738445) (lf 140203773255855) (lf 125354795368476)) (node (lf 4228243495) (lf 103367511432038939215151174) (lf 17114783975) (lf 14228676692))) (node (node (lf 918828892453732493) (lf 16980091037) (lf 140202833862875) (lf 3244331)) (node (lf 51131384569883) (lf 118210990497927) (lf 62129453998121) (lf 3252619)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 1085497268139327664) (lf 1490979)) (node (lf 62125695672361) (lf 66526426882133) (lf 16980598971) (lf 126458065109076)))) (node (node (node (node (lf 4630585349) (lf 139653412798566) (lf 4630585349) (lf 4630585349)) (lf 11363464594523139899412) (lf 8255152219) (lf 1148555360443678942)) (node (lf 10403111059) (lf 1564861) (lf 1013431976446263456) (lf 3260741)) (node (lf 53328528777233) (lf 647245) (lf 62129722662957) (lf 109960827043856)) (node (lf 1417379) (lf 8855378520966094717072) (lf 2056419) (lf 131952670539816))) (node (node (lf 4764917767) (lf 12282306713) (lf 123709890978005) (lf 3227907)) (node (lf 47830836371463) (lf 46734412161093) (lf 9003074083391570215076) (lf 3539285)) (node (lf 8264866511433774596240) (lf 6241787981) (lf 69826438291535) (lf 15302066276)) (node (lf 12684992677) (lf 102762974708232082422267924) (lf 16980582645) (lf 14228570196))) (node (node (lf 84122371432583) (lf 33539064504349) (lf 53332690034775) (lf 3326235)) (node (lf 7969714099905612644488) (lf 7822338331541218279556) (lf 1908841) (lf 3539301)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 1974385) (lf 138548935098396)) (node (lf 11879702695) (lf 103367511432038939215052822) (lf 16577781943) (lf 16107724912))) (node (node (lf 96217938927759) (lf 69823216607263) (lf 140202833862815) (lf 3522863)) (node (lf 8117288054694580748428) (lf 8486466157489704943750) (lf 132506789404841) (lf 3506553)) (node (lf 26940786663461) (lf 1712209) (lf 974899) (lf 14228414548)) (node (lf 11879702673) (lf 66526963769429) (lf 2072701) (lf 126458870415456))))) (node (node (node (node (node (lf 1106053) (lf 138553498501216) (lf 1106053) (lf 1106053)) (lf 16174686377) (lf 136904298930391) (lf 68726792364093)) (node (lf 1187857) (lf 17114325179) (lf 140202699514015) (lf 3522869)) (node (lf 52228882882575) (lf 99135754527527676485877828) (lf 9150634525732254580904) (lf 3342715)) (node (lf 10920940892388331929608) (lf 132506252353743) (lf 679987) (lf 1925283))) (node (node (node (lf 11074117765) (lf 17047576702) (lf 11074117765) (lf 11074117765)) (lf 12685058197) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 46732801122309) (lf 1450145) (lf 15504023779) (lf 3408201)) (node (lf 10805829785) (lf 1695949) (lf 139104396091621) (lf 1245219)) (node (lf 1532067) (lf 14430150867) (lf 1728691) (lf 13087703092))) (node (node (lf 10134610055) (lf 1116992775226982552) (lf 123709890928845) (lf 3350935)) (node (lf 100615582834823) (lf 97926090784102505085681668) (lf 108203214782563847118798918) (lf 3211615)) (node (lf 1466531) (lf 14027432133) (lf 132507192058063) (lf 16644243576)) (node (lf 15906218125) (lf 8117540287063797563540) (lf 16443416757) (lf 1491051))) (node (node (lf 7379454317793767399558) (lf 11658900734477227884572) (lf 69825364451415) (lf 3227943)) (node (lf 120407060603027) (lf 47833655336967) (lf 66527500754985) (lf 3244397)) (node (lf 56628003282983) (lf 5302181903) (lf 132507192107185) (lf 125354929586206)) (node (lf 12819226767) (lf 9076798002144061571270) (lf 8389615707) (lf 125357748158536)))) (node (node (node (node (lf 1204359) (lf 15772450916) (lf 1204359) (lf 1204359)) (lf 3557187603) (lf 119311307448473) (lf 1139548161054703804)) (node (lf 82209907429036952849072140) (lf 17114325167) (lf 6510321697) (lf 3326269)) (node (lf 122606352326807) (lf 128106595147973) (lf 876643) (lf 3383707)) (node (lf 11879653541) (lf 114912724066449) (lf 2007267) (lf 98967321215016))) (node (node (node (lf 13221798021) (lf 138555109113976) (lf 13221798021) (lf 13221798021)) (lf 12819292311) (lf 51133398294557) (lf 8389599345)) (node (lf 117108525670533) (lf 680003) (lf 107598678076773038304280612) (lf 3244363)) (node (lf 123705863938201) (lf 1794255) (lf 139104396091565) (lf 1491096)) (node (lf 4094042157) (lf 14430134419) (lf 8121131093) (lf 126455917625396))) (node (node (lf 13355901063) (lf 94905178124558541550665754) (lf 123709890863261) (lf 3178761)) (node (lf 118209782145159) (lf 112713432342661) (lf 131407143297191) (lf 3514795)) (node (lf 29139809902597) (lf 15906480325) (lf 132507191861423) (lf 12215091228)) (node (lf 4228259887) (lf 9003002018649834291348) (lf 8121147479) (lf 16912924796))) (node (node (lf 112711552966797) (lf 12685058221) (lf 69825364418591) (lf 3522857)) (node (lf 837756402579759250) (lf 118211393167559) (lf 66527500738601) (lf 3457393)) (node (lf 127005875314855) (lf 14966989007) (lf 8892402629997261095088) (lf 139648580960286)) (node (lf 26941189333009) (lf 9076798002144061472918) (lf 114248139091603012690067514) (lf 138551887888456)))) (node (node (node (node (lf 1597587) (lf 15435915366) (lf 1597587) (lf 1597587)) (lf 33538661834773) (lf 9150593986187708924056) (lf 1139544861982818492)) (node (lf 1204243) (lf 140200551833775) (lf 1013431976714764496) (lf 3547567)) (node (lf 1318945) (lf 8560262138234951729288) (lf 1925347) (lf 85771570872336)) (node (lf 483375) (lf 123709085524113) (lf 2023651) (lf 123156577386536))) (node (node (lf 4764803079) (lf 1499305) (lf 68725718556749) (lf 3162371)) (node (lf 7822230220957885309060) (lf 1728707) (lf 9003074085041039229092) (lf 3391829)) (node (lf 10805780625) (lf 1053962173398220994) (lf 130307497500845) (lf 14228324436)) (node (lf 90673421238059478307602444) (lf 102762974726248130400632900) (lf 7852564565) (lf 1491011))) (node (node (lf 22541129293829) (lf 12550824091) (lf 139103053652125) (lf 3211543)) (node (lf 14563877013) (lf 125907840311429) (lf 9076843046387410583718) (lf 3342691)) (node (lf 125905424130181) (lf 15906480269) (lf 8855513644349823500462) (lf 126454307012636)) (node (lf 3154436111) (lf 103366625961301253300994070) (lf 17114783959) (lf 15033983072))) (node (node (lf 918828892453707908) (lf 139100905971885) (lf 123710025162959) (lf 3309867)) (node (lf 51131384602653) (lf 127008023109831) (lf 66527500509225) (lf 3375481)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 958547) (lf 1491107)) (node (lf 62125695639569) (lf 53332287348809) (lf 17114816731) (lf 15772319828)))) (node (node (node (node (lf 4630683653) (lf 16108052592) (lf 4630683653) (lf 4630683653)) (lf 11363716799950764785700) (lf 6241869851) (lf 1148555360443678910)) (node (lf 12013756563) (lf 1564833) (lf 1013430876934635680) (lf 3293509)) (node (lf 1297089471455674396) (lf 745549) (lf 68726792429645) (lf 131951059927056)) (node (lf 1532077) (lf 1728595) (lf 2056403) (lf 136350717116456))) (node (node (lf 4765048839) (lf 1482921) (lf 139103322218715) (lf 3252619)) (node (lf 1252017190627065862) (lf 55531042054213) (lf 9003074085041038983332) (lf 3359063)) (node (lf 319523) (lf 6241755205) (lf 69826438291503) (lf 15436284006)) (node (lf 11611185293) (lf 102762974726246480931749908) (lf 16980549861) (lf 14362787926))) (node (node (lf 110510650499205) (lf 68723570860085) (lf 53332690001999) (lf 3522847)) (node (lf 1269787) (lf 8412634141899923931268) (lf 62129454243941) (lf 3359079)) (node (lf 8412526040113757855906) (lf 6376005711) (lf 7584194609) (lf 139648446742556)) (node (lf 12819243183) (lf 122610110881943) (lf 16577650871) (lf 16644595832))) (node (node (lf 96217938911367) (lf 1432213954964701230) (lf 140202699612375) (lf 3211569)) (node (lf 8117414157133615939732) (lf 1646665) (lf 132506789388489) (lf 3539321)) (node (lf 22542605918217) (lf 53331750363153) (lf 1007715) (lf 14362632278)) (node (lf 16174686383) (lf 66526426865737) (lf 8389615709) (lf 15033262176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf522f7c5110bdd 0xf521fbc2e507ee 0xf62419c2e908be 0xa3c0d443d98742) (w 0x1c2c36c4287850e 0xf742bd83d6906b 0x185c2c6861287af 0x175c24183e687bb)) (q (w 0x185e38786be8c27 0x12fa35fc70b0e11 0x20a25cc4b90b1e 0x169426944bf83d6) (w 0x167c30e459b8b36 0xb416f47098b32 0x18341e283c90a4e 0x20de1d485c10be6))) (q (q (w 0xf1e1e78591078d 0x1704306859f0791 0x17042f8860c879f 0x20ee2eb83ea9073) (w 0xfba386c70f0e19 0x5e21f4c3e90b32 0x131a1f7c1e1045a 0x17c4308483d8946)) (q (w 0x4e40938764907f 0x9c42e1883e9083 0x193437985889087 0x1f9420787f28b13) (w 0x104420687e28c9b 0x1c2c35b464d8c9a 0x8e412187908de7 0x1cbc11b872a8fe7)))) (q (q (q (w 0x1b3c36648458fe6 0x211e17983ec8d9b 0x8fe120823f0e55 0x2022424c2cb0789) (w 0x183a425c7f10822 0xbd41f4484d8be2 0x1eec20787bc909f 0x213e23c884e90a3)) (q (w 0xf1a32bc657017d 0x48c08848538596 0x21561ca849e8223 0x87611285790439) (w 0x183a112c52707b9 0x1e3a2bcc5930b42 0x1ac242bc2410486 0x66419286770d92))) (q (q (w 0x216e2a681a890b3 0x217613482730a2a 0x184242fc54d0ad9 0xf02430c5c304e2) (w 0x19e21dcc3b90aee 0x12c21e0c1990c8e 0x17d40d445778b0a 0x11542e083c88cf3)) (q (w 0x1a0e385868290c7 0x1c2e3c587df0031 0x1f7e22b852d07b9 0x1a1635d86cf0d09) (w 0xa4c0d446bb8446 0x219628d83dc8527 0x109a36fc70f0dbd 0x161c1de470f8be6))))) (q (q (q (q (w 0x19de33b819890cf 0xdcc212834d066d 0x1832434c49d093e 0x39c213486b8b26) (w 0x8ec39740e78762 0x17c430e43b1848a 0x21b637a863c884f 0x6a2437c0050cea)) (q (w 0x1aba135c26b04ee 0x21b6192800510da 0x6a2438c6f50d5d 0x1912136c26d04f2) (w 0x160c25646458c8e 0x192435b86d9076e 0x192610885a88c8f 0x13ac35bc1510305))) (q (q (w 0x10d405283ba89d7 0x14c419b46d98b76 0xad42b9856d06da 0x15cc0dd856a90e7) (w 0x21de2fc81a890eb 0xeda354c6cf0d51 0x18f400246cf857e 0x161c1dd463d8c7e)) (q (w 0x774154463f8446 0xafc3dd487983c2 0x192c337487b8f86 0x5b60b681a88cdf) (w 0x662325c64b0d0d 0x19d40cc468790de 0x1abe35783248ceb 0x12377c6f10ddd)))) (q (q (q (w 0x19b231bc6390c6e 0xa3430f46398de2 0xf5e05c83d68cdb 0x962437c51910ed) (w 0x17c430f48778422 0x21fe16c83c690fb 0x12ba041c1e30105 0x15b2440c2230b0a)) (q (w 0x34a441c5730696 0xeea442c0150022 0x158c0e444398872 0x11cc1f34563840a) (w 0xebc1f64887875a 0x1882444c5df0196 0x222e2ef828d08f2 0x14f629e853f10b1))) (q (q (w 0x113429fc38b093d 0xe1c23b849c911b 0x11cc2208498911f 0x1b6e37886da8883) (w 0x1fa2378c6170ded 0x183a448c4f709ce 0xe542b948938a4e 0x1914002489589fe)) (q (w 0x225e2ea84d28c8b 0x1f4244cc0590619 0x2276143889b8c52 0x19b62c6858b0cd9) (w 0x227e27984ef1021 0x1322149c2970525 0x11e441d42978946 0x228625184ca9077)))))) (q (q (q (q (q (w 0xf22451c86f0c3d 0x9a40d448a58892 0x29421c48a784e6 0xb941ea44398b76) (w 0x197e34b865e9153 0x1894310854d10dd 0xc94438869a9157 0x13cc3f548718592)) (q (w 0x167425e48ad89ee 0x20c2458c60d115f 0x1892459c62f0c56 0x12fa311c6230b2a) (w 0x12404144bf86f6 0x146628c85fa8107 0xbf22adc5150ab5 0x14542ab42fd856a))) (q (q (w 0xbee15a82fa8aaf 0xbe215cc2b90951 0xacc16d42f9856a 0xb7615982dc85b7) (w 0x5d216fc2b305bd 0x5140bc4175828a 0x5de0a2817682f3 0x14e2254c5150ab1)) (q (w 0x50c0ae45138a26 0x5860a1816082bb 0xfba0afc14302bd 0x142c29243ef828a) (w 0x148e28585228a2b 0xb2209fc13f02d5 0xab4176416b8556 0xb262868540855b)))) (q (q (q (w 0x150a163c2ab058d 0x143c25242ed8a1a 0x1496202884e894b 0x20ca1fbc5d307ed) (w 0x16fc45845398ba6 0x150e15988688a83 0x20da0d0c1a110e5 0x143429e45598666)) (q (w 0x14f63e4889c8a1b 0x122fdc6430009 0x190400246258c76 0x18ee3388198800b) (w 0x6da0ccc6730331 0x19f40ed41b78cf6 0x93e344824e83b7 0xc92320c6ab0649))) (q (q (w 0x1ac419246438d5a 0xc9635983248ce3 0x1292339c6d30949 0x1b54252467b8dae) (w 0x129636884a48cfb 0x17ba344c7070bdd 0x1a5c32a45ef8e0a 0x6de34b81b68cab)) (q (w 0x93a0edc69703b5 0x1c0431d424f8d2e 0x190638086408c77 0x1b92252c7010949) (w 0x1c0c31246978e06 0x66638181988c4b 0x199a321c7030c85 0x1bd434d46678dea))))) (q (q (q (q (w 0x19ce37a86728d37 0x1234ec6eb0d39 0x1b2434f40058dd6 0x1a8e36486a28d3f) (w 0x19c22fdc6c90bf5 0x1a5434946718d92 0x197634a865c8d27 0x1a3a334c6950cd1)) (q (w 0x1a54331468f8d2a 0xade15b80188cc7 0x62159c2b30031 0xca400c42b5856a) (w 0xcce19980188653 0x6234ac7930031 0x1f4c00c46ab8fb2 0x1ac63ea80188d5b))) (q (q (w 0x62359c7e10031 0x1ee400c46c98fba 0x1b4e3ed80188da3 0x6236ac7330031) (w 0x1e9c00c46d78fae 0x5e00b83368033 0xcda372c779066d 0x4c19b400d801a)) (q (w 0xcde3c386e48027 0x19ea15cc1490571 0x50433e467b8282 0x12960a084a48cfb) (w 0x1a520a0c1410ce5 0x1e0c35546738ee2 0x1aae3bd86ac8d2b 0x1aca356c77d0d61)))) (q (q (q (w 0x1e2436446b18f1a 0x1b263bb86d08d67 0x1b52368c7850da5 0x1e0436b46d38e52) (w 0x663b980188dab 0x14f22acc32b0ab1 0x544440453d8eee 0x1b960a884b28daf)) (q (w 0x15de0a88577043d 0x1bae27b84ef0fcd 0x16e434188350aed 0x4c00b870a8aef) (w 0x15aa37ac821001a 0x4a380c5290722 0x1842381c47508f6 0x167c382c513038a))) (q (q (w 0x17041e483c7069e 0xc621e7c449079e 0x1eea383c3950a06 0xf62385c7c309da) (w 0x18321ecc5cf07ea 0x16b440947058e0a 0x16c43d645ab8b56 0xaec1e647338b5a)) (q (w 0xe941d1886c8ef3 0x1bcc4338220874b 0x6ec33c477b8d06 0x1a1a33cc3dd0c22) (w 0x1882343c16702d2 0x7f40d447878be2 0x4c43a747938406 0x175c3c341318e36))))))) (q (q (q (q (q (q (w 0x1ee621488648f4f 0xa0614081970505 0xa0e3e882910ec1 0xa0c145828d0edd) (w 0x121414887a68507 0x1de1a88076890b 0x21221a8c3530c21 0x4c358476f88a6)) (q (w 0xeda358c827001a 0x148a3e9c2af0556 0x191435047d58362 0x7e155801f058e) (w 0x109a155c2990f0d 0x143c25742c78a8a 0x147c16186468faf 0x132e01e84ca8a3f))) (q (q (w 0x191e0e981cd052d 0x178c25786db0df5 0x1f662d685cd0946 0xeec1dc82c30749) (w 0xec26547d38fa6 0x1f6e2bd85e28997 0x12b23eec5450ae5 0xd1425944ad8946)) (q (w 0x168430847e1867e 0x20ce2a286229043 0x1f5a41bc5cd1141 0xbc15947d78a16) (w 0x219e2518588909f 0x1a52434c1730465 0x1a5600680170026 0xfc2427c143109d)))) (q (q (q (w 0x2132436c23300a2 0x170c13b88738a5e 0xf2e15983ca84ef 0xad2440c1630465) (w 0x5cc269489d802e 0x33c1f648a18a92 0x22aa1f6c5df05ea 0x15fc30448b1850e)) (q (w 0x6c40d681af095e 0x6b635f88350b66 0x8140ff82871145 0x13ec2a288828363) (w 0xc622d9c5450362 0x183a451c4fb05e6 0x4c42748b58bea 0x22de00682de909f))) (q (q (w 0x1ac641380170d61 0x7fe10281ff0351 0x2272413c277050d 0x1aca44ec2ef05ea) (w 0x1ace40f80170026 0x135c26881e502e9 0xae628b82b889af 0xc6618c80230621)) (q (w 0x109c0f4c1e90aad 0xe3c18945178f4e 0xfa202fc05f059e 0x187a17ac2f5019e) (w 0x114c41c438f8a9a 0xd3c16f48b98a5a 0xd841ae84c69177 0x22f623f83e686c3))))) (q (q (q (q (w 0x13c1b983e505f1 0x3ce04e80f2917f 0x212460c3830939 0xbf2023c379008e) (w 0x176443e437986e6 0x2316293860c9187 0x231e2ea85450361 0x1e72464c5290ae9)) (q (w 0x5da274c79909d2 0x133e02881e5099e 0x232e3ca84e50f35 0x233631b869902d5) (w 0x1b3a467c4f10f39 0x129c25b46cf8b6e 0x234e1bb855691a3 0x11c06980410125))) (q (q (w 0x10608783df027a 0x20fa023c37d0ae1 0xf12049c27508aa 0x5da087c40b05a2) (w 0x11241ee43df83ba 0x235e1ca857491ab 0x137e25184df095d 0x101446cc3950939)) (q (w 0x106c21083ba91b7 0xf1401683c88843 0x23762a68622805b 0x13421cdc39b0935) (w 0x17542a888df85e2 0x206040811491c3 0x238e2ea85450c39 0x152c472c47b0c45)))) (q (q (q (w 0x23a613a83dc91cf 0x1842423c5db108d 0x23b62df88eb84ea 0x23be2a584870c45) (w 0x16fc2f882730c1d 0x170445248f18a6a 0x23ce1c4849c914b 0x23d61f3804f07d5)) (q (w 0x188247bc527096d 0x1dba0f4c61d03d2 0x100e1d384030b82 0x23123b7c4f70bc5) (w 0x4e424c48f98b7e 0x23f61ca849a91f7 0x22d247fc2d1078d 0x77c2b848b58a4e))) (q (q (w 0x16bc1fa85e283bf 0x1c3e239870e9203 0x24a449c5bf1125 0xdc431140938b82) (w 0x23d415a490386de 0x241e2cf860c920b 0x17041a3834b078a 0x242609c849c868f)) (q (w 0x23d2485c1290915 0x5ec283490d875a 0x243e17d83e68a0f 0x1eda481c9030ae1) (w 0xeb41f547b78472 0x244e2f8888a9223 0x178a48ac3950635 0x177c11949178df2)))))) (q (q (q (q (q (w 0x16fc2f888c49233 0x11242e083c4918b 0x247622488389237 0x57248fc835122d) (w 0x1edc3984921837e 0x3400b86ac8e63 0xbf2356c7f70026 0xc4418d8375008a)) (q (w 0xc6e2ea84d0808b 0x134c26a85db05f1 0xd1420d83248f6f 0x19262ee86488fef) (w 0x248e2a285d509b1 0x1912492c02f02b9 0x1b4a493c0a3014e 0x1d0c0068013002e))) (q (q (w 0x10fc1d6870e8e87 0xe0c1c580128e1f 0x230e14988c29253 0x1aca495c2510351) (w 0x22f2359c81f001a 0x183a40fc5d7075a 0x22f62c7859d04ea 0x155a424c4471091)) (q (w 0xab20f5c1eb06f6 0x175443e492d86ba 0x1eda498c545125f 0x1dd23dbc4d506da) (w 0x2152393c7270472 0x96c43247758822 0xd5c0e3851290ab 0x1b8e32586e290cb)))) (q (q (q (w 0x127a499c54d114d 0x102c24f493586de 0x96c3dc4937872a 0x14b41c885748f73) (w 0x24ee13a87de9273 0x19f249ec139093d 0xac40a0467d8562 0x19ee158867a8283)) (q (w 0x20da158c2b10949 0x173c48044a589c2 0x43e2e2810e906f 0x22d21a3c349068d) (w 0x142c3fb45c58b7e 0x156622185588fef 0x1f62372c5b90dc9 0x16ec3bd47d989c2))) (q (q (w 0x16ce2ea85b28ef7 0x145a28fc5b50a3d 0x16e436b45178bae 0x10624a80408daf) (w 0x19e033800700d1 0x1a60598009016d 0x2ce26a859709b1 0x147a05bc32d0b65)) (q (w 0x35402044d5886e 0x139c277880a8083 0x10ac218832481ab 0x5442dc84b089b3) (w 0x5c42744b18946 0x16ce44888ca8a3f 0x1734270891f0961 0x21964328102909f))))) (q (q (q (q (w 0x1c9c46648b587ba 0x1a16342821c9197 0x1052466c34f07b9 0x240624c849b072a) (w 0x131a155c5d90555 0x203c34a491f85ca 0x17c42ec85a88d2b 0x9d422888b4901f)) (q (w 0x18cc09688130ff6 0x127a49fc55d0c5e 0xe54205844b026a 0x250627787a28897) (w 0xf6a4a1c6c708e1 0xfc24a2c5d305ca 0xeda4a3c5d7075a 0xbb24a4c325085a))) (q (q (w 0x1bc441b494b83b2 0x4743a643d987b2 0x46c38b411d8e32 0x126208ec11d0232) (w 0x11e41f846f1926a 0x100448d47198bae 0x253641a86d6926b 0x3fc0f381c31255)) (q (w 0x3f6089811101fa 0x4462ed82f3110d 0x320e1c6a50559 0x18320f3c3930712) (w 0x1432443c7050a6a 0x1c9c343450d8e4e 0x18de39386368d0f 0x1892002c7270009)))) (q (q (q (w 0x1c9c1d246258e4e 0x19163938644874b 0x17ea31ec7270c79 0x1c9c33b45fb8e4e) (w 0xf0639383c08cef 0x18ea33ac7270ce9 0x1c9c0cc463b8e4e 0x1f4e39387d28333)) (q (w 0x7a42cc72710b1 0x1c9c493401f8e4e 0x1f0c27087c48e4f 0x1d2411e87ce924f) (w 0x1e603c810a9257 0x12c425783410a45 0x12c60a885b90946 0x1b524a7c6370c9d))) (q (q (w 0x200400b800d0026 0x200632283248dab 0x254621283770e85 0x1e1a4a9c5d90e5d) (w 0x210c1a9887d12a2 0x254c13885c3109a 0x255623d874292a3 0x25444abc28d0e5d)) (q (w 0x25664ab878692a3 0x1cea4aac44d12a9 0x25564ac89550c66 0xebc2ef80cb07d5) (w 0x23361a688cc87d7 0x21f24acc1510445 0x168443549339266 0x4e4204849e90d7)))))))) (q (q (q (q (q (q (q (w 0x5b60a2816c92b7 0x6ee0e281bb0551 0xb9417387270cf5 0x195e3128656838b) (w 0x117e22f845d0d5d 0xb4c1e380210625 0x192c379863e92bb 0x134a31fc6ff0df2)) (q (w 0x8e43a1495f89f2 0xcd419887c912c3 0x175430f432d865a 0xcd609581148663) (w 0xf5a0e1c6450385 0x177426d823305c2 0x1f261d3893487af 0x11242e083a70059))) (q (q (w 0x6cc0da84ae926b 0x83410786868367 0x259647a890e92c7 0x16a4b3c14f0311) (w 0x14417d494f929e 0x25ae0a5821c92d3 0x25b60a885b9043d 0x87a015c02b02b9)) (q (w 0xbac252496f841a 0x1144474416982d2 0x2be057887e92e3 0x25243fc0590615) (w 0x82c440406380c6 0x192c337821f0306 0x220623e82aa812b 0xb224b9c36307b5)))) (q (q (q (w 0x5f414b84a506ca 0x1ba437687d50fb2 0x5ac4a4417d8c8e 0xe5420942978d42) (w 0x109a164c317062a 0xb1a18bc5450baa 0x11f41cd42c78bba 0x104e16183b686cb)) (q (w 0x4fa323c2350fa1 0x25260c28189039a 0x25224bac03f0309 0x17bc2c449778cd2) (w 0x25e627f82c88bdf 0x25ee00e83031195 0x1ca4bec1d9030d 0x10541c18397001a))) (q (q (w 0x12640e385330be6 0x16fc308849b0206 0x4d4228897104ea 0x131c4a441c7865a) (w 0x21640cc83690cca 0x6660c28189039a 0x8ca164c4fb0591 0xaa42ca867910f2)) (q (w 0x105619685bf0c22 0x19e627d83950621 0x21e639682350e5d 0x1d0a4bfc2390d91) (w 0x25dc33d498188ea 0x19f24bbc185098a 0x107415685890d46 0xb8c40046a38642))))) (q (q (q (q (w 0x8e43d248018582 0x21e643c82411307 0x2616174816710b1 0x1d2a4c3c2490b11) (w 0x2546396874912a2 0xd92476c5f111d9 0x1d3438b875b0252 0x4cc1b247178ea6)) (q (w 0x1c8c38a87450e4a 0x1c724c4c73b0e96 0x16221b2c76306ca 0xd92287c5110a1e) (w 0x90439743658eea 0x7bc33a4511846a 0x5340d7821c8e3b 0x7142f585889317))) (q (q (w 0xe8415f82bd1002 0x260c39645eb8146 0xe5427f83109307 0x6d4291498d8822) (w 0x263e0a886d7043a 0x200413a842f0e45 0x263c39e816b044a 0x1a84374862b0e8a)) (q (w 0x1bfc32587310c8a 0x185c1ea803d106a 0x17f41ec85cf0dee 0xef419f84290e82) (w 0xe841fa85af0776 0x264641b86f90de6 0x208620a85bf1041 0x96c145812b0e7a)))) (q (q (q (w 0x88c110872502a2 0x1ca405c820f0176 0x89431587449327 0x87439e825b132b) (w 0x264c4c8814f058a 0xf6437f864b0e5e 0x16bc1dd8429077a 0x1be437983a107ea)) (q (w 0x14c1644991906e 0x22d439a873f1292 0x12ac0a886cf0fb2 0xaec1da83b30bc2) (w 0x265439e81510966 0x9d409a80a10b5e 0x29c312866508a2 0x25c428d87310146))) (q (q (w 0xf444c880a50e46 0x20d437986ff0cde 0xf5401e82e10df2 0xfd441b86f70c2e) (w 0xb261ec83a10b9e 0x9f430d81d312f9 0x5342c4820d0cea 0x20044a4867b083a)) (q (w 0x263c465897b05ca 0x1bfc325866f0c56 0xef419f870d106a 0x1be437985af0776) (w 0x199432286e90c7a 0x185c1ea803d0c4a 0x173c1fa88370dee 0x1f1a13ec3d90742)))))) (q (q (q (q (q (w 0x9f432b461b8472 0x185c1ea803d0e62 0x173c1fa88370dee 0x1f0a13ec3d90742) (w 0x8e43e5470d8472 0x2646386822512fb 0x5444c9c25b0c56 0x9f410782230442)) (q (w 0x10a42fe86ff0c96 0xe841fa85af0776 0x20dc30d86f90de6 0xb144c9821c84fb) (w 0x1bfc325827d029e 0x16bc1dd8429077a 0x1be437983a107ea 0x104443d427d906e))) (q (q (w 0x37609c80dd0472 0x6243ec862b0fa9 0xb0c06e80531292 0x20dc37f866f07ea) (w 0x15da3eac4ab0dd2 0x1ee61db86e50f72 0xe842d781510faa 0x1be441a86f307ea)) (q (w 0x1d6a3eac5fd106e 0x264243dc751131a 0x1c3443d827508a2 0xaec2f5870d8c56) (w 0x29417085cf0b5e 0x9d411c874e8bd7 0x10a4315887b9322 0x8642f58991876e)))) (q (q (q (w 0x29437c86f30b5e 0x1894332861b0faa 0x28439380a3014e 0x1bdc30b83d5007a) (w 0xe842e783f5106e 0x25222f5c3d90172 0x1c344c9c30305ca 0xb8437f866f0576)) (q (w 0x189433287d5014a 0x28439380a3014e 0x1bdc30b83d5007a 0xe842e783f5106e) (w 0x17ac4c883d90172 0x1bcc05c85af0faa 0x1c9c05280a10df2 0xf405386250cca))) (q (q (w 0x20dc37b861707aa 0xf641d085cf07ea 0x9f6398827d0146 0xb222f5c08f129d) (w 0x1f0213ec87904fa 0x1c3639d82c98472 0x8e43e7427d84fa 0x264631487d58e92)) (q (w 0x2642217c42f04cd 0x199c4a4427d84fa 0x199e0c28675130a 0x261629c83f710e1) (w 0x158213ec62d04f9 0x7660f8818703b2 0x13e42a284a70635 0x19dc0ec86349323))))) (q (q (q (q (w 0x10b42c48515041a 0x2004180867d083a 0x5344bd88cb05ca 0xe842e785af02a2) (w 0x1bbc37f866f0dee 0x17ec19f88370df6 0x265632287130dd2 0x75407b80f50215)) (q (w 0x13ac33b826703ae 0x1b5c4c781b30abe 0x161410686051196 0x2654111821d1326) (w 0x17ec374868d0cca 0x195c322863d0c4a 0x192c32f866f0e62 0xef419f88350dfe))) (q (q (w 0x16bc37c86f30776 0x1bdc30b83d5007a 0xe842e783f5106e 0x22043b340f587b2) (w 0x3de3e187fb102a 0x1f4414181390829 0x17c43a588090f1a 0x3dc2df86110b42)) (q (w 0x54412d86050faa 0x83c05d82230442 0x10ba0d9c4290172 0x73431d86670d16) (w 0x62410686051316 0x74111821d030a 0xcfc39880f5029e 0x185c1ea81b3007a)))) (q (q (q (w 0xeec1de85cf0dee 0xe841fa86f90de6 0x20dc37f866f0c96 0x1d0207ac5af07b2) (w 0x3d607a81b38c36 0x5aa20ac2390e91 0x1b0c320869d05c6 0x10be19f843b0d82)) (q (w 0xb8c17286710cf9 0x1a6417482b089d7 0x1624275816b10e2 0x10be19f842f0c02) (w 0x18163a582390fa1 0xb8c27586710bdd 0x9f407a88788bdf 0x1f9c3ba881081eb))) (q (q (w 0x127a30dc7fb0e7a 0x1d1440183970822 0x186a1cbc71f0fd6 0x1fec39e8755025e) (w 0x212c09786f08c37 0x1d2c404875f0d62 0x186c47c88c50be6 0x18ee09787748c37)) (q (w 0x1582320c4f91245 0x65c18682ed0302 0x10ec3448345067a 0x16242ff841d0c6a) (w 0xe8417182e5038a 0x1c4c37686c5014a 0x19f2176c219076a 0x17fc14b858905d2))))))) (q (q (q (q (q (q (w 0x1d52186c3a1086e 0x8ca19ec73d127e 0x9d43a7468b8bb2 0x1884469887c8d3b) (w 0x17c4308869d0bb2 0x2024425893c8d83 0x76c13d86c10e96 0x15844a7837d0112)) (q (w 0x1cc40e581f1030e 0x2582361c55d0cde 0x1a7429988c30aaa 0x1844306819b0346) (w 0xcb42df85f10d82 0x9ec12786748347 0x18f42df81a30d86 0x130c262855d0e62))) (q (q (w 0x107c35185890982 0x183428d8419083a 0x93e21485bf0be2 0x9ee2ec828d10f9) (w 0x1e1c23a82750ea5 0x70c260828d0346 0x1764127843b063a 0x16fc2f886110d3a)) (q (w 0x157419e86050faa 0x86c176830d0c6a 0x173c2d7814d0432 0x29405083f50742) (w 0x1be437986f70dfe 0x1bec37786fd0d52 0x29c05185fb106e 0x1cc439387130d8a)))) (q (q (q (w 0x7c433a424f8852 0xd1428a41f583ea 0x4fc4a581930ac2 0xbb631a81f50306) (w 0xd1621b842d0d5d 0x83420ec987043d 0x2524182834505da 0xe8417182e5038a)) (q (w 0x1c4c37686e90c7a 0x29c31286650e4e 0xa3434542ed8146 0x18440b1869d060b) (w 0x7d42df85f10306 0x181431a833d0faa 0x1f0c11c873c883f 0x2561468094885b))) (q (q (w 0x7cc38e44c38bb2 0x1f1432087ca8d47 0x1a8c0c184c302c6 0xba44a4894f085a) (w 0x107c21b862f052e 0xe84105820d042e 0x1be437980a507ea 0x1c9c389863d05c2)) (q (w 0x28c05386250cca 0x93c17686050852 0x19bc32586fb0dde 0x1cc441b86f70dfe) (w 0xa5e05085af0b9e 0x1f54174c5bf107d 0xc3412d8635067a 0xbb43028297043e))))) (q (q (q (q (w 0xfd42e785af049e 0x19bc37b80a50142 0x1be437986ff0c96 0x17ec41b86fb0dde) (w 0x1c9c38980a70146 0x1f52127c4290e62 0x146c303825b07ba 0x93c0a884b30aee)) (q (w 0x16bc21483b50366 0x20dc37c88350172 0x11443aa424f807a 0x9b43ab42978ff6) (w 0x224c25e8149094e 0xbb619685bf0a4e 0xc363f284510ea1 0x107e29384ff0971))) (q (q (w 0x18d428a81d90ce9 0x1abc2c485e70bda 0xc0c18081c5057a 0x8640a683a105c6) (w 0x1fec06e873c83b3 0x1cd411c87ba8967 0x25e44c682c88987 0xb841e883b30bc2)) (q (w 0x173c37b861707aa 0x1be437983b70576 0x14c1fa85af0742 0x179e4be87448a2b) (w 0x14c25984c30a2a 0x1a1c26481d3030e 0x18242f4857f0cea 0x1bfc33780b90c6a)))) (q (q (q (w 0x6cc31e86df0d7e 0x232c18e81c30682 0x16bc37c86f3076e 0xf5439883d9007a) (w 0xfd441b86f70c2e 0x1a72259c3a10b9e 0x130e2f8861104f6 0x14563e084510e9d)) (q (w 0x130e2df84c304f6 0x68c23a82390e75 0x1a742ec828d0f0e 0x68e2f885bf0c22) (w 0x1e1c212823912a9 0x68c28a85d9051a 0x1574317833d0faa 0xc740e184c10966))) (q (q (w 0x86c0ec88cb0c0a 0x1bfc33780a1029a 0x28c31e86fb0dde 0x1c9c38986e9014e) (w 0x93c1db8731007a 0x173c37b861707aa 0x20dc37c86f307b2 0x6cc1fa85af0742)) (q (w 0x97c34341a3814a 0xc740e181b30966 0x1be437983b71196 0x1cc41ec803d0b5e) (w 0x20dc37b861707aa 0x18d41d085cf07ea 0x76413181b683b3 0x232c1a183410306)))))) (q (q (q (q (q (w 0x19bc31286651326 0x185c1ea803d0dfe 0x1cc41ec85cf0dee 0x20dc37c86f3076e) (w 0x18d41fa85af0742 0x614351894e836f 0x18f425981d904be 0x189433289930366)) (q (w 0x1be437983b70e62 0xf541ec803d0b5e 0x173c1fa86f70c2e 0x20dc37f866f0742) (w 0x1e20ecc1b70c6a 0x7cc070827f0242 0x6dc0ec81950326 0x194c34886570cbe))) (q (q (w 0xc7431e86610cb6 0x19944c988cb063e 0xf437f866f0c4a 0x173c37b861707aa) (w 0x1be437983b707b2 0xfd42d783a1106e 0x25dc20e40798e62 0x7dc0fa894f041a)) (q (w 0x1f54261853b0ac2 0xd0421680790c5e 0x264c46586050676 0x192c33780a10346) (w 0x18f437d86ef0dfe 0x189433287270e26 0x1cc405180a7007a 0x185c1ea824f076e)))) (q (q (q (w 0x1bcc1ec85cf0dee 0x16bc1d088370df2 0x1e605281b307ea 0x37639780dd0f81) (w 0xf6405c85af0129 0x2562ec88370dfe 0xaa411c82050e89 0x51c10881a9051a)) (q (w 0x75c0478117060a 0x195403586750396 0xcb40b186510dfe 0x97c3ec892d04c6) (w 0x37404a825b0c06 0x6240c18053129e 0x28c31e86ff0cde 0x2940d986a5014e))) (q (q (w 0x181416181510956 0x93c1db8079057e 0x2e42d786f90de6 0x1c9c38986350142) (w 0x1bdc30b83d5007a 0xe842e783f5106e 0x9f407a873107b2 0x7344a78184822f)) (q (w 0x1cc431e86750d46 0x68c12f896e8347 0x29c31a8117035a 0x1bfc325866f0146) (w 0x1cc401e87270e26 0x1e415f81510366 0x185c1ea824f076e 0x3d41ec85cf0dee))))) (q (q (q (q (w 0x20dc37c86f304fa 0x45e1fa85af0742 0x65c1248867027d 0x6d426f813e835b) (w 0x85c0d682670326 0x60c02980dd012a 0x1bfc33780a50312 0x199431e868d106a)) (q (w 0x185c1ea803d0c4a 0x28c05385cf0dee 0x18140a884ab0e62 0x20dc37c86f3076e) (w 0x2e41fa85af0742 0x9f407a80a107b2 0x3764a78948812b 0x2542af81f709be))) (q (q (w 0x54415f81170c5e 0x199412783b700f2 0x185c1ea803d0c4a 0x1bdc33786f3106a) (w 0x20dc1ec86ff0df2 0x173c2d780a70146 0x9f439883f50742 0x8e4396407981ea)) (q (w 0x1e443c4095846a 0x7540eb810a80f3 0x7440e7810a81eb 0x197c33780f50306) (w 0x45e2f5818681eb 0x1cc434381a30305 0x45e3988116835b 0xb941928669027d)))) (q (q (q (w 0x229c17441b785c6 0x74619687290e92 0x20243d58843100d 0x21041b2839683ab) (w 0x83c0cb85ee83b3 0xaf41d08801036e 0x65e01e87310366 0x1f0c3e782ed0f95)) (q (w 0x1cf41768744836f 0x72c0db82390e92 0x17942f68675036f 0x864319863d0b12) (w 0x10ac1dd8099038a 0x52c0a681970646 0xb0418181870312 0x19bc39885af0576))) (q (q (w 0x1be437986d90dfe 0x173c1fa83d5007a 0x1bdc30b83f707b2 0x208a0cbc3a1106e) (w 0x20943ac880d11da 0x10a439384d90397 0x16bc0cb83b7077a 0x1be437986d90e62)) (q (w 0xf5417183d9007a 0xfd441b86f70c2e 0x8820cbc3a10b9e 0x200410785ef130e) (w 0xef40f9c3a109d6 0x10ac21884d90e4e 0x6da127c2e30742 0x46c2c481f90bca))))))))) (q (q (q (q (q (q (q (q (w 0x195c0a5814d0432 0x189433f86651292 0x124431987310132 0x71415d83030602) (w 0x93c1dd83b7014e 0x1cc42d781970366 0x1b3437f864b0cde 0x1be437986d90dfa)) (q (w 0x173c1fa83d5007a 0x1bdc30b83f707b2 0x65e31883a1106e 0x6de465897b12cd) (w 0x143c2c489850cf9 0x53434782670492 0x88411186a10d3e 0x185c001820f02d6))) (q (q (w 0x209418287c68007 0x8340b181cd0cce 0x262c11181850416 0x232c4bd81b7029e) (w 0x1cc42d783b50006 0x1bfc325866f0172 0xf437c86f30db2 0x20dc37b861707aa)) (q (w 0xf641d085cf07ea 0xe218842b032e 0x3840c180f5027d 0x3d6337820d0432) (w 0x1a24126824b0215 0x123c32f80f50b12 0x199431e865b0cae 0x19f439880990c4a)))) (q (q (q (w 0x2642fd853906ce 0x173c30b83d5007a 0x1a8c06e40f58e62 0x199431e820d0432) (w 0x42a06ec7310c4a 0x1a24126824b091e 0x19f432b80dd0b12 0x3d439880990bf6)) (q (w 0x72c26c853906ce 0xc1de80a70e4e 0x1cc42d784290856 0x1b6437f865f0cde) (w 0xf5401e86f90de6 0xfd441b86f70c2e 0x65c1ec83a10b9e 0x224c13a87508007))) (q (q (w 0x37621685e7083e 0x8642c485e50faa 0x61c0c484c50296 0x16bc32b811b129e) (w 0x19bc37b87310b9e 0x1be437986d90dfe 0xf41d083f5106e 0xaec31980a70132)) (q (w 0xcec248831d0386 0xf5401e80a71196 0x65c2e786f70c2e 0x1cc41ec83bb0132) (w 0xe8437c86f3076e 0x1bf436683f50b5e 0x9f403c8003106e 0x1f2c34e889281eb))))) (q (q (q (q (w 0x6bc10f820b060a 0x6140b181cd03f2 0x10b42f880dd0296 0x46c4a787d50c0a) (w 0x19bc05c85af0cae 0x1bcc36c86ff0c96 0xe841fa88370df2 0x18cc398863d0d02)) (q (w 0x232c19d849101ea 0xedc04c80a70576 0x1cc42d780030776 0x1be437986fd0d9a) (w 0x1bdc30b83d5007a 0xe842e783f5106e 0x9f403c819707b2 0xe43c80790c62))) (q (q (w 0x99a04cc6470f69 0x83c106863d0d1a 0x87421982c5036a 0xeec1de86d70446) (w 0x16bc0a886d90e62 0x6d4319852281bb 0x10c41da86e50aee 0x37439887270dd2)) (q (w 0x185c1ea83d9007a 0x192c37985cf0dee 0x20d41d083f50dfe 0x252207ac8370df2) (w 0x187a09fc18902fa 0x2c00682870a96 0x24ec30780730b16 0x1f2c34e812d01f6)))) (q (q (q (w 0x17c4182872f0e9e 0x181418287cf065a 0x87c085820b01be 0x64c0da816304fe) (w 0x106428d81ab032a 0xc943ec84b10d6e 0xd74496808b0112 0x253c043811b0922)) (q (w 0x19bc05c8657027e 0x5443eb864b0cbe 0x18f434886e90d4a 0x1cc401e86250cca) (w 0x1bf436686df04fa 0x1cc439380a10db2 0xf406e80a70146 0x1bdc30b83d507b2))) (q (q (w 0x20d437f864b0b9e 0x3d41db82c30d9e 0x20dc37c86f300f2 0xc1fa85af0742) (w 0x1e431880790c66 0xa4c3c3400390f2 0x1e243e585350bb2 0x16fc2f888f90c1a)) (q (w 0xdf443f403d865a 0x1dd424d87210fde 0xb9c0f940798736 0x1d9a044c7ef010f) (w 0xf4045c7c30556 0x1a2c02481768173 0x188c2d0854d0a8a 0x1502024c5d90c42)))))) (q (q (q (q (q (w 0x149c112825b12d6 0x159413683dc81bb 0x4bc213849b0a9a 0x20443aa82970bb2) (w 0x1fec39e87830f86 0x11443ac40df865a 0xb9c40040f58ffe 0x94442d40fb857a)) (q (w 0x6f42cb88ab084e 0x13fc20f84b50286 0x17c444985270b7e 0x131c176410b865a) (w 0x15c4250853b0a9a 0x7b40a5837d097a 0xd40c381850616 0x1cc41e986570076))) (q (q (w 0x46e29385bf0be2 0x4fe3b182ab0f75 0xb8407d8991102d 0x4fc08d83db128a) (w 0x116c39883a10216 0x2f4393411b8576 0xaf407d832507b6 0x23620bec0a30742)) (q (w 0x11a40be41938822 0x12408a417d88da 0x2262024c0c50532 0xe6c24d872106fa) (w 0x1db40be83b70852 0x4bc0c987ef0092 0x1d74411845b0742 0x114431d4195814a)))) (q (q (q (w 0x1f041558764832f 0x4a6094874c835f 0x4fc0d78193032e 0x65e01b8974827f) (w 0xc9439380bd07b6 0x6be1d0846d08d2 0x4fc39782ab0e49 0x1cc415f82c3035e)) (q (w 0x4fe052815108b6 0x6d641a86f30f71 0x6de3e582ab0ed5 0x6d4161813f035e) (w 0x1f5c22d87310742 0x1da209fc83502a2 0x1f120dec761058e 0x5a40de82ab062e))) (q (q (w 0x6d4161845f0c7a 0x1b7c22d83f50742 0x20d40a887d70dee 0x118c2d788370df2) (w 0x115c0378102836b 0xdec13681a90d66 0x39407181eb0aa6 0x48c08981150c4e)) (q (w 0x1dac2ec80c50532 0x1d143c487cb0eb6 0x17c409f8463036a 0x1cc41fa85cf0b5e) (w 0x1bfc33786f908b6 0x28441b86f70c2e 0xcb405180a7014a 0xec01a818480df))))) (q (q (q (q (w 0x572071c19707b6 0x9e42f98387001a 0x8942a088f90936 0x1f9c18687510a4e) (w 0x4a2089c32d0326 0x202089c113025e 0x39413686d5052a 0x3143c080fd0c2a)) (q (w 0xc42040c32d0246 0x1b541c2831501b6 0xf6c1708081088a 0x52c2ce80e30cae) (w 0x149c27f841f096a 0x1d4c3b287e50b7e 0x1cc408987c10ff6 0x114409288fc8103))) (q (q (w 0x1cec39187250e6a 0xe8419c82bd0102 0x1f8420940818576 0x37421640c5864a) (w 0x64c044807881b7 0x208c3a488070272 0x1e615d873101b6 0x20ac408803d1059)) (q (w 0x37405c88148113 0x1db4093804881bb 0x37441887490f9e 0xcfc044807908c6) (w 0xef421084290576 0x1e622d83a10776 0x1e1c42685d90d39 0xa0c30285bf0a4e)))) (q (q (q (w 0x42c302408981ee 0xce430d8297061a 0x11b4234817d10e2 0x29c22d87310112) (w 0x22615d80a50366 0x1d243e78195100d 0x1cc4044883101bb 0x37401e80de8113)) (q (w 0x179c04483b70852 0x181422d87310742 0x46c0db403d814a 0x2e40458429076e) (w 0x122044c45b0742 0x20ac3ae876d025a 0x117404487490f9e 0x28c302803d08c6))) (q (q (w 0x116c03c80a5014e 0x179a01ec6df0c2e 0x10a415d87d501b6 0x23a203cc3bb077a) (w 0x2263fd87530a4e 0x21ec39181c70e79 0x132c3ab40898112 0x12f425084a7117a)) (q (w 0x1c9c1ed80e30296 0x149c192887101f6 0x22414b80f50b7e 0x1cc41d083d10766) (w 0x28c05380a50142 0x10a41db80810576 0xe841e883b30112 0x29c05280a1042a))))))) (q (q (q (q (q (q (w 0x114443d40818146 0x2043a288030eb6 0x11ac03c87d5014a 0xf4230846f08ce) (w 0x1b7c30b845b0742 0x263c31e86e6807b 0x88c3f082c5041e 0x1e60a883bb077a)) (q (w 0x201c02484630ed9 0x20ac3ae8195025a 0x181403787490f9e 0x38c03c80a508b6) (w 0x1aa401e861702a2 0xc37b866f0dfa 0x1bcc41a85e10b9e 0x20dc37f864b0df2))) (q (q (w 0x16bc1d083f50e62 0x119c23580c48093 0x38c03c87270092 0x178401e81510fae) (w 0xfd41d085cf0b5e 0x192c33780030e62 0x1be441a86f30dfe 0x1bf435486f70c2e)) (q (w 0x9c490403d906e 0x176414687868093 0xf6a03cc7c300df 0x21c43228087017a) (w 0x874110814f041e 0x20619286170742 0x17c403c85bf0c21 0x96c3ea8605010f)))) (q (q (q (w 0x116c398846d0102 0x1322040c33f0852 0x1614107820d0d0e 0x8843e2814f029a) (w 0x17642ea853b043a 0x21c3c3862304b6 0x116c39882830c0a 0x10a436f80810faa)) (q (w 0xe841dd83bd0842 0x11443e040818366 0x1bc34e874f010e 0x20405287d50c0a) (w 0x173c2d7863308b6 0x192c37b800307ea 0x20dc37c86f30dfe 0x98410e4081807a))) (q (q (w 0x18ac0404087829a 0x83c3224081807a 0x1b5c11182c50fee 0x2260a883bb077a) (w 0x22e236865707b5 0x224162820f06c6 0x1cc41d083bd0446 0x8340d6408982a2)) (q (w 0x108c2c4851d0173 0x70c19284a30fb2 0x6bc32b83db06c6 0x29c3eb82bf0586) (w 0x20d404487270146 0x16bc32586f90de6 0x185c0a880e30e62 0x20dc37f866f0dee))))) (q (q (q (q (w 0x3162e783a107ea 0x1f8420d845f0875 0x18f436280c5076e 0x29405380a30e4e) (w 0x5443eb80e30112 0x173c2d7803d0102 0xc39883f50742 0x1bcc37f864b0cde)) (q (w 0x1bdc30b86f9106a 0x1514198403d906e 0x200404583248103 0x83c46586450366) (w 0x1cc41fa83a10b9e 0x11c428684cc8117 0x50436380bb02ce 0x1abc32188590c8a))) (q (q (w 0x5fc18540bb864a 0x1a8433d816b099a 0x1bf435486f70dbe 0x6040bf81da818b) (w 0xac40b384cc81b7 0x36c185816b0d32 0x31434983c10502 0xdac1b4846b08da)) (q (w 0x16241ed80bb06be 0x53412f8601085e 0x22c28782230442 0x1bf435486df0b9e) (w 0xeec21b84330872 0x185c37983bd0842 0x1bfc32586f90dee 0xe841fa8731106e)))) (q (q (q (w 0x7bc1c0408b8b5e 0x594185818703e2 0x216417380550d6a 0xb2205dc8710c86) (w 0x181438b812d06ca 0x7d435185e71312 0xc2c0c3816b0d36 0x11b41ed80350076)) (q (w 0x2ec1b1835f08d6 0x534398820d0366 0x19f2062c5cf01c6 0xc2c266816b0d3e) (w 0xd7c1b480350076 0x10bc05d858907b6 0x143c110825f0c02 0x22c071814d018a))) (q (q (w 0x1bf435486df0b9e 0x10dc21984290872 0x1bcc1de84210776 0x192c37c86f70c2e) (w 0x1cc441b86ff0cde 0x22e2d783a107ea 0x7340d986670331 0x6242c2820d04c6)) (q (w 0x74111821d030a 0x10dc0458001029e 0x16bc1dd83bd0842 0x192c33787310b9e) (w 0xfd437b86df0dfe 0xe8441b86f90de6 0x195c4c983da8003 0x142c1a081af1196)))))) (q (q (q (q (q (w 0x85c2c083b50c12 0x86407186250cca 0x1cc405180a70742 0xd1432b8972803b) (w 0xe84071863d035e 0x10dc39880a3014e 0x741db81b30117 0x19bc2e785af0432)) (q (w 0x1bdc30b86bf0dfe 0x20dc37c86f307ea 0x162200ec0010742 0xf6c07d81c50846) (w 0x185c398817d0cae 0xe8428780a3014e 0x165c29584bc8177 0x1874146853d0b16))) (q (q (w 0x1a1c264853b0c46 0x31639885cf0386 0x257a06dc12d0325 0x3762ea84a70a8a) (w 0x37439f82390f89 0x37e39881630d0e 0x3962ec828d0c41 0x1f043dd81310325)) (q (w 0x45c35180e50e5e 0xf6c082810701be 0x17a430285e7018a 0x182431785e50afe) (w 0x173c0a5814d0436 0x10b4398863d08b6 0x75c082808e818b 0xab40c1805b07b6)))) (q (q (q (w 0x19dc0d681a31292 0x31410f825f04c6 0x193c2fd85cf08e2 0x1cc431286650c6e) (w 0xcec1a083430c62 0x2ec0b5831d063e 0x1a8435286cb0c52 0x192c33787310e4e)) (q (w 0x185c35f86ff0caa 0x1bcc1fa84390dbe 0x143c05180a70df2 0xe8441b86f7003a) (w 0xed415d85af0b9e 0xa0c310405b8002 0x181425e858b0b1a 0x162430484a10a36))) (q (q (w 0x173c2d784690846 0x250a047c45b0742 0x29c438864302fa 0x18842ea87c48177) (w 0x16242f2828301ca 0x5ac30286990562 0xd401d830b099a 0xd7c1b4846d07b6)) (q (w 0x116c39880bb06c6 0x185c28780a70dbe 0x36c3dd40bb8742 0x394397874f0f82) (w 0x18bc2f286050bce 0x2ec15e83410c12 0x1afc22d842d011e 0x1bcc21c86fd0d52))))) (q (q (q (q (w 0x18a40a582bb0df2 0x19bc30b80e30436 0xed402d83f50dfe 0xe8441b86f7003a) (w 0xf400085af0b9e 0x16e01e86310006 0xd8c23680bf07b5 0x1c9c00283250cb2)) (q (w 0x28c05387310742 0xb9c02a8308800b 0x73c0908108811f 0x17a442c80e103de) (w 0xe40c381410b12 0xf6c01b803f05d6 0x198c32e8617017a 0xde2878731064a))) (q (q (w 0x1b1c01b862908e1 0x1cc41fa83450c86 0x143c37f865f0cde 0x173c1d088370dee) (w 0x10dc20d84330b5e 0x1cfc0ec87fc806f 0x1ac08f8545011a 0xa0c32886610c46)) (q (w 0x17fc2f385890282 0x181426684290c5e 0x11b41ed80350076 0xd7c1b5836908d6) (w 0x14047803706c6 0x106c21b808b029a 0x143c02d83b70866 0x405380a3003a)))) (q (q (q (w 0xc22d85cf0b5e 0x185c37f86550cde 0x1bf435486f70dbe 0x1bcc1fa803d0872) (w 0x61d088370df2 0x1f642c485210171 0x108c1ed81c30946 0x1432b86cf0642)) (q (w 0x29c05181af0116 0x13543eb80e30112 0x173c2d7800102a2 0xc39883f50742) (w 0x1bcc37f864b0cde 0x1bdc30b86f9106a 0x12d2000c03d106e 0x443c40038b3a))) (q (q (w 0x1627c84b48003 0x1200ec53502b9 0xcb41434005894e 0xde19681a8806b) (w 0x9b201cc32d0a85 0xcb4453403b865a 0xfe196826a807b 0x1e4a006c32d0019)) (q (w 0xcb4009405b865a 0x5e19680168027 0x6c2035c32d0e05 0xcb44584089865a) (w 0x23619688b68117 0x209a047c32d03fd 0xcb446340a3865a 0x2e6196889c814f)))))))) (q (q (q (q (q (q (q (w 0x24a205dc32d1185 0xcb40f340bd865a 0x316196851e817f 0x24ca06dc32d02d9) (w 0x5ec00040df865a 0x1e2406e87848003 0x3860a287830f1a 0x1b2200cc00d0031)) (q (w 0x1b42071c00d002e 0x3d600680170026 0x2452000c0011089 0x6207bc0650a06) (w 0x12e200cc0170026 0x3ee28081550a56 0x54005801112fd 0x176414688aa81fb))) (q (q (w 0x3400b8672820b 0x42614d88dc820f 0x1c1a085c4a3095d 0x3da032c41100ca) (w 0x29439640f78822 0x80401b41138e46 0x8dc397411783f6 0x47e11b87a48237)) (q (w 0x1e1c43e83770911 0x41e00981068243 0xda071c01301c5 0x146c2574123850a) (w 0x48e1448122824b 0xaa2093c3870935 0xb3c1894129811e 0x1524269412d8716)))) (q (q (q (w 0x4c62a78570825f 0x4fe2938501096d 0xd2c24f890b092d 0x1c1430683270656) (w 0x15340fd88948283 0x14a416684b8829b 0x19401c80f682cf 0xa541194039872a)) (q (w 0x3de1c8849e80cb 0x18320b5c38d0ae9 0x16fc29982cd0006 0x120424380e28007) (w 0x5f6052875e82db 0x5fe0a886bb0775 0x1e1a0c0c8f10069 0x60e2f8861f06ee))) (q (q (w 0x1ae432586db0dad 0x215436b41898d7a 0x174c48f4195843a 0x6662978034832f) (w 0x15aa0d1c931109a 0x8e43e641a98a8e 0xb7413988cc835f 0x12d425b802f124a)) (q (w 0x129c2df852709f2 0x6c60d78746805f 0x12ea0dac3b10002 0x6c200ec4b5003a) (w 0x16fc00e41b78762 0x24c414e81a2803b 0x24c40cc856c8347 0x1eca0ccc0a70a8a))))) (q (q (q (q (w 0x233416e41bd8482 0x3120e2c15b0387 0x224c2b685f30a8e 0xb344928273040a) (w 0x129c29384b7096a 0x13cc39e87450b7e 0x71e26e872b09de 0x21120e5c03d0551)) (q (w 0x8540e381cd82f6 0x6d40db873f0e6a 0x3141c28574838f 0x12d42f9808f059a) (w 0x149c0d440c5896e 0x113421f87c301c6 0x13bc09c8775072a 0x8e426e88450f82))) (q (q (w 0x1e5401786ea8353 0x71c31681a8839f 0x6d40db8215039e 0x16fc47b41a98766) (w 0x5243b884ef0f06 0x13a20a1c4dd0286 0x13cc3f941d7913e 0x22b43ca41d98f96)) (q (w 0x76611c81d883b7 0x6d40db81a9038e 0x3120d4c1c70486 0x16fc44985c50b3a) (w 0x18b43fe40c58a4e 0x314134808f11ae 0x35427988190a4e 0x90c3c284dd0f36)))) (q (q (q (w 0x6dc0da81a90fd2 0x250440a41a9838e 0x50c062819903cf 0x20b20e7c4dd039e) (w 0x3820f5c7a309e6 0x72070c77109e6 0x4c00b800d0566 0x6043c38183084a)) (q (w 0x20fc426835301c2 0x16fc25381eb0baa 0x13740e781d70956 0x15b42938814803b) (w 0xf43d1854909de 0x13740a1808f0332 0x154c497419984d2 0x3840c0803d039f))) (q (q (w 0x6640eb81eb0956 0x1094090401d803a 0x17540c0883f0f0e 0x154c26940e18b7e) (w 0xecc121801c8303 0x23c42f401d842a 0x149c4498269007a 0x137406a84f31032)) (q (w 0x1e6a0ccc5f10f0a 0x7440e81990486 0x6dc0da81c70352 0x314277873c803b) (w 0x50c26e87350e56 0x215c27787ac8333 0x13bc3c741a98482 0x7143d441c78f5a)))))) (q (q (q (q (q (w 0x149c06284b7096a 0x6640d485bf094e 0x6d426e83b30286 0x1d12062c01d036e) (w 0x1e3a0ccc72b09e6 0x9040d4c7b109e6 0x6dc0da80c50332 0x15242b640c5803a)) (q (w 0x6a401e8527011e 0x9a41388773038e 0x6dc0da84dd018a 0x8fc08f40c5803a) (w 0x316062817b003a 0x1eba08fc2430e51 0x74062873f0482 0x12d413881c4803b))) (q (q (w 0x129c293802f096e 0x16cc3ce87990b7e 0x70c25a40c589ba 0x129c09f852702ae) (w 0x90c39e413f8b7e 0x13741d9813f02af 0x6a61218744827f 0x90c39f413f827e)) (q (w 0x13b4062813f0387 0xecc17f84f709e2 0x15b42938156827f 0x81c08f803d0a92) (w 0x31409f81c30352 0xbfc27b84f109da 0x6d426e83b3003a 0x139c422401d836e)))) (q (q (q (w 0x740db80c58002 0x9cc01a81ce803b 0x50c3c4413f807a 0x1aaa0a1c4f302f6) (w 0x55e00b800d0026 0x175401b80db0301 0xf74297803681b7 0x18442ce85f51142)) (q (w 0x6a62a388de8303 0xec13c854d0175 0x42e271810a8077 0x1aca0dac4f911a1) (w 0x70e1558481090e 0x71629984570c19 0x22a20e3c34b0e09 0x71c30641cf8ba6))) (q (q (w 0x17740b98064838f 0xa6014807680cb 0x251a03bc4050221 0x100449a411188fe) (w 0x59e27f816683d7 0x7120d4c4fb0351 0xabc1d241c58b7e 0x7be2d6884e83db)) (q (w 0xe20f9c5b10edd 0x16ec31f40398822 0x7e62db87d283eb 0x5020fdc0450ad5) (w 0x8ca0ffc5f3087e 0xfa105c5950b42 0xe44466856b0a92 0x6d425a815b05ba))))) (q (q (q (q (w 0x149c2e184f9094e 0x6d61a8884c82b7 0x1d3a0f0c1e101b9 0x8663d28217814a) (w 0x1e520bec17d0f69 0x13843cd421b8dd6 0x200a06ac0d50f32 0x1e62111c79709e6)) (q (w 0x86e375821b09da 0x8fe3d184e71039 0x76e45688cf03b5 0x36a0a1c1430ee1) (w 0x1cfa06dc1170342 0x1fa208bc73d09c2 0x202a0d0c4ed09c2 0x6860d087e709ca))) (q (q (w 0x5243c68545112d 0x163c3084249828a 0x20d40ca424b8b3a 0x25320cac1510d06) (w 0xea437a424d8d06 0x110c2298106849f 0x2ac1d5886284a3 0x97e14681828157)) (q (w 0xcda131c13f107d 0x13ec0c081a90a5a 0x17cc1ee824b0bba 0x1e2413141818c22) (w 0x114c3a142679262 0x13bc126426b8886 0x10fc22686ac84db 0x974130867684f3)))) (q (q (q (w 0x9f62dc895884bb 0x255c131818304d5 0x9fe20588fe84d7 0x166a099c1330735) (w 0xaca140c86b0ad2 0xb5419b8013002e 0xadc1e6428785b2 0x4c006808d002e)) (q (w 0xec3ef408d866e 0xc9c19584888077 0x1704394826a8527 0x9ae2ea801d0e6e) (w 0x246a03dc07b0121 0x5c19b82b70566 0x15641c88013001a 0x11243ba849f0de2))) (q (q (w 0xa6609c8297881a 0x6542bb80a10ef1 0xb7c48d429b8b82 0xab611c87bc8557) (w 0x4c2157c3a9101d 0xac601e860b054a 0x97a160c3f90361 0xec416042c38bb2)) (q (w 0x6f60de87468583 0xa4c09084430e09 0x17042ec806f051a 0x83c00f42938be2) (w 0x213412d821f043a 0x1f640b4851b0682 0x192c00e81ef02a2 0x178c37b86df0dfe))))))) (q (q (q (q (w 0x7e2d885cf09ce 0x170422183a90789 0x6bc319897c841f 0x1d1210fc747035f) (w 0x6be0d7821f0c66 0x188a10fc443107d 0x944240883f10ba 0x23bc45c85c1020e)) (q (w 0x110c34a42518522 0x17c42e0883f1126 0x254c06f42c59172 0xc12163c273006a) (w 0x51c0a28777110a 0xd44a981208593 0x20fc42684430a5e 0x12342e083d1058e))) (q (q (w 0x87a163c3d10592 0x124210fc12101be 0x11e214860b008e 0x1f0c28d82bb0959) (w 0x11c4628839078a 0x1be437e88350d9a 0x1222023c5c10bc6 0x188c221860b1206)) (q (w 0x37c2cc80468593 0xf401a808f0a9a 0x1f62023c27304d2 0x1f0c28d82d982a2) (w 0x139c0238893109a 0x118c08c82430f22 0x3f411c87610e9e 0x173c2f885c1058e)))) (q (q (q (w 0x87a023c0930b62 0x1f143c285d9051a 0x12342e083d1008e 0x4242ec816c808f) (w 0x5b6148803d01be 0x8e415b80b10795 0x38c009800d002e 0x17040b6883f0886)) (q (w 0xa4447780931172 0x1ddc1578336843f 0x87c157c1470292 0x1704023829111de) (w 0xbe2023c8b9042a 0x136c27d821f86e6 0x440a281490492 0x5162a288e30346))) (q (q (w 0x17c40d880470baa 0xb042e083d10c32 0x90c3a54047835e 0x6be11c874a8347) (w 0x6c4124c62d0c09 0xb1c3a24047808e 0x1f0a16fc243058f 0xaec3e287f303de)) (q (w 0x166446280d7079a 0x23c2a680df0592 0x9cc134803d006a 0x170411c848d07a2) (w 0x1af 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,9335097462319430082761),(2,9003096605238333579460),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982156111924),(14,16979255381),(15,347130056043931486611203821692531218227241),(20,108313439338637),(21,810742502202318997),(22,9003002018649834406021),(23,626470506182461403436869386408),(26,140200551743650),(27,102266259734690),(28,8892344063956423540889),(29,77078356138414129341022365),(30,139100905914530),(31,1139514621721690274),(32,37056632180424777868648959363538632844),(34,591805464962424588981524570308),(35,76473708648580479248425013),(36,98967322140813),(45,102266460979345),(47,7969916788280344584325),(49,62871559003799853940744334),(50,8523220018653901873302),(51,900812294652559497),(52,954862087519273109),(53,1148541615004549255),(55,140204712902839),(59,1040455223679312073),(60,1148557008503029860),(61,53199193144125146398785671),(64,1148555360108077246),(65,113260906021007),(67,11363433064927097757716),(68,9408947495607328972962),(69,9408947495606255190178),(70,4949472510447885535449209307201684),(71,132503634845858),(73,140204712829085),(74,1499188),(76,17046683700),(81,9408979020801566482594),(83,1148550411634221218),(85,1139529467276009619),(87,8449599696438547423365),(89,1071984270166769830),(91,9408924972109419585698),(92,65894390187793823386845316),(93,9408979019151762096290),(94,1013429776953188487),(95,1013429776952729733),(98,66527366406229),(106,1035953269896061033),(107,1563334790775733224760971643855000596553235502793069617205),(109,347128062080518212994444297075377734754466),(110,1148550411634647206),(111,77078356160951919157158050),(112,5172640916414970060980218741670046),(113,119860593524918),(114,140204511576247),(115,9224371956933029240979),(121,981886983952621719),(122,1035947774888738918),(123,8892344074404938490016),(125,1085493417432424617),(126,1335449),(130,9408924967160140628130),(131,981897982156013608),(132,1148550411030225055),(133,107598678076772488547999780),(135,8449622216635707965641),(136,1148538315932745878),(137,810733705034899477),(139,1035953268822319209),(141,1384600),(142,711654512695975969),(143,1384611),(144,631425893670441575936614187166),(145,105015642783906),(146,107603142224867673034735652),(147,8892344075504718569632),(148,8892186430823780860064),(150,68010047270111171421732997),(151,74357830281905344559308966),(152,8892393607403165581487),(153,8892344075504718160017),(159,1148557008704086178),(160,345768926698246765039319961216160435454105),(161,1139503075641204841),(162,5172640922157994983535052286771326),(166,77077913362524161107681449),(171,981897982156275784),(173,5132046386646723875508227581321378),(174,810742502202318980),(175,1026919682631073957),(176,1026919682362613892),(179,1085493418036633764),(180,108203325431501441642864647),(181,8892393620597171101872),(182,77078356138413579987861663),(186,819750800968704134),(187,1035923583082487942),(188,1035927981531652230),(190,9371756723147742289941),(191,19275854690058815708675330310209347604),(192,626471413245770007480309874871),(193,1148557009710866622),(196,103064911087296948547690516),(201,8892344075503443116185),(202,1032518465439133596883513319444),(203,108202919607636519910301769),(204,1080956279747190889),(208,1035953272043544681),(209,17047036030),(212,9076883578784056991945),(214,3300654586388159914529773949965984495220867076),(215,17047150718),(216,2031736),(217,107),(218,9408979025752925774012),(219,120),(221,130304879992992),(222,16643981364),(225,77078356133909979957813360),(226,1139548160047816861),(227,76473782561672415852331217),(229,9334908281994935025824),(230,169),(231,103366958029716727928602697),(232,9408870922864496410748),(234,8265132206217455468596),(235,1080989266169765993),(236,131951663980649),(237,1080973873006977129),(239,8892402629995650343087),(240,9408924972111030116527),(243,9371972902526926135401),(244,77078245480486929828659406),(245,1139534415213011077),(246,32039670540121858879045636),(247,36573806527533662142373929),(249,113643491687314119574593577),(250,113944653095951862283403284),(252,56494340006368608151984496294695583748),(253,4888645092304779284478619689754820),(255,42208120919988085970484312658465702041),(261,1130507972356915350),(263,1139531116745236676),(267,819740899793084437),(268,819754098697609237),(269,1026930677478531177),(270,1387141674136010772),(271,1004420378071195782),(273,8855446054064213532768),(274,1139543212245614780),(287,9371981909726180876393),(292,17046642785),(293,139103456428220),(294,126034501659974902867107860),(295,9150544443292870344824),(296,631425893485924568112336986152),(302,14905446626656480772125),(303,1148557009710866615),(305,9408979022453518598306),(307,77078356151939224357552240),(309,1148557008703782999),(310,126034981293335217824931860),(315,1148557009375109293),(316,9335065932723455115348),(317,140204713033911),(318,11363649242107862130708),(319,8449622216635707891860),(320,626470506440724832066708332710),(321,12818825246),(323,1031444175731146949),(329,5172640919135016261624988643549342),(331,9335137992516583030937),(332,1139543211977121945),(333,69291141274676464081290942479478464553),(341,5132014198391834056808925222207620),(342,14228332628),(343,77078356151929327813492899),(344,626470505813431943620986159265),(345,887298196832829572),(346,896305396087570564),(347,950348591616016516),(348,15436906723),(352,6510288983),(353,140204712779959),(354,77078356138418528931250276),(355,631425892452659193205647745111),(356,2843689418615799581441027431203380329511780510),(364,36573991003988746660388905),(365,1026937276964864197),(366,954875284611965060),(367,631425892452708736100083703895),(378,8191327264457543311495),(380,963883583378350214),(381,1035941177416278150),(382,1035945575865442438),(386,1148518522240155798),(396,8560262142083443769477),(397,9408911461862038323398),(404,923326993851793540),(409,986377388634980484),(410,8302034736750850654350),(411,119860593524899),(419,1139529467276435661),(432,108203214755541699263078479),(444,1035950524204638342),(455,9408965512754818957487),(461,8892344075504718184593),(472,249),(476,12544200349672429617172),(483,990910679573102740),(487,76473413554725100480798868),(491,465545827166514644037136952800634645184599),(494,139104060407996),(495,1035925232349929606),(500,999917878962077846),(501,999917878961954963),(502,7969961829224622252167),(503,126456656355462),(513,1139528917520589001),(522,16912932988),(531,1148557009711120606),(544,8302021240249377882269),(549,1085491219550249117),(578,140204712845471),(594,13208413748962578186278),(596,1144046262788145326),(607,131401304367238),(615,131404995559591),(619,609136625549358428175966994566),(623,107598678099293235598630948),(643,9150634525732254580777),(648,181),(649,1080994217999302828),(651,77078356133924276226678990),(652,1144052860663316666),(657,13429788193594314162220),(658,9408852905719019782279),(671,8302025743848334500000),(672,9335115476717939490980),(683,1080995317645164718),(684,9335137989218249908424),(685,1144045712428351662),(689,72846599224890719823233164),(700,139104060145843),(717,1071984270166614182),(725,138553766912117),(729,1035937876733272169),(755,1966192),(777,9408812373322977894598),(779,3383639),(785,140203706269886),(796,3481897),(804,75566866777478066511241399),(805,3547445),(806,977365238222061640),(822,140204176162999),(824,14942340130748496445506),(828,72846304040972138493558980),(834,1535760461839237140),(837,9408695262138332397718),(842,1026940575633997924),(843,3219821),(854,981901280825409620),(856,1144034165945630846),(857,1080983771162443888),(868,100065357119620),(870,3514721),(873,83572682702980),(874,1008926177124515936),(879,3383655),(881,2941237),(882,107598382910851808959569961),(885,1026930674324283433),(888,1013430876934627488),(889,3416405),(890,1117012568181407864),(896,8892402627798036652237),(898,76473782561672415852331212),(900,140203706269907),(901,1026930678418055273),(902,1835104),(903,1139534415481462938),(908,9408852905719624155286),(920,67),(921,125356406153333),(929,119860593524888),(957,126033763704625420093005844),(979,1148557008100319422),(987,589329584920792349826102902918),(996,1139534415213011140),(1002,2064508),(1004,4464598511229095051300),(1005,13872496542763149099091),(1006,9408924972660920287408),(1039,1148538315999994054),(1040,5132016672759796009754518745251990),(1049,1148550411634589886),(1050,3416421),(1052,1148557009039884501),(1053,9408852906269715611798),(1054,108203214782563847118823494),(1055,1148557009576755388),(1057,140204712886453),(1058,40),(1059,8523368657784919367830),(1060,73752777004220180550230217),(1062,1148557009576886460),(1064,977381184965869640),(1065,8117540287063462060180),(1072,139104999932085),(1074,594282856124500891624589729940),(1076,74357461157846294518423702),(1078,4990022472863264925714901640593543),(1079,1148555905367113890),(1081,9408979022454189424813),(1082,1085498367650955437),(1083,9224227824150620070042),(1089,1085498367650930864),(1091,76473782561672415315329197),(1092,972895730301067411),(1093,1148555359034204343),(1094,9335065929974206242976),(1095,8892344072205848141984),(1096,1035937873579024425),(1097,1139548160853319868),(1101,139650191564921),(1105,72846304000439192561197192),(1106,9335065929974743187604),(1111,9261364533069014925476),(1113,139654889152625),(1114,626470203840285489743847989396),(1116,1148557009375371469),(1117,1067478469435760772),(1119,122608969900183),(1120,8302034751047723458720),(1122,1148557009375502556),(1124,8892375604549595537584),(1126,139101979844796),(1130,1139540463198052540),(1131,8892393620598513279152),(1133,8892344075504382976160),(1136,9408884439714182586569),(1137,1148555360108077278),(1138,1148548761964372158),(1139,1148550411231813822),(1141,1139548161054572701),(1143,1148550410023714975),(1145,8302034751047723122833),(1146,9076798002144061571207),(1148,1139548160853319900),(1149,1013431976714764441),(1152,5030634336814818517032617809019032),(1154,4990022473165680938140083596443780),(1155,1139544861982818515),(1156,1013431976446263449),(1158,9076798003793396162695),(1159,4990042282019735149658621567631494),(1160,9076798003793396162710),(1161,1148557008301646007),(1162,72846340934460285912645768),(1163,15348236069760230293592),(1164,7932955736241568268438),(1165,9335065929974743187652),(1166,1148557009039925461),(1171,1035953270835585129),(1173,16912818300),(1176,1148557009375518910),(1179,8892344074404737130656),(1180,9335137996365679403184),(1181,139104395829405),(1182,1013430876934635673),(1192,83571340443700),(1195,17114325144),(1197,1013430876867526809),(1198,66498890031625530464845957),(1200,119860593524919),(1201,2150190453584401461496005454520324),(1202,609136020754362200886062203080),(1204,1035941177416278183),(1206,11363649245956354228265),(1208,139104060448925),(1214,16107380848),(1216,9408852910117402280088),(1217,1474612),(1224,1148550411634647238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2361855,get4 s2361855 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2361855 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14bc01a80d90551 0xdfc42840d9909a 0x188c22d84910e36 0x3641048567023a) (w 0x2134214852f006a 0x7411c80d7107e 0x1bf436680930b82 0x173c20785b30bc6)) (q (w 0xb1c4be80fd0b62 0x18640a240d785be 0x1f2a06cc5d50be2 0x1e2409f80e10526) (w 0x17041e880d701b2 0x42c07a40d7891a 0xb14221851b02a2 0x20d40b6883f109a))) (q (q (w 0x17042d985e30df2 0x23bc45c85b10b9e 0x3d2070c2510522 0x20fc1628443003e) (w 0x94407082ff02da 0xa4447788b90b82 0x1e0c12d829a803f 0xea437c88c5107e)) (q (w 0x50c19b85e30886 0x173c2e0801f0ee2 0xa4447788b90b62 0x8dc22180e2803f) (w 0x22e42e0816d107e 0x7c157829111de 0xa442e088b911de 0x114c359401f8bce)))) (q (q (q (w 0x36413381830886 0x35c148801f0baa 0x17041e881b10c66 0x6c412480470582) (w 0x153405d87a4803f 0x9cc1348773006e 0x14443d2404784e2 0x1ddc01a40d78bb2)) (q (w 0x35c09080e1851a 0x20fc42684430a5e 0x12342e083d1008e 0x1ec411a87ca808f) (w 0x26400f80470c66 0x422023c62d003e 0x1dcc00c80370902 0x23bc138827304d2))) (q (q (w 0x8d436440d78522 0x4c00c8017001a 0x23bc06b883f0886 0x6614885c11172) (w 0x210c22981c30f95 0x7c04c80190f62 0x6f402386330c5a 0xd406f4019803e)) (q (w 0xea42d4401f84e6 0x11e0a38149066e 0xf3200cc3b10031 0x3400982b70162) (w 0x14cc1438337002e 0x115447540998b82 0xb643fe40d78b82 0x1eac40287970ff6))))) (q (q (q (q (w 0x97c023801e81bf 0x37c20682470bb2 0x170441c883f0a36 0x11e45c85f107e6) (w 0x152c3e081ab0175 0x1b540f783410a46 0x1e5c3fd87fd01be 0x110c3d58781100a)) (q (w 0x22e406c80470892 0x15742e083d10bfa 0x11e1f987110d2e 0x11c404840d0e95) (w 0x7c2ec87c0808f 0x159413d40bb8f02 0x2ec14b849f048e 0x170441c883f0546))) (q (q (w 0x36616187c08177 0x2ec22484430daa 0x156435840bb9172 0x127c49b86f10722) (w 0x4e43a540fd8892 0x11c05d880901fa 0x2ee00b80b0808f 0x1b542a588ef0591)) (q (w 0x2474221829d0542 0x170445c88c5109a 0xa5c3a540fd8a4e 0x3f440488d50546) (w 0x18d4023852707a2 0x11e2ae80190bfa 0x146c1e682bb0dc9 0x6438640fd8b3e)))) (q (q (q (w 0x47614c872a8213 0x167c2c281250c19 0x11242e0829b12da 0x1842090c151106a) (w 0x48412d88d501fa 0x11242e081950142 0x1be4325873d106a 0x1ccc37585e30dfe)) (q (w 0x1d1c20583f30532 0x1744084811d0532 0x3405d4047808e 0x1bc42ac8391011a) (w 0x9d41518937093e 0x23614c84490b82 0x5a40d680570309 0x1c5439f820d04c2))) (q (q (w 0x87413e87410e46 0x19ac37086dd0c96 0x13bc0a881950dca 0x82c0b187470e7a) (w 0xa7c05880970136 0x24dc22581810276 0x28415d88bb05fe 0x167c452891b005a)) (q (w 0x23446a86110a36 0x11242e0811d008e 0x1cb40848299048e 0xf32023c1090532) (w 0xf2015c4bd0056 0xe1c2b8854f0e52 0x15c394808e80af 0x23c098405784d2)))))) (q (q (q (q (q (w 0xa1a04bc269007a 0x167c2f9802b00ae 0x235430682730b3a 0x149c38684490532) (w 0xae00c85c1008e 0xaa023c47511c5 0x90c39d402b8a22 0x2ee00c802b00af)) (q (w 0x3f622184530da9 0x46a084c28f11c9 0xae01580bb0532 0xaaa05dc3fb0e69) (w 0x46e22485c1005a 0x20e4421851b01bd 0x20243c085c104c6 0x1f04022827a81bf))) (q (q (w 0x14141f983fb0fca 0x71c40283d101be 0x20e41a7878104c6 0x170440485f10e0a) (w 0x36407e404580ae 0x200c3158809008a 0x11600c88050056 0x37e0e78583032d)) (q (w 0x9ec08ec45b0a76 0x98c3fe87c100de 0x1b7c30b85c10f02 0x16c42e785e30dee) (w 0x83c326873a8243 0x7409087e505a2 0x83c16887e48243 0x1b5409083f307f6)))) (q (q (q (w 0x3f40ea88390a66 0x88c06c88090bfa 0x18ac02280571012 0xac00c88051006) (w 0x5443ec88188033 0x1e743c4881104c6 0x15e206893c808b 0x1cac39e815109bd)) (q (w 0x173c2f186f9106a 0x364135873e81b3 0x170448e851b008a 0x1124421873303ae) (w 0x15c30c85fd12a2 0x11242e085f1038e 0xfcc151888c808b 0x20fc02b80450176))) (q (q (w 0x17042f881c70e0a 0x11600c802b0892 0x3400b82b71235 0x11d40358287066e) (w 0x14cc224840d11f6 0x1bc12340d9923a 0x210c06c809908ea 0x11448e84490126)) (q (w 0xacc1e240938032 0x2a41a383370026 0x127c0ff859f015a 0x103409c8141079e) (w 0x1d2a056c4490b82 0x4863a280fd8c56 0xac00c8093015a 0x17403d412587a2))))) (q (q (q (q (w 0x2a402d833300bb 0xa4134803d073a 0x221c087802d0792 0xea4107861101ae) (w 0x1e24359807b8be6 0x4e424f83470b82 0x1ac2098c40d0892 0x4c4315878d00f6)) (q (w 0x103409c849f068e 0x49409084490b82 0x1ee00c802b0126 0x24e20681390de1) (w 0x24c07e84490e8a 0x1124015804501fb 0x422022c07b0032 0x24c0e881098aaa))) (q (q (w 0x1ec00c84490bfa 0xac03d80fd008a 0x71a022c0190892 0x11242e0805701b2) (w 0x734022407b8be2 0x3661c18496808b 0x1ec3a340fd8816 0x20fc3c5803d0212)) (q (w 0xac02284490b82 0x26c058407b8032 0x43c07e824e8213 0x112404980ac81fb) (w 0x102c1c58496815b 0x1ec0568746824b 0x1141e8802b0032 0x7f402e82b280f7)))) (q (q (q (w 0xb401e80290152 0x184444380d70792 0x1bd42f983a9041e 0x24c24f8347073a) (w 0x11242e0840d0272 0xac00c87470f16 0x25740584029808a 0x1bd41b783730126)) (q (w 0x35c430853301fa 0x83c2cf83ab0c1a 0x102c13f810f05a2 0x11242e0807b0052) (w 0x46a00cc0450032 0x2354308852d0b3e 0xa622485c1011a 0x71c015c2a3093d))) (q (q (w 0xac466402d8c22 0x167c08d83c5068e 0x11242e08029005a 0x661d880188053) (w 0x246a015c55b0ae1 0x17041438099120e 0xcdc15b402d8892 0x2bc2cf81c50026)) (q (w 0xa1c016891b0156 0x8e439b402d8892 0x6600c801d0f7a 0xe2017c15b005d) (w 0x8e439440398272 0x8e436940458eee 0x1ee4b080e280bb 0x1eea046c1bb0a25))))))) (q (q (q (q (q (q (w 0x1502049c7cb09e2 0xa1443b40998576 0x11e420283e68153 0x2ae2ef888b0b3e) (w 0x2b61d3840107cd 0x2be29682a307b9 0x134c268805102e9 0x94c07c80ee81af)) (q (w 0xe7207cc10d013a 0x3f6195832f0ab2 0x3f41ca810f038d 0x17041d4843f0be6) (w 0x10fc095849881fb 0x46e0d380ee821b 0x1ce2098c43f11f5 0xe54090413f803a))) (q (q (w 0x4fc03b8517092e 0x125c1ca832f0262 0x3c17d4141887e 0x94c07c80ef07d2) (w 0x18442c58964828b 0xffc39a4145828a 0x1cac13686a682b7 0xf7411b83070a36)) (q (w 0x27407c80d105c2 0x176c48883e711ea 0x1c3c27682bf028a 0x1ce439e872d075a) (w 0x125c1be832f0e6a 0x5040ad801d021a 0x17cc430811311f2 0x4c421f8499026a)))) (q (q (q (w 0x34409d839c81a3 0x125c195832f0282 0x1842068c43f0932 0x17cc3a385bd0546) (w 0x23ec068843f0932 0x3f439b40d1887e 0x126424b81310276 0x242068c0d1087e)) (q (w 0x6439c4091810a 0x196032896881f3 0x34407c84010e6d 0x3e420682ac81f3) (w 0x16fc04640f981a2 0x240407ec61107ba 0x1dfc095828b007a 0x178421f85f30656))) (q (q (w 0x8e407c801d0766 0x4ac145808c807b 0x9cc1ee410d8a5e 0x10fc195810d0263) (w 0x23e42df8886821b 0x17cc1958037021a 0xf438780eb087e 0x8ca01ec2390e52)) (q (w 0x101406683f100ca 0x164c2c8858b052a 0x8cc0f1833480cb 0x19439c410d852a) (w 0x3e400e80d1065e 0x1ce2032c03d0472 0x4ba0a0c01d019a 0xfc41ce82fb0ad2))))) (q (q (q (q (w 0x1f403f8739080a 0x4ac24d81150456 0xcbc08685a50b4e 0x5043068295003a) (w 0x3e411c803d00ca 0xcac2f9843f01a2 0xf42ef8738807b 0xf607c801d0472)) (q (w 0x1960a381490b51 0x8ca03fc0150235 0x33c43640f980a2 0xb6c0af80310666) (w 0x95c03a86110b7e 0x3bc0cf825504a6 0xeb42ef85f30656 0x21a401b403180fe))) (q (q (w 0x4843a340758246 0x1d413983dd0a5e 0x3b404f83f105f6 0x19c018800f013a) (w 0x4d4034807f046e 0x2184197812b0276 0x222c2ef870f087e 0x102420383ad0be6)) (q (w 0x11cc06884050802 0x46e2978130821b 0x27c1f882fb00ea 0xc4007809d01da) (w 0xcac197839d00ce 0x218403483ad0bbe 0x1edc17d40318be6 0x16fc007822d0a12)))) (q (q (q (w 0x12a4077824b0552 0x67c1398203110e 0x1d417d40678336 0xcbc00780ed013e) (w 0xf74410808c80d3 0x48c03480ef04a6 0xcac19783e100ce 0x101c2f9888b0bbe)) (q (w 0x126c11b80310736 0x3442048401080a 0x19e239843f0e1e 0x8bc077825301f9) (w 0xe6c03383f10196 0x1c3c2f9832b0062 0x100420483ad0bbe 0x10fc24d80d1080a))) (q (q (w 0x72a018c23708e6 0x2462033c07d00b6 0xe7404184bf0502 0xfc402582fb00ce) (w 0x3ac14580cd022a 0xeb42ef832b065e 0x14bc09182a88097 0x1c0484067811e)) (q (w 0x16c05a80210512 0x2194046851300da 0x18442df8067073a 0x39c13a897101d2) (w 0xcac197804b0062 0x102438785f310c2 0x126c06884050802 0x1ca018c473087e)))))) (q (q (q (q (q (w 0x9d445a81030266 0x2d401e85bf00fe 0x54005878b00ca 0x21841958031033a) (w 0x177c38785f3087e 0x10042048407075a 0xc6086847301a2 0x1ce201ec47501c9)) (q (w 0xc600c80310472 0xf9a025c23b0e8d 0x2c4452405b85de 0x1961d3840103d6) (w 0x4d446686f1066d 0x1f24032844904ea 0x543bf877d0802 0x2e444482b280cb))) (q (q (w 0x7ac014840307da 0xc41d384010f92 0x11dc09340298e72 0x194014873680cf) (w 0xa60188019046a 0x2412034c47701b1 0xb423b80ad07d6 0x177c1d3840103d6)) (q (w 0xa439b80310e72 0x64018823500ca 0x16a016c13f0053 0xf7202dc477080a) (w 0xc6415b4065854a 0xbbc02d82f507d6 0x11dc2ef84050706 0x5440fa85e280db)))) (q (q (q (w 0x1d2c395873d0b96 0x56c2d7872d0226 0x8dc01482350436 0x10a4025802d1226) (w 0x65448b407588a2 0x1cac39e872d0b96 0x244c089807d8e96 0xa40ad85af005a)) (q (w 0x1d411a804b0436 0x244c03e407f846e 0xa40ad85af005a 0x1d411a804b0436) (w 0x19c3a1407d846e 0x28408188b506ae 0x9d44b8813500fa 0xb4018807500fe))) (q (q (w 0x3fc06680f280cf 0x3409180b51042 0xecc0188337002e 0x4d40148235005a) (w 0x17d44b885350a66 0x1d62df82750c22 0x40407f802500e5 0xdb41f880cd01e6)) (q (w 0x1d423b849b0712 0x14cc29a859f0bea 0x9d44b881350c22 0x16fc01685df0062) (w 0x1ce1c38120804b 0x48429380970449 0x1d2a039c0730e52 0x244c03940758b96))))) (q (q (q (q (w 0x1ce033804b005a 0x8743bd814b0131 0x1be41ee864b04b6 0x1d0c0f985330dfe) (w 0x44c0ad872b0e6a 0x244c018807300ea 0x8d4012804b005a 0x1cb4014823700ce)) (q (w 0x8d43964025846a 0x1bec3ed83ba80e7 0x16bc33586390de6 0x76c01785b280eb) (w 0xbc39f407d8286 0x7c40e987450992 0x15412e8165030e 0xe8c0f682210ce2))) (q (q (w 0xeec15e85870b06 0x1bcc36f814f0772 0x1be437b81f50c96 0x172c1ad85e30dfe) (w 0x1cac39a87430e46 0x16bc39887290e96 0x56c1d9807d00ea 0x1134228811300e6)) (q (w 0x19c11a80250852 0x244c11b81b30062 0x96014804b005a 0xbe20284771181) (w 0x3d415980b90cf1 0x4c00b800d0d66 0x19449c4055880a 0xc40880658a5a)))) (q (q (q (w 0x13bc02a844d111a 0x137420284f309ce 0xc03281d680ab 0x154083844d111a) (w 0xc426e814300da 0x94202804b046e 0x2bc0904003805a 0x94202844d111a)) (q (w 0x156025802d1226 0x9f402989630309 0xaec3258313010e 0x42c33583bf0dba) (w 0x1cfc28d826d0312 0x48415884fb0c1e 0x1ca439885af02a2 0x13fc09040538852))) (q (q (w 0x44c39680530e7a 0xadc11a87230036 0x11442cf8591073e 0xbc03682f507d6) (w 0x1a41c182ef00b6 0x1cac02a874308ee 0x9420280030e52 0xb42ef89130096)) (q (w 0xc401481b3046e 0x168c26d40038472 0x109a00dc5db07ce 0x4c17d40258bae) (w 0x1134071402986da 0x18ac3e5402d887e 0x223c3e687d10063 0x4e41228003005a)))))))) (q (q (q (q (q (q (q (w 0x21cc2ab404b8812 0xa3c14e83710b22 0x1e9c01283e7006a 0x1274014804b0bae) (w 0x10fc22684090272 0xa423b802c8053 0xc07140298006 0x61a01ac43f089a)) (q (w 0xffc02c81f700ea 0x1e4438d87cb0432 0x13743de87cd0f76 0x32400d84d702c6) (w 0xf9c1f483710b46 0x223c23b82f7093a 0x91401485db006a 0x4e4001842908a2))) (q (q (w 0xc3de401b8812 0x1f441c880308053 0x91400180e30f9a 0x11e4239895b0de2) (w 0xc609c84090932 0xe24016401b8036 0x127423b80e2805b 0x113420481390006)) (q (w 0x940254035887e 0xb400d833706e2 0x11341d980030926 0xc401a8031087e) (w 0x11dc479801a805b 0x4e422482790efa 0x1f2200dc02d0812 0x4c00b83370566)))) (q (q (q (w 0xc61c980bf0d5a 0xa414b83470739 0x126437884730062 0x4e4016801b12b6) (w 0x34200dc2410812 0x90c00d402988e6 0x223401780e28037 0x4e420480290036)) (q (w 0xc397401b8006 0x264410f86228053 0x264402880dc805b 0xc6204849c805f) (w 0xfc201ac5f11125 0x111c29f404b85f6 0xc623c803080a7 0xf1202ac05d0d91))) (q (q (w 0x36c18d40598b8e 0x13f42ce85f70bf2 0x20ba02dc8e30a8a 0x20a2032c01d0b6a) (w 0x3402a406789ea 0x1b61c580bd002e 0x19e2039c44701ed 0x14c40b5407585e6)) (q (w 0x14a4280857480fb 0x20e00380b080ff 0x2322043c3610921 0x14a4002408d871a) (w 0x207c48682fa800b 0x264401782f88123 0xdb43848612812f 0x120c012409986e2))))) (q (q (q (q (w 0x175c04540258a96 0x20e0078082813f 0x8ca057c5f703d1 0x5bc2cd80b3117e) (w 0x1fc2059c5dd09fa 0x1fb205ac7a309ee 0x19e0ed879f00ce 0x192024c04906b1)) (q (w 0x111c09240658b5e 0x2f620588488173 0xf2018c1390061 0x1014034403d8bee) (w 0x23627f808c80d3 0x26203ac40500e9 0xbc01640998906 0x1eec27287c4805b))) (q (q (w 0x2fe0ec8000805f 0x1cba064c62f0f95 0x1d12066c237017e 0x662068c7490c5e) (w 0x2fe00080bf019a 0x36639780cd8072 0x36411e86290e91 0x23844c040d9803a)) (q (w 0xe408f874b00b6 0x2fc253816701b2 0x1d2a06cc00109ba 0x7406dc7490c52) (w 0x62c06e40cd819a 0x137406c80cd0fba 0x33600080bf072a 0x126294804902cd)))) (q (q (q (w 0x64a06cc01d0829 0x18a406c40dd8272 0x7431487ce81b3 0xb3400240d981b2) (w 0x3415a8990800b 0x38e35880170026 0x137407188e10fa1 0x11425380bf0002)) (q (w 0x77406b40e781b2 0x1f4206bc56f09a6 0x142c580d70a8a 0x426e80e70a52) (w 0x33425380bf072a 0x994342400581b2 0x1ed40be875f0776 0x15142b540d79062))) (q (q (w 0x52c214844f01ae 0xb3429481670092 0x8d42ee81a901c6 0x1784032801d000a) (w 0x426e83f50742 0x33425380bf072a 0x11a002c0d9008a 0x140d780478bee)) (q (w 0x11c3e880d9017e 0x1605f80d9000a 0x1f1427380390f21 0x1405f80010e5e) (w 0x139c49587a08093 0x18a440e40659036 0xf403280c5019b 0x124002801d0002)))))) (q (q (q (q (q (w 0x59c0c7808c8093 0x2fc01c874880cb 0x1440d84e70f42 0x1cfa062c01d0002) (w 0x59c08340d7800a 0x235c2a582010372 0x3661ca852b10ea 0x364082811f0ee1)) (q (w 0x1a2a073c4e709ba 0x34c18a8211031a 0x341bc82b3006e 0x11f40358337002e) (w 0x3641ca806508f6 0x53407384dd09ce 0x1d2c06c80e10e56 0x1405f84dd07a2))) (q (q (w 0x35c273872f0092 0x19606286290002 0x1ae166852903f5 0xe411f847b020d) (w 0x139c31480dd00d6 0xe5400084dd07a2 0x3140248005017e 0x2072069c0650822)) (q (w 0x1ac31480f508f6 0x19420880d301ba 0xf440028049018a 0x2fc1ca800109ba) (w 0x2fc01c8116800b 0x126002800101aa 0x1e82032c0a70fb9 0x79a035c81309de)))) (q (q (q (w 0x11401c84dd00ca 0xe403540c5872a 0x1d2a01cc0c50c52 0x1d24394862900ca) (w 0x426e801d0072 0x12400280bf072a 0x38c2768694800b 0x21d41c3839102ae)) (q (w 0x186426e8545008e 0x8c43104039833a 0x11d40c8817907de 0x1c00680230bee) (w 0x15d41c3839105ba 0x80429580fb02aa 0x66c01c85b30342 0x81c03f402389ba))) (q (q (w 0x68407a80398722 0xb410d40498b66 0x55a016c5450166 0x68402484e50072) (w 0x11ec23a802d0b66 0x1141e8810501c2 0xecc00080050046 0x140178000805b)) (q (w 0xe404b870a8073 0x400283d108f6 0x7844374039805a 0x16c47186230436) (w 0xe401780450a8a 0x41d98023005a 0x8dc0494023800a 0x1401185e100ce))))) (q (q (q (q (w 0x18a449540238002 0xb6011801d0346 0x18a43f784f70f41 0x400e8005005a) (w 0x14000802d016a 0x32c02540018046 0x23d200ec5df001e 0xbf2011c5d708f2)) (q (w 0x4ac49b402d89f6 0xdc4378648805f 0x12619780ae8073 0x12e39c82390f7d) (w 0x23ea02dc47b024d 0x260a032c43d08ea 0x111c429406784e2 0x384437825880d7))) (q (q (w 0x10c1894037806e 0x11e4082405180a2 0x13ec179831880ff 0x1a405684588127) (w 0x113c006406988ee 0x4d4220888f093e 0x2be00180da812f 0x2ce12686e10949)) (q (w 0x35440e87a3102a 0x2ce0598812816b 0x2f40b185930465 0xb841f283e3016a) (w 0x8e406d40b58bbe 0xbbc03440bf8006 0x20f2034c327065e 0x1734089821d0dc6)))) (q (q (q (w 0x1cfc39b873d04ca 0x52c3a489830e46 0x2e41aa84dd0ac6 0x814151807d011a) (w 0x125c00682e10a76 0x2ac311807f11b6 0x2fc1468479007a 0x8d411c809700d2)) (q (w 0xc20285df0126 0x1fe2034c00b072a 0x1f2049c5cf0b9a 0x1439c407d840a) (w 0xb409640978e6e 0x1c2088061122a 0x1a404b82cf064e 0x122c05b82fc805b))) (q (q (w 0x2e4223802f12ba 0xc9c195802d0816 0x1a4003800b072a 0xf4473800c805b) (w 0x13ec48a40ab851a 0x25741e382fd0042 0x1c1ca800d087a 0x19e2010c2d30816)) (q (w 0x37406d40c585e2 0xc055800706f2 0x102c1698021018a 0xc4c03080ae8043) (w 0xe5420582d30042 0x8e404b40218156 0x1a4016802100c3 0x143bf40218bce))))))) (q (q (q (q (q (q (w 0x239c4b040058efa 0x179c05f828d007a 0x54008805c805b 0x146c31480b480bb) (w 0xa7c48c84cf0ae2 0x26c4c18889054e 0x43c19485930142 0x2f423c83c700b2)) (q (w 0x111c02982cb07da 0x10141ca83a70172 0x15c202cc4c100ba 0xd341a7849f054e) (w 0x24640b880510ab6 0x33c2928327072a 0x14620283ed0b4e 0xa2404785310055))) (q (q (w 0x144015c2850246 0xc9c1ca80cf0a4a 0xae193802a80a3 0x130406a80b30f41) (w 0x17241e380a100b2 0xc3c28d83530b52 0x220c2b885190572 0xf7c26781a5011a)) (q (w 0xb84195800302ee 0x260c48c81631112 0x101441d802b046a 0x84c0658395075e) (w 0x17426080510652 0x1cfa015c2370bbe 0x206a028c23909f6 0x1f403f8003019a)))) (q (q (q (w 0x2462001c05d00a2 0x22242d382b30086 0xbcc42380751146 0x14403e81230006) (w 0xe02e8405072a 0xc06780cb0651 0x1aa001c05d0056 0x43fa402b8816)) (q (w 0x8d408440438ff2 0x112c029802b0272 0x31c04b40518816 0xca4060809680b3) (w 0x144002805100b2 0x5dc0f2866c800b 0x8dc05b868b017a 0x20c00a82130756))) (q (q (w 0x122c14682350162 0x14c015802f0272 0x102c22580b9088e 0xcac001800500c2) (w 0xec4010802d064e 0xe11c87350bce 0x122002c55111c9 0x77c30f40158bae)) (q (w 0x11fc04840218a9a 0x1634457402b865e 0xbe04c8030805b 0x260a024c26f1305) (w 0x89c4c140518452 0x1662e1898280a7 0x91a02ec5c71305 0x8540ae4061842a))))) (q (q (q (q (w 0x1ae10a816080d3 0x260a01fc03f1305 0x210c4c1407584ee 0x20e051898280fb) (w 0x1b2046c4090055 0x1dc00a406d8706 0x11e424e88db00da 0x17dc23f861c802b)) (q (w 0xd2447d406d8bae 0x3e2018c4790062 0xffc39b404f809e 0x1dc0ad87e280ef) (w 0x18e09b806280ef 0x2463de80010f7d 0xd4c42640978f82 0x19e02c806700fa))) (q (q (w 0x15c203ec52b0ae1 0x8140e440998692 0xbe204802e8137 0xaa050c5f10369) (w 0x101400a402b8bae 0xc62048030802b 0x72051c28f071d 0x175c046401d875e)) (q (w 0x2ae0bd8174811b 0x1a2057c17b02ed 0x5ec035406982f6 0x1860bd806080d7) (w 0x142058c06b1089 0x2ac422405180ba 0x238c2a2859d09b6 0x6fc013806880bb)))) (q (q (q (w 0xe4429484bd06b2 0x7e2eb801e804f 0x183401f83490041 0x1642f8852d0142) (w 0xd600f80348043 0xbec20b80c30221 0x15ec0bf402b8056 0x10d40fa85e30afa)) (q (w 0x54427785ad014a 0xc143a7403f87fa 0xdc498809d015e 0x114035809b01c2) (w 0x17c4051884500aa 0xd542bc80671276 0x1f0a02cc52d07ba 0x2bc1828059007e))) (q (q (w 0xdc04e80e11262 0xd54033806b0136 0x28c296857907ba 0x1ef402a80450be2) (w 0x24c404e80af060a 0x1ac04d80e1006e 0xf742bc8355108a 0xd445c852d00ce)) (q (w 0x28c022801f00aa 0x18202cc5d70be2 0x26c038839900c6 0x211410285e100d6) (w 0x14bc22284430056 0x27c07280830236 0x5c23f87a711c6 0x28c00f808500b2)))))) (q (q (q (q (q (w 0x17c42f08055090a 0x11401a80250bae 0x1ef401f874e802f 0x22e449d802b908a) (w 0x1114221802a807f 0x3423f809f0236 0xd401287c3007e 0x640258017008a)) (q (w 0x11fc072402b8e1a 0x17c283403f8be2 0x15d409e804107ca 0xd5404781290466) (w 0x15e405480af0692 0x8e442280f107ba 0x28c00f806f051a 0x34296803b090a))) (q (q (w 0x17c42f0802b007e 0x11401a80250bae 0x6402580170012 0x11fc04f40098e1a) (w 0x2403a8021001a 0x5c02280250bae 0x2638680190096 0x7c053809907b9)) (q (w 0x1b4006802b8a5a 0x9400b80090a8a 0x1c3402280190096 0x1b401580128013) (w 0x26a006c0250a8a 0x3c41aa80370162 0x8449d83dd0af2 0x121401a832b0a5a)))) (q (q (q (w 0x7c2eb85f10146 0x7e42328086802f 0x1bcc36f86cd02a6 0x1be437b86fd03ea) (w 0x128c2e685b10bc6 0xa0c10b874f0232 0xcc0d989270f8a 0x20c2f880e5001a)) (q (w 0x175c48683f30f4e 0x27c08d84450852 0x3943de807908fe 0x27c08d84430be2) (w 0x18b400b801308fe 0x24003800f004a 0x11400c804b006a 0x1c3431887d50e1a))) (q (q (w 0x1c3431687d1000f 0x18b4003874b0472 0x18cc2f340078e1a 0x12a003c0070e1a) (w 0xa400380190036 0x8c4874009800e 0x1c02006c5d708f2 0x24068400f89f2)) (q (w 0x56416b802c8027 0x243e740178a6e 0xdd400640198192 0xe9c20080ad0c46) (w 0x8e4009400d88f2 0x1ea00cc0190027 0x1c397802f011a 0x6c018872e8037))))) (q (q (q (q (w 0x244003401b800e 0x141a00dc01b003f 0xe1c2a5857300fa 0x1cc032807a8043) (w 0x1cbc011c40d0272 0x239c00380190036 0x8a012c0070032 0x3844ab82050042)) (q (w 0x6400385e1004a 0x25a00dc8450036 0x6c246883308f2 0x1c62010c0070032) (w 0x175402e84db009a 0x238c2ce85450e12 0x14c42b8402588f2 0xbdc03d80298722))) (q (q (w 0xa3c102801f004a 0x1c023802101c2 0x7e00c801b0a8a 0x1254154806100a5) (w 0x15c41a783cd078a 0x23c223839100ae 0x167c2fc807b008a 0x20cc04080050b1a)) (q (w 0x164228545008e 0x11ec030840d1211 0x2114023807b070e 0x1784003801b003e) (w 0xf0c02d40218032 0x1684028829f093a 0x1242b888e30382 0x1ec010838708f6)))) (q (q (q (w 0x1407082050052 0x6c0238545003e 0x1600c80070bc2 0x4402a401b8472) (w 0x13c38c400b8016 0x141c00b8055019e 0x2c03f85310aea 0x222c00e859f0b42)) (q (w 0x1ec1c885d908f2 0x4601e828d11ce 0x4402580010e6d 0x1c00285e1108a) (w 0x2a008c01b0032 0x2e23c807f003a 0x41430b86df0239 0x7cc3be86f70112))) (q (q (w 0x12c04980430002 0x211410288910016 0xc00d80770022 0xa3447385d90aba) (w 0x60038019000a 0x163422382d5004d 0x141c2ba400b8b3a 0x394045800b0a62)) (q (w 0xe4404a80450bb2 0xf414688e700f6 0x5e06f873e8023 0x2c283401b8a76) (w 0x116c00d861f1106 0x1bdc30b86df0022 0xc422889103e6 0x8c05d80930aba))))))))) (q (q (q (q (w 0x254000800d0096 0x6401e88e700f6 0x1414685d90bc2 0x1b7c00b400b800e) (w 0x14ec37b845b0c2e 0x22444881f3020a 0x1140058845040a 0x8c02580930176)) (q (w 0xc04a8001001a 0xa3447385d90aba 0x600c8007000a 0x1bdc0b9861707ad) (w 0xfec01485e30072 0x16ac02580a70b9e 0x1142ce859f0b42 0x3c27b845b08f2))) (q (q (w 0x211441980810cda 0x239c03d80010a8a 0x14001828d007a 0x642ae8009000e) (w 0x1600480da8003 0x2e004889b0f9d 0x400282390002 0xc2ae80128003)) (q (w 0x1600082ff000e 0x1c00080150122 0x64c23d8022801b 0x1f3c397862f0bce) (w 0x400380050012 0xc0054005801a 0x2400380051166 0x1cba002c00105fe)))) (w 0xbfc00c855d0006 0x1c00281390002 0x36e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h64 h92 h96
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2361855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4136,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1221,Z2250,Z3168⟩,⟨Z346,(R (R Z1576 u27 27) u32 32),Z2424,Z3547⟩,⟨Z721,Z1819,Z2686,Z3866⟩,⟨Z1001,Z2035,(R u57 Z2925 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4157,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1311 u28 28),(R u37 Z2287 37),(R Z3260 u128 128)⟩,⟨Z459,(R u96 (R u92 Z1643 92) 96),Z2488,Z3641⟩,⟨(R (R Z803 u12 12) u32 32),(R u37 Z1879 37),Z2771,Z3916⟩,⟨(R u85 Z1064 85),(R u57 Z2067 57),(R u121 Z2941 121),Z4032⟩⟩,⟨⟨(R u65 Z116 65),(R u96 (R u92 Z1432 92) 96),Z2359,Z3323⟩,⟨Z541,Z1727,Z2594,Z3742⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),Z2830,(R Z3934 u12 12)⟩,⟨(R u85 Z1109 85),Z2143,(R u121 Z2978 121),(R Z4056 u27 27)⟩⟩,⟨⟨Z182,Z1517,Z2388,Z3471⟩,⟨(R Z643 u5 5),Z1765,Z2649,Z3786⟩,⟨Z933,(R u37 Z1961 37),Z2882,(R Z3965 u27 27)⟩,⟨(R u85 Z1166 85),Z2205,Z3052,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1228 96),Z2256,Z3183⟩,⟨Z360,(R u96 Z1584 96),Z2430,Z3596⟩,⟨Z745,Z1842,Z2699,Z3874⟩,⟨(R Z1015 u28 28),Z2046,(R u57 Z2929 57),Z4010⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4162,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1339,Z2329,(R u64 Z3265 64)⟩,⟨Z489,(R (R u96 Z1656 96) u128 128),Z2537,Z3658⟩,⟨Z810,(R u101 Z1890 101),Z2791,(R Z3921 u12 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),(R u121 Z2945 121),Z4038⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1456 21),Z2367,Z3331⟩,⟨Z547,Z1735,Z2616,Z3756⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1933 101),Z2839,(R Z3938 u12 12)⟩,⟨Z1128,Z2166,Z2998,(R Z4060 u27 27)⟩⟩,⟨⟨Z193,(R u96 Z1530 96),Z2395,Z3506⟩,⟨Z654,Z1782,Z2658,Z3817⟩,⟨Z946,(R u37 Z1972 37),Z2897,Z3974⟩,⟨(R u85 Z1170 85),Z2218,(R u57 Z3112 57),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1274 121),Z2267,(R Z3207 u128 128)⟩,⟨Z400,(R u96 Z1589 96),Z2457,Z3609⟩,⟨Z772,Z1865,(R u37 (R u21 Z2720 21) 37),Z3888⟩,⟨Z1038,Z2051,(R u121 Z2933 121),(R Z4018 u27 27)⟩⟩,⟨⟨⟨Z87,Z4167,Z87,Z87⟩,(R u92 Z1376 92),Z2340,(R u64 Z3276 64)⟩,⟨Z506,(R u37 (R u1 Z1678 1) 37),Z2565,Z3668⟩,⟨(R u96 Z817 96),(R u101 Z1896 101),Z2795,(R Z3926 u12 12)⟩,⟨(R u21 Z1080 21),(R u121 Z2109 121),(R u57 Z2950 57),Z4046⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),Z2371,Z3375⟩,⟨Z559,Z1752,Z2641,Z3765⟩,⟨Z898,(R u101 Z1938 101),Z2849,Z3949⟩,⟨(R u21 Z1132 21),Z2170,(R u57 Z3011 57),(R Z4064 u27 27)⟩⟩,⟨⟨(R Z295 u69 69),(R u96 Z1539 96),Z2406,Z3517⟩,⟨(R Z666 u69 69),Z1797,Z2664,Z3830⟩,⟨Z979,(R u101 Z1987 101),(R Z2909 u128 128),Z3982⟩,⟨Z1189,Z2222,(R u121 Z3132 121),Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4150,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1296,Z2276,Z3211⟩,⟨(R u1 Z408 1),Z1598,(R Z2484 u128 128),Z3632⟩,⟨Z781,Z1869,(R u101 (R u85 Z2746 85) 101),Z3897⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2056,(R u121 Z2937 121),Z4026⟩⟩,⟨⟨(R u1 Z101 1),(R u96 (R u92 Z1426 92) 96),Z2348,Z3318⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),Z2590,Z3712⟩,⟨(R u96 Z822 96),Z1905,Z2802,(R Z3930 u12 12)⟩,⟨(R u85 Z1103 85),Z2139,(R u57 Z2955 57),(R Z4052 u27 27)⟩⟩,⟨⟨Z160,Z1496,Z2380,Z3427⟩,⟨(R u92 Z610 92),Z1758,Z2645,Z3776⟩,⟨Z928,Z1957,Z2856,Z3955⟩,⟨(R u21 Z1142 21),Z2193,(R u121 Z3038 121),Z4088⟩⟩,⟨⟨(R Z323 u5 5),Z1546,Z2414,Z3525⟩,⟨Z700,Z1813,Z2674,Z3859⟩,⟨Z988,(R u101 Z1999 101),(R u57 Z2918 57),Z3992⟩,⟨(R Z1206 u32 32),Z2229,(R u121 Z3144 121),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4137,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u96 Z1222 96),Z2251,(R u64 Z3173 64)⟩,⟨(R Z349 u69 69),(R (R Z1578 u27 27) u32 32),Z2425,Z3564⟩,⟨Z723,Z1822,Z2692,Z3868⟩,⟨(R Z1011 u28 28),Z2042,(R u57 Z2926 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4158,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1312 u28 28),(R u37 Z2290 37),(R Z3261 u128 128)⟩,⟨Z469,(R u96 (R u92 Z1644 92) 96),(R u57 Z2490 57),Z3649⟩,⟨Z804,(R u37 Z1885 37),Z2777,(R Z3918 u12 12)⟩,⟨(R u85 Z1065 85),(R u57 Z2070 57),(R u121 Z2942 121),Z4033⟩⟩,⟨⟨(R u65 Z117 65),(R u96 (R u92 Z1437 92) 96),Z2361,Z3325⟩,⟨Z542,Z1729,Z2606,Z3746⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1912 37),Z2832,(R Z3935 u12 12)⟩,⟨(R u85 Z1110 85),Z2156,(R u121 Z2979 121),(R Z4057 u27 27)⟩⟩,⟨⟨Z185,Z1518,Z2389,Z3475⟩,⟨Z647,Z1770,Z2651,Z3792⟩,⟨Z936,(R u37 Z1969 37),Z2886,Z3969⟩,⟨(R u85 Z1167 85),Z2207,(R Z3076 u28 28),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1235,Z2260,Z3204⟩,⟨Z372,(R u96 Z1585 96),Z2434,Z3598⟩,⟨Z748,Z1843,(R u37 (R u21 Z2710 21) 37),Z3875⟩,⟨Z1016,Z2048,(R u121 Z2930 121),Z4012⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4163,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1369 92),Z2330,(R u64 Z3269 64)⟩,⟨Z492,(R u37 (R u1 Z1666 1) 37),Z2541,Z3661⟩,⟨(R u96 Z813 96),(R u101 Z1891 101),Z2792,(R Z3922 u12 12)⟩,⟨Z1076,(R u121 Z2100 121),(R u57 Z2947 57),Z4041⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1462 21),Z2368,Z3339⟩,⟨Z554,Z1749,Z2618,Z3757⟩,⟨Z883,(R u101 Z1934 101),Z2840,(R Z3939 u12 12)⟩,⟨Z1129,Z2167,(R u57 Z3000 57),(R Z4061 u27 27)⟩⟩,⟨⟨(R Z272 u5 5),Z1533,Z2399,Z3509⟩,⟨Z660,Z1785,Z2660,Z3823⟩,⟨(R Z962 u27 27),(R u37 Z1973 37),(R Z2906 u128 128),Z3977⟩,⟨(R u85 Z1171 85),Z2219,(R u57 Z3117 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1277 121),Z2272,(R Z3208 u128 128)⟩,⟨Z402,Z1592,Z2463,Z3612⟩,⟨Z773,Z1866,(R u101 (R u85 Z2736 85) 101),Z3892⟩,⟨(R u21 Z1044 21),Z2052,(R u121 Z2934 121),Z4021⟩⟩,⟨⟨Z88,Z1393,Z2341,(R u64 Z3281 64)⟩,⟨Z508,(R u101 (R u65 Z1692 65) 101),Z2567,Z3670⟩,⟨Z818,(R u101 Z1898 101),Z2796,(R Z3927 u12 12)⟩,⟨(R u21 Z1081 21),Z2117,(R u57 Z2951 57),Z4047⟩⟩,⟨⟨Z141,(R u85 Z1481 85),Z2372,Z3385⟩,⟨Z560,Z1753,Z2642,Z3769⟩,⟨Z903,(R u101 Z1939 101),Z2850,Z3952⟩,⟨(R u21 Z1133 21),Z2188,(R u57 Z3013 57),Z4080⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1541 96),Z2409,Z3519⟩,⟨(R Z670 u69 69),Z1799,Z2665,Z3833⟩,⟨Z980,(R u101 Z1995 101),(R Z2910 u128 128),Z3984⟩,⟨Z1194,Z2223,(R u121 Z3137 121),Z4115⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,Z1305,(R u37 Z2278 37),Z3237⟩,⟨(R u65 Z434 65),Z1599,(R Z2485 u128 128),Z3635⟩,⟨Z786,Z1870,Z2753,(R Z3902 u27 27)⟩,⟨(R u85 Z1060 85),Z2057,(R u121 Z2938 121),Z4027⟩⟩,⟨⟨(R u1 Z102 1),(R u96 (R u92 Z1427 92) 96),Z2353,Z3319⟩,⟨Z525,Z1712,Z2591,Z3713⟩,⟨(R u96 Z823 96),(R u37 Z1906 37),Z2806,(R Z3931 u12 12)⟩,⟨(R u85 Z1106 85),Z2140,(R u57 Z2956 57),(R Z4053 u27 27)⟩⟩,⟨⟨(R Z163 u12 12),Z1500,Z2382,Z3445⟩,⟨(R u92 Z611 92),Z1759,Z2646,Z3780⟩,⟨Z929,Z1958,Z2858,Z3957⟩,⟨Z1154,Z2194,(R u121 Z3039 121),Z4090⟩⟩,⟨⟨Z332,Z1553,Z2416,Z3534⟩,⟨Z718,Z1814,Z2679,Z3862⟩,⟨Z989,(R u101 Z2000 101),(R u57 Z2921 57),Z3994⟩,⟨Z1215,Z2231,Z3155,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4138,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z1223 96),Z2254,(R u64 Z3174 64)⟩,⟨(R Z352 u69 69),(R u96 Z1580 96),Z2427,Z3569⟩,⟨Z731,Z1825,Z2695,Z3871⟩,⟨(R Z1013 u28 28),Z2043,(R u57 Z2927 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4160,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1314 u28 28),(R u101 Z2304 101),(R Z3262 u128 128)⟩,⟨Z478,(R u96 Z1646 96),Z2511,Z3651⟩,⟨Z807,(R u37 (R Z1888 u5 5) 37),Z2778,(R Z3919 u12 12)⟩,⟨(R u85 Z1066 85),(R u57 Z2074 57),(R u121 Z2943 121),(R Z4034 u27 27)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u92 Z1439 92) 96),Z2365,Z3327⟩,⟨Z544,Z1732,Z2610,Z3749⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1913 37),Z2837,(R Z3936 u12 12)⟩,⟨(R u85 Z1111 85),Z2164,(R u121 Z2980 121),(R Z4058 u27 27)⟩⟩,⟨⟨Z187,Z1519,Z2391,Z3500⟩,⟨Z648,Z1773,Z2655,Z3811⟩,⟨Z942,(R u37 Z1970 37),Z2888,Z3972⟩,⟨(R u85 Z1168 85),Z2214,Z3105,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1242 57),Z2262,(R Z3205 u128 128)⟩,⟨Z375,(R u96 Z1586 96),Z2435,Z3601⟩,⟨Z751,Z1844,(R u37 (R u21 Z2716 21) 37),Z3880⟩,⟨(R u92 Z1023 92),Z2049,(R u121 Z2931 121),Z4016⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4164,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1372 92),Z2335,(R u64 Z3270 64)⟩,⟨Z500,(R u37 (R u1 Z1672 1) 37),Z2562,Z3663⟩,⟨(R u96 Z815 96),(R u101 Z1892 101),Z2793,(R Z3923 u12 12)⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),(R u57 Z2948 57),Z4042⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1467 21),Z2369,Z3341⟩,⟨Z557,Z1750,Z2619,Z3762⟩,⟨Z894,(R u101 Z1936 101),Z2841,Z3940⟩,⟨(R u21 Z1130 21),Z2168,(R u57 Z3001 57),(R Z4062 u27 27)⟩⟩,⟨⟨Z287,Z1536,Z2400,Z3512⟩,⟨Z663,Z1788,Z2661,Z3825⟩,⟨Z969,(R u101 Z1985 101),(R Z2907 u128 128),Z3979⟩,⟨Z1182,Z2220,(R u57 Z3124 57),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1288,Z2273,Z3209⟩,⟨Z404,Z1596,Z2468,Z3613⟩,⟨Z775,Z1867,(R u101 (R u85 Z2742 85) 101),(R Z3895 u12 12)⟩,⟨(R u21 Z1046 21),Z2054,(R u121 Z2935 121),Z4022⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R u92 Z1421 92) 96),Z2342,(R u64 (R Z3288 u32 32) 64)⟩,⟨Z509,(R u101 (R u65 Z1698 65) 101),Z2588,Z3690⟩,⟨(R u96 Z819 96),(R u101 Z1901 101),Z2797,(R Z3928 u12 12)⟩,⟨(R u21 Z1085 21),Z2135,(R u57 Z2952 57),Z4049⟩⟩,⟨⟨Z151,(R u85 Z1487 85),Z2374,Z3399⟩,⟨Z598,Z1755,Z2643,Z3773⟩,⟨Z922,(R u101 Z1940 101),Z2852,Z3953⟩,⟨(R u21 Z1140 21),Z2191,(R u121 Z3036 121),Z4082⟩⟩,⟨⟨(R Z297 u69 69),(R u96 Z1542 96),Z2411,Z3521⟩,⟨Z681,Z1800,Z2666,Z3854⟩,⟨Z983,(R u101 Z1996 101),(R Z2911 u128 128),(R Z3985 u27 27)⟩,⟨Z1195,Z2226,(R u121 Z3138 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4153,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1309 u28 28),(R u37 Z2284 37),(R Z3258 u128 128)⟩,⟨(R u65 Z443 65),(R u96 (R u92 Z1633 92) 96),(R Z2486 u128 128),Z3637⟩,⟨Z792,(R u37 Z1873 37),Z2766,Z3906⟩,⟨(R u85 Z1061 85),Z2060,(R u121 Z2939 121),Z4030⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1428 92),Z2356,Z3321⟩,⟨Z530,Z1723,Z2592,Z3715⟩,⟨Z825,(R u37 Z1907 37),Z2823,(R Z3932 u12 12)⟩,⟨(R u85 Z1107 85),Z2141,(R u121 Z2973 121),(R Z4054 u27 27)⟩⟩,⟨⟨Z172,Z1506,Z2383,Z3449⟩,⟨Z613,Z1760,Z2647,Z3783⟩,⟨Z930,(R u37 Z1959 37),Z2859,Z3959⟩,⟨(R u85 Z1156 85),Z2195,(R u121 Z3040 121),Z4096⟩⟩,⟨⟨Z334,Z1573,Z2418,Z3543⟩,⟨Z719,Z1817,Z2680,Z3863⟩,⟨Z990,Z2011,(R u57 Z2922 57),Z3996⟩,⟨(R u96 Z1216 96),Z2235,Z3158,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4139,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1226 96),Z2255,Z3178⟩,⟨Z353,(R u96 Z1583 96),Z2428,Z3570⟩,⟨Z742,Z1839,Z2697,Z3872⟩,⟨(R Z1014 u28 28),Z2045,(R u57 Z2928 57),Z4008⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4161,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1326 92),Z2325,Z3263⟩,⟨Z479,(R u96 (R u92 Z1649 92) 96),(R u121 Z2516 121),Z3653⟩,⟨(R u96 Z809 96),(R u101 Z1889 101),Z2790,(R Z3920 u12 12)⟩,⟨(R u85 Z1069 85),(R u121 Z2093 121),(R u121 Z2944 121),Z4037⟩⟩,⟨⟨(R u65 Z125 65),(R u92 Z1444 92),Z2366,Z3328⟩,⟨Z546,Z1734,Z2615,Z3752⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),Z2838,(R Z3937 u12 12)⟩,⟨(R u85 Z1112 85),Z2165,(R u121 Z2982 121),(R Z4059 u27 27)⟩⟩,⟨⟨Z192,(R Z1524 u32 32),Z2394,Z3501⟩,⟨Z651,Z1774,Z2656,Z3813⟩,⟨Z943,(R u37 Z1971 37),Z2889,Z3973⟩,⟨(R u85 Z1169 85),Z2217,(R u57 Z3111 57),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1245 57),Z2264,(R Z3206 u128 128)⟩,⟨Z377,(R u96 Z1588 96),(R u64 Z2451 64),Z3604⟩,⟨Z757,Z1847,(R u37 (R u21 Z2719 21) 37),Z3881⟩,⟨(R u92 Z1026 92),Z2050,(R u121 Z2932 121),Z4017⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4165,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1373 92),Z2336,(R u64 Z3275 64)⟩,⟨Z503,(R u37 (R u1 Z1677 1) 37),Z2563,Z3665⟩,⟨Z816,(R u101 Z1895 101),Z2794,(R (R Z3924 u12 12) u27 27)⟩,⟨(R u21 Z1078 21),(R u121 Z2106 121),(R u57 Z2949 57),Z4043⟩⟩,⟨⟨(R u65 Z129 65),Z1470,Z2370,Z3351⟩,⟨Z558,Z1751,Z2639,Z3763⟩,⟨Z897,(R u101 Z1937 101),Z2842,(R Z3945 u27 27)⟩,⟨(R u21 Z1131 21),Z2169,(R u57 Z3002 57),(R Z4063 u27 27)⟩⟩,⟨⟨Z293,(R u96 Z1537 96),Z2401,Z3515⟩,⟨(R Z665 u69 69),Z1796,Z2662,Z3829⟩,⟨Z971,(R u101 Z1986 101),Z2908,Z3980⟩,⟨Z1188,Z2221,Z3129,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1294,Z2275,(R Z3210 u128 128)⟩,⟨Z406,Z1597,(R Z2482 u128 128),Z3620⟩,⟨Z777,Z1868,(R u101 (R u85 Z2745 85) 101),Z3896⟩,⟨(R u21 Z1050 21),Z2055,(R u121 Z2936 121),Z4025⟩⟩,⟨⟨(R u1 Z92 1),(R u96 (R u92 Z1425 92) 96),Z2346,Z3317⟩,⟨Z511,(R u101 (R u65 Z1703 65) 101),Z2589,Z3708⟩,⟨(R u96 Z820 96),(R u101 (R Z1904 u69 69) 101),Z2798,(R Z3929 u12 12)⟩,⟨Z1102,Z2138,(R u57 Z2954 57),(R Z4051 u27 27)⟩⟩,⟨⟨Z153,(R u85 Z1490 85),Z2375,Z3424⟩,⟨(R u92 Z607 92),Z1757,Z2644,Z3774⟩,⟨Z925,(R u101 Z1941 101),Z2855,Z3954⟩,⟨(R u21 Z1141 21),Z2192,(R u121 Z3037 121),Z4086⟩⟩,⟨⟨(R Z298 u69 69),Z1544,Z2413,Z3524⟩,⟨Z687,Z1808,Z2667,Z3858⟩,⟨Z985,(R u101 Z1998 101),(R u57 Z2917 57),(R Z3986 u27 27)⟩,⟨Z1201,Z2228,(R u121 Z3143 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4155,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1310 u28 28),(R u37 Z2285 37),(R Z3259 u128 128)⟩,⟨(R u65 Z449 65),(R u96 (R u92 Z1638 92) 96),(R Z2487 u128 128),Z3639⟩,⟨(R (R Z800 u12 12) u32 32),(R u37 Z1875 37),Z2770,Z3914⟩,⟨(R u85 Z1062 85),Z2064,(R u121 Z2940 121),Z4031⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u92 Z1431 92) 96),Z2358,Z3322⟩,⟨(R (R Z533 u12 12) u27 27),Z1726,Z2593,Z3716⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),Z2824,(R Z3933 u12 12)⟩,⟨(R u85 Z1108 85),Z2142,(R u121 Z2977 121),(R Z4055 u27 27)⟩⟩,⟨⟨Z180,Z1507,Z2387,Z3467⟩,⟨Z618,Z1761,Z2648,Z3784⟩,⟨Z931,(R u37 Z1960 37),(R u64 Z2874 64),Z3960⟩,⟨(R u85 Z1157 85),Z2203,(R u121 Z3041 121),Z4098⟩⟩,⟨⟨Z343,(R (R Z1575 u27 27) u32 32),Z2420,Z3546⟩,⟨Z720,Z1818,Z2685,Z3864⟩,⟨Z992,Z2029,(R u57 Z2923 57),Z3998⟩,⟨(R u96 Z1217 96),Z2237,(R u64 Z3161 64),Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
