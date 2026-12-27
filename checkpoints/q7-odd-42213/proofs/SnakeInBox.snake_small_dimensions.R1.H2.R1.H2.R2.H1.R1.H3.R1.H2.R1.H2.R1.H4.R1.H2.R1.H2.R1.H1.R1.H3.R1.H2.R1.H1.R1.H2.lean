import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 88521223381137) (lf 2064632) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117047) (lf 130307766132901)) (node (node (lf 110512261177481) (lf 92369177608216) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826474012186542088) (lf 127007486189767) (lf 139104127590605)) (node (node (lf 99516071190661) (lf 15033720928) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783057) (lf 62128917192783) (lf 141303956185273)) (node (node (lf 1286173) (lf 12885778496) (lf 1286173) (lf 1286173)) (lf 136902151184567) (lf 6510321741) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (lf 1351843) (lf 35738356260897) (lf 1044962122311188646)) (node (node (lf 17043571204103) (lf 86871887822876) (lf 17043571204103) (lf 17043571204103)) (lf 1532077) (lf 119310502109321) (lf 140203773452463)) (node (node (lf 87421443301511) (lf 98967321215016) (lf 87421443301511) (lf 87421443301511)) (lf 12282405043) (lf 123709085556881) (lf 141304224768237)) (node (node (lf 8117414157133615890572) (lf 16107044931) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9150449853405433495704) (lf 6510338079) (lf 3408153))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (lf 99517145063557) (lf 141300197695649) (lf 136904835915977)) (node (node (lf 7674638247921714299016) (lf 17046929436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992677) (lf 1925327) (lf 132507192107217)) (node (node (lf 119307280507029) (lf 105565196386356) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447589) (lf 6375923735) (lf 140204578824383)) (node (node (lf 8191210140627843104918) (lf 17047289928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977629) (lf 53332555735073) (lf 3424553))) (node (node (node (lf 40134926016521) (lf 83572547584016) (lf 40134926016521) (lf 40134926016521)) (lf 127005875314855) (lf 4899512325) (lf 893035)) (node (node (lf 1220629) (lf 16912728094) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 1695823) (lf 2056403)) (node (node (lf 7969822190145161576584) (lf 13423263816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530086) (lf 136903761928345) (lf 141304358969537)) (node (node (lf 53328528777233) (lf 1884267) (lf 53328528777233) (lf 53328528777233)) (lf 139100905971885) (lf 9445746397716005126304) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (lf 123705863938193) (lf 105015911309471) (lf 9003056068993060733092)) (node (node (lf 24740957921293) (lf 10201096216) (lf 24740957921293) (lf 24740957921293)) (lf 128104447402149) (lf 1035941177349128326) (lf 8855504637150434525356)) (node (node (lf 810731505810817156) (lf 1884323) (lf 810731505810817156) (lf 810731505810817156)) (lf 132503030833321) (lf 53331750363153) (lf 1153058410180968632)) (node (node (lf 86322065875085) (lf 16913006656) (lf 86322065875085) (lf 86322065875085)) (lf 106115288703145) (lf 139103322218715) (lf 3260675))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 96718788228421268288241696) (lf 62129454227529)) (node (node (lf 96217938927759) (lf 12215091228) (lf 96217938927759) (lf 96217938927759)) (lf 1532067) (lf 7969930299079227113608) (lf 9372026984762365821102)) (node (node (lf 100615985488007) (lf 13087604776) (lf 100615985488007) (lf 100615985488007)) (lf 12282388627) (lf 132506252353681) (lf 141304224653501)) (node (node (lf 86441664369572614550798358) (lf 2064451) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12685107379) (lf 123710025195679) (lf 3522841))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229502117) (lf 9445602264933595480224) (lf 132506789388489)) (node (node (lf 1204243) (lf 98966650126366) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 7315497029) (lf 132507057856721)) (node (node (lf 119309428007063) (lf 123157382692916) (lf 119309428007063) (lf 119309428007063)) (lf 9002857885867424759972) (lf 794713) (lf 1153061709118423230)) (node (node (lf 18144022470681) (lf 15772418144) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187741) (lf 106390194929471083827036192) (lf 3244331))) (node (node (node (lf 110510650499207) (lf 105562780467216) (lf 110510650499207) (lf 110510650499207)) (lf 127005875298439) (lf 125907840344261) (lf 1925347)) (node (node (lf 3556941843) (lf 12080021539) (lf 3556941843) (lf 3556941843)) (lf 16040583343) (lf 100949364644900102929432590) (lf 1728691)) (node (node (lf 50029859676187) (lf 1491051) (lf 50029859676187) (lf 50029859676187)) (lf 855784546461073558) (lf 136354006106264) (lf 141304224751841)) (node (node (lf 53330676293657) (lf 2064614) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697964) (lf 8634112179769926238370) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 1335431) (lf 1335431)) (lf 123708011454617) (lf 140200551833775) (lf 128108608643239)) (node (node (lf 95118293082253) (lf 125354526933016) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123428) (lf 99135754527523827993837576) (lf 1648378493627121710)) (node (node (lf 1677910035) (lf 16107044899) (lf 1677910035) (lf 1677910035)) (lf 106114751733905) (lf 132505178595529) (lf 9445854496202495295672)) (node (node (lf 103914386137229) (lf 15033172035) (lf 103914386137229) (lf 103914386137229)) (lf 136901614280873) (lf 123709890863261) (lf 3416479))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (lf 55528894308389) (lf 106115691421881) (lf 1621353596925313064)) (node (node (lf 113811198828687) (lf 123155772080156) (lf 113811198828687) (lf 113811198828687)) (lf 7315267629) (lf 8560262142083443753096) (lf 111225898279995991999184976)) (node (node (lf 1253401) (lf 15436415016) (lf 1253401) (lf 1253401)) (lf 31339638464533) (lf 119860928987282) (lf 9445872513900345000124)) (node (node (lf 122606352326807) (lf 123158724870216) (lf 122606352326807) (lf 122606352326807)) (lf 12819325083) (lf 140202699612319) (lf 3522845))) (node (node (node (lf 22541666164743) (lf 3506545) (lf 22541666164743) (lf 22541666164743)) (lf 8412490009117514285188) (lf 581699) (lf 128108474212521)) (node (node (lf 10134659219) (lf 109961766567966) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 15906513101) (lf 9445818464107210014896)) (node (node (lf 119309428007061) (lf 15772057652) (lf 119309428007061) (lf 119309428007061)) (lf 9002857885867424645268) (lf 6510288921) (lf 70926084087873)) (node (node (lf 35736342749209) (lf 17047486560) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021021) (lf 123710025179297) (lf 3440941))) (node (node (node (lf 84122371432581) (lf 15771762704) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 918844288368394372) (lf 62129722662957)) (node (node (lf 3556974613) (lf 12885426211) (lf 3556974613) (lf 3556974613)) (lf 62125695688745) (lf 14966972615) (lf 16712114357)) (node (node (lf 120407194837147) (lf 2064566) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 14967070931) (lf 141304224555201)) (node (node (lf 106113677910173) (lf 2031851) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244511) (lf 59930162274341) (lf 3506497)))) (node (node (node (node (lf 873787397950718084) (lf 3473749) (lf 873787397950718084) (lf 873787397950718084)) (lf 8265006124671624741008) (lf 9371810785588751548590) (lf 127008828350631)) (node (node (lf 112711552966797) (lf 131951596797976) (lf 112711552966797) (lf 112711552966797)) (lf 385069) (lf 119311039013063) (lf 140203907735759)) (node (node (lf 2080563219) (lf 2064419) (lf 2080563219) (lf 2080563219)) (lf 8855234388183685070992) (lf 123709085556937) (lf 17114816731)) (node (node (lf 8117288054694580748428) (lf 1884227) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136902151184537) (lf 1135028616763637916) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3391845) (lf 11208302727) (lf 11208302727)) (lf 88255274378863047984037892) (lf 106115557171377) (lf 128108608659625)) (node (node (lf 26939175837705) (lf 15771861020) (lf 26939175837705) (lf 26939175837705)) (lf 11879686309) (lf 1794253) (lf 111225898279995991730552880)) (node (node (lf 84628054252200188107210760) (lf 16644374568) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1387141674337476628) (lf 186923151458324) (lf 141304358985919)) (node (node (lf 122606218043535) (lf 15772221512) (lf 122606218043535) (lf 122606218043535)) (lf 9224227824150620029082) (lf 1144036915530023070) (lf 3227943))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (lf 1324083581831888902) (lf 1859779) (lf 136904835670185)) (node (node (lf 14161207443) (lf 10604077086) (lf 14161207443) (lf 14161207443)) (lf 11879702695) (lf 13758931085) (lf 2007267)) (node (node (lf 6789122479188201341064) (lf 17047126068) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 53332287234073) (lf 141304359002337)) (node (node (lf 53330676293663) (lf 131956697071716) (lf 53330676293663) (lf 53330676293663)) (lf 106115557073053) (lf 123709890961569) (lf 3424565))) (node (node (node (lf 110511187370117) (lf 85772107743256) (lf 110511187370117) (lf 110511187370117)) (lf 57727112224777) (lf 5302198343) (lf 132507057823917)) (node (node (lf 99516071190675) (lf 1597603) (lf 99516071190675) (lf 99516071190675)) (lf 62125695639569) (lf 14966972559) (lf 141303956283609)) (node (node (lf 837756402579759250) (lf 109964048269376) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 9224371956933029675162) (lf 9482770506746634698944)) (node (node (lf 123705863954585) (lf 2081003) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 13134568226422339960868) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 2081016) (lf 106113677893785) (lf 106113677893785)) (lf 106115691307167) (lf 9003074085041039229124)) (node (node (lf 110512261243017) (lf 98966247473176) (lf 110512261243017) (lf 110512261243017)) (lf 89464347826477860678582280) (lf 127007083520135) (lf 139104127590573)) (node (node (lf 99516339626117) (lf 15301640227) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607919) (lf 62127843418185) (lf 141303956054201)) (node (node (lf 85837127663781805736280084) (lf 15772155968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107875993) (lf 6510321693) (lf 3219847))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (lf 1368227) (lf 70922862534705) (lf 1071984270166769830)) (node (node (lf 25840603766799) (lf 10940022812) (lf 25840603766799) (lf 25840603766799)) (lf 1925293) (lf 128107668971721) (lf 131407143362735)) (node (node (lf 100615985504407) (lf 12215189544) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 132506252353737) (lf 141304224768221)) (node (node (lf 1302559) (lf 16107724912) (lf 1302559) (lf 1302559)) (lf 9150449853405299277976) (lf 6376087583) (lf 3424537))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (lf 125906229469349) (lf 7121298999747529801888) (lf 136904835915945)) (node (node (lf 7674638256168252850316) (lf 10603487262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611185293) (lf 1925339) (lf 132507192107185)) (node (node (lf 88520954929289) (lf 12080144436) (lf 88520954929289) (lf 88520954929289)) (lf 101716973625493) (lf 778263) (lf 140203773386943)) (node (node (lf 8191210140627843072142) (lf 125359358771296) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 33538661785629) (lf 106390194929471084095537232) (lf 3457321))) (node (node (node (lf 40134926082057) (lf 92368640737296) (lf 40134926082057) (lf 40134926082057)) (lf 127004935774343) (lf 6778626117) (lf 909419)) (node (node (lf 29138736029715) (lf 17046945822) (lf 29138736029715) (lf 29138736029715)) (lf 11745419407) (lf 5436465223) (lf 2056371)) (node (node (lf 7969822190145161560200) (lf 15033876576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530070) (lf 136354476007624) (lf 141304358904001)) (node (node (lf 53330676293661) (lf 1925350) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971869) (lf 9445746397715736690848) (lf 3326269)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (lf 123708011454621) (lf 140200551866551) (lf 9003074083391570215076)) (node (node (lf 42333143965709) (lf 13087473688) (lf 42333143965709) (lf 42333143965709)) (lf 101716705222823) (lf 1646665) (lf 9298240007368015970476)) (node (node (lf 810733704834072708) (lf 1925155) (lf 810733704834072708) (lf 810733704834072708)) (lf 106114751766673) (lf 62127843385361) (lf 1153058410180837560)) (node (node (lf 103914386186381) (lf 17047224384) (lf 103914386186381) (lf 103914386186381)) (lf 106115288703129) (lf 123709890977949) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (lf 29140078370853) (lf 96718788228421268288176160) (lf 62129454227497)) (node (node (lf 113810124972175) (lf 105563585773596) (lf 113810124972175) (lf 113810124972175)) (lf 1925307) (lf 8560226109437932765320) (lf 1974385)) (node (node (lf 711652314142883974) (lf 109962437656616) (lf 711652314142883974) (lf 711652314142883974)) (lf 6863008549520194945170) (lf 8855446076609906966728) (lf 139104127525053)) (node (node (lf 86441664369572614550765582) (lf 2064579) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12685107355) (lf 140202833862863) (lf 3326235))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 9445602264933327044768) (lf 132506789388457)) (node (node (lf 1543675923) (lf 12215107614) (lf 1543675923) (lf 1543675923)) (lf 15906218125) (lf 5167947789) (lf 132507057856689)) (node (node (lf 119307817394325) (lf 125356405981236) (lf 119307817394325) (lf 119307817394325)) (lf 9002857885867424759956) (lf 729161) (lf 1153061708313116862)) (node (node (lf 35736342749213) (lf 131956428636256) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472891) (lf 106390194929469984315408416) (lf 3260715))) (node (node (node (lf 92919001325703) (lf 109960827043856) (lf 92919001325703) (lf 92919001325703)) (lf 6715398561535624495238) (lf 112713432342661) (lf 2056427)) (node (node (lf 29139004497941) (lf 12080930868) (lf 29139004497941) (lf 29139004497941)) (lf 16040452239) (lf 14027448519) (lf 1126034062429536434)) (node (node (lf 10404369013426501156891) (lf 1925302) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1515577) (lf 6241869851) (lf 141304224751809)) (node (node (lf 53330676293649) (lf 2080998) (lf 53330676293649) (lf 53330676293649)) (lf 9298023808194401632412) (lf 1876069) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (lf 123708011454609) (lf 140200551833759) (lf 131407277777095)) (node (node (lf 112710479126669) (lf 15436283928) (lf 112710479126669) (lf 112710479126669)) (lf 8560118005452542083208) (lf 99135754527527676485877768) (lf 140203907735783)) (node (node (lf 17044108140551) (lf 16107462768) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607913) (lf 114912858284177) (lf 17114833147)) (node (node (lf 121508719730837) (lf 15033983072) (lf 121508719730837) (lf 121508719730837)) (lf 136901614280857) (lf 139103322218653) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969221) (lf 106115691421873) (lf 132506789404901)) (node (node (lf 927837190414786694) (lf 125354795368476) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094009381) (lf 12175328519692063703106) (lf 111225898279995991999184944)) (node (node (lf 84628054144109948558278664) (lf 11275165736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 33538661720085) (lf 6241689621) (lf 9445872513899808129212)) (node (node (lf 122608365609119) (lf 125357748158536) (lf 122608365609119) (lf 122608365609119)) (lf 16845889723) (lf 140202699514015) (lf 3408159))) (node (node (node (lf 40134925950983) (lf 3539313) (lf 40134925950983) (lf 40134925950983)) (lf 8412526037914533249156) (lf 1614019) (lf 136905372803273)) (node (node (lf 10403094675) (lf 123155906297886) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 14027432077) (lf 9445818464106941382832)) (node (node (lf 119307817394313) (lf 131953475846196) (lf 119307817394313) (lf 119307817394313)) (lf 105015777091763) (lf 6510288969) (lf 211114890494048)) (node (node (lf 53328528793625) (lf 15436906596) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138605) (lf 123710025113761) (lf 3359023))) (node (node (node (lf 92918464454789) (lf 16644177936) (lf 92918464454789) (lf 92918464454789)) (lf 31339370061861) (lf 1026930679425286276) (lf 13429720636300764741676)) (node (node (lf 3557007381) (lf 12886237248) (lf 3557007381) (lf 3557007381)) (lf 62126769446959) (lf 16040714439) (lf 16980549861)) (node (node (lf 102814874558611) (lf 2080950) (lf 102814874558611) (lf 102814874558611)) (lf 35737953443865) (lf 16846151899) (lf 141303956250849)) (node (node (lf 123705863954589) (lf 2064491) (lf 123705863954589) (lf 123705863954589)) (lf 35738356146207) (lf 1603340847951945796) (lf 3522881)))) (node (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (lf 1335331) (lf 9371810785588751483038) (lf 131407143297191)) (node (node (lf 918828891648401540) (lf 16644243480) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318609442) (lf 128107668906183) (lf 140203907735727)) (node (node (lf 2080563207) (lf 2064547) (lf 2080563207) (lf 2080563207)) (lf 8855301943827497320592) (lf 132505178579145) (lf 17114816699)) (node (node (lf 8117414157133615939732) (lf 1884355) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 1826911) (lf 3358995))) (node (node (node (lf 13355786375) (lf 3457381) (lf 13355786375) (lf 13355786375)) (lf 99517413531813) (lf 141300197728433) (lf 136905372803303)) (node (node (lf 97317584773261) (lf 131951865233436) (lf 97317584773261) (lf 97317584773261)) (lf 12685025453) (lf 1925325) (lf 111225898279994892218925104)) (node (node (lf 84628054252200188107194376) (lf 16912810024) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1387139475112755220) (lf 186922882859028) (lf 141304358887647)) (node (node (lf 122608365592719) (lf 131954818023496) (lf 122608365592719) (lf 122608365592719)) (lf 1548349) (lf 1843297) (lf 3309863))) (node (node (node (lf 40134925950981) (lf 3416479) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 1613893) (lf 9150666052579048063176)) (node (node (lf 12013756563) (lf 15771877406) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 15906611405) (lf 2007251)) (node (node (lf 7969714099905612644488) (lf 12886392896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642841255) (lf 136904298930377) (lf 141304359002305)) (node (node (lf 35736342732825) (lf 16644866148) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472877) (lf 123709890896033) (lf 3473717))) (node (node (node (lf 110512261111941) (lf 86871619387416) (lf 110512261111941) (lf 110512261111941)) (lf 31339370061833) (lf 4899528711) (lf 139104396091597)) (node (node (lf 99516339626131) (lf 13422362659) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446929) (lf 16040714383) (lf 136905641238745)) (node (node (lf 981871590655615122) (lf 123158187999296) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 1810525) (lf 9482770504547611443392)) (node (node (lf 106113677910161) (lf 16644964464) (lf 106113677910161) (lf 106113677910161)) (lf 140200686117051) (lf 130307766132963) (lf 3260741))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490121) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863938201) (lf 2081020) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117039) (lf 9003074085041039229092)) (node (node (lf 7379454313395251101828) (lf 12215058456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 89464347826477860678565896) (lf 927851487757353094) (lf 130307497500845)) (node (node (lf 702645114753925252) (lf 15302156388) (lf 702645114753925252) (lf 702645114753925252)) (lf 106114751766697) (lf 62128917192781) (lf 136904835801273)) (node (node (lf 85837127663781805736230924) (lf 131954281152576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136901614297257) (lf 6241755165) (lf 3227907))) (node (node (node (lf 13221568645) (lf 3178845) (lf 13221568645) (lf 13221568645)) (lf 1466531) (lf 96716463925156082222497824) (lf 1071983720075411622)) (node (node (lf 43432789811215) (lf 92369446043676) (lf 43432789811215) (lf 43432789811215)) (lf 1532079) (lf 128107132035209) (lf 140203773255855)) (node (node (lf 100615582834823) (lf 105564391079976) (lf 100615582834823) (lf 100615582834823)) (lf 12148170899) (lf 123709085524113) (lf 139105067049149)) (node (node (lf 52229017165847) (lf 2031683) (lf 52229017165847) (lf 52229017165847)) (lf 4228358203) (lf 6375989279) (lf 3473689))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (lf 125905424130181) (lf 9445602264933595545776) (lf 128108608430249)) (node (node (lf 7674638256168252850312) (lf 10940039198) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218149) (lf 1053962173398220994) (lf 132507192074449)) (node (node (lf 119307817394327) (lf 13087703092) (lf 119307817394327) (lf 119307817394327)) (lf 103915996881045) (lf 1540282755513368598) (lf 1153061709118554334)) (node (node (lf 8191210140077751713934) (lf 15436873824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 11658617006051033448476) (lf 106389051217826615441096736) (lf 3506473))) (node (node (node (lf 79791760533807327459983364) (lf 98965710602256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100617059360903) (lf 6778560517) (lf 1941739)) (node (node (lf 1677893651) (lf 11274616867) (lf 1677893651) (lf 1677893651)) (lf 16040452263) (lf 7449731143) (lf 1859795)) (node (node (lf 17044376608787) (lf 15302312036) (lf 17044376608787) (lf 17044376608787)) (lf 828762948696850582) (lf 123159866572952) (lf 141304358772929)) (node (node (lf 35736342700049) (lf 16108011632) (lf 35736342700049) (lf 35736342700049)) (lf 139100905906333) (lf 9445746396616225063072) (lf 3211583)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (lf 106113677861009) (lf 140200551866527) (lf 9003074085041038983332)) (node (node (lf 86321394720901) (lf 109961363914776) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289447) (lf 99135754527527676485877828) (lf 1957999)) (node (node (lf 1237015) (lf 1335403) (lf 1237015) (lf 1237015)) (lf 132504104607917) (lf 62128917192721) (lf 1121530463204868280)) (node (node (lf 121506840682645) (lf 13422362691) (lf 121506840682645) (lf 121506840682645)) (lf 136902151184565) (lf 139103053766813) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 96718788228421268019740704) (lf 57731139051561)) (node (node (lf 96217938911367) (lf 13087506460) (lf 96217938911367) (lf 96217938911367)) (lf 1053944579064430754) (lf 8560262138234951729288) (lf 62129722499121)) (node (node (lf 819742003801809042) (lf 123156577386536) (lf 819742003801809042) (lf 819742003801809042)) (lf 1482805) (lf 8855446076609906966672) (lf 9445872513900345131228)) (node (node (lf 88521357615255) (lf 2080835) (lf 88521357615255) (lf 88521357615255)) (lf 16845873339) (lf 123710025097375) (lf 3391773))) (node (node (node (lf 22541129293831) (lf 3457393) (lf 22541129293831) (lf 22541129293831)) (lf 6641602578041397330052) (lf 9445602263833815416992) (lf 136904835899593)) (node (node (lf 1812111379) (lf 105563719991326) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 14027432133) (lf 132507057660081)) (node (node (lf 101715094446217) (lf 15436513332) (lf 101715094446217) (lf 101715094446217)) (lf 9002839869819446395028) (lf 729113) (lf 1148555359906676926)) (node (node (lf 53328528793629) (lf 16644833376) (lf 53328528793629) (lf 53328528793629)) (lf 103916399665309) (lf 123710025212121) (lf 3309867))) (node (node (node (lf 110511187370119) (lf 125353990062096) (lf 110511187370119) (lf 110511187370119)) (lf 8486322024707362447522) (lf 125907571875973) (lf 1941613)) (node (node (lf 1946361877) (lf 1490979) (lf 1946361877) (lf 1946361877)) (lf 8781505959783715618958) (lf 14966989007) (lf 16980582645)) (node (node (lf 87421711769747) (lf 16107618416) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542185) (lf 14967087323) (lf 141304224686305)) (node (node (lf 88521357631641) (lf 16108052592) (lf 88521357631641) (lf 88521357631641)) (lf 9298010295745849426076) (lf 59930430971973) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (lf 8264866511433774596240) (lf 140200551768223) (lf 131407277777063)) (node (node (lf 95118293049477) (lf 10201423896) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034123400) (lf 99135754527527676485861384) (lf 132507192058063)) (node (node (lf 2080579607) (lf 2031651) (lf 2080579607) (lf 2080579607)) (lf 7084346957107568115856) (lf 132506252353743) (lf 16980599003)) (node (node (lf 121508719730829) (lf 15301640259) (lf 121508719730829) (lf 121508719730829)) (lf 106115288604825) (lf 139103053652125) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (lf 55528894341157) (lf 141300197744829) (lf 136904835916005)) (node (node (lf 927837191354318991) (lf 15436316700) (lf 927837191354318991) (lf 927837191354318991)) (lf 7315365933) (lf 1695949) (lf 111225344864161882050265136)) (node (node (lf 84628054252200188107210772) (lf 15771959336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11363464596172608667668) (lf 186923151458372) (lf 9335178535360133824700)) (node (node (lf 122606218076311) (lf 15436677192) (lf 122606218076311) (lf 122606218076311)) (lf 12550824091) (lf 1144037465621479630) (lf 3522847))) (node (node (node (lf 40133315338245) (lf 3252619) (lf 40133315338245) (lf 40133315338245)) (lf 8412526040113556504708) (lf 1630403) (lf 136905372803241)) (node (node (lf 14161191059) (lf 125354929586206) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 14832738501) (lf 9445818463007429755056)) (node (node (lf 119309428072601) (lf 16644472884) (lf 119309428072601) (lf 119309428072601)) (lf 101717107957927) (lf 6510288921) (lf 141304359002361)) (node (node (lf 35736342749201) (lf 15301697636) (lf 35736342749201) (lf 35736342749201)) (lf 106115557138589) (lf 123709890961617) (lf 3375413))) (node (node (node (lf 110510650499205) (lf 16912613392) (lf 110510650499205) (lf 110510650499205)) (lf 26940786647049) (lf 1026932878448541828) (lf 139104396091621)) (node (node (lf 3556941829) (lf 1597475) (lf 3556941829) (lf 3556941829)) (lf 35737416572945) (lf 13893165199) (lf 16980549813)) (node (node (lf 120407060603027) (lf 12885450816) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 14967070875) (lf 141303956250817)) (node (node (lf 88521357598865) (lf 2064619) (lf 88521357598865) (lf 88521357598865)) (lf 1432179320012783646) (lf 1603340847951945764) (lf 3547567)))) (node (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (lf 303139) (lf 9371806279240076607646) (lf 1071984270166999238)) (node (node (lf 918828892453707908) (lf 16912678936) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433773) (lf 119310502125705) (lf 132507191861423)) (node (node (lf 87421443301523) (lf 2080803) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827497287824) (lf 114912724066449) (lf 16846119099)) (node (node (lf 8117414157133615939724) (lf 1925187) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7084382990303170461848) (lf 6510338139) (lf 3391763))) (node (node (node (lf 10134610055) (lf 3506533) (lf 10134610055) (lf 10134610055)) (lf 95119098552453) (lf 106115288670369) (lf 132506789404873)) (node (node (lf 6493974569610265067656) (lf 16644276252) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 1695939) (lf 132507192107241)) (node (node (lf 88520954929301) (lf 17047027752) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136010772) (lf 186923151294484) (lf 141304358887615)) (node (node (lf 7010483411371519295630) (lf 16644636744) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738222026805) (lf 53332690051153) (lf 3326247))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 5167980613) (lf 8855486620552901755048)) (node (node (lf 14161240211) (lf 131951999451166) (lf 14161240211) (lf 14161240211)) (lf 11879702671) (lf 15906480269) (lf 2007219)) (node (node (lf 7969822190145161576596) (lf 1491011) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617327796375) (lf 123709622395033) (lf 141304358969585)) (node (node (lf 53328528777241) (lf 16913301604) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472861) (lf 9445746397716005191888) (lf 3506485))) (node (node (node (lf 92919001391241) (lf 10200834072) (lf 92919001391241) (lf 92919001391241)) (lf 89464347826477860678582308) (lf 5302181895) (lf 139104396091565)) (node (node (lf 86321931657349) (lf 13423108168) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 1712209) (lf 136905641238713)) (node (node (lf 981886983818403986) (lf 125357211287616) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719529) (lf 6510321755) (lf 3162371)) (node (node (lf 123705863954577) (lf 16913399920) (lf 123705863954577) (lf 123705863954577)) (lf 106115691372719) (lf 128108474425509) (lf 3227975))))) (node (node (node (node (node (lf 1106053) (lf 3539273) (lf 1106053) (lf 1106053)) (lf 106113677893777) (lf 140200686117023) (lf 8707908163813707907236)) (node (node (lf 1155085) (lf 105563317338136) (lf 1155085) (lf 1155085)) (lf 97318121824421) (lf 1035937878814244998) (lf 139104127393965)) (node (node (lf 810733705035423890) (lf 1884195) (lf 810733705035423890) (lf 810733705035423890)) (lf 97318390276241) (lf 62128917192777) (lf 1153058410180968664)) (node (node (lf 121506840682651) (lf 16644571200) (lf 121506840682651) (lf 121506840682651)) (lf 136901614297241) (lf 12839366271999406604316) (lf 3252619))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (lf 1859747) (lf 96718788228421268288241712) (lf 1908841)) (node (node (lf 87420906365063) (lf 98966515908636) (lf 87420906365063) (lf 87420906365063)) (lf 1925295) (lf 8560262142083443769540) (lf 8855513644349823500462)) (node (node (lf 100615985488019) (lf 11274838056) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 132505178546321) (lf 141304224653533)) (node (node (lf 86440483642843358226989070) (lf 2031811) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 12819341499) (lf 140202833862875) (lf 3490073))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 99517413499013) (lf 9445602264933595545760) (lf 136905372803301)) (node (node (lf 7674638256168252833928) (lf 92369580261406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 6241755205) (lf 141303419363505)) (node (node (lf 119307280507017) (lf 109963242962996) (lf 119307280507017) (lf 119307280507017)) (lf 6936804533563976614036) (lf 1777753) (lf 1153061709118554302)) (node (node (lf 1318945) (lf 15033262176) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 106390194929471084095537184) (lf 3522857))) (node (node (node (lf 84122371432583) (lf 12214992912) (lf 84122371432583) (lf 84122371432583)) (lf 127005875364007) (lf 97926681079912863791333380) (lf 1958123)) (node (node (lf 29139004465171) (lf 11275624488) (lf 29139004465171) (lf 29139004465171)) (lf 12819226767) (lf 5302181903) (lf 1859763)) (node (node (lf 32437673631771) (lf 1884342) (lf 32437673631771) (lf 32437673631771)) (lf 855785096552431766) (lf 136354476007576) (lf 141304224751857)) (node (node (lf 53328528744465) (lf 2031846) (lf 53328528744465) (lf 53328528744465)) (lf 7084401006900703232156) (lf 15504023779) (lf 3326271)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 105015642808479) (lf 128108608643271)) (node (node (lf 112709673787525) (lf 123155503644696) (lf 112709673787525) (lf 112709673787525)) (lf 6789194545579406164104) (lf 99135164195684672269221896) (lf 62129856700463)) (node (node (lf 17044108140563) (lf 1925283) (lf 17044108140563) (lf 17044108140563)) (lf 132503030833297) (lf 123709085573321) (lf 1153058409375531192)) (node (node (lf 121506840682637) (lf 13423370312) (lf 121506840682637) (lf 121506840682637)) (lf 101716973658265) (lf 139103322218701) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (lf 29139809902597) (lf 96718788228420168508112928) (lf 62129453998121)) (node (node (lf 113810124955783) (lf 109961632350236) (lf 113810124955783) (lf 113810124955783)) (lf 1417261) (lf 8560262142083443769480) (lf 62129454063665)) (node (node (lf 819742003734659206) (lf 125355600674856) (lf 819742003734659206) (lf 819742003734659206)) (lf 33538930286613) (lf 14698569875) (lf 9445872513900345131196)) (node (node (lf 105014166282391) (lf 2080963) (lf 105014166282391) (lf 105014166282391)) (lf 12819325107) (lf 140202833862815) (lf 3440925))) (node (node (node (lf 40133315338247) (lf 3482023) (lf 40133315338247) (lf 40133315338247)) (lf 8412526040113757855906) (lf 565315) (lf 136904835899561)) (node (node (lf 1234000593027235859) (lf 10603749406) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1433647) (lf 14832771277) (lf 9445818464107210014928)) (node (node (lf 119307280490633) (lf 12080472116) (lf 119307280490633) (lf 119307280490633)) (lf 9002857884217955877012) (lf 6510288969) (lf 2105473)) (node (node (lf 18144022437905) (lf 16913268832) (lf 18144022437905) (lf 18144022437905)) (lf 139100906021045) (lf 141302345490653) (lf 3326251))) (node (node (node (lf 110512261111943) (lf 15436218384) (lf 110512261111943) (lf 110512261111943)) (lf 8486285992611741450374) (lf 1026932878649893058) (lf 62129722662989)) (node (node (lf 1677893637) (lf 1491107) (lf 1677893637) (lf 1677893637)) (lf 1450033) (lf 16040730831) (lf 16712114405)) (node (node (lf 102815008792731) (lf 2031798) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542169) (lf 14832853203) (lf 141304224686273)) (node (node (lf 88521357631633) (lf 2031723) (lf 88521357631633) (lf 88521357631633)) (lf 1564735) (lf 57731139018789) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (lf 8265006124671624773784) (lf 7084410014100092207262) (lf 128108608413863)) (node (node (lf 112710479093893) (lf 15771828248) (lf 112710479093893) (lf 112710479093893)) (lf 8560118009301034107016) (lf 119310502125765) (lf 132507192058031)) (node (node (lf 1677910023) (lf 2031779) (lf 1677910023) (lf 1677910023)) (lf 8855301943827497320616) (lf 123709085573265) (lf 16980598971)) (node (node (lf 6936696433977169445004) (lf 15302418532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184553) (lf 1008927827197264028) (lf 3383707))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (lf 55528894275589) (lf 141300197744817) (lf 128108608659657)) (node (node (lf 927837191354310790) (lf 10469859356) (lf 927837191354310790) (lf 927837191354310790)) (lf 90673421238059478307602444) (lf 1679555) (lf 111225898279995991998988336)) (node (node (lf 84628054252196339615170568) (lf 131952670539816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1387141674337476644) (lf 1531274456746983444) (lf 9445872510601273245884)) (node (node (lf 122608365592731) (lf 13422649416) (lf 122608365592731) (lf 122608365592731)) (lf 16845856923) (lf 1008928926708908190) (lf 3309861))) (node (node (node (lf 22541666164741) (lf 3449251) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 1728707) (lf 132506789159081)) (node (node (lf 10403111059) (lf 15436333086) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122137102) (lf 15906480325) (lf 2056437)) (node (node (lf 119309428007049) (lf 16912908340) (lf 119309428007049) (lf 119309428007049)) (lf 105015777091751) (lf 5973286937) (lf 141304359002353)) (node (node (lf 53328528793617) (lf 15772450916) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472885) (lf 141302345474265) (lf 3391797))) (node (node (node (lf 92919001325701) (lf 17046831120) (lf 92919001325701) (lf 92919001325701)) (lf 31338833158153) (lf 1630279) (lf 132507057823949)) (node (node (lf 86321931657363) (lf 1335363) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446953) (lf 16040845519) (lf 16443547829)) (node (node (lf 120409073885339) (lf 13087801408) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 14698569883) (lf 141303956119745)) (node (node (lf 106113677910169) (lf 2080875) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405495) (lf 1603338648727093284) (lf 3178821)))) (node (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (lf 319523) (lf 1581121) (lf 1071984270166999206)) (node (node (lf 1171471) (lf 17046896664) (lf 1171471) (lf 1171471)) (lf 1417379) (lf 119311039013061) (lf 140203773452495)) (node (node (lf 100615582834835) (lf 2080931) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827363070096) (lf 132506252353741) (lf 9372081034554964132026)) (node (node (lf 8117414155484147122316) (lf 1925315) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9150418326558640242840) (lf 6510338127) (lf 3375385))) (node (node (node (lf 11208351879) (lf 3539301) (lf 11208351879) (lf 11208351879)) (lf 125905692598437) (lf 141300197695665) (lf 132506789404841)) (node (node (lf 7674566190327676371080) (lf 16912711708) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906250925) (lf 1794255) (lf 141303419363565)) (node (node (lf 84122774184073) (lf 12215287860) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608667668) (lf 1531274456746983444) (lf 141304358756543)) (node (node (lf 8191075032088930599054) (lf 16913072200) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738221977645) (lf 53332690051105) (lf 3408169))) (node (node (node (lf 40133852274697) (lf 3342721) (lf 40133852274697) (lf 40133852274697)) (lf 100616656707719) (lf 6778593349) (lf 9150666052578913616040)) (node (node (lf 7748434236364146507923) (lf 16644292638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 8707854109071898083468) (lf 2056419)) (node (node (lf 7969822186296669536392) (lf 1597622) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 136904298930329) (lf 141304358969569)) (node (node (lf 35736342732817) (lf 17047519332) (lf 35736342732817) (lf 35736342732817)) (lf 103915996946589) (lf 9445746397716005191840) (lf 3522869))) (node (node (node (lf 110511187435657) (lf 10939990040) (lf 110511187435657) (lf 110511187435657)) (lf 89464347790445215167578120) (lf 12027628456416746422278) (lf 132507057627309)) (node (node (lf 99516339658901) (lf 15033172003) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 53331750412361) (lf 141303956185305)) (node (node (lf 981886983952621714) (lf 15436611648) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719513) (lf 6241869853) (lf 3187075)) (node (node (lf 123708011454623) (lf 17047617648) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372703) (lf 130307497681093) (lf 3408201))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62251c4a30a55 0x20ba503c06700e2 0xd42504c7a310ae 0xd8a1a3c3470dba) (w 0x9041a34a0b8642 0x10141564a0d8206 0x191425543fb87f6 0x1b403c8018941f)) (q (w 0x284642d883880db 0x1e7c3cb881f0a89 0x1cca50ac1391427 0x1512399c7370dae) (w 0x207a39bc5a10aa2 0x15c0024a1790ba 0xb941b44a1980a2 0xf9415684110e8e))) (q (q (w 0x183250dc73307a2 0x2ca303c6070db2 0x1b9c30f40b385d6 0x6841d5817e8c1b) (w 0x169c2624a1d8332 0x1c4c3964a1f8b56 0x288e2a585389443 0x289607c81010031)) (q (w 0x249239bc1150e6d 0x2882513c9870736 0x25643768a218eaa 0x2802514c95512ae) (w 0x25ea515c6f10dea 0x2622516c76b0ed2 0x28be51689cf0eee 0xab2518c1f902c1)))) (q (q (q (w 0x26c21fcc3f90806 0x26f2201c5610abe 0x100e20189cd0aba 0x226c446855b111d) (w 0x216c3d64a338806 0x1c4c3ad87308f5b 0x19643768710946b 0x24844ab87690736)) (q (w 0x1c464aa89471292 0x289a51bc85b0fd5 0x1d544c44a398732 0x1dac4c54a3b8ec2) (w 0x24e251eca3b140a 0x289e5138a39072a 0x28d251cc7130e61 0x20aa51fc3d70dea))) (q (q (w 0x1d543874a4190ba 0xf843984a438cb2 0x1c1a522c7590e26 0x273c4e686410eaa) (w 0x291e4e289d11362 0x27323ecc8570fb1 0x26c449689cf1486 0x1d6c4c34a4393a2)) (q (w 0x292651e8a011406 0x1c3a525c41306cd 0x104c1b14a4d8cb2 0x294642d8814949f) (w 0x171429b8a53905a 0x193444d4a558a92 0x207a52bc88d1122 0x9843104a419482))))) (q (q (q (q (w 0x20ce41a883294b3 0x29762e48a5b8fe2 0x28dc3eb4a5f8856 0xcd619a842514c3) (w 0x298e4c58a4f12b5 0x220444383971135 0x1bb43854a27944e 0x1ebc42b881694cb)) (q (w 0x17123d7c1850a7a 0x1c4c397481794a6 0x29a63ac8a3894cf 0xab2535c1ed0379) (w 0x15844574a6d8476 0xc141564a6f917a 0x251c2b0895494e3 0x29d6189844c94e7))) (q (q (w 0x179253bc1ed037d 0x1bb44ab4a798a46 0x19643864a7b8de2 0x29fe33a873294fb) (w 0xab2540c6e30e5d 0x20a44064a83858a 0x2a1614d84b30f9a 0x2a1e37a86ed12a9)) (q (w 0xd1a544c3250695 0xf5c3984a8b8476 0x101c2254a8d8dea 0x1e3c3e74a8f83ee) (w 0x294c29d47cf8536 0x70a548c5490b92 0xfec2224a93880e 0x1cc254ac3d70476)))) (q (q (q (w 0xab254bc3e30dea 0x1b741b24a998e2e 0x172452d842c9537 0x12b426684ae953b) (w 0x2a8615c82ac953f 0x62551c85b0fad 0x25ba552c917134e 0x1cca553c3830736)) (q (w 0x1f72554c5950cf6 0xcec555c81b106a 0xab2557c53b155b 0x213c40c4ab18822) (w 0x17dc29d8ab39076 0x2ade52985ca956b 0xd2a55cc2610c45 0x96c1b34abb87c6))) (q (q (w 0x2afe20582ac957b 0x206a530ca61085d 0x1d543844ac1906a 0x2b161c887089587) (w 0x2b1e11082230525 0x1312564c57b0e61 0x1f3414d4acb8b1a 0x191413182948f9b)) (q (w 0x2b3e2c98a96959b 0xa4c20882b90635 0x984568c367052a 0x1cb256ac64515a7) (w 0x286e50d8ad78dba 0x2b6629781750af1 0x2b6e182823b052d 0x2b7633e83090da9)))))) (q (q (q (q (q (w 0x2a4e0ff85af1525 0x2a4256fc2fd0529 0x1bd455d4ae18b42 0x47c00c4abb8642) (w 0x26bc4b98ae3824a 0x80c1ee844c95cb 0xbdc530833e95cf 0xdec4424a618462)) (q (w 0xe4c49f4ae99106 0x2ba65748aeb870e 0x2bb607e80f70031 0x1f5c577c85b0f7d) (w 0x18ac19b827d15e3 0x58a579c23105ee 0x15d42da4af581fa 0x2bde0e181bd09e2))) (q (q (w 0x200257cc1d910f5 0x2bf64178afb90ae 0x1d1257fc5c90926 0x1844304b018e26) (w 0x2c1642a87849607 0x180c30482c50d15 0xafc1628296960f 0xf841564b098d16)) (q (w 0x2c3642b87c09617 0xd2c585c3cf1615 0x14582880a961f 0x1ce41b14b058966) (w 0xd3239cc3290dd6 0x21544054a6d94da 0x2c4e190834c9623 0x1ffa58ac6ed1139)))) (q (q (q (w 0x123458bc81510b6 0x22743aa889e9633 0x172c52985349637 0x1ce0398296963b) (w 0x181258fc6810c05 0x24c05f4b218d02 0xf441f282ac9647 0x2b2e2ca8aca964b)) (q (w 0x64343802f09bd 0x5bc06984c5055a 0x2c940d0819d02e2 0x1c5456c40d39596) (w 0x24c04684c50032 0x2360f78acb01a6 0x1062069c2310bed 0xec60e181bf0762))) (q (q (w 0x37a20cc78f0f19 0x205429a478d864a 0xb04156478f8f22 0x282c1a6834b0812) (w 0x3ec00c4ad98642 0x2ca619386ea964f 0x2a22595c8330b85 0x3ec55d4a8981f6)) (q (w 0x2cbe118827c965b 0xc9c1564b318c56 0x2cd60818aba9667 0x16d42b887150dd5) (w 0x160c07985388b6b 0x131434382ac966f 0x1ccc39887150e2e 0x17da565cacb164a))))) (q (q (q (q (w 0x111a59cc2310c5a 0x296c2144b3b87ee 0xd5c4424b3d8b8e 0x1bb438987090e8e) (w 0x185c58d889f113a 0x117c4bc4b1b8c36 0x294c2e34b3f92fa 0x1b4c15f86ce9683)) (q (w 0x1cdc52085c69687 0xa2c1354b4583a6 0x1c6c1564b4785b2 0x2d2e5a182ac9693) (w 0x1f145a6c8351009 0x141c1418493169f 0x1ea25a8c2f70c5e 0xf641fc47a98f2a))) (q (q (w 0x2d4e0f8844d0896 0x229a5aac45f0a69 0x1bc45624b5781da 0x2d663c28004958b) (w 0x1bbc3014b5b8f0e 0x2bbe577881496bb 0x2d7e17082d90889 0x11225b0c8150a71)) (q (w 0x12425b1c2e105b2 0x5bc0e04b658c5a 0x2da602e813896cf 0x252a5b2c06316c9) (w 0x25825b5c94708be 0xd8a5b6c96508be 0x2dbe11182671666 0xd225b8c03108e5)))) (q (q (q (w 0xecc3754b738642 0xab45b7832716eb 0x25425bbc2670446 0x1e543e34b798642) (w 0x2dee19280188f8f 0x124a5bec25d0559 0x1f7a5bfc5070c5e 0xdec58947df8f2a)) (q (w 0x2e060788b609627 0x18225c1c37316a1 0x2e1e1148b8588b6 0x141c22f8b190a7d) (w 0x27044ff89df0c52 0x2c66283848c8a7f 0x1d323e4c7c90535 0x9844b94b8987de))) (q (q (w 0x27625c5c373127a 0x202c2594b8d8c5a 0x2e461e382ac971f 0xf361ef83cd0559) (w 0xd441a5824116f5 0x260c1e688aa96f7 0x1b8c1d68a6c9727 0x213c4264a6d8cd6)) (q (w 0x1aec5cac831109b 0x2bf42464b978b96 0x141c22f86290b96 0x117c314848c9733) (w 0x27743aa89de9737 0x1d543ae89fc973b 0x28143b389fe973f 0x1c5c5944ba1973e))))))) (q (q (q (q (q (q (w 0xa2c156826b1747 0x88c3698b4305b2 0x16c40b885788517 0x18c5c14ba58e32) (w 0x1f5c42d87a09707 0x2ea650887fe974f 0xd2a5d5c2f71661 0xb041a54bad805a)) (q (w 0x2ec6078833a975f 0x1bb43b583970e11 0x200e42788029767 0x3c45ab4bb58f4a) (w 0x36e06d832a96af 0x2dca5dbcbb50275 0x2edc5bf4bb986f6 0xdec5054bb780c6))) (q (q (w 0x2ef634186049777 0x2efe304845b0a75 0x2f060f481dd1155 0x1e82582c57d1609) (w 0x2f1629d8bc394a2 0x2f1e3bf877d0009 0x2f264b882611275 0x8c44ee4bcb86e2)) (q (w 0x2d825e6c6ef14f6 0x2f463d08bcf8f22 0x22fc2c181dd0276 0x2c4c5dc80e1079a) (w 0x2c6c2a4822304ce 0x10ba5e9c97113ea 0x205451e87910fd6 0x22fc2c181dd0a72)))) (q (q (q (w 0x3841dd83cd0e9e 0xdec5898bb90e12 0x24ec13a897104ce 0x27d42a486170446) (w 0x9844b84bd58452 0x8a45e98bd517af 0xf3445f4bd39636 0x27d407080ed0696)) (q (w 0xd2c0168b2697ab 0xc841bd83cd1772 0x34439c8a04964f 0xd2c016801901aa) (w 0x1c2419086191772 0x88c023861706f6 0x1efc13e473988aa 0x2e843c882f70c56))) (q (q (w 0x2f6629c8815147a 0xeb45dd80d90dd5 0x92400c82ad074e 0x2f644ee86090496) (w 0x2c9c45f85830e72 0x1c342b2849717aa 0xdec190893b0e12 0x16ec22a826104ce)) (q (w 0x185c02382570446 0x27d458d85490c32 0x1f0a39cc97117a6 0x2f563d28bd3909e) (w 0x1d1c293871b1695 0x119c5d58b9f13fa 0x143be877f0fee 0x4442c089bf10ea))))) (q (q (q (q (w 0x18c028805d00ae 0x4ec09a85390a76 0x1e4c3d087bf1036 0x28143eb87dd0f22) (w 0x26a448c89f51762 0x26243c9c1e901e2 0x99c1c083571276 0x95c111897104c2)) (q (w 0x2d2e2a4861b0c2e 0x18244ee82311791 0x16ec3838565092e 0x1ce44ab86190c2e) (w 0x15cc0e04bc98452 0x14bc0ba81ef0dd6 0xf042628019117e 0x21d4217848108da))) (q (q (w 0x18c02e8275137e 0x1fac39b813b11c2 0x1e5c3c8881f0f42 0x135c29d8813102a) (w 0x2774304860508b6 0xd5c1aa893b0462 0x1d3c4b8826106b2 0x11dc22a81e91792)) (q (w 0x186430b80470446 0x8a407889f50a92 0x2c6c39c89571696 0x9d61c0897082eb) (w 0x5d60ba85739312 0x2ec25a5ca3d0e11 0x1dfc3fb84670462 0x15c08880050efa)))) (q (q (q (w 0x4ec09a853b00a2 0x3c43cf87d51026 0x27723bec58103d2 0x1dfe11482310c12) (w 0x238450284130f25 0x185c12b82230e6e 0x98449d82670c36 0x1e4e23b854912e2)) (q (w 0x1e5c3c8877d16c1 0x1dfc3c9881f1042 0x2d2c4b882611276 0x1c342b284970916) (w 0x1ce44ab80f102ea 0x152430c86170b76 0x5d64d489191636 0x2f5c49d83731479))) (q (q (w 0x185c0ba836b0e12 0x1f545d841759636 0x1d1a39cc81f0f2e 0x28f44c4877f8802) (w 0x2f3439c8793140a 0x2f2c4b882611276 0x186c0ba86d714f6 0x1f7c5d841759636)) (q (w 0x1e4e2d08b448e73 0x4d23eac66b1691 0x2ec2410c5391786 0x99c5934b45843a) (w 0xdcc4914b498446 0x2e2c51e4b4b92b6 0xdc45a4894096c3 0x98449289831156)))))) (q (q (q (q (q (w 0x24845a488a49717 0x2e2c1b78373126a 0x1d545b04b4984c2 0x1bb430b836b0e12) (w 0x8c4304897c96c3 0x2344604b8b8452 0x166c27e848110ee 0x172c4e0805d0782)) (q (w 0x2e0c09d842f0b8e 0x1e843f5882d05ee 0x9841338791127a 0x14e44b988e3102a) (w 0x11545d089f90f26 0x11c12b822308ee 0x1d543a78b610a92 0x13a2046c0f103d2))) (q (q (w 0x12cc16a859f0a02 0x1f94405809f07ea 0x7bc3c1878715ee 0x286443b87810f0a) (w 0x44402e83bd07de 0x4ec217842d021a 0x11dc3d087eb026a 0x24744fb81e90b76)) (q (w 0x27e47182f7135a 0x8a411886091739 0x14ec22d8bb10dda 0x27c3c887d7102a) (w 0x1e5c408881f0e6e 0x98449e8b830efa 0x24744d688c112e6 0x186430b82571742)))) (q (q (q (w 0x16042c187550e9e 0x3c45b0808d0afa 0x1e8a046c4770a92 0x13a63f6809f90ae) (w 0xc9c1dc477d826a 0x2cb459a80188f03 0x88c22a837b1182 0x2344ac8973008e)) (q (w 0x2c6c0ba8755147a 0x14e43ca881c8f07 0x9245ec89de8f0b 0xab41f08bb90452) (w 0x20840868bbb0812 0x238c1308267127a 0x3b43c989f912e6 0x88c23b87830b06))) (q (q (w 0x2344ac81e904ae 0x2d843a78755147a 0x152458d81750dda 0x1e0e3c287f2811b) (w 0x2cda3c2c7130e8d 0x22a449f85831682 0x166c1358acb0722 0x1c4c3a3874505c2)) (q (w 0x11543a8896b12e6 0x152430d80470446 0x1c1c2b284810e12 0x185c0ba86ed011a) (w 0x1e1e58d81e90b76 0x25b23c8c223168d 0x11c3c387910da6 0x159424c87090c36))))) (q (q (q (q (w 0x5d4376808d0e0e 0x20523c3c5bb0c2e 0x2cdc3c9c42f146e 0x2b2c17b88c10782) (w 0x1d444ac89f9127a 0x7a4111845513fe 0x70439b88e28f2b 0x6408380330176)) (q (w 0x131412785770a5e 0x19ec33a8acb0516 0x2d0c36783150cca 0x1e142da87950da6) (w 0x99c1bd835706aa 0x1154086878704c2 0x186c023822308ee 0x1c245b085490c32))) (q (q (w 0x120424b849d0932 0x1bb404687070aca 0x107c2dd861702ea 0x208205dc81f1636) (w 0x2d5c46081078b06 0x27e4133837b1596 0x15142cd8b0112e6 0x11dc22a881f0176)) (q (w 0x2d842a4861b0446 0x1c1c2b284810e12 0x185c0ba86ed011a 0x2ee58d81e90b76) (w 0x2b2c127cb371181 0xd5c3c289f912b2 0x1bb4111826706f6 0x171c2c188a88517)))) (q (q (q (w 0xb842cd87511596 0x1b4c3c28b0112da 0xa2c3c8897312d6 0x115437687090446) (w 0x12642a4861b008e 0x23438385650902 0x16ec30b81750dda 0x20ac4098b1b03d2)) (q (w 0x1e1205dc0bb0f2e 0xe04135897305c2 0x1bb438482231766 0x256c1ab87848517) (w 0x1bb4384828b1316 0xd5608a88ca8517 0x5d404680bb0515 0x23630d8617008e))) (q (q (w 0x2ee15687211651 0x9741c88b0b16f5 0x2c3a0bac6ed0446 0xa2e111826b0642) (w 0xa0224bc4130e99 0x31a140c2310c5a 0x16d60f78091060e 0x1e1e2a28a410b91)) (q (w 0xa023cac82d0b91 0xa060318b65169e 0x25623cbcaeb0119 0x1f5e4ab87a38eaa) (w 0x99c3f2c75512e5 0x121426081750516 0x289430b870d0ac2 0x115404680470446)))))))) (q (q (q (q (q (q (q (w 0x1bac08f853082eb 0xab41d383ad1416 0x99c589834b0582 0x28940ba89710642) (w 0x121426084bf0fae 0x88c3cb870d0ac2 0x186430b804708aa 0x1c220baca7b011a)) (q (w 0x4c430b817515d2 0x28120baca7b011a 0x24f23cbc7170e36 0x1f5e3aa8a3d06da) (w 0x204649d836d1479 0x1f5e1c387090fae 0x1be437687451409 0x1f5e3eb86f98dae))) (q (q (w 0x1c3438786ed1021 0x115424284f10fae 0x22fa3ebc387008e 0x20f42fc48118b06) (w 0x141c5d0481f906a 0x28663ff848d1057 0x286442d88391671 0x24ec4ee845f0c5a)) (q (w 0x20e637686ef137e 0x1f1451e8bab1741 0x18b42468805106a 0x14c5ac480588be) (w 0x2e844058b5110aa 0x3a407a84b3147a 0x14d429d857d0b02 0x202e50c885b102a)))) (q (q (q (w 0x2464405862f1741 0x1baa405c9f31352 0xc9c00485310f2e 0x182433c82ad049a) (w 0x202c22d8b070c06 0x88c12b880513ba 0x152430c845508ee 0x185c1338175065a)) (q (w 0x2fa405c2611276 0x20ac4054a1980e2 0x20e425f84b5137e 0x11c22a848509c2) (w 0x98430b861b0fae 0x5d423b8549011a 0x2ef429880ba9017 0x11c401880090c0a))) (q (q (w 0x14c437540bb88de 0x934193800908df 0x18243908683055a 0x141c402482b8c06) (w 0x20164528a6f1176 0x201407985830a7d 0x20160308b508a7f 0x15ec5d08b991381)) (q (w 0x14fc0f6817f033e 0x28960a581c70e9e 0x25f44ec880510d9 0xae40608a251366) (w 0x54c00480330582 0x2e72019c2a10296 0x14fe04a81538a7e 0x51449e8b770066))))) (q (q (q (q (w 0x1d9c38684f509d6 0x2ec41587550ed6 0xe1c41c880b096a 0xcb4133825708ee) (w 0x12fc00485310446 0x5d413087d7090a 0x186430d8549011a 0xce02384550c2e)) (q (w 0x1bac3cb853f0559 0x7c013815906ba 0x7e1c3822304ae 0xd6c1ae8af702fd) (w 0x68439186eb064e 0x88c5928aed032e 0x7c0a9804708aa 0x16ec00485310066))) (q (q (w 0x1d543b3870d09ea 0x202c25a80bb1056 0x95c23b83871072 0x1f5c0238485097e) (w 0x99c30d8549011a 0x18640ba832d04c2 0x7e11184550c2e 0x9e0b681730835)) (q (w 0x2e844e08b991739 0x67c0cb857b038e 0x54c5928aed004e 0x115423b822304ae) (w 0x1dac3b3874f008e 0x76446340338eaa 0x24ba0b9cb511732 0x27045d0817316a2)))) (q (q (q (w 0x15ec0ac804b147a 0x1a2404d87350402 0x37c20d86e10542 0x2c94576802714ee) (w 0xca41b181530066 0x20ac00f8ae30032 0x1d9c3b587550176 0x99c19682231016)) (q (w 0x13c425f84b50e9e 0x121441c870d09ea 0x186c3eb804708aa 0x15240ba82610c32) (w 0xe1c30b825708ee 0x13c437c401f811a 0x7c3878709090a 0x186c30b804708aa))) (q (q (w 0x238200fc08d070e 0x1fb4216802783b2 0x1d3442b83ef0826 0xbdc5d587790f82) (w 0x1aac3a785bb083e 0xce5d08257147a 0x43442788230a89 0x1cfc5d583630f86)) (q (w 0x166c1b68a051742 0x277451e836d0066 0x1b7437686ef1276 0x1584386870f0dae) (w 0x152430d847704ae 0x2341c3826102ea 0x130424240338c2e 0x11c22a8033003e)))))) (q (q (q (q (q (w 0xce3b386d2803f 0x21da04dc01f0fc9 0xcc06289ff100a 0x262c0aa8157127a) (w 0xe6c1cc87911382 0x1c24580870706d6 0x13c427584f50136 0x115423b8257090a)) (q (w 0x152430d8617008e 0x1c1a04dc01f011a 0x185c04d85610fca 0x2cda046c01f011a) (w 0x25c204dc583156e 0x25c2046c01f011a 0x7c04680bb8dda 0x2362b08484803f))) (q (q (w 0x37e1db83b50dd5 0xfa20a9c5610e19 0x20c0b141738756 0x5fe2b0839b02eb) (w 0xfaa0cbc3d31721 0x364298435b8582 0x13c404687068757 0x11543a3874b0dae)) (q (w 0xede3768a04811b 0xfa64e8855f0e0e 0x15843a284f10909 0x1154384870f0dae) (w 0xe1c1cd826a89eb 0xfa404682e109ea 0x273a046c0470446 0x1c1c1f4c4850ab6)))) (q (q (q (w 0x1d1c3a586d709e2 0x71c2f044f58f0a 0x1c4c4b8453f8af6 0x1be62a688828c33) (w 0x12142ad80bb0e0d 0x185c30c874509e2 0x258c02384550c36 0xd5c27a4619803e)) (q (w 0x185c02384550c32 0xfa227ac01f0c36 0x1b5c376874509e2 0x115427a87090e1e) (w 0x7c30d8617008e 0x1c24378895887d3 0x18661f4897289eb 0x13d61b5837109e9))) (q (q (w 0x1c8e378837b0e11 0x2704140c45f0501 0x1bbc2a3855b13be 0x1e5e27a87090e1e) (w 0x1f0636786751409 0x1e945c0853f0275 0x1f0c3df884f10b6 0x27fc17b862f0506)) (q (w 0x18c14089df0f82 0x270427884eb01e2 0x1c1c2a3855b090a 0x1e5c1c0898b076e) (w 0x24f427a872312b2 0x227c4e8861904c2 0x11dc12b808d07d2 0x186c30b804708aa))))) (q (q (q (q (w 0x1da4502408d803e 0x23400f89d10503 0x13d63be842e87d3 0xfa43aa875f139d) (w 0xd8a046c01f011a 0x2da1f4c3870246 0xb400c453f85c6 0x65c5b9834b01a2)) (q (w 0x115411182670642 0x2f5409d4617808e 0x1866031862f0506 0xa0a3bec4810ac9) (w 0x1f06317879780c6 0x113408182b904a1 0x82c1ea834b0692 0x1f961eb89708faf))) (q (q (w 0x201637887770e15 0x202e1b886f11299 0xc0418583a90559 0x20ae225844706c2) (w 0x41241cc3711299 0xb406882490fae 0x65c156834b16e6 0xeac375486d8642)) (q (w 0x19ac2618669133e 0x54008812a8757 0xff41d5886d144b 0xc843bb83ff07ee) (w 0x21b651689888757 0xd941b083ab12fd 0x9c440588390642 0x65a405c13106d6)))) (q (q (q (w 0x28de22584470602 0xd22520c0ed1151 0x1c2a537c72f0c02 0x3440824acb8de2) (w 0x111c34183fa95db 0x2c3e38983d70e5e 0x111c226830b07f5 0x1b8c15c83489637)) (q (w 0x259a596c2bf0e5e 0xf5c500480b9016 0x2d463b88a00968f 0x5a45424b59888e) (w 0x202c4f34b6182ce 0x2d965e181329017 0xd845bdc4011405 0x25544b783211703))) (q (q (w 0xeac1b04b83930e 0x2e6637883211723 0x73c05e886510d2 0x4225d9c131038e) (w 0x1dcc3844bc98642 0xa8420d4bcb8c76 0x179c3104bd9853a 0x2d2a5eec63517b7)) (q (w 0x4b25efc9411626 0x2f86589834d064a 0x2f8e00480070255 0xd2c19283210259) (w 0x94c12886f10582 0x24fa129cbe3144a 0x2f9636e86f106c2 0x3440968bc906c1))))))) (q (q (q (q (q (q (w 0x1a841564bc997c6 0x1b8c193874717cf 0x24fc4ac840106c2 0x2f7c5f0877712a2) (w 0x2fa60988a2506d6 0x24fc5f5c40112b1 0x2fb63788be51282 0xe9c4c18ab11315)) (q (w 0x4b40848b730756 0x9445f480d11792 0x2fb40988be3144a 0x1e840994ab186d6) (w 0xb0c40a8bb310b6 0x18c5dc853b0572 0x4144bc83df167e 0x1d7c38585470ab6))) (q (q (w 0xdc01e83ab17b2 0x2f24096812b0212 0x43413880e101a2 0x4b609881a317c6) (w 0x174422582bb088d 0x10041b086e30e92 0x1ddc49f89590e16 0x4b41298bdf17c2)) (q (w 0x9c40d18bed1562 0x2f741b8813106d6 0x23245cc88cc825b 0xaec18c4ab19196) (w 0x2e66225844705be 0x25043bb81ff1056 0x1b9c190862512a2 0x111a415c361044a)))) (q (q (q (w 0x2d2c3bb81ff0fca 0xdc4138882b127e 0x1252415c36b1796 0x142c58bc53b162e) (w 0x18c1a3886701c2 0x25845b682b90616 0xf4c2a3855b089a 0x1ddc1fc862b0e16)) (q (w 0x2d2c4b5896512da 0xdac13888ef127e 0xf844c44bb386e2 0x64156824716e6) (w 0x25dc47989411306 0x49c0948409081e 0x20ac0d78bb307fe 0x4b45588bdd1796))) (q (q (w 0x9c41b5813106e2 0x25041ff893e835f 0x2ac40d786f117ca 0x4c41b58271025a) (w 0xd9449f412d86e2 0x2eca0d7c6dd0de2 0x91e1388b4b03fe 0xffc1b283211281)) (q (w 0x2f2c5ee882b048e 0xdac1b8812d035e 0xc845f58940848f 0x14ea415c36706ca) (w 0x3840e78ab196ca 0xae4185834710ce 0x1764534897096cb 0x10745b2844d1767))))) (q (q (q (q (w 0x189417482ad032e 0x25ac47786e7075e 0x10762a388cb022a 0x2ac60e480ed1561) (w 0xf543eb841d088d 0x18c55888a90416 0x151c2ad896116da 0x232c3bb81150e16)) (q (w 0x20ac477893f1696 0x9c409681af048e 0x4b65ee837106d6 0xc840d7cb9106c9) (w 0x202c0968b82848f 0x2ee220ec37106d6 0x14ea405c321175a 0x28ac1a5482b88be))) (q (q (w 0x2e0e098812b01a2 0xc845c181ff16b1 0xd8c4c38b470086 0x261c4aa8b7b0642) (w 0x2d6620e837106d6 0x2dee031805d10d5 0xf5c2e8874b1409 0xb641708b5f0896)) (q (w 0x1ddc378870b05ca 0x1bac06a85309707 0x65c33584c3133e 0xc843788b731626) (w 0xf5c4fa8196933f 0x1ccc08a88e09723 0xffc0e385d90266 0xae41628bbb089a)))) (q (q (q (w 0xd2c082825101a2 0x4c40768b911016 0xc843eb870b0a8e 0xd2a5d6c7770de2) (w 0x117c0cb853b01c2 0x1e945d688b31172 0x9fc3e1884f1032 0x151c313825700c6)) (q (w 0x8a419086350fae 0x9c41378611133e 0x1bc43858b830e46 0x4ca3e1c2230eee) (w 0x2dec08a827f17aa 0xffc0e3821311a2 0x34415c8bbb089a 0x202c1a5810504a2))) (q (q (w 0x26e4457819701da 0x189c12b81310f86 0x18d43eb855b0a8e 0x18444cf82290642) (w 0x2e0c391827104de 0x88c3bb86f10e16 0x19ac261846e84ff 0x1f5c12485fd055a)) (q (w 0xc845dc834b020a 0x17f63bb86f10e46 0x19ac261866908dd 0x2eec1fb85fd032e) (w 0x1c009804304ca 0x1bc4190827f001e 0x996111813104e2 0xab413fc3db12ad)))))) (q (q (q (q (q (w 0xdc4134894c88df 0x25441fb846e8bfb 0xab41ec88a688df 0x18c22f83ad1562) (w 0x151c4a386eb1296 0x1c2c32086110c6a 0x25443bb82230e12 0xf241ec82ac8c23)) (q (w 0x36453d861087b3 0x9bc09881a30256 0x1846086822304e2 0x255a3e1c5af0e91) (w 0x112c15d82ad0796 0xd8c30888c903fe 0x88c4a8846f0eee 0x9fc5bb446f84ca))) (q (q (w 0x1b7437386e906ba 0x9c42fe826f08de 0xdac13289510446 0x99c4a6427f86e2) (w 0xdac132837104fe 0xd7622d860a84ff 0x251c4a5845f1561 0x1c2c32086350a8e)) (q (w 0x4ca237c1150e12 0x29ec23745fd97a2 0x229c464886500ba 0x111c10581ff0426) (w 0x99413f883917d6 0x11be1b8836b0eee 0x25fa308ca631199 0x2c2c4c447d78c6a)))) (q (q (q (w 0x43408a86109073 0x16bc209874a8c23 0x2cfc0318ab1119a 0x1854320863512f2) (w 0x1d7c1348b490e46 0x15344c5861112fe 0xc84378897706d6 0x2d641b8846f1282)) (q (w 0x9441a4499f883a 0x11325a4c2a10646 0x2ac45b288a90416 0x2a4c15688cb022a) (w 0x10c01f8b6d1692 0x9b41358635000e 0x1c244b5822316be 0x1bc4385855b0a8e))) (q (q (w 0x258403187e50eee 0x1ddc4b9870b0ab6 0x25bc49f8b4b0de2 0xdac138841d133e) (w 0x1f9449f426d86e2 0x9fc0d7441d86e2 0x4c41b582710de2 0x13c424441af8642)) (q (w 0x10c17282670e96 0x1d942008a0b06c2 0x27c448b8a03055a 0xc841e983c7035e) (w 0x6be20e845506d6 0xca402287c30255 0x11bc1b083670dc6 0x25544ac87770802))))) (q (q (q (q (w 0x4c41b5841d035e 0x620d7c26d06e2 0xd9c5f18329008a 0x111c23781ff06c2) (w 0x23ac4ac87770802 0xdc4098836b12aa 0x9fe0d7826d08aa 0x994123c6f1048d)) (q (w 0x1d1a132c13104e2 0x9bc30d86170dae 0x11141b0804305b2 0x280c3b284011416) (w 0xc8413289f1122e 0x9b41b5827104fe 0x2ed40994265835e 0x142c07081cf0926))) (q (q (w 0x25b41a38867022a 0xc3415c830b1196 0x111c22683fb080e 0x126c4b080631766) (w 0x1c2438586270a8e 0x25ac4b987770de2 0x9944b788ef127e 0x11dc1b8836b035e)) (q (w 0x11c1b241af84da 0xb455241cf808a 0xc841a58b7301a2 0x9fe27986a884cb) (w 0x187a20eca7b0e15 0x1904386446f8bce 0x94c5ef449b8ab6 0x1c8c095863501a2)))) (q (q (q (w 0x4c44c5875f0826 0xd941b086f1039e 0xdac1b889410642 0x185e1388b4b130e) (w 0x9b40d78987011a 0x11542ad84868ecb 0x215e42b884a890f 0x1d94243886d0e15)) (q (w 0x2d2c3788321039e 0x9b40d789871282 0xdac13885bb06e2 0x9b601c8160835f) (w 0x121e38586ed1311 0x4040b180230699 0x11341fe83d88ecb 0xf6459d499f8896))) (q (q (w 0x267c1868303055a 0x163c28c85e49527 0x2d6655985f29677 0x14ea5b2c66d0e5d) (w 0x2e0e2458b6b0a96 0x11ac00384890951 0x166408584b5096e 0x58c2b680d10326)) (q (w 0x1fc2f185e502c2 0x1e457a41938a4a 0x28e0518b60896f 0x2ee3bb80bb0e15) (w 0x224c2af8a6513d1 0x6bc1b5897f0eee 0xdac2af80ba8b33 0x1d1c30a83608177))))))))) (q (q (q (q (q (q (q (q (w 0x207c40d4bad8802 0x2ec5d683b6903f 0x1c3c38586d70dba 0xede1b587770abe) (w 0xd9401c80210109 0x121a5dac16102ba 0x213c41d44878abe 0x584010815c9077)) (q (w 0xdac4368486909f 0xede2cc83b70b76 0x18d4243c6ef0e19 0x1dcc31d870e90db) (w 0xd2c1d3835a9793 0x3fc1a3435b869a 0x57407c8a0697a3 0x2002503c20f02c2))) (q (q (w 0xb64225480190ae 0x113418583f890af 0x1b8c1a54bd9888e 0x15ec070873117bf) (w 0x17e25f0c5350a76 0xd2c11486e316ca 0xafc2264b6586a2 0x1cc426d85d90d12)) (q (w 0x17642264be58e5e 0x94433682b90e66 0xd24114802d0bf2 0x20f45b28be50dc6) (w 0xf5c5f0881b106a 0x18d4448845f113a 0x2f2c2a38a330c4e 0x16ec378870b0e12)))) (q (q (q (w 0x1ddc44b887f04e2 0x2f94389889e97d3 0x2f2c31a889d112e 0x2f963bb870b0e12) (w 0xfdc1fe830d0559 0x2f925f5c447089a 0xcf25f2c36b162a 0x99c1b04bed8fba)) (q (w 0x206c41a8bec97df 0xf7443c80f30a76 0x2244118845f113a 0x1c242a38a330c6a) (w 0x2f941dd8b150e16 0x221c3bb8be91106 0xdac2dd8599076e 0xfdc1564599835e))) (q (q (w 0x2fa60b783b897cb 0x226a5f6c40106c1 0x276a5f8c599035e 0x10c1354bf38492) (w 0x1cba5fac2e106be 0xb6c5504bf78cea 0x2fe601d86209543 0xd2c1a883231541)) (q (w 0x1b7c3a34351889a 0x1b64373834897f7 0x2ffe285849497fb 0x300636c86e70699) (w 0x12601c4d10bc9 0x18424a44198832 0x301e1818196980b 0x30261fe885706c1))))) (q (q (q (q (w 0x65a3bfc6d70efd 0x65e226844b07fa 0x106a605c0a90385 0x1a4c1374c0d874e) (w 0x303e3a383610d36 0x2afa608c40b075a 0x92c1a64abf8822 0xb941b04c138dee)) (q (w 0x1c4c2088747182b 0x282c1708364982f 0x305c5014c198642 0xdac1f083cf055a) (w 0x28044b7832113e2 0x1cbc2058a829837 0x280c3898c171416 0x306c1a58349027a))) (q (q (w 0x25bc19089f106d6 0x124a09eca2b1402 0x1b45da48019002 0x5740b08a0701f2) (w 0x28ac09e876515c6 0xc844d3836b04e2 0x3064606406d92de 0x2ebc1a6413d9416)) (q (w 0xdac565806c8ecb 0x280c3ac8a0080db 0x1d7c5024a0780da 0x281c03687691507) (w 0x1fce3fa87f280db 0x103c1b382e30385 0x2ebe16c8366940f 0xb145dacabf1415)))) (q (q (q (w 0xd2c1a48a670282 0x1d6437a8c171616 0xa40d04c0d8642 0x28046068a029837) (w 0x2862606c55f13e2 0x287c2d5808f0a7e 0x4f2047c3610e92 0xc841a58c1915b2)) (q (w 0x157c606896e827b 0x2bb2036c36b00da 0xd2c1a4820b005a 0x1dc437a83d7032e) (w 0xbe444c453f8642 0x10045054a1990c2 0x25fc30b812c95b3 0xc8460b8b0a825b))) (q (q (w 0x2bb63ea87468c2f 0x1d944bf82670c2a 0x1c8c378832106d6 0x1d2a606c9870ebe) (w 0x4ac2d7897f0c2a 0x10c5fa8c0d01a2 0x1d7c391806d04e2 0x1b4443812d130e)) (q (w 0x27f2096c98b130e 0x191c5fac87505f2 0x4ac068834d04a6 0x112c02181ff0426) (w 0x1ddc12383ab0e46 0x9c41eb8b470de2 0x1b45f882ef06d6 0x2802129c12d0642)))))) (q (q (q (q (q (w 0x14fe17789f10a7e 0x1bc43bb83ab0889 0xdac13882530a7e 0x4b40368bf105de) (w 0x94e06a86ea825b 0x25fa1d5c9831071 0x2ac44558b2704d2 0xeac1a48249167e)) (q (w 0x1c2c2a3855b0c22 0x298c3af8bb5119a 0x1bc41b28c191316 0x221c4bb8983130e) (w 0x1b45f8827b06d6 0x280a29fc12d0642 0x1ccc5fa483995b2 0x2f2c31a8251058a))) (q (q (w 0x1764082800f04de 0xd24226820b0426 0x30645c8880b0696 0x1ddc12388050e46) (w 0x4b429f88390de2 0xbbc1b582710642 0x221a096c06d17e2 0x2ecc4b942479696)) (q (w 0xbbc38587e5089a 0x91c4b787770de2 0xdac1388bf1025a 0x2f2c449412d80da) (w 0x10c1b0424786d6 0x227c30b889c8a7f 0xdcc1b58885112e 0x1a223f2c06d025a)))) (q (q (q (w 0x29a4162860109b6 0x1c8c44b889f14ce 0x91c44e86f116e6 0x1bc4442836b0fca) (w 0x1b409683731136 0x1f943b4889c8fcb 0x4b41b9806d1136 0x4b6285886080db)) (q (w 0x246a3f2c3d71235 0x8843f28b730dea 0x1b4479836b11de 0x3fc3b483ea8fcb) (w 0x157c1a4834d0e16 0xdcc48b887f0de2 0x88415487e5083e 0xdac036829f044a))) (q (q (w 0x19dc234860280db 0x304409283628fcb 0x100418182ad064e 0xf2c15648058576) (w 0x21864ab883987b6 0x298e41c82df0f09 0xb7c593c6e30e8d 0x2d1e200844b1812)) (q (w 0x23c3a48521143d 0xab43ea8319064e 0x112c15d8805168e 0x9c45018401088e) (w 0x261c10889f106d6 0x48c036895506da 0x2d444d38ae3024a 0x1b44aa836d130e))))) (q (q (q (q (w 0xff45d7844a811f 0xaec19383ec900b 0x112c1b183d91072 0x20145018401088e) (w 0x261c10889f106d6 0x23c036895506da 0x25541b6898716a2 0xdac20e408f80da)) (q (w 0x10761b6898887db 0x1c2c376821107da 0xfb6047836b0abe 0xedc43482f91309) (w 0x1da43b9895706da 0x1b4107821107da 0x1b44ab43ed811e 0x157c38586ed10d3))) (q (q (w 0x10744d3c08f06d6 0xdac2af870b0dda 0x2f244f44a1f811e 0x2fd2571c55f06d6) (w 0x1bb403686410326 0x11342af870f0e16 0xdac20f83b705de 0x125435685f88327)) (q (w 0x216c41a87ff107a 0x3cc29d88151036 0x267c2a5845f117e 0x27d44ee89fd137e) (w 0x1bb4571819305de 0x1c3c313870b0dde 0xedc139827b0abe 0x287c1b5808f083e)))) (q (q (q (w 0x1ed20c9c9a707da 0x1da443442738fea 0x1ddc20e808f0326 0x23e04781930ed2) (w 0x24fa0c9c81f0a69 0x256a13dc06d011e 0x23c4b7836d0176 0xdc444d408f84f6)) (q (w 0x2f2c4a640bb92aa 0x219417c895314f6 0x25040d7836b0426 0x218213dc06d06e6) (w 0xdac225844d07fa 0x6bc177893f12a2 0x220c1b989410eee 0x9ec036808f0176))) (q (q (w 0x1b404780bb1106 0x1b412380ba835f 0x2c5404781af06e2 0x221c2cc82131432) (w 0xdc403680bb06da 0x2272123c08f035e 0x112c22683fd1072 0x16641778897048e)) (q (w 0xdb44438777110a 0xdc41b5806d0176 0x246a047c1af011e 0x157c3bb870b0dda) (w 0xdc448b88f310fe 0x1b404788eb06da 0x1a6c3ea406d86d6 0x1fe2047c74b0e92))))))) (q (q (q (q (q (q (w 0x6be23384b31622 0x91e1908123149d 0x65e0cb8c0717d5 0x1f54156840d0e91) (w 0x1b8c332872e84f7 0xf5c223834b06a2 0x26fc22f89dc86a3 0xc84192812e876f)) (q (w 0xa41618250825f 0x2ce27d80b287db 0xcaa1f6c22107d9 0x19ac38f432b844a) (w 0x122622a8488883b 0x17a22ccc6670d4d 0x115424245e988b2 0x14c622b8530890b))) (q (q (w 0x11c223ac45308e9 0x114c239447188a6 0x9ae111826a88e7 0x1aa2137c22304dd) (w 0x199434446a78cce 0x1a2e332868a8d13 0x932128c22104a1 0x88412a424d8442)) (q (w 0x1aa63788bb884ab 0x2f32356c45316e1 0x1bc4589471f8dda 0x36e1da80da8f6b) (w 0x91a1dac37515b1 0x884550424786f2 0x9fe333827e8ff3 0x962339c6610ce5)))) (q (q (q (w 0x113c2334259843e 0x11fe228847e88cf 0x8e2348c6630d21 0x1bd45224239843a) (w 0x206e0378acc902b 0x2b9240fc38915b5 0x1bcc5904861923e 0x269e4798b9290d3)) (q (w 0x202a50fc6f31779 0xdb45d5480b86f6 0x2a861f08b2c948b 0x29b2201c4030e21) (w 0x199458447118dae 0x2b361548b4894db 0x2f6204dc5490135 0xdb45304ad983f6))) (q (q (w 0x2b6e1b68af294c3 0x298a145c6f50515 0x88454a443b8876 0x2a563798b0e94c7) (w 0x2f8250dc7131435 0x1bd45b24ae38dea 0x1e2e3c5800495cb 0x33a002c7890009)) (q (w 0x1e7406747898f36 0xa6e3e5829a819f 0xb5a15bc7d1056d 0x202425942d78fa6) (w 0x1e7640684b28f37 0x1e22259c80f0965 0x217416b478990ba 0x33e42d80ce85af))))) (q (q (q (q (w 0x1ec23d3c8350f4d 0x21643cd47b18fea 0x1ee642a87b88f37 0x21023e5c8550ff9) (w 0x21143fd47d190aa 0x1642280048fa7 0x1e2a14dc8450535 0x20a43ce478b9052)) (q (w 0x1f9e3f487e68f3b 0x1ef23d5c7e90f55 0x1fa43f147bd8fd2 0x12f625e80188fc7) (w 0x6222bc4570031 0x23d400c445388a6 0x115622a80188fd3 0x6222cc4590031))) (q (q (w 0x265c00c47f59252 0x1ff64c780188ff7 0x62404c9770031 0x26bc00c480d9356) (w 0x20a64d18018901f 0x6241ac95f0031 0x222c00c48419336 0x21564c98018908b)) (q (w 0x6242cc9450031 0x5c2624019915a 0x216e47c84c4802f 0x1312006c00d0989) (w 0x243c42d40138026 0x17a611385e8898b 0x1fa206dc22501b5 0x89c22c47e98436)))) (q (q (q (w 0x202e378880a88b3 0x1fea3fac8e70fe9 0x23f43fe47fb920a 0x202647988088ffb) (w 0x203a406c91b1019 0x244c414480f923e 0x20d647788349053 0x2112420c9091081)) (q (w 0x240442a484590fe 0x2166475885890ab 0x2a8200cc8a30031 0x2dbc1b3485b8dea) (w 0x10ee219843a90bb 0x2a52445c38914c5 0x8c419d48ad8eb6 0x49408f880891eb))) (q (q (w 0x243e11885f891f3 0x22fa494c231066d 0x2a8c49449458782 0x4c00b8aa49253) (w 0x114a4afc9f1001a 0x2a924bbc125023e 0xa124c7c125023e 0x1bb438f89bf00c2)) (q (w 0x265e1ad83609327 0x266e2d385ab0025 0x268e34482c90e61 0x9524d5c2db0635) (w 0x191440d82930572 0xfac1a549af84c6 0x298e371871b0eca 0x12ba54acabf06c5)))))) (q (q (q (q (q (w 0x1b42550c5230cae 0x105a579c63f0d26 0x1c4c580874905d2 0x277c22f89c09613) (w 0xc84120834c961f 0x1b5c5314b118dea 0x268e4d1872c94c7 0x1fe20b2c1650f11)) (q (w 0xa5414983610816 0x984349863f0c1a 0x1a4c31f860c8f13 0x6a405181aa9627) (w 0x187a051c1ab014a 0x2c5634980a584c2 0x17d2590c64b0bce 0x112a596c7db1076))) (q (q (w 0x2d1e41c843b080a 0x111c180830b17c9 0xff42254b49889a 0x2d2441c830116a3) (w 0x2d1e5a3844696cb 0x2dbe16d82e70179 0xc8c5b8c02d0691 0xb6c1568acd959a)) (q (w 0xd44226844710b6 0x2eae07685369727 0x2e5a5d7c5070929 0x294429d4bb38a0a) (w 0x1cc415f8a989773 0x1c4c3a44a998e66 0x2f3634686b2977b 0x2e4e1eb86f51725)))) (q (q (q (w 0xd2c01682c504a1 0x1ccc39886e30692 0x2f8612b827c97b3 0x2b361918acd0695) (w 0x2f9618583010559 0x2fc628085050965 0x10ba603c32317d1 0x198c3594c0d85ee)) (q (w 0x2f9443946638cc2 0x19ca608c91713e2 0xd8a339c79d1086 0x18ac4ed484387fe) (w 0x25cc20388ca983b 0xffc20088e2983f 0x43c09a4c1f983e 0x2f3c416410f81ca))) (q (q (w 0x2ac0614bcf8b8e 0xf1414d87e09843 0x308e26d87308537 0x3400980171011) (w 0x34009880e984b 0x1d6c5de4c2793f2 0x30ae1ba83629853 0x4e2282c5050b95)) (q (w 0x240a089c0510226 0x299a616c21d0bea 0xc841d04c2f8eb6 0xfea1d0c347069e) (w 0xdd41a54c318cfa 0x104c5de4c338642 0x27ac1338b0a986b 0x2c2a61bc22313f2))))) (q (q (q (q (w 0x30e6111866705ca 0x30ee02b80ef0275 0x30f61eb83d5117d 0x30fe37a83d71865) (w 0xdd437a83d716e5 0x2e3c0728b5a9883 0x260451f89f681cb 0x19b43964c4393e6)) (q (w 0x30ae1908c2a988b 0x1fea229c03108a5 0x1fee00680170026 0x8ce11980570509) (w 0xa12623c7a70269 0x2e425eac13b17aa 0x114a624c3d71236 0x260c61244538442))) (q (q (w 0x312e33085f2984b 0x299a626c6991601 0x313e37a83e10cfa 0x314637a87571471) (w 0x314e34b82670c3d 0x125262ac757189d 0x1d2257ec5c915fa 0x1c4c3ab8c4f157e)) (q (w 0x27c3f6842898af 0x13a6274813a98b3 0x316e2ca858d12bd 0x31763b183fb011d) (w 0x317e3d288030929 0xc3418183fb15d9 0xb941564aed8ec6 0x1b7c38b86210c3a)))) (q (q (q (w 0x318639987310cfa 0x942631c7170e5d 0xdec3788b731016 0x319e34b862298cb) (w 0xab4585867d0e5d 0x43c61d8b5a98d3 0x4c229410f8226 0x27e400b8c268227)) (q (w 0x309e3aa8a6688a7 0x1e3a5c6c62f1719 0x31ae38987310af6 0xc0e18683030559) (w 0x31b6335874513f1 0x31be11282210691 0xfea636c66718d9 0x6340824c4f989e))) (q (q (w 0x31ce50485c898e3 0x20b42e24c758276 0x228c1ea8c6e98ef 0x5c009882898f3) (w 0x11ac258482993da 0xc8c1a74c7b8a3a 0x2a7c23a84ac98fb 0x1874172826a953f)) (q (w 0x1d463d4c7f8c42 0x17a633485e898f7 0x32062578025094d 0x27f25b8cb710695) (w 0x32164c48c838ea2 0x309a643c2e90b31 0x14742544c239846 0x1d1a03ac07508d6)))))))) (q (q (q (q (q (q (q (w 0x3192644c69b082a 0x2fba645c37b0c2e 0xb143544c8d881e 0x1c4c30b8c8b0e5e) (w 0x322e1bd86f10eaa 0x1baa647c75d0e0d 0x194c2b24c918ade 0x325627786a69927)) (q (w 0x325e41e8ac10a69 0x1144227848d1319 0x326e12d83609933 0x187a58ac63f1629) (w 0x121264ec61d011a 0x14c264fc04509e2 0x1dd43874ca181b2 0x329608683669947))) (q (q (w 0x24ea653c0ff0695 0x143c2f14ca98ed2 0x248a656c5ad1957 0x1bb449d4caf881e) (w 0x32ce32089309963 0x299265ac5990e8d 0x1d7c3854a658ed2 0x32e61eb893a996f)) (q (w 0x2de27c803d016d 0x58a27cccb10e15 0xd42658c0790202 0x1bd449d43518dea) (w 0x32f61628a669977 0x1fd265fc5310dd5 0x157c5324cc18072 0x331633a872c9987)))) (q (q (q (w 0x2d1a663c2bf0631 0x331c3994b478802 0x20e41818b50998f 0x24e2181cbeb0796) (w 0x332649d836b1986 0x3302576c69315d9 0x340424cc18652 0x216294851f0026)) (q (w 0x32da5fcc03917f1 0x1c2a665c55f0dde 0xe40af4ccd8ec2 0x1b0c6174ccf86ca) (w 0x1e1434d8839088a 0x334e3ad8b4699a3 0x11c172861b04dd 0x33563ad87848c37))) (q (q (w 0x3302181c76f0605 0x293c5258161109e 0x24f42d088c70246 0x1bb43b5870a9983) (w 0xdac49c893b19af 0x336e2c18bce99b3 0x2c1266ec4011279 0x2a4429a80e90b02)) (q (w 0x24c4436892f08be 0x20b423c847b14a2 0x249c47285c90f0e 0x13e2548c5491266) (w 0x118457044f98e9e 0x1c3a548ca9101ea 0x24c449e863b173e 0x2a44570c507126e))))) (q (q (q (q (w 0x15f423c8b8e9523 0x117c29a848f0b02 0x2bec498886d125e 0x1724416882f14a2) (w 0x12c10088630a12 0x5740af88a516b6 0x239407080f301ea 0x123e2a98933124e)) (q (w 0x117c497886d1261 0x1722582c5530a76 0x2c14528882d15c2 0x43408d8119091e) (w 0x1c2a247c5531522 0x123a548c6ed0ece 0x7641b5893909f2 0x33644928cc9125a))) (q (q (w 0x1bb4659870c891f 0x24e4247892b1276 0x332449685a106d6 0x48c525893c891f) (w 0x160c0f18bce95c3 0x3843fa80f7114a 0x213c0b0815d0072 0x152409184f91982)) (q (w 0x24f43ae870e909f 0x143449589370ca6 0x2294431809b0a12 0x213c0e381ed03ea) (w 0x13e424788c715c2 0xdac66c89251272 0x123e4918cc9125a 0x2e5a27cc50d0d75)))) (q (q (q (w 0x24ea427c2fb0a1a 0x1d5449e4ae18eaa 0x1bc4385893b160b 0x24e4247892106d6) (w 0x2f1c3fb8466891f 0xd343b282508fef 0x123c2b08938973f 0x111c3b585629983)) (q (w 0xdac66e820307ba 0x33666648cc1091e 0x17140e38b471279 0x282a66fc8e7126a) (w 0x24f2670cc3f0282 0x20b466f859b177a 0x33844908b3714a2 0x33742c189390ed6))) (q (q (w 0x151c1b58cd9114a 0x33044958507091e 0x336649d8cc9125a 0x3174463830d151d) (w 0x24d42cd893d0b42 0x117c52a430d91ce 0x160c0798509125e 0x229443186471242)) (q (w 0x80c1068709187e 0xc0c37681c70296 0x24d43ba830d1276 0x336449b856311ce) (w 0x24b42478cc11256 0x231a181c36b1992 0x2c6c203886303ae 0x71c4738935088e)))))) (q (q (q (q (q (w 0xc0e1818922861b 0x1e3a547c7131279 0x1c2431a892f08be 0xab258dc82d1262) (w 0x24dc463867d195e 0x170c2e3850703b2 0x332449688e7126a 0x3304495848f0a8e)) (q (w 0x24c262ec303124a 0x337e3848cd98c76 0x31743a88ce1926e 0x1cbc398857b1636) (w 0x24b41b586ed151e 0x24ac24785471992 0x158c18189251982 0x3176660848f1992))) (q (q (w 0x317449e840b1245 0x1d1c35e870898bb 0x24f45478937184e 0x3324496836b0ea2) (w 0x1bb462e8303124a 0x338e31d870898bb 0x2c6c2e1850719c1 0x2a3c37687310af6)) (q (w 0x3324496836b18ba 0x3304495848f0a8e 0x33042478cc90ac6 0x2c6e55f8784951f) (w 0x21220c9c45f0325 0x24bc358845f0f1e 0x24dc34187510a0e 0x189c34686bd055a)))) (q (q (q (w 0x19b420684150af6 0x231c39887090e8a 0x16843898c270e92 0x239c49a86ed127a) (w 0x2a3c49c859b0a8e 0x123c664892d06d6 0xc0c4928cc11256 0x123c66485628f1f)) (q (w 0x78c04d4a8f9982 0x14ec19885f698bb 0x187400f861e8663 0x2944508833099c3) (w 0x1e3c5828a8e8663 0x7642d085c88f1f 0x339620783e8951f 0x24bc22f86290661))) (q (q (w 0x2a3c41689310bce 0x22945928ce5118e 0x239c49a8c5d1246 0x123c2b1878f0a8e) (w 0x141c18189250ea2 0x33244968cc11256 0x179c4984ce58dce 0x20b45288b55125e)) (q (w 0x22942c181e30b96 0x151c672892107c6 0x24943a8878f091e 0x330449585070606) (w 0x1d22672ccc9125a 0x1d544638ce7882a 0x166c49e85a10e26 0x3384350893c99d3))))) (q (q (q (q (w 0x248458589310c6a 0x33ae4738935166e 0x1d543a386a11261 0x248c49e8713157e) (w 0x33ac4528b2507ca 0x1e3c2a388e7126a 0x24b4660848f0ac6 0x2482672cce51992)) (q (w 0x160c45283e30662 0x24bc22f862916aa 0x1e3c2a38a5119ca 0x24b4660892b091e) (w 0x48c42e43319992 0x2c941f28caf1246 0x170c4988583114a 0x1e3c1b588e7126a))) (q (q (w 0xcc44168a8f118e 0x1d44660892b0a0e 0x123c2a38303124a 0x2292198ccc9125a) (w 0x2c2c592892118ba 0x1d44283833119d2 0x24ac49688e7126a 0x158c3c78303124a)) (q (w 0xc0e2478cc91982 0x231c3a484131245 0x166c49e85a10e26 0x24dc3b38cde8663) (w 0xdac2b186ed0606 0xc0e660848f1992 0x1d74247c6470e11 0x18d42f38b5c8f1f)))) (q (q (q (w 0xc0e181893a995f 0x218a60ac2e91829 0x10ac10b80b9017a 0xfbc20782e705b6) (w 0x21e043804b083e 0x21c1b082671261 0x1ea43d88133030a 0x171c043c8370fe6)) (q (w 0x7a42dd855501da 0x4341dd8abb114a 0xc841a58b0b1832 0x239c49d89350de2) (w 0x24e420f8b4b06d6 0xc0c440836f1242 0xdac55d88a50b06 0xdbc490841f1696))) (q (q (w 0x2e649d83031102 0x30642e3810d010d 0x22941dd8b0b0b06 0x239c49a8b351016) (w 0x24e40f485bb06d6 0x24ec20f8b4b0642 0x248405c855501c2 0x21e181888106de)) (q (w 0x4ce3208b050e45 0x24bc12485e716ed 0x14dc099892b08be 0x1aa42e3882d14a2) (w 0x2294585826f0b06 0x3ec06a8c1906ca 0x155404387f501a2 0x239c49a80b901c2))))))) (q (q (q (q (w 0x2d2c19081e906d6 0xdbc49086f1083e 0x24ec18188811272 0x2e61348bdc810f) (w 0x7a45e741339262 0xc8429f8bba842f 0x24d4645893c8a6f 0xc840e7813311ce)) (q (w 0x2d2c1b7892106d6 0x220449c893b083e 0x123a043c0870606 0x185c39841338ece) (w 0x123e37887130eaa 0x24ec49b86471915 0x1d3c3a88709127a 0x248449c86f1010e))) (q (q (w 0x24d420f836f1696 0xc0c440836b11ce 0x14fe27b8598810f 0x33445de8c170c2a) (w 0x2c165f6840119aa 0x8525bbc5650e15 0xf7421d809d0182 0x15b42518a3507b6)) (q (w 0x16dc01e80370972 0xf60d8812b17c6 0x27617286150b31 0x2c14194803d06ce) (w 0x1bb427b870919a2 0x33545a38cd7177a 0x24d420089391276 0x16ec181836b11ce)))) (q (q (q (w 0x3063a78087124a 0x2eaa0d8cc4f19a1 0x304491421588be 0x1a845938bec8183) (w 0x10c13744a384ce 0xf245f28b52960b 0xc344638863114a 0x24d40e981e703ba)) (q (w 0xc0c440836b11ce 0xc0c2a88880861b 0x305c194803c8793 0xb94352892306ce) (w 0x112c66a8bbd19a2 0xf6c41c843b07f6 0x335c18188e7126a 0x1d6c1b586ed0e12))) (q (q (w 0x1a3417786b2807b 0x10ee3ad8cd5088a 0x24dc21d84011245 0x10ee336862706d6) (w 0x213421d8c3119a1 0x28d42bd85c71062 0x1bb4384803d184e 0x16ec1b588e7126a)) (w 0x24ec3ad830d0182 0x24e404389250792 0x7b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(15,1121523314164293729),(19,1134993974026051617),(25,76473745654672370307825840),(30,9408596135661892214824),(54,15099961385),(57,70124486732194071404748933),(58,7969916788280344584325),(66,4888640138428559205244554033037449),(70,136904701436071),(71,77380661380303427791585442),(77,4722803376017522294813),(78,1080995317846491303),(79,3449113),(81,26125523834744210752942738446213621525698821931025),(82,8781695141208057634985),(89,131401304367238),(91,1004398385019674767),(92,9187519006128649724039),(93,1116991673835397161),(103,1878015339741216787),(105,13134550210372348321833),(109,100067639189659),(111,1099002567986733211),(114,17614096554156082120528953502209196036),(131,240186966055574762560415776788),(135,65968618583412868917040702894438080537),(137,70730204155725630730969234),(150,5608458778881888428056),(151,815249949449183366),(153,9335174031760842072248),(158,42207938353528343586404865519989735572),(169,9187577554573274316953),(178,15237150232416933281811),(185,9298023808193998979227),(186,65289410679062857581273236),(191,9187383865151929393300),(201,32644834507276465109278756),(203,5192893616363044901254205212475552),(215,2150183033198643116711202311913476),(216,42540468506037652354663435912693063842),(231,896317493198864519),(266,102762421323925918308343833),(267,316941969976585270537650118676),(281,732891939054749633958316810245),(284,10773348923201055662084),(291,1148518522441425049),(294,810742502202318980),(295,12544929970196264452149),(296,1026915284316102788),(297,9224471039420614746259),(298,1026919682631049348),(300,161631296610310),(306,614092010897349643393312153734),(309,819750800968704134),(310,65288783413198209519108231),(311,1035923583082487942),(313,3547423),(314,138555176788153),(317,633902377769191254640641196191),(319,1144046262788087982),(320,141304291860705),(325,5132029041279524382573637607260294),(333,262461726587306266396180365340),(347,126941195826498353548787724),(363,124825649438156246720233486),(385,92369244856360),(405,837769598330101906),(408,9445872468810502234152),(410,1318510146938183532983522861252628),(419,846777897163456660),(424,633901771793477300343650123924),(426,100066161532951),(429,5111771392894879038909064716451988),(430,9003074083391569952837),(464,5030641754480161663230886806749332),(469,7084401004151521427520),(472,5152281742740121736583994464714894),(474,1148524020133961878),(475,138553767559237),(486,8633927506343123763357),(492,8633945525139679756445),(500,9187334333253817720985),(502,125355601207437),(508,8633945526239057166495),(509,9408893426020367302818),(513,6641516970059816665128),(524,15089733908562725355524),(526,1144052860663316666),(553,139652608147660),(554,896305396087570564),(555,950348591616016516),(556,124804368744580),(563,11953940561512800755716),(567,1071984270167023782),(568,112163609419908),(569,125357748953220),(570,125358017388676),(575,1468216364308684806),(578,113263121064070),(579,1121523865933775032),(580,126457663250566),(583,5172640921855320698655895604076706),(587,9408965508355497320607),(589,9187577554025129255096),(593,633902377658380194606088642735),(601,15053020595190753755202),(603,65289410679057909577621637),(606,932334193106534532),(610,119860593524899),(628,97019543903250137147932680),(634,21269432945554116374103402128552935444),(636,911162558709718157058575302673),(642,871548477452536442068228743200),(664,14631461010),(667,9187334333803909259399),(671,1080995317645303982),(697,138555176722496),(716,1080995317645164718),(730,62870525954605979326881928),(756,15436906723),(766,27808540622222377347088392),(771,1062977070777794724),(774,1071984270166614182),(776,7084378484496734035991),(779,5192928284428055190603983178080418),(780,18777130473263230519975806581998821396),(781,131404995559591),(817,13577380161132121882672),(825,269902968788186869195566759980),(836,1080994217999302828),(837,1135039063399170220),(840,201218077605934),(851,1144046262788145326),(852,1121499673590669476),(854,125357748953253),(892,98966247776308),(904,621503028255454755554388623508),(911,136905639665701),(913,1153058409375260853),(921,1153060608667254972),(923,1540284403572531225),(924,1950089428534067225),(946,9002839869819446468756),(958,8523404687681248616600),(959,9445881518350417797303),(960,9224227824150620070042),(961,176477790994452),(962,1153061709319880894),(963,316941969976567251741429727254),(964,631422266450292380783674204296),(965,14942159955973048942596),(966,7748447747163028619411),(967,9408961008055680278712),(968,833265998501306502),(969,103065648781396971675320352),(970,125733008043305150622335008),(971,732891938021731965830582026265),(973,14352044320389790793794),(974,14942340130748496445506),(977,1157564209166712884),(979,3514649),(980,3547417),(981,3350811),(982,3416349),(983,27807802878564067291856908),(984,3547421),(986,1121496924677243028),(988,3252519),(990,3350823),(992,732894658104826098746225115161),(993,9445881521098324426911),(995,3547433),(996,14610298719827390726178),(997,3252551),(998,14905446625006743552034),(999,15089914065743839068194),(1000,3252585),(1001,3285317),(1002,1148555905367113890),(1003,1121524415689392192),(1004,3449141),(1007,3547445),(1009,3350845),(1010,73753367372096930460573897),(1011,3350847),(1012,80273342496803),(1017,3547457),(1018,756685010740740136),(1019,2028429149014349121198275170451460),(1020,1053947328648847525),(1021,8634103167071704154212),(1022,900800198816596040),(1024,111527244178577625526616072),(1025,3481929),(1026,77378373727311667563593878),(1028,864771401797632064),(1029,1121499673590669445),(1030,138548264091780),(1031,139647775719556),(1032,138548934877277),(1034,9408979012007419617453),(1035,103064505213886385210654752),(1037,8523301086745796616327),(1039,8560158544446727987336),(1040,27808540730312616896020500),(1044,8855419053362740494448),(1045,1531279404549349396),(1049,3514721),(1050,100065357119620),(1052,9335106449725394895010),(1053,3481957),(1056,126453636186244),(1057,7121271975400583717014),(1058,684627416702812184),(1062,3481969),(1063,21269940112270350741253668588879085585),(1066,1008886589873487968),(1067,77378373754333815083688096),(1068,810728206269186100),(1069,9445872477612233072813),(1070,70730683699002957085638806),(1072,139648245620868),(1076,9335097462319832735908),(1078,1121523316177961144),(1093,5192928284428055208616731950260389),(1110,5172640917321664286063109030035616),(1146,11363649243757330898964),(1148,7084373967159050666048),(1159,107598382910851808959569961),(1172,15385039454025237831721),(1186,1134992872366907445),(1199,136354073264332),(1211,7268841412844082880644),(1223,1116993323170717828),(1225,6004209810874544182295957709594641),(1227,41875631250592733429665244409371000980),(1229,9408893443614701092999),(1231,5192876272810673208979631618916509),(1233,633901773896676373164203933900),(1235,7084401004151520624668),(1237,8855301951524280041616),(1239,4685801179856761649532260978843780),(1283,67102172214685994126139542),(1284,2892057),(1285,855785096552554646),(1286,6936804533563372576901),(1287,69823140833611887920095368),(1288,3416421),(1289,1265563178243768342),(1290,232759326336479403015212810248),(1291,3383639),(1292,8855121781692070961176),(1293,42540468506035234244706733728592011414),(1294,544759509646406076895413289100),(1295,9335097462319832473764),(1296,9408979025203170214108),(1297,186923151335444),(1298,89620802109591),(1299,101709120864280),(1300,129757137502260),(1301,2007221),(1302,1157564209166024768),(1303,141303955062848),(1304,68010047175512486482985096),(1305,119303454654488),(1306,9408979022452780179644),(1307,5192876272810894574414864539975825),(1308,9445881522748867182780),(1309,141304358969408),(1310,17249017920),(1311,1148557007965921461),(1312,100066027315221),(1313,8265114223702903947304),(1314,89464680070542517336350758),(1315,1099001468877013064),(1316,2105408),(1317,9408668240539762811030),(1318,9445854480807251869865),(1319,9408668240540568117398),(1320,3416405),(1321,2892117),(1322,29319919527915765629190164),(1323,1049422282772512792),(1324,8560329705973257527465),(1325,2892097),(1326,97021019827457707723063328),(1327,21269615559049534883946869228933873696),(1328,2596428234244067602451461721817108),(1329,631425591623309979134427627668),(1330,1139547610023657656),(1331,9445881522748867313852),(1332,9408979022453115945148),(1333,57429843203460139597349006),(1334,623994324093810174514053849224),(1335,42540427933790804520439880442526998706),(1336,70729281728435107755532450),(1337,977380085454143540),(1338,77380144655277889710006432),(1339,67101249760377172994998414),(1340,77380144799410672119652512),(1341,16712114228),(1342,9187577545777181294761),(1343,9445872508951536042172),(1344,9445872510601272983731),(1345,141304157642977),(1346,2150158270771006118241827568320546),(1347,16980549684),(1348,9002857885867424587923),(1349,6936804533563641110676),(1350,9445872513898734166197),(1351,106390194929467784755159071),(1352,1139547611097399480),(1353,5192893616363044901254203937390749),(1354,631420148985217471730276384918),(1355,9445872513898734067869),(1356,5192923329947815094563755007525026),(1357,1103483076057809046),(1358,21269615559049534883946869228665438240),(1359,70126110225834137407783044),(1360,72846082639502610793832584),(1361,3416373),(1362,136349240836228),(1363,12416524441),(1364,9445872508949925167261),(1365,2793781),(1366,1535758262815981588),(1367,3246933232537424920596),(1368,26598876928343399387545608),(1369,2924885),(1370,3837377679277026476052),(1371,103065648925529754084966432),(1372,8781695141206178586793),(1373,9334881264245931221140),(1374,7010591510958125162646),(1375,9408893424920318804130),(1376,3514709),(1377,9408979025203170181304),(1378,1153058409375244457),(1379,1044936279962443912),(1380,9445872513900344737885),(1381,1153058408301527221),(1382,73752887558569537844977832),(1383,9445872513899069612189),(1384,347127895805225232848442309977061838684296),(1385,347127895805321794589395165407953789517960),(1386,347127895784965108583386372167512590778504),(1387,9445872513899808129203),(1388,633896029395852146902847185041),(1389,34155880939183128199897126),(1390,77380587593332631719485609),(1391,70124818809619494066241672),(1392,1157565308678242344),(1393,841876607301413202392781619268),(1394,59155838735741777352989303377482260548),(1395,77380587377133459179020441),(1396,136901613223960),(1397,136901614051380),(1398,77077913385045457242562722),(1399,2793769),(1400,2531625),(1401,77380661380311127124476073),(1402,65288783381671362859958405),(1403,628941247145531512119742349454),(1404,5829855727766254919704),(1405,3449161),(1406,21269757543346214365297005674463756296),(1407,21269757543346214365297005674597974024),(1408,1153061709319880926),(1409,5608458756888971116553),(1410,1035923583082487959),(1411,5111771407403575510474127448834244),(1412,633902378470167539338148495518),(1413,9335106447525834768546),(1414,3449129),(1415,139653279187013),(1416,76471347316702669368885381),(1417,9408924972107674493094),(1418,9408924972110828724393),(1419,31435318297265438351065096),(1420,812122821762973238486863757380),(1421,633902378470239620021729198242),(1422,38689205310397982842585120),(1423,76473561146694288360972484),(1424,9408924972111030050985),(1425,62871706505693199774892168),(1426,9335106447525364908189),(1428,9224471039422762541239),(1429,129662016957052695708631120),(1430,1391671665465532452),(1431,732891939054749636707565772838),(1432,732894659137843769623208861734),(1433,8633900483645847994530),(1434,9334881264245931221125),(1435,1531277205525930013),(1436,13134536684180303421481),(1437,77380587521266241387438240),(1438,21269615559050744104914389037461471264),(1439,1026930679088717888),(1440,103065648925530853865095200),(1441,9445818464106941382829),(1442,1387139475112747033),(1444,5192876272810820787439669213397137),(1445,864791195288018969),(1446,3514697),(1447,2695465),(1448,77378373727311667630825632),(1449,633896029395834128106291191965),(1450,1531279404817907785),(1451,98966515687445),(1452,1535786853541388356),(1453,14647012050793696116740),(1454,9187541525778134745284),(1455,9445602263833815408807),(1456,17613853160286055090968586459025743899),(1457,9445602263833211363488),(1458,5192923326923987750380801516372113),(1459,67102393593621030745907350),(1460,693273020434064477219409018897),(1461,1026930678283411508),(1462,125357748830277),(1463,7047444454062500708488),(1464,9002857885867424759941),(1465,9002857885867559002276),(1466,9003029036947587162290),(1467,77380440032886442341892248),(1468,129204898652212),(1469,900799093062967305),(1470,70730683680981960566825122),(1471,812122821504678280811744927752),(1472,9150454356455372243110),(1473,12544812889798481444884),(1474,9003056068993060470853),(1475,9003056068993059692581),(1476,1148555359906676799),(1477,4949482415780776796520441406890021),(1478,1080989261941514281),(1479,14610298737421724516418),(1480,869298644079460514),(1481,42540427894171886084087061399695802528),(1482,3023201),(1483,21269940112270350741253668589885849632),(1484,5192891141994123632034088530215056),(1485,99136086627472196929921094),(1486,141303956144228),(1487,604183654732200676539210301572),(1488,17249017968),(1489,9335151503865019850935),(1490,9408830389920510238877),(1491,2531609),(1492,2924873),(1494,5192928283521324121560996096958642),(1495,812122821762973238486863740936),(1496,1387139475112755225),(1497,21269940112270350741253668589684523040),(1498,631420148985217473379543826582),(1499,18777313052093003310028687415124893716),(1500,229254080528404),(1501,1121500773102297238),(1502,1153061709319749822),(1503,841872979749375778082781855764),(1504,864776896871931929),(1505,2793753),(1506,154487289839636),(1507,14351864145614343290884),(1508,9187564043226247266488),(1509,9187577559523090243768),(1510,111229993524735999197642800),(1511,38689205319407381657157652),(1512,6936804533563037032601),(1513,3481897),(1514,17281748935912820717339926705188536328),(1515,138553968631975),(1516,5192923329947593733634870962725032),(1517,1044962122512515238),(1518,1121523316177813670),(1519,9261364506677715837076),(1520,89466672332408328712167460),(1521,86871620378757),(1522,8633945523490613641361),(1523,77077839598069161934553250),(1524,75564874335441879278280861),(1525,5192893616363044919269153611989152),(1526,9408708773487305965734),(1527,8523251547150365376687),(1528,123314603042287727034376258),(1529,1116992225001381988),(1530,1135039057156775977),(1531,77380587633871627650638012),(1532,1044962122310688903),(1533,1153061708313157822),(1534,1022420481855627428),(1535,812122821762932697843544236040),(1536,1022418282630906004),(1537,77379997225458082443272352),(1538,812120101089506725772176728081),(1539,75564874335441879479607453),(1540,77378373727311667765043360),(1541,67102393539577835217404049),(1542,792320314938127971692275114016),(1543,348491517940605776222563223910101816721542),(1544,1116998822943662096),(1545,8449437547608159715461),(1546,1076461478293684399),(1547,77380661434325732129390767),(1548,828762948898250902),(1549,66497856797758229383905413),(1550,1117018059497611305),(1551,12953575454),(1552,62871780364728738858016908),(1553,633902378470293671467688763580),(1554,981897982156210240),(1555,9408979025203170214076),(1556,1148557008100139198),(1557,869299193969549462),(1558,1603406818918072355),(1559,9408979022453853921468),(1561,9002880406064719110292),(1562,9445881522747390484639),(1563,9372085504066308186279),(1564,1139542110049312935),(1565,84628054252205136379322373),(1566,106115557138460),(1567,1139516820879220884),(1568,1139516820879220900),(1569,120958426636352),(1570,9445872513900345000045),(1571,129660541032845124865015828),(1572,106115557138606),(1573,1603340298196131908),(1574,9445881522748665872591),(1576,9408979020803512697013),(1577,8892375605650314944687),(1578,1148557009375109293),(1579,631425893486019173392735183010),(1580,84931761487178633834856480),(1581,1139547059999326365),(1582,4722803376018327773213),(1583,84930876147055783683063816),(1584,348491185511912385671640094802524149088418),(1585,9445872510601272983739),(1586,75264044833085625088704680),(1587,8892375605648435830950),(1588,42540427933790804815610302520303665314),(1589,1032519373425441507983682633796),(1590,17181794526),(1591,1098981675520925859),(1592,8154186043692512592004),(1593,84931761631311415976001568),(1594,21269615559049534883906320337264082952),(1595,125731864331660682236395552),(1596,9002880403865561489436),(1597,8560262140434175893637),(1598,9002857887516692086932),(1599,70126220951332925597876358),(1600,8560262142083443769477),(1601,1135039056150536257),(1602,1135039060378656865),(1603,1080995317645164735),(1604,9445881521099398045855),(1605,5172640921855320734684142732902562),(1606,8523224525002509770911),(1607,9408961008055680303320),(1608,9224471039423501000882),(1609,9187564044325691793560),(1610,1144046262788169902),(1611,196269000294468),(1612,12101964889459450839107),(1613,7010591510958326538409),(1614,1121527164670107874),(1615,122608969900183),(1616,14631461015),(1617,9187564043775398912184),(1618,855785096552431639),(1619,73751411801025943633633433),(1620,1157562008532746280),(1621,77379554490087314904653984),(1622,77379554463060768935116959),(1623,1121526065091354820),(1624,65289410679069454651039877),(1625,1121524413810147368),(1626,633902378359568160581247025326),(1627,9408961008054606430392),(1628,869298644079411240),(1629,134702322483240),(1630,77380661434358717813727397),(1631,9224471039423299338386),(1633,1139547610023395481),(1634,77380587633871627650638044),(1635,5192923328738372621993826374189200),(1637,9408960999808268959897),(1638,9408961008054002262200),(1639,534845714311296607532533055623),(1640,42540468506037652354663435913095741602),(1641,631425893227580087885358186656),(1642,1148557009173881022),(1643,1139547609419489464),(1644,1121528814004142120),(1645,38689205319405178875781140),(1646,869299743725256744),(1648,9187550532977523703905),(1649,9445854496203099398328),(1651,9445881521098122977439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8406880430fe9 0x179c670408786c6 0x18d438440c18c6a 0xf601e893c861b) (w 0x30543ea43c98b42 0x10ee55f874b0e92 0x14dc1b0861504dd 0xf2446384130e96)) (q (w 0x24d4391843b053a 0xf42cd836b11ce 0x24e41b789210642 0xc0c4408b4b124a) (w 0xf2649e893915c2 0x231c2038bbd1275 0x1d8401e859b0b42 0x1d2201ec93d0792))) (q (q (w 0x21c61943c98ec2 0x24e221dc32116e2 0x100421d403d807a 0xdac65d8cb91246) (w 0x24bc22f8b168877 0x24f2570c9310c6a 0x3374491443b8876 0x2c9e5ac853a962f)) (q (w 0x24f25a3ccd91271 0xd8c1b08043181e 0x2d1c38486d70dba 0x1ddc4918b1711ce) (w 0xdac49c803d125a 0x2d1e1098b64962f 0x218c02f850b15c1 0x24ac49b8627168e)))) (q (q (q (w 0x151c2ad8b170e12 0x3c449d8a650dda 0x248449c89230eee 0xdac47389350876) (w 0xf449683031102 0x24ec58586a88877 0x239c49a85f70452 0x206441d829d0c4e)) (q (w 0xc843b280e10a76 0x24bc2ad892b08be 0x151c39189310c6a 0xdbc49086f10e16) (w 0x24e45a5803d125a 0xc0c440843b124a 0x2afc49e486386d6 0x2d2c473893510c6))) (q (q (w 0x218e18188810876 0x2c2c145880b010d 0x99c29b88e7126a 0xc841b5886306c2) (w 0x249449c836f1242 0xc0c440843b1696 0x852043c93b1262 0x32a404342158aae)) (q (w 0xf601e892d1272 0x1baa043c38914e9 0x2bd2145c6ef0bce 0x3ac09a430380ee) (w 0x218e55583388877 0x1a7c53ac4810c39 0x2bd6349874495c3 0xce204bc0971439))))) (q (q (q (q (w 0xb141264b1781e6 0x2d661ee87329697 0x2d961218389068d 0x2eae34c85b30e95) (w 0x1bcc38983db0e5d 0xe6c53e4c0f8d06 0x34e22780d294fb 0x1f0a618c7131911)) (q (w 0x30ce3b48713082a 0x2642627c769159d 0xe4c1a54ca98a92 0x32ee1c6834a9973) (w 0x33060fa807d02b1 0x32e2664c7551779 0x1bbc3c74cb98de2 0x337e31d870699bb))) (q (q (w 0x2c62672c6350e0d 0x2c6622784510aa6 0x11c2674c1d90859 0x11c43044ceb9552) (w 0x8142ef4ced90d2 0x1bbc5fc8a9e99df 0x190424187070db2 0x7cc2ef4a9f800e)) (q (w 0x1d14643874899e3 0x32ee3788cba99e7 0x331253ec56114f9 0x98c3104cc58de6) (w 0x4d267ac4830bce 0x318a5e2c44f178a 0xb2c3454c638cea 0x33e62f3860899ef)))) (q (q (q (w 0x14ea5fbc6f317ed 0x1c642bc4cfb90c6 0x2a8c19c45798b4e 0x16e60fc85b899fb) (w 0x1ae267fc6430e19 0x2f0c09b4d0185ee 0x1bc41c687089787 0x1c4c1f18bf69a07)) (q (w 0x341e28886d29a0b 0x342636a84ef0da1 0x181a618c7571861 0x1a743684d0b8452) (w 0x34362d085c68d3b 0x180a243c387090d 0x1b6c37286091696 0x343e29184b08dcb))) (q (q (w 0xa4a688c3871349 0x4946674d1384c2 0x34564368998999f 0xfbc2134d17934a) (w 0x25746888d169a33 0x1e1c0ec89749a2f 0x16843a787610a0e 0x26444c687091342)) (q (w 0x157c2b086350f1e 0x26944cc89ad0dde 0x4340a48123119e 0x345c2a3895d08a2) (w 0x1cf4162885c8f1f 0x32bc06087090c12 0x26644d686350bce 0xe1c377855f1322)))))) (q (q (q (q (q (w 0x1e3c68b895d133a 0x4cc4d4478f934a 0x28844d641339342 0x2d542f9857b0cda) (w 0x26a45288a110dda 0x113c3148b190ffe 0x1c2a42ec549132a 0x26b44bac6ed0eaa)) (q (w 0x2634510c5611352 0x26943c78d1790ba 0x17cc2bd8c448f1f 0x2a4654889a89a37) (w 0x347637687670e11 0x26944cc863b1352 0x2574688878f1342 0x347e66189a88f1f))) (q (q (w 0x1e3c4c8895d070e 0x9841b2478f934a 0x94017815e9a43 0xe1c68f8ca89a47) (w 0x1772654c95d134a 0x16f44c8875f0abe 0x166c29a89ad0af6 0x32a422784510a8a)) (q (w 0x34542394d2589fa 0x266268ac78f1a46 0x26a44d08d1d0c76 0x34542af89911632) (w 0x2b0464c8d25021a 0x32664c68ca9169a 0x34c4cc8789124d 0xbc3da89a11286)))) (q (q (q (w 0x11cc356885d004a 0x1e3c4ae899d132a 0x18d44cc40d3931a 0x1bbc4d487550e12) (w 0x326441e89ad01a6 0x34c68f899081a7 0x217631d8d1c81a7 0x264458c89a91342)) (q (w 0x266441188031a3e 0x121a069c98d01a6 0x34a411c5610c9a 0xb6c13f40d39442) (w 0xa5452c861f06c2 0x26343af808304c2 0x18ac3148991124e 0x1b6438786ab1a2e))) (q (q (w 0x121c4ca870d0dba 0x121e4ae80d30c4e 0x26642438a911341 0x28866898926890f) (w 0x11cc356862d004a 0x189c3c7895d132a 0x121c2b0898d1332 0x18bc510447381a6)) (q (w 0xc430286bf1342 0x179c313895d004a 0xc9c17482ac8d5b 0x98411f836506ce) (w 0x1afe4ae899d11ee 0x1afc493862f0265 0x25dc23884d70c0a 0x3042f387090d5a))))) (q (q (q (q (w 0x26344cc84730dde 0x121c2af85611322 0x257447b80d30c4e 0x13cc24240d38f1e) (w 0x1884239c61f0267 0xc8437b834c890f 0x90c07c834c8d5b 0x20c0b046bf8dee)) (q (w 0x269247bc55d0f1f 0x16ac62640d381a6 0x1ee63dc825892ef 0x34e4ae8d1101a5) (w 0xd2a4c6c41306d1 0x90c356499186ee 0x1ec149499d86ee 0x152c4df49a18c8a))) (q (q (w 0x2a462068c069443 0xd2258cc2df0d4d 0x29c2603c2430646 0xbfc3684a7185fa) (w 0x31363998b250d2e 0x32662b086ed0e19 0x12c4279803b0911 0xbc23a4ca9894e)) (q (w 0x2cdc0e68b409a23 0x1a4c3114d158b06 0x347e018824c9a2f 0x1b7c3028b5d0582) (w 0x1d9c33a8a7f0e5a 0x34961c28a4c9a47 0x1aa2693c5e714b1 0x1c4c30b872f0c02)))) (q (q (q (w 0x2be2694c7230dee 0x3d420c4af983d2 0x5c4224d2b81d2 0x211644b800d0026) (w 0x34b628785190025 0xb24697c3a70559 0x1132698c7310e5a 0x20a2699c347031a)) (q (w 0x10ea414c9ed001a 0x84147443b8392 0x4043b24d35805a 0x349e31c8d269a6f) (w 0x34e617584fb0b31 0x246269dc6e31811 0x1bb448c4d3d8eaa 0x350623b85449a7f))) (q (q (w 0x202c1a580d10fd1 0x14dc1b0825b1616 0xc84485821b1776 0x24723f4c37b0de2) (w 0x8ec6454d438822 0x350c5858349157e 0xc84378821b1216 0xecc1294d4586f6)) (q (w 0x35166a2891c84a7 0x35141248abf1239 0x86c6a18b0b0692 0xdec37883211216) (w 0x24743aa8d289a87 0x34a61bd890b0436 0x86c6948c8b1239 0x1fa66a187e91216))))))) (q (q (q (q (q (q (w 0x34d262ccc590269 0xff464d4d298576 0x350e2af8cb69a6b 0x17da3f4c7e91231) (w 0x4045884d4588be 0x1fa448a4d4786ee 0x28443368c2c8fd3 0x9040108292985b)) (q (w 0x97c06b812a8043 0x11be133846e9a93 0x1cba6a5c05d0275 0x287a6a6c58f0d12) (w 0x7dc2234d4f8492 0x354e34987849aa3 0x1c223f4c7e911d9 0x11c26aac6550eba))) (q (q (w 0x1d7c3844d5789ae 0x356e3b08d029ab3 0x301a633c25d18cd 0xe261c486f7078e) (w 0xf1e092806b02b1 0x3432239c47314b1 0x1a646834d0d83a6 0x35763498c9c9a0f)) (q (w 0x1c1a6afc3850e19 0x156c3874d618ab6 0x29e62ae8a789ac7 0x359626e82cb0d11) (w 0x359e39981a10de6 0x158a0bac55d02e9 0x35a60ae81590106 0x2d52282c5810a09)))) (q (q (q (w 0xe1c6614d6b9566 0x35be2c987309adb 0x17926a8c3951aa1 0xc9c5f444ed89da) (w 0x30bc25188389ae3 0x242c10d875b0802 0x18d415f86889ae7 0x35cc38484451846)) (q (w 0x1c4c3768d531072 0x1004251890b0436 0x23b448a87610702 0x35ce48c8907123a) (w 0x1a4c38486d91939 0x24526bac75d0c76 0x30b46134d779a7e 0x29141dd89190f7e))) (q (q (w 0x190c48188e515b6 0x23a410f86270c6a 0x24446b988f10fd2 0x241c48e89151aea) (w 0x34f43844c2d9aee 0x245448e8d77185a 0x34f622d8cae985b 0x23fc3a881e9085d)) (q (w 0x1f0438388fb0ab6 0x240c5e987eb0c6a 0xcdc56d87db1546 0x1fa4474821d043e) (w 0xe1c43e836b120e 0x30b41c288e505ee 0x1d546b988f111da 0x87648a891d1232))))) (q (q (q (q (w 0x2d1410fcaab0a71 0x1cc42bd80f10a9a 0x1c4c3aa821d0776 0x24743f488e91232) (w 0x30b41c3887d06d6 0x23ea10ec8ed122a 0x11dc24c8a1500c6 0x345c5a1811503a2)) (q (w 0xd5c55f859b1186 0x1b7c3a387450826 0x1a4c6478c9d0a8e 0x874488875d0c76) (w 0x2474483890b0436 0x23941b58d7311e2 0x30b41c3887d070a 0x245469f88ed122a))) (q (q (w 0x87631d8d5c8437 0x11c23e0c39919ad 0x107437547e98062 0x36e06f80db02e2) (w 0x2da069c0d31111 0x137467b40b78372 0x107626a8d108373 0x14da43ec6ed184d)) (q (w 0x1d6c607453786f6 0x230e3ab8d529113 0x318a472c3771621 0x1d5c68248e98de6) (w 0x23c63208c9891db 0x1afa47dc6f7180d 0x18fc63346bf871e 0xf1e1c183c691ff)))) (q (q (q (w 0x298a073c0e702c9 0x1c4c61141658e26 0x222e3ad888a9207 0x26ba0cbc375032d) (w 0x19843394907800e 0x21628a80848ce7 0x2f62247c37b091d 0x2f14069490b8dea)) (q (w 0x24563b88b469223 0x34ca48cc6ef1a45 0x1bd4634491d87aa 0x6c63b181b0935f) (w 0x31323b1c75b19a1 0x1d546354a638c7e 0xc7414e831e9623 0xc7e19286be863b))) (q (q (w 0x241a192c7551205 0x148c04246bf80de 0x128e20884a2810b 0x6c2481c6471231) (w 0x1bb458841b18dea 0x1c0078c70920f 0x15f42c084b29233 0x44e00b81129623)) (q (w 0x2c0e5bd8b031119 0x1ccc5a2cd650341 0x2dee11b833a968f 0x2c023fbc21b0fed) (w 0xe143844bc58eb2 0x19f418786d497b3 0x2aae555833e980f 0x1cbc2bd83bb0a72)))))) (q (q (q (q (q (w 0x163454b4c0f8e5a 0xdec4ad4c238e2a 0x30b632a8d1c984f 0x1bb4384863b12fd) (w 0x127c3674c4d8ece 0x309e6138c4c98c7 0x1c2a626c4d70e65 0x14942f24c6786f6)) (q (w 0x181426a87e898d3 0x14ec6958b1098d7 0x2f62638c21b16aa 0x40447c4c998caa) (w 0x1fee4eb87fa99a3 0x1fea67bc7130dd5 0x23a682c5890b1e 0x2c0434d82c91a62))) (q (q (w 0x1cb433d87fb0b4e 0x275c4bb8d0514d2 0x2d1a688c713120a 0x2382691c3dd0b26) (w 0x22744b88a05048e 0xe3c6534d3392ae 0x1ac12f8292994f 0x3c003810a9a7f)) (q (w 0x35762d088e29aa7 0x1d326b2c6a10c45 0x199c5f34d738d42 0x26ea6bbc62517cf) (w 0x34826bcc50d0a12 0x177a6bdc6dd0706 0x1d5458044ed89da 0xb4416986b89afb)))) (q (q (q (w 0x143c2d585e085a3 0x360620387c29aff 0x360e1be826117d9 0x1ac435c82b10ce5) (w 0x1ac619089908563 0x66c17382c71a5d 0xb1e0e08a770332 0x30d20fec1fd037d)) (q (w 0x1a0c39642e78eb2 0x86c5b049919346 0x2f1e10d8bc696c3 0x1062002c21b0009) (w 0x86c5ad44198436 0x1e2e10d878a96b7 0x28a3e6c21b0f99 0x86c3e740a38436))) (q (q (w 0x1f2610d87c88f9f 0xa6a542c21b1509 0x86c087429b8436 0x39610d80e4821f) (w 0xa5210dc21b1a55 0x274a695c06b04be 0x3262697c6430c9e 0x3f45524d858ece)) (q (w 0x263c1b24d8781ee 0x984689860d00ee 0x362e1b6803c9b13 0x32e06580cd0351) (w 0x187a066c38711e1 0x36362f382610c72 0x12ca6c7c5531379 0x141c4fd4d918436))))) (q (q (q (q (w 0x364e328864b137a 0x1c5c1b2825b0559 0x2f1c3cc4d958dc6 0x8e43c587b68f33) (w 0x25cc6be89708473 0x2f1e3768d848f6f 0x2f3a6c2c5070d71 0x5826cbc59d0afa)) (q (w 0xc0c4c78aa500d6 0x27443a889fe9b33 0x3400988549b37 0x1b3a6cec9c9002e) (w 0x12ca6cfc67b0a36 0x16344224da18832 0x11e42464da38b2a 0x13dc4224da589fe))) (q (q (w 0x1d6c66a8bbd0ada 0x1bd46178a3f09b6 0x10044424c2f87ae 0x19d436a4c2f985e) (w 0x313626a8c4c9b4f 0x1cbc39987150b2d 0xa5401182909b53 0x2b5e3718ad68047)) (q (w 0x4b644c812d1119 0x36ae37386450c3d 0x36b616582c90341 0x30625bec22316f9) (w 0xa941f34daf86f2 0xddc5b94db1853a 0x167c2ce8b8e9b67 0x2cce12d8b329b6b)))) (q (q (q (w 0x36de1c2836706c6 0x2cce1b38b331529 0x36e608083791825 0x2c5a6ddcabf0e99) (w 0x11746d04b178782 0x36fe66b89f49b7b 0x125624a8b4f0509 0x187a6e0c03b0909)) (q (w 0x8c41424dc38c66 0x187c023861c9b8b 0x11fa023c6690cce 0x58a23fcb8f0f96) (w 0x1cba3e5c16101a2 0x19ac4fa8b8f8dda 0x19ac5c74dc78cca 0x371c4f84b8f8cca))) (q (q (w 0x1baa219c4370866 0x1dac4fa432b8656 0x358e3268d62886f 0x371a6e4cb2b10a1) (w 0x2e3a21cc43f0872 0x2c141b14dc78ed6 0x31245c74b0586c2 0x165a624c2a713ea)) (q (w 0xe043c84dcb87ba 0x2a7c320861f0e1e 0x2a7e4f186690cce 0x36fa6e6cdc713e9) (w 0x2de41b044398872 0xa0c14282570462 0xdc4624895096f3 0x1bfc4f18643126a)))))))) (q (q (q (q (q (q (q (w 0x3ac19f4dbf8872 0xeec1ee82311172 0x27d46248dc712a2 0x36fc5bc87bf1546) (w 0x1fec313843305de 0x130425d84c30c6a 0x278c321893500c6 0x10e437f87051372)) (q (w 0x11c24240eb92d6 0x130433380eb0c3a 0x2a7a023c9e30cd2 0x33844e487770ab6) (w 0x19a433380470c82 0x12ec42289f113c6 0x1cb2023c4c30982 0x3ae332866b0dda))) (q (q (w 0x157c219ca6513e9 0x372c07544398732 0x10e44fa876b1b8e 0x11c26184bb13e2) (w 0x3ae3a389f8808f 0x10e63028d1f0c05 0xf254fc0fd02b1 0x10c1364b7980da)) (q (w 0x10ce21989c884db 0x27243b985290d9d 0x19a4332866719c2 0x1d3420988da9a3f) (w 0x199c335859b0b42 0xc5c68f89f09b7f 0x11c15382a3062a 0x347c31d89f09a3f)))) (q (q (q (w 0xa9c02382a3062e 0x347e32189f0808f 0x29633486670149 0x12126e3c6ed13e9) (w 0x347c0524dcb8ab6 0xd9a023c04712d6 0xd82052c3830246 0x1e640324d1f8642)) (q (w 0x7a42ac8a9c80cb 0x7a4216479986e6 0x3dc08e8cc09b9f 0x6f439f8a769ba3) (w 0x48405f81590312 0x104c3e14189814e 0x11e02389e2837b 0x181a53bc0630509))) (q (q (w 0x14c2143c28d050e 0xdcc3cb428d81aa 0x19ac1ab80ea8f2f 0x187c4f140eb8cce) (w 0x25ac333866901d6 0x19ac2d7874481d7 0x371c3844dd38cce 0x33844f140eb81d6)) (q (w 0x199c07587691392 0x1e2c3dd40eb8cd2 0x3ae07589f48cd3 0x130c25d85bb0b2d) (w 0x157c10a88968f77 0x85656087bb1392 0x165a3ddc8b90af6 0x371e26184bb0abe))))) (q (q (q (q (w 0x3cc19f82150fb9 0x24d44eb89b90462 0x190c31a86410e16 0x85645c857b01d6) (w 0x278a6eac229067d 0xf5c1dd8951042a 0x1dac5c7872d07ba 0x27d4332866b0dda)) (q (w 0x371c1b88896842b 0x1cb41ee8cd712a2 0x27d462486ed171e 0x24d410a86650cd6) (w 0x278c21b80eb0c86 0x3ac32189e2842b 0x155c0788bb8886f 0x17cc5d4848c9893))) (q (q (w 0x2ea64ba89f48be7 0x278a21bc4371269 0x24d64f680eb0c76 0x27b6075864113c5) (w 0x35f41f7859b0f31 0x199c4fa87550f0a 0x24d4283875105ee 0x26e410a8983086e)) (q (w 0x2a723ccc9f913da 0x1e146be83ef0b36 0xbdc33389f50eaa 0x8544c18751086e) (w 0x24d44f689b90a0e 0x16dc5c48a5e953b 0x1304333866b1b7e 0x91c1dd85bb0986)))) (q (q (q (w 0xdb44b5895118ca 0x1d4417b82a3153a 0x26e428382151306 0x24d42f58799112e) (w 0x130e4f6843704e2 0x1cb40dd81950185 0x1d543c28d7d14ce 0x1994333866b0dda)) (q (w 0x236c45c89f5008e 0x7ac0ec81e310e2 0x8544c18047838e 0x16ec35584bb0a56) (w 0x30e49a89ed0982 0x26e406185530985 0xeec52f40c393da 0x35f453383ef0b36))) (q (q (w 0x199433387550f0a 0x260c3a8843705ee 0x27b44dc8507042a 0x30c4eb86ef126a) (w 0x27b44dc855313ea 0x12ec4f6852b008e 0x13042dd89350d56 0x11e4fc82151306)) (q (w 0x1eec3f840c38866 0x1cb41dd8593085e 0xbdc332866b171e 0x2de410a8983126a) (w 0x10dc13880471392 0x27d407586fb0dfe 0x275c4f689b90186 0x29942e6872c8187)))))) (q (q (q (q (q (w 0x1d3c4fa8c6d0dda 0x2724332866b0186 0x18d44f140c3808e 0x10ba061c0eb0186) (w 0x1d7c6e9419589d2 0x19ac2c9872c8377 0x6ec4fc44338cca 0x260c06181d111b6)) (q (w 0x30e02389c9042a 0x30c44b855f1751 0x11e4fc80471392 0x27e43a384311b99) (w 0x19ac07580470e02 0x154459e40c38cce 0x31b42cd836b03d2 0x260c333874707de))) (q (q (w 0x27e453383bb0186 0x19ac332872d0af6 0x3ac02386fd0e02 0x105c1bd83e6842b) (w 0x27240ddc1bb0866 0xa9c1518a67042a 0x1d1c37e86650556 0x3ac023870113f2)) (q (w 0x27d406186670cd6 0x225c1c3896a842b 0x361210ac047042a 0x6ec3c24433972a) (w 0x27d44e489f914ce 0x199c15189830ea2 0x1c0433282ab054e 0x85407580470dfa)))) (q (q (q (w 0x2ee2023c0c3126a 0x11c4f840c388be 0x44408b8418808f 0x6ee1bb8a0a81d7) (w 0x10a210ac37d0895 0xffc10a42a387de 0x1dc42c98b58842b 0xaae32b86d0854f)) (q (w 0x2c42214c077153d 0x9423844378a02 0x1e6c41285868977 0xb9e2d782e68983) (w 0x22a4460898d1141 0x13a63498b008987 0x256c46682e71315 0xffc615455392f6))) (q (q (w 0x19964b8898911c2 0x30fc620802d0209 0x19ae0758b108ccf 0x1bee1eb87711215) (w 0x255c4a482e712b1 0xf0419f46fd9192 0x8d419f47018462 0x1db453c4235877e)) (q (w 0x234417389c08f33 0x88c5da47bb92c2 0x11c1bc832106ca 0x9a407c885490e3) (w 0x21c41b28d370eca 0x27144e883790642 0x3fc1bc8aba90e3 0x22e61bc8364912f))))) (q (q (q (q (w 0x368246dc7131989 0x113249ac46108f2 0xda24a8c3d70ee2 0x225c4b9496b8dce) (w 0x30bc44f49839182 0xd8a4dcc883113a 0x2c424e4c37f0802 0xed44b849d78832)) (q (w 0x88c15649e3940a 0xd8c1b283f707fa 0xde44b849ed808e 0xc8445c49f1913a) (w 0x27e631e8d1693eb 0xd424c1c983113d 0xe2c108877118de 0xf5c37a888512c6))) (q (q (w 0xefc19f4a79987e 0xb4c35a4a9d8456 0x1872141c2f10506 0xbc631986930bce) (w 0x270c4ef82e711a9 0x11e42334b3d92ca 0x2094413879b0fa6 0x256a233c4c70b0e)) (q (w 0x23ca2c3c8a907ba 0x11c3c28b1b0802 0x10044798abe8f37 0x22ca3e9c369008e) (w 0x22ba412c9c30b26 0x1f22413c9b10b26 0x221a3e4c3f107e6 0x2d664a0895b13ea)))) (q (q (q (w 0x11e425987bd04b1 0x14ec26387f68f7b 0x1cac3054b898a72 0x310c4a74b8f8de6) (w 0x117423d89349753 0x30ae61a8960926b 0x21ea617c71508a5 0x30d446e487b986a)) (q (w 0x31b61dd8d189887 0x25f4614c4011851 0x88c1b04cc592ca 0x30d44664d19844a) (w 0xf0c19f4da192b6 0x1a4c6e1422b8456 0x10043a44dbf8bce 0x11ec02984909b87))) (q (q (w 0x37361bf8bec9b8f 0x203242ac12510a9 0x375e08f8dd3824a 0x304c3b28221176a) (w 0x27c437b83210d5a 0x22744ee8971140a 0x370a356c04712ae 0x256449f89410e26)) (q (w 0x376636f860293e3 0x25644a0875b13e1 0x37763508bc49bb7 0xfea6efc6830499) (w 0x11c15643fb808e 0x286e0238a1a855b 0x222a1fcc04707f1 0x11c5a9488b808e))))))) (q (q (q (q (q (q (w 0x2c960238b2496a7 0x2c1a1e6c0470799 0x11c1ec4b07808e 0x22b602388ac87b3) (w 0x65a4cfc047133d 0x11c3fc4197808e 0x2afe0238abe8ff3 0x2b625f5c04717d5)) (q (w 0x11c41c4ad9808e 0x2c2e0238b0a9073 0x4f213dc04704f5 0x11c30b413d808e) (w 0x2ed60238bb48c2f 0x2a5251bc047146d 0x11c3c44a95808e 0x36023800c8f13))) (q (q (w 0x2d225c9c0471725 0x11c54c4b49808e 0x2f960238be49533 0x5a009c0470025) (w 0x11c4cd4017808e 0x315e0238c569337 0x26ba630c04718c1 0x11c04249af808e)) (q (w 0x6c602381b0810b 0x322a3b1c0470ec5 0x11c2474c8b808e 0x2bb60238aec891f) (w 0x2a4a669c04719a5 0x11c48a4a93808e 0x34c60238d30922b 0x29c258dc0471635)))) (q (q (q (w 0x11c5314a71808e 0x34b60238d2c94c7 0x44a163c047058d 0x11c6db4113808e) (w 0x36ee0238dba9b6f 0x2cca5bec04716f9 0x11c6ca4b33808e 0x365608f8854808f)) (q (w 0x247c4898dbf1211 0x22126dfc223120a 0x2e441a383750716 0x378e08e880c9bc3) (w 0xd9a42cc00d10b1 0xbdc35d4de58252 0x37366e688349bcf 0x25226f4cc151b75))) (q (q (w 0x2e4a53cc9cf14f2 0x376c4ab4deb98de 0x37b607c88089bb7 0x1cd426e8dad0d11) (w 0x27f2628c1a118a2 0x5c41a4def85ee 0x5c4064835801a 0x143c696800d1be3)) (q (w 0x1bd46284df38a32 0x3782628c3e30e26 0x19142534de18482 0x37d631f8d16894f) (w 0xfea6fbc0f112ad 0x37e6225844d07a6 0x2e446fdc3fb088d 0x37e66fc82fd060a))))) (q (q (q (q (w 0x37f604186571a1d 0x148c687841d0bb9 0x97c5ac4d0f8cae 0x4c44ad812512b6) (w 0x37de6fb889c96b3 0x216600b801310b1 0x111c226830507f5 0x441118dcc9bff)) (q (w 0x4600a82250016 0x373609184131665 0x104c52786e30e91 0x31e41a84e018246) (w 0x29c42214e038dea 0x222c1918a709c0b 0xf5c63783470696 0xf2c538488b8dea))) (q (q (w 0x3400b87f49c0f 0x3826538844a8feb 0x37fc1ed83cb07f6 0x1c5c6a64e0b8eb6) (w 0x216c5388a990712 0xf5c4a8808705fa 0xfdc53840878dea 0x2d421c4c44d088e)) (q (w 0xe241e5883914e2 0x1bd430b86b092a3 0x2f143608b4696a3 0x1c4c39887330de6) (w 0x34842cc4d4d8bc2 0x1ccc27786c10282 0x2212360c5e10bbe 0x3522706c93f01e2)))) (q (q (q (w 0xc9c1dc8361035a 0x22726a4cb33055a 0x18e467c4e0f81e2 0x340098df099f3) (w 0xef41df87cc9be3 0x223c07889489c23 0x15740418aa09c27 0x34c42c788449543)) (q (w 0x2f145de86a10d3e 0x385e34d8b0a9c2b 0x1d64389887f1c29 0x894110834c9c2b) (w 0x37f62ae8dfc9c33 0x37a2687c55d1a1d 0x3c44a94de98e26 0x3cc4414e1b9132))) (q (q (w 0x224270ecb5710f2 0x283a70fc94b01e2 0x35ca289c5130902 0x2cdc4594d73882a) (w 0x1d946f48b0a9c43 0x1bd419086b11c32 0x1bdc1218cf89bd3 0x9046ca8bb49c47)) (q (w 0x326a6cac9010476 0xc841ef89a7157e 0x28941b243df91e6 0xf3454549a78446) (w 0x22e2545c411157e 0x185c53448b984be 0x20c2ae815e9c4b 0x1d645928d4c82bf)))))) (q (q (q (q (q (w 0x2f1459286c11a9b 0x1d242088d310dba 0x1b061c187590e26 0xbfe17f83090559) (w 0x334a713c1150875 0xc143ea40118022 0x248c17388c69c53 0x30a44924e2b9276)) (q (w 0x36ca716c93b1246 0x27b2717c6f70486 0x10241564e318476 0x349c4f54409881e) (w 0x85670382149c67 0x57a0b7c16f1c09 0x221a687c0831a1e 0xed43084e059372))) (q (q (w 0xbf41828d488c23 0x25026a4c401088a 0x26244ad88f316a2 0x278e4f189569c0f) (w 0x2d644a08ded1c0d 0x13c4279874496b3 0x13dc2db4ded8912 0x2cca703cbbd0f0a)) (q (w 0x16346124b33957e 0x38de33e8a1a9c6b 0x38e62d885b31849 0x36ca71bc7571c6d) (w 0x2a45354e3b8476 0x66c1638b250e7e 0x4c00c42c783da 0x32d200cc00d002e)))) (q (q (q (w 0x380437182610b66 0x1cfe2098a4f1496 0x1842520ca411109 0x1112308c10d0642) (w 0x37e45c88d491c52 0x10045f68d1904b6 0x19142444a6b8642 0x174c25484b1008a)) (q (w 0xd944774cb58b56 0x28c2714c2250446 0xf841a44a318aba 0x24041908bb51b2a) (w 0x36721f0c6f5071e 0x215271ec5b10b66 0xf846a3834d01a2 0x1bd41c783211b2a))) (q (q (w 0x21562d788ca87c3 0x24d26cacdd312e1 0x745c4457f8afe 0x38fe01b828e9ba7) (w 0x3532720cd2713d1 0x16645804d4d9bba 0x12a4322850f0ba6 0x97459245d3895a)) (q (w 0x18e42f38a690c42 0x286a721c5930de6 0x39163ac85931b5a 0x1fd26a6c5931a99) (w 0x4c41a47f58026 0x741df8238906b 0xfde1fb82ac8473 0x20161c488051071))))) (q (q (q (q (w 0x2302723c0a9017d 0x392607080ed1576 0x11dc2458e33161d 0x392e1908d209c67) (w 0x3484726c6e714b1 0xd82728c6451c9f 0x1dc40434e5384c2 0x884620891a810f)) (q (w 0x379612f8de49cab 0x2a3210ac2150711 0x2a3637a83d717be 0x8525efc2ff0529) (w 0x17e20ffc77103fe 0xc141fc42158cda 0xfda3b8cd51089a 0x11846de43f787fa))) (q (q (w 0x29620480a487fb 0x3632518c0831461 0x7fa6a8cd2704fe 0x7fe4bf89e91212) (w 0x348424e832717bd 0x2f7e32b82611ca2 0x14563b685150bc1 0x2d9e2048b670559)) (q (w 0x13020b7c3d902dd 0x348448444c1898e 0x18fc7274dbd844a 0x395e16282ac9c9f) (w 0x39662c982050d81 0x267c72dc2fd07b1 0x397e1018e5d8712 0x265a722ce451665)))) (q (q (q (w 0x1ed448b49978642 0x2a92730c22111d6 0x121a731c129024e 0x156c38644878c86) (w 0x3b444d4e658cb2 0x35c1dc4e67917a 0x1b5c11d8aa5055a 0xf343588347141a)) (q (w 0x6ec1b0825b04be 0x6ee1908a031516 0x3562545c55b1499 0x1662734c64f0dde) (w 0x1bac3a68531097e 0x2e565ca86b89cd7 0xd8414782bb157d 0x904515834c9cdb))) (q (q (w 0x227a737c321131e 0x168446f4e719c92 0x2304076889e9ce7 0x38409e88611ceb) (w 0x263c6a38a009cef 0x47c6b6880c9cf3 0xba413f4e7b824a 0x39446908dab06ce)) (q (w 0x10445024dab84c2 0xd2c1e6825b06c2 0xc8455d81bb0de2 0x39f64c78bb49ca3) (w 0x1d944728a031cce 0x3841908a2b1402 0x1bac06c845691cb 0xd841308e7f8bd2))))))))) (q (q (q (q (q (q (q (q (w 0x5945da8abf0a6e 0x1ed43b282411cee 0x267472888e50de2 0x239620f80e10642) (w 0x2552740c6431299 0x3a045ec4e8394f6 0x3a0c4ab87551d03 0x2394741c95512b2)) (q (w 0x2802472c0e11cc2 0xf544c44e85987e 0x3a1e190834b1576 0x1dde10587771cb9) (w 0x3b44c7825b1bc1 0x22f473383b517da 0x38450181bb130e 0xf7c4c54de18642))) (q (q (w 0x221a1efc18107aa 0x22ac5da80ed11f2 0x34d45c848f99316 0x9041ef88f91a6b) (w 0x1bc43da834b0eca 0xf7e07083211bc2 0x166c2d08e011191 0x37866c1894c91f3)) (q (w 0x1d846f086dd1d01 0xf7c4aa89591282 0xf7e0708e6111ca 0x103c20483cd1c75) (w 0x118c04587ae91cb 0x28ac1a4408b8b0a 0x2afc1e6823b08c7 0x2a9412f83610822)))) (q (q (q (w 0xc840dd80fb0206 0x1d920ddca03122e 0x39e42c2cb331456 0x2a923d7c9170642) (w 0x40407c898f1172 0x1ebe19087af1173 0x1bac6f485711941 0xc842f48a2b1402)) (q (w 0x2c2c5004ca1933a 0x9841b084111bc3 0x161448b83211942 0x1ac22c2c9170642) (w 0x107c0b285851456 0x328648b8de08b0b 0x96c6508a2b16e1 0x4145f1841306c2))) (q (q (w 0x118a6f0c32101a2 0x2ccc60c823b1942 0x6ec3d785851bc2 0x6ee19089171406) (w 0xf341208dd71831 0x225c6538e610f6a 0x118e378832101fe 0x239416d8e3f0255)) (q (w 0xc841e6825b06c2 0x11d428945858de2 0x15944d58b19096a 0x1c3414a86230ed2) (w 0x1ebe7308e508a27 0x26ae07d83450b09 0xd84375825b0fa9 0x1024407845908ae))))) (q (q (q (q (w 0x39945874ca18252 0x188c3638779156a 0x27ac3218709052a 0x144c38446c793be) (w 0x1b1c5e389eb0c86 0x97c0e78037157e 0x8ec650812b0a6e 0x26ac3548e2f0452)) (q (w 0x40c07d86f10642 0x28942098d188a27 0x2ed2289c513123e 0x203c363c6a90476) (w 0xd94111825f079a 0x3ec08185131832 0xc841ef84630f5e 0x1212231c1bb083e))) (q (q (w 0x188c3b4877d093a 0x39fa3bec70d052a 0x1c4612d82610e22 0x1ebe1af8d290811) (w 0x59422c84570dd5 0xc84430811f024a 0x190c3be870882cb 0x2c2c3fc8c1513d6)) (q (w 0xd844cb83a7157e 0x59419087650696 0x1c4437887b50482 0xc84378834b133a) (w 0x27aa0b2c7b50482 0x2afc3fc82950c86 0x14dc12f8037074e 0x1ed41a5876502ca)))) (q (q (q (w 0x59637883211cc2 0x40409f8e6d101d 0x4fe1a280d10642 0x4fc08287af0255) (w 0x8ec55f413f81a2 0x4fc40586a9101e 0x4fe068832106c2 0x96c1a2cb0b13d1)) (q (w 0x107c0b2813f04c2 0x203209fc1bb08c6 0x203c22c845719ee 0x1bc4190813f1016) (w 0x6ec231816501a2 0x494082413f883e 0x25d222bc0d1000e 0x31bc08283eb0282))) (q (q (w 0xa7c00582a9123e 0x5940688457027e 0x118c0dd86f1083e 0xd2c585835a827f) (w 0xa5c25085648553 0x193c73486070e1a 0x88c725834486b7 0xd161908c1906ca)) (q (w 0x2ccc1568253101d 0x1aa4717823b0bd2 0x97c15483451016 0x2eec60c83650446) (w 0x1bc4231813f1c96 0x4fe190841f0376 0x3ec552825f1701 0xf5450683211d0a)))))) (q (q (q (q (q (w 0x94e11d83f68377 0x3a1a0ddc1bb130d 0x14dc09543458de2 0x8ec2898ca107ee) (w 0x1bc419089ab0d52 0xf5608180fb01fe 0x2022231cc7911e5 0xf3412f86a904a6)) (q (w 0xf545dd8c1906ca 0xd1407d810308c6 0xf7c0c081bb0de2 0x28020ddc13f0642) (w 0x115c55281010cce 0x4064c38e8501a2 0xf4c5c883f71579 0x28ac7188db284a7))) (q (q (w 0x245c4c3810104a6 0x96c1d541018642 0x41440587af06c2 0x334406884570256) (w 0x596080832102ca 0x1d945c883f71935 0x94e37883211976 0x20321a2c3211a69)) (q (w 0x202c082814119ae 0x94c0688457068a 0x1c2a0b2c10102ca 0x31bc08284350282) (w 0x2c4798e191a32 0x4043788165002a 0x3545ba82ac82cb 0x38bc404823b0bd2)))) (q (q (q (w 0xaa41d5880b0d52 0x30645dd8e4b0de2 0x4041b2825f0446 0x8ec354425f8642) (w 0x88c12f834513da 0x6ec080816506ca 0x4067418321027e 0x35ba09fc1ed078d)) (q (w 0x370414a41658ed2 0xab41848bdf0377 0x1c34174827f09e6 0xd9c321860d14b2) (w 0x97e1b283270dce 0x57a1d5c5610f1d 0xc8445c43d39cde 0x27344de83d307ab))) (q (q (w 0x35b451043d39136 0x1c3432c89b1111a 0x15242a383d30de2 0x1be21e9c54d0a96) (w 0x15242a583d30806 0x246a080c2710202 0x90c717858507c6 0xf7e321870887a7)) (q (w 0x4aa1fbc1410ac9 0xb9c2c980d108ae 0x277c2478d6d16a2 0x100e4ee8b9d120a) (w 0x193c73482810e45 0x100c30b86c68503 0x27745ce890513be 0x19641fb42818502))))) (q (q (q (q (w 0x277c391870b16a2 0xa044ee8b9d120a 0x147424484aa87ef 0xaec18d868b096a) (w 0x98414b82871616 0x8403d802f04b6 0x159422b81050016 0x2e840a083d30d56)) (q (w 0x38bc391870d01a2 0xfdc327899d0486 0xa2435440218502 0x27745ce8b0b0e46) (w 0x53c1ad407b8446 0x281415d82c9052e 0xe9c58583cd07d6 0x26741218e2f0e1a))) (q (q (w 0xd94111807b0c9e 0xc840108bbb1832 0x1ee11f8a1e8043 0x4041c2837712a9) (w 0x4740908aa48203 0xa0634b861e823b 0x2a42143cbc30a75 0x4721adc2ad0faa)) (q (w 0x226c51981f91962 0x26f451889bd0b76 0x76c410411d8262 0xf4e44d88bd1cce) (w 0xfae5aa8507156d 0xfde5aa8509156d 0x1812201c5b112bd 0x2f4221ac6750c96)))) (q (q (q (w 0x1a0c156445787c6 0x22f42c183d288c7 0x161650f82ac8943 0x1e12333c10112dd) (w 0x19144f346c78eb2 0x4bc02186f98526 0x4be041815f069a 0x1612043c211010d)) (q (w 0xb6458588fb17fa 0x25b21a6c293052e 0x1dcc38745858caa 0x4044b847118caa) (w 0x1dc035880c8efb 0xab41918ca68f1f 0x355c30247af879a 0x36d245cc6091013))) (q (q (w 0x1bc453e48fb96b6 0x160c0f183ea932f 0x279445a897f1357 0x256c4d5896c93db) (w 0x28364b088a912c6 0xd1c1eb84570caa 0x34745064a259986 0xd1c1eb8cc3144a)) (q (w 0x16e42ee4a2588ae 0x12d425c84d10bca 0x11322dcc9a30e5a 0xd240a5832314e2) (w 0xf5c66b876b18de 0x27b44e24a318de2 0x30b45188a0c93db 0x25945128cc308ae))))))) (q (q (q (q (q (q (w 0xb7c0358294944b 0x974373861f090e 0x28341f187af194e 0x259c32187090ed6) (w 0x9766168cc30de2 0x1ebe5728ab315c5 0x28c6192868910f9 0x2d52548cc970bed)) (q (w 0x88412e4a5394a6 0x199c3be8a250476 0x97608089650202 0xd1c60087290c09) (w 0x90c563834c944b 0x1ac22c8cec869b 0x90c18f834d00ee 0x199c378825d0c9e))) (q (q (w 0x199c3788a7d0efa 0x152c4cb896084bb 0x976333810104ba 0x1da418fc3df12cd) (w 0x25d44b944598de2 0x199c08084590aca 0x355a12ec77d04ba 0x2ace3048605005e)) (q (w 0x325425a8475141d 0x120c31182df1632 0x1be03782631036 0x2812131c7551589) (w 0x98c4b9481b9ab6 0x97432c81010efa 0x1da4545425d8cce 0x121c00382548ccf)))) (q (q (q (w 0x1b6414982950572 0x2ade20383c8941f 0x2b0a563c3df1299 0x346c29a4ac38dda) (w 0x40412e893e95c7 0x2b965d2895e84bb 0x974080839112dd 0x2dd662f813884bb)) (q (w 0x124a5c0c75f0e0d 0x97449f44939006 0xf545a841018202 0x279a12ec377122e) (w 0x97450143d59c96 0x25bc44d825d9402 0x157c3854b918e9e 0x1c425ddcc991396))) (q (q (w 0x258c4b687118abe 0x35b45024bbb9776 0x2f0e3558d9b12e6 0x350c4b183e1139d) (w 0xe221f0c6f10722 0x29e41eb83898296 0x157c480897b139e 0x29e637883910e16)) (q (w 0x258c4ad808712e1 0xf845e18a7911de 0x1bc41c8874f1776 0xe4437883df1126) (w 0x21e0808b910e9e 0x245c3a78e251405 0xf865008a2b06ee 0x2dc408280d107a9))))) (q (q (q (q (w 0xf561bb83210d62 0x164c1ea86171405 0xddc5158a0107c2 0x1d3c4b78917139a) (w 0x162414643e18262 0x27ac2478b5119ee 0x193c2f4832113d2 0x1c8c32c856507be)) (q (w 0x1bc43a7870b0262 0x384289428d8722 0x88c70c810506ca 0x107c14680150016) (w 0xc8437883910262 0x123e72a88f2851b 0xa344f58a6b12fd 0xe4437883df0262))) (q (q (w 0x193c562428d8e9e 0x258c22c89708a27 0x21c1f08391051a 0xe4456540878202) (w 0x21c2a3854d1722 0x972043c1010e9e 0xd6c703425d8e9e 0x1cc41ea856d157e)) (q (w 0x1c4c30b8c5718aa 0x1d444fd8a03182e 0xc8448b85bb0e9e 0x2804515825d06ee) (w 0x261c5358a02851b 0x25bc1bb825d051a 0x1d444f2425d8e9e 0x1bc43a783df1932)))) (q (q (q (w 0x351c5ac428d8722 0xe221eac9891316 0x123c1ea8253068a 0x19643858565051a) (w 0xe4437885bb0e46 0x1c22129c74f04ba 0xa363a787510b0a 0x37e4445814b0ac9)) (q (w 0x1c244b9865912ea 0x23bc4b8828d12b6 0x9741c886f104a6 0x4043a780870b76) (w 0x19dc2348606810f 0x9762d9840284a7 0x3332146c6590ac9 0xd164e8897b0aca))) (q (q (w 0x2ac21c4c5611499 0x355450243d580be 0x222c0a58dfe87c3 0x179c10e440387ae) (w 0x229c5ab810688b3 0x25543768ac6820f 0x123c1c2893e891f 0x2162247c74f12aa)) (q (w 0x1df22c2c5890b1e 0x21e0808087091e 0x183427982ff0375 0x9846908e4f064e) (w 0x4860908de28203 0x12b425884eb0911 0x123e130825e8377 0x2802256c0eb0965)))))) (q (q (q (q (q (w 0x1b7469044eb9506 0x114406448f891e 0x1df61cd889c8d63 0x222e022869f0909) (w 0x121a526c7d91095 0x29e62f38a6b84c2 0x2032563c4091b6d 0x344c0dd43038606)) (q (w 0x263c092824508da 0x6ee04186510706 0x26d25acc26113cd 0x27aa5c8c6430cb2) (w 0x18325ddc91f091e 0x98469083670e7a 0x296e52d842e97a3 0x2f425d3cba70269))) (q (q (w 0x29f42434bdf8c86 0x2afc1b086dd0dce 0x1e3c6ca8d13047a 0x9845e88125023e) (w 0x28144f489710c86 0x121e48d8a010736 0x20417784f910e9 0x17c41db8d130522)) (q (w 0x21345d8853b0452 0x1e843d28aa314a2 0xe145e8810d026a 0x27a44b8864304c2) (w 0xdbc0f48a051742 0x2774243889d01e2 0x13ac3a78087139e 0x7b421442919402)))) (q (q (q (w 0x49453c89e8890f 0x2f4424744f99046 0xa4432784f913d2 0x13e650083851236) (w 0x1e3e09381291019 0x18245fec2291761 0x14ec22d89e90bce 0x4d43d08aa314a2)) (q (w 0x27a2600c0f1021a 0x7a46008a0517be 0xe1427c889d06de 0xa44377864f010e) (w 0xa4627589cf1402 0x25c227cc45b1771 0x15244e742918522 0xa3a148c4eb0522))) (q (q (w 0x18e468944eb848a 0x315e1948aa49803 0x2cdc2c181dd1681 0xa4451e8a009683) (w 0x317e2d78e008523 0xe0c599829d0e7d 0x17c17d81948e7f 0x103c1b44c7983ca)) (q (w 0x325e67e87a0881f 0x4540e88c9b826a 0x205a653c36f1943 0x22f44398b370a12) (w 0x14260e38203041a 0x257a40bc51b0da9 0xe6c3884cb18b4e 0x32ee0e881348e23))))) (q (q (q (q (w 0x311e08a81d1188d 0x334632786ef17b1 0xe145dd8123113d 0x33f632189e899db) (w 0x9845358bf9141d 0x190c1ef86d9070a 0x2fe62d78cf0941f 0x283e6688385141d)) (q (w 0x104c1f44cf193d2 0x346e20587f887d3 0x1c221c4c39b0711 0x34d63278d298dde) (w 0xcb42458cf112e1 0x33c60438a010522 0xa543fc840b1409 0x29641b0849d1a26))) (q (q (w 0x1b6436e89e904c2 0xa441c28d2517b2 0x280467889bf0cb2 0x33444b8429192e2) (w 0x2d4e72d8b528ff3 0x2792678c3d91bfd 0x11326a3c6550c86 0x33c26aac20307b2)) (q (w 0xbf42254cf18406 0x14fa17eccf1080a 0x2fb46e1877f04b6 0x22d2202c6dd0dae) (w 0xe5c50789090eee 0x296424e82948a7f 0x360c202477784c2 0x10161cb8bd90dba)))) (q (q (q (w 0x1dfe4b18a8b12c1 0x238217ec20305f9 0x166c2d083c9080e 0x10a462b8d208793) (w 0x315e3ac8a02880f 0x196a678c291139a 0x280c3ab8a4b04c2 0x31c26abc5eb0246)) (q (w 0x2e6e6d28b9b08f6 0x20b44178a5115f6 0x1d5c4fd8507151e 0x355c46f8a031492) (w 0x1d3c4d28291010e 0x355e67889bd08be 0x8f423b8d650635 0x8042d08d130f0e))) (q (q (w 0x237c03b8023038e 0x47c091898f1b32 0x279c5e88261021a 0x27ec2838c5d117a) (w 0x280c524875b0eae 0x33c42dd85631aae 0x226c3a78291010e 0x2f4218dc96f137a)) (q (w 0x18e46c68d271116 0x276c4b78a0313ce 0x7429d431b8636 0x2a8c528833b1712) (w 0xc9c5f3860c803b 0x344c11e8abf06c2 0x263c4f3864504c2 0x25bc3adc083122e)))))))) (q (q (q (q (q (q (q (w 0x19145e8488b9406 0x222e501888b13ce 0x2e260f582fb0859 0x33d2445c88b12dd) (w 0x16040d746518ca2 0x7429d85390006 0x222c18d400394a2 0x29745c4431b9136)) (q (w 0x1722445c50d03d6 0x10843e78d9717e2 0x2a9c18d4421877e 0x8e45d8431b9136) (w 0x8e61b780f10672 0x124428180590959 0x14ec40c8803091a 0x5aa02cc11107fa))) (q (q (w 0x10640678339077a 0x29443d5853b08ca 0x6043d08b111546 0x269425081351042) (w 0x7a41b780f10262 0x140e28288fa82d7 0x29443ef882d16f6 0x119433547ab903a)) (q (w 0x5aa47dc53b0a72 0x16742cf80870a86 0x33c42d08a490636 0x2e2617986ba94bb) (w 0x2ec41de85f1150a 0x3c41b782350672 0x2a8c528884d0a76 0x1e843d285810b7a)))) (q (q (q (w 0x297408b81351042 0xdbc078874f134a 0x7a42ce859f010e 0x1d5c4fd8a490636) (w 0x29761488cf11406 0xac4346849712dd 0x1e942c085bd109a 0x1d3c4d281351042)) (q (w 0x21c1b7859b01e2 0xc6c0f4859d0b3e 0x1c4c2d088df1492 0x33c4501875713f6) (w 0x20725e8ca5d0522 0x14e400d87398e72 0xac46da85bd16b6 0x20b4424813b0a0a))) (q (q (w 0x21c07880030f42 0x125c346859d0b3e 0x45c2a0896f00b2 0x27ec52e8bd10222) (w 0x237c50187130eae 0x16842cf859d03d2 0x166c524836f19e2 0x3c43a789a50522)) (q (w 0x171a001c0870636 0x1f7c4168b7b0cd6 0x3c447d881d14a2 0x280a02cc1e906de) (w 0xa444fd82b18eae 0x13f425389bc8cd7 0x172422d845f08ee 0x285c41b853b0a8a))))) (q (q (q (q (w 0x1e843cf87a914a2 0x16ec2b3813513ce 0x2e243e644a78262 0x14ec3c583bd0be2) (w 0x8d45bd83391762 0x20c43ef8a51109a 0x14042e48837105a 0x7a41b780f100b2)) (q (w 0x129c02cc1170222 0x26941b781e90cd6 0xc04380f10e9e 0x8d6524831b19e2) (w 0x29c40b780470f01 0x7c42218abd060a 0x3502023c37d07fe 0x279c3cf8d27142e))) (q (q (w 0xdbc0f4813512de 0x276c524816f81e2 0x3ac00d8bb0860b 0x20b409d85c917e2) (w 0x207452887a90fbe 0x6e0788d97134a 0x1a7c374868115c9 0x18e46c6898d0c06)) (q (w 0x15ec4f382610bce 0x6c29d853908b6 0x7a415889fb0ef6 0x16ec078841f06de) (w 0x1bcc3a78b41117a 0x237c4b7810d13b6 0x11a00dc305022a 0x237c00d898707ba)))) (q (q (q (w 0xc14086811512de 0x33c45a088bd046a 0x21c3a7831b0006 0x280a001c9170522) (w 0x166c48b896f0d82 0x3cc45e82050b26 0x226c14880870037 0x1e245014047939a)) (q (w 0x18fc080898f00ee 0x8d61c1891713ce 0xa4c501835f011d 0x37f44c78add0062) (w 0x20c32b8d0f0a46 0x166c2f58917046a 0x164c36042358706 0x317c46f81cb117a))) (q (q (w 0x245c14881c71406 0xa4e1c1859b0006 0x15e469080d702f1 0x1b6c36e895f0b32) (w 0x1774698850f0a32 0x117c2bd89bd1466 0x317c389853b0a72 0x102c2088bc50706)) (q (w 0x226c4e68e59177a 0x23dc32d4179922e 0xa5c147826106be 0x17540b043058706) (w 0xb144c780c70e66 0xc1411e82c10586 0xbec439820f00fa 0x20743f9842b05de)))))) (q (q (q (q (q (w 0x396445e83c102f2 0x280c5de83ef157e 0xe0c11a89fb0526 0xc48b8291010e) (w 0x27342cd85eb1136 0x1cca11ec96f008e 0x1ad40a3866d1cda 0x34c427e86dd1af6)) (q (w 0x1c4c1c185e10bbe 0x2ef42088bc50d1a 0x16242c7895e828f 0x279c34f81470527) (w 0x51e5e2891716b2 0x178c2c484ef12bd 0x26f45198b3b0bbe 0x108c0a34305939a))) (q (q (w 0x2ad411483391406 0xf045e2830508be 0x27345018e59117a 0x106218dc9171136) (w 0x117c5ff804f00aa 0xb5c12b86f8809f 0x106405081a716c2 0xcf44d28229046e)) (q (w 0x12cc02789bd0106 0x83c43982fb0116 0x200c42682af0636 0x2afc1e082730fbe) (w 0x1694073868d07de 0x204c40c81cb0b46 0x2f145de88bd103a 0xb9c72c817911be)))) (q (q (q (w 0xe0c11a89fb1406 0x245c4d28291010e 0x27342cd889b0006 0x11e4b78047047a) (w 0x289c1088e0b1405 0x245c138804f930e 0xc1c05240559136 0x6940ef88df10e6)) (q (w 0x8a414782ef0856 0x164c45e83c1156a 0x13f402583ef0bc2 0x2d64246849106ce) (w 0x207440c87f31006 0x23dc4de845f0a76 0x1504086859b122e 0x2ad2050c3830036))) (q (q (w 0x12cc20c8465046e 0x168c2d2811b0232 0x21cc46f83c10116 0x81410781f9117a) (w 0xd92052c9a5038e 0x8a414782ff064e 0xc6c02589fb156a 0x200c4268b590922)) (q (w 0x14ec40e88190fbe 0x23dc05089bd08be 0x4342cd89170706 0x273402a801b0a82) (w 0x16244af40a19136 0x28cc59d85df195a 0x2844b741a5937a 0x154023801b014a))))) (q (q (q (q (w 0xc1488087139a 0x30d44b7401b9136 0x11e2d088df1406 0xc148859b0036) (w 0x280c72c896e8037 0x3cc45e8291122e 0x15644d89cd010e 0x188a050c4850c49)) (q (w 0x263c64f80230d86 0x245c203863f14c6 0x47c04b898e814b 0x164c48b83831c8a) (w 0x169c4af896f040a 0x15450185af0b56 0x21c07080f3117a 0x1564e6889b0522))) (q (q (w 0x19bc27382f316c1 0x6ac0d48545028e 0x285c426822913f6 0x2ad45938af504e6) (w 0x279c40e88131032 0x2694182845f0a76 0x72c1f78bc50e26 0xb9c46f8e59117a)) (q (w 0xc5de8abf055e 0x273402a8a030522 0x25e48b889b0036 0x29440bc869313cd) (w 0x21cc04580a30f66 0x72c1578097041e 0x22f41f78abf0782 0x21c72c8bc5177a)))) (q (q (q (w 0x237c0018917134a 0x154501829105ce 0x25e4e6889b0036 0x27344de8a331675) (w 0x39b403b898e8147 0x19b43998ad71a42 0x279c55a8b270452 0xe0c48b845f16b2)) (q (w 0x279c3228d12828f 0x12220bccab50452 0x12a40af86451aa6 0x5e422d8cb50962) (w 0x28c0418519040a 0x163c0a389bd1466 0x25c2d585a712be 0xa44043832d0706))) (q (q (w 0x273402a8a030006 0x9c4027896f1136 0x273444d89170522 0x25bc5538e44809f) (w 0x280c102810d122e 0x21c07080f3117a 0x13c4e6889b0522 0x32b42d4895e80ab)) (q (w 0x51e343895e812f 0x1b0450d85ab0b4e 0xe0c5998593040a 0xbcc3594179922e) (w 0x27ec337868d0636 0x25dc3e684b3178a 0x5a40b384e10b56 0x16242c7818312be))))))) (q (q (q (q (q (w 0x106436e8d310af6 0x8dc1b383650f16 0x1ec44268ab516b2 0x14ec40e88190fbe) (w 0x269447b89bd08be 0xabc14e871300aa 0x46c48b83831666 0x72c04383c10232)) (q (w 0x13c0868179117a 0xb9c46f80031136 0x59e4e68a030522 0x257c0b484e10965) (w 0x15ec2c4858f0306 0x1b7469841a7934a 0x69c5ac836706ca 0x1ec455a82370832))) (q (q (w 0xa44043853b103a 0x69e0018917134a 0x174c6a98ad51bd9 0x28cc041815f1bfa) (w 0x69c22d845f137a 0x59c10788730116 0x5e445e83c10396 0x237c14e811b0232)) (q (w 0xcb41c182e71666 0x226c0018917010e 0x154027810d139a 0xa445018713083e) (w 0x20144b7405592de 0x1544c38a270422 0x9c44e6804f021a 0x226c00189170522)))) (q (q (q (w 0x1561c1875a809f 0x158a045c78913cd 0x46608f8d9900aa 0x213a0b3c21b1621) (w 0x19b44fd81a78ea2 0x16ec08c41a98af6 0x158c6cc41198706 0x35a420380f70d7e)) (q (w 0x17ac19689e70232 0x31c20d5c3830b76 0x11e4416845f14a2 0x1e1c2e489bd08f6) (w 0x27ec3a8850d00aa 0xe0c4d281430f12 0x6a469841df838e 0xa741f2872f1626))) (q (q (w 0x2ccc6bd8d2106ce 0x21cc4f3826103be 0x21c0d581c70402 0x280c3898003122e) (w 0x27ea0d4c3830522 0x98423b87511bea 0x20b44f385450b8e 0x78c4098a51142e)) (q (w 0x6a445e8b370b06 0x6a64b78a03010e 0x19146c184771c99 0x26f44f3896f0a8a) (w 0x160c4098509142e 0xbf470588bd166e 0x6a44c38a271406 0x245c148808704e2))))) (q (q (q (w 0x13c00d889b0006 0x1a4c6cf825c8353 0x1e120d5c71315ea 0x35a20efc6a1082a) (w 0x38408685bb154e 0x1a6415589bc846b 0x15ec2c6895f07ee 0x38dc33e83091552)) (q (w 0x297a11bc3e5122e 0x222c17d850d065e 0x3cc45e823713f6 0xd9414486d0846f) (w 0x257c16686dd0d32 0x2aa40c7858d14ce 0x27ec71b867d0612 0xf943e482370ea2))) (q (q (w 0x2a9c5ad8b33055e 0x21cc46f811b12de 0x8d40e3820103da 0x3a407980f5117a) (w 0x245c4d28291010e 0x46e501810d0006 0x19f41848af313cd 0x158c35f89e6831f)) (q (w 0x10a407b8aa51b32 0x1cfc46f8d15117a 0x2a9c5998d69031e 0xa44043832d12de) (w 0x16ec2f58003122e 0x11aca03021a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9482743439510144352344),(2,1805979735667294212),(6,119860593524869),(8,77078355922229802355130521),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(13,614069340512605507951981690904),(14,69288037739148315056355777896826159110),(15,1121523314164293729),(16,616567891123494356532786962532),(17,8560118009301034123397),(19,1134993974026051617),(25,76473745654672370307825840),(30,11274756136),(35,9445872512799355969631),(39,614069340512605507952048799768),(42,77078171490817311583182999),(44,11693273235047945913023646594075013598600302370839),(50,178283313818643190094904737796),(54,15099961385),(55,42207857218949957472717436195311771780),(57,70124486732194071404748933),(58,7969916788280344584325),(61,9335097462319832473769),(66,8892344073304956797065),(67,11342250036),(69,77078171670961847373471880),(70,136904701436071),(71,77380661380303427791585442),(75,5192910944804618751216295020331167),(77,4722803376017522294813),(78,1080995317846491303),(79,3449113),(80,71939609680759268614389894),(81,633901773822713712494573584408),(82,12857055425156926830041019912364576834797666425760620760735878),(89,131401304367238),(91,122607224676495),(92,9187519006128649724039),(93,1116991673835397161),(96,1121527164602982497),(97,1878056575856877588),(101,86441664369572614550757395),(102,9335174024611331760281),(103,1878015339741216787),(105,548888),(109,42208100637574250414168774627279741083),(111,1099002567986733211),(114,2150158270771006118223683948429316),(115,15237249312708716838931),(117,1842008533156159492),(128,4888635188481126597756107506335894),(131,3651219995269255719798172708708374),(135,8052809885670516225224695043317785),(137,981897982156251301),(140,5172628522505253474251359925756001),(141,2765522460921471436278290580789372751729319957),(142,614086268352119002818116001864),(144,1134994527540666500),(150,8855337958878606925848),(151,337600654003482264024475929772426081280148),(153,131405062922374),(158,5152336212101924120836326584139924),(159,55314591963024861254811783),(163,9335169524311380312237),(169,9187577554573274316953),(175,68009493773195772754575508),(178,76473782584192612810850461),(179,262472608211071987804453117958),(181,22654457455614712306326412996349500236627641024518),(183,41210712959584681490513528824914976790),(185,9298023808193998979227),(186,68009493773195773224362132),(188,42540468506038860689957543406214520982),(191,9187383865151929393300),(196,349852646556287192490701929761965796819079),(199,77380661434360920393752745),(201,32644834507276465109278756),(202,21269432945554116374103402128552919048),(203,77380144655275140729553056),(210,42540427928833301559516055909626871832),(211,2292179711696774792755624393572369),(212,614069340512605507951511404566),(213,5192928284428571933651619169247391),(215,2150183033198643116711202311913476),(216,77078356138407532338520226),(220,138554573168781),(221,614087478458620317854501904535),(222,9445881521098324369567),(231,896317493198864519),(239,9445881522747994398879),(254,68010268423848631332905102),(255,69521536491437294936645696),(266,13135149190774270754852),(267,316941969976585270537650118676),(269,1842008535035191302),(270,1148554810352263394),(271,169880721227796),(277,93089354384378223936118804),(281,732891939054749633958316810245),(282,2765522462085499265264096899348848110985740311),(284,51177306249535301369560528217786433542),(291,1148518522441425049),(294,810742502202318980),(295,12544929970196264452149),(296,1026915284316102788),(297,8892375604549394178212),(298,1026919682631049348),(300,161631296610310),(302,1148554259388268703),(303,42208039790346949657205826791880802454),(305,9408979025202364457129),(306,614092010897349643393312153734),(309,819750800968704134),(310,7969822193993922060423),(311,1035923583082487942),(313,3547423),(314,138555176788153),(317,77380661294708645384437919),(319,1144046262788087982),(320,8892375605650314879142),(321,61150491679155904760929236365452058632),(323,26598877040931190847209480),(325,9224493560170953719986),(326,9187528010580400349336),(328,16912818280),(329,1139547060267884750),(333,32038784983802034472189980),(337,96721112801902981483528224),(339,1139540463197888669),(340,40545348567032547517528142249213526164),(342,102266259734690),(344,141304224743665),(347,126941195826498353548787724),(355,2865992888066742328871473610975229720875139217),(360,111225898279992691584786471),(371,1148557008301383839),(376,1148550411634647238),(382,633902376256387101061167685785),(383,1085469776657326242),(385,5111702065834015653545581921583238),(390,9445854496202428293304),(398,1080969475564830864),(399,9445854496199273791657),(402,9408979025203169960124),(405,619043772456560809334480994450),(408,9445872468810502234152),(410,1318510146938183532983522861252628),(418,616567892304158035392045252672),(419,846777897163456660),(422,76473118411300978417803400),(424,633901771793477300343650123924),(426,100066161532951),(429,631406246227570903356657623197),(430,9003074083391569952837),(452,1153058407294771353),(464,5030641754480161663230886806749332),(469,75263048690883548272599190),(472,5152281742740121736583994464714894),(474,1148524020133961878),(475,138553767559237),(483,6752269527285920596103),(484,77078319285482568494620767),(486,851279847053607069),(489,614065413200738164844075089942),(490,217899512319331716922228260881),(492,869298643609600157),(495,9445854496202427924649),(496,9298280543613422600361),(500,9408960974516347199641),(501,316946805938140666284986671136),(502,125355601207437),(508,869299742987010207),(509,1148524020670759074),(510,262470492037462823644113813510),(513,42540468506029490334268419510201761945),(514,633902378322674673532467077289),(515,41210753561568084644873420307497664646),(516,860288145685758111),(519,6752310067929776644246),(524,1842008532686258180),(526,125359158239381),(528,2157849512833513015812402573046927188184128207316802977812),(537,874024357531165756010856521776),(538,76473561187226685007012004),(539,123314603042287727235702850),(540,604186074354943536044875022504),(541,693273020434118519865450110998),(553,139652608147660),(554,896305396087570564),(555,9334881263145278742681),(556,1148554810352263397),(561,9335119980315284979874),(563,17614299422823098871850617961630105604),(567,8781695141208258961583),(568,112163609419908),(569,574474002033328334246881050758),(570,125358017388676),(575,262470492037476336092599304198),(578,113263121064070),(579,55616823417928518548504709),(580,126457663250566),(583,628948804112468715316786249878),(585,128452205653182433972502536),(586,17281748995341499385625032102718504968),(587,9408965508355497320607),(589,9187577554025129255096),(592,614065413200760682842211942422),(593,77380661335251488196714671),(595,2765522456767532520069133717220645600831389716),(598,262470492037476332790977060868),(601,15053020595190753755202),(603,65289410679057909577621637),(605,112163609419913),(606,932334193106534532),(608,262472305979671133940831764508),(609,6567788573550717419548),(610,119860593524899),(628,9445881522748665946334),(629,69217792367483099657863301),(630,9445746396616225054880),(634,21269432945554116374103402128552935444),(636,229261395558420),(641,3925105398290748809472586302120162740483964932),(642,106390195001530327132381216),(649,1153058409173917865),(650,76473450434700800018735264),(664,14631461010),(667,1121500773102297223),(671,5192913420683848668155116468379676),(681,1139516265283977246),(697,138555176722496),(703,262471398547351086679644676114),(706,9335065932723052249140),(707,1139514621787897884),(716,1080995317645164718),(730,62870525954605979326881928),(732,348491351847975831162306061872583793115289),(756,15436906723),(761,267426484283590783378655854660),(766,27808540622222377347088392),(771,1062977070777794724),(774,1071984270166614182),(776,77075810226509976908800023),(779,633902378470018916152197423266),(780,18777130473263230519975806581998821396),(781,131404995559591),(808,1040457421494231175),(817,13577380161132121882672),(818,1135006621966532638),(819,9335174021312796885161),(820,1328598175166021636),(825,32946918338680239438708780),(836,1080994217999302828),(837,1135039063399170220),(840,201218077605934),(846,77380144848956864486310063),(851,1144046262788145326),(852,1121499673590669476),(854,1134988476669132824),(856,1135016517638963332),(863,69823878703367138647023751),(867,1148557009174143166),(882,70126147096801536703266948),(893,626466576952146184164456439976),(894,824257694298177566),(896,762601591975068479025706147860),(904,1121528813467279513),(911,136905639665701),(913,1153058409375260853),(921,1153060608667254972),(923,1540284403572531225),(924,1535758262815981593),(927,5192928280497164618876831199862934),(941,631424380852779927786717651095),(945,631425893596731147089935270050),(946,9002839869819446468756),(952,5192774760216294470220711923540121),(955,4706091024657652984521996463636649),(958,1135044007711547416),(959,77380439762647372874383432),(961,176477790994452),(962,1153061709319880894),(963,316941969976567251741429727254),(964,77077913371508819166044296),(965,1823994134176776196),(966,7748447747163028619411),(967,1135007722082852996),(968,833265998501306502),(969,103065648781396971675320352),(970,125733008043305150622335008),(971,732891938021772498227228360729),(972,76473450434699699231654041),(973,77380661434355418943291456),(974,14942340130748496445506),(977,1157564209166712884),(979,3514649),(980,3547417),(981,2090419709035413911489651777117085232234650475755416469510),(982,3416349),(983,42540427780268103842932285496745459780),(986,1121496924677243028),(987,136905171386550),(988,218256145440774),(989,1139534414205222942),(990,2150158270166432550492466906980358),(992,1139547609419489433),(993,9445881521098324426911),(995,3547433),(996,14610298723676822274079),(997,7969822190145161552008),(999,1842030525603495980),(1000,3252585),(1001,77075773310498890396647488),(1002,1148555905367113890),(1003,1121524415689392192),(1004,3449141),(1007,3547445),(1009,3350845),(1010,73753367372096930460573897),(1011,3350847),(1012,112163609419941),(1017,3547457),(1018,981897982156013608),(1019,247610980104290664207699984388),(1020,1153060059783930025),(1021,1026940575633997924),(1022,900800198816596040),(1024,111527244178577625526616072),(1025,3481929),(1026,5192923314532166053426229494939798),(1028,604184865318429931882050519172),(1029,1121499673590669445),(1030,138548264091780),(1031,139647775719556),(1032,138548934877277),(1034,9408979012007419617453),(1035,77380144848956864352297136),(1037,1135044010865860789),(1039,8560158544446727987336),(1040,27808540730312616896020500),(1041,1121522214787014809),(1042,9335079443514820132892),(1043,9335047906772287815708),(1044,1080983771162443888),(1045,1531279404549349396),(1049,3514721),(1050,119860593524918),(1052,1139516821281816738),(1053,3481957),(1056,126453636186244),(1057,7121271975400583717014),(1058,981897982155882520),(1062,3481969),(1066,1148541615004368926),(1067,77378373754333815083688096),(1068,981897982156111924),(1069,9445872477612233072813),(1070,1139547611097522360),(1072,139648245620868),(1073,1535760462040702996),(1076,9335097462319832735908),(1078,1121523316177961144),(1080,73752739962095649416200288),(1085,633902378470167534388063223832),(1086,1148557009912430780),(1092,1148557008569901229),(1093,2596428233036211820100495746727953),(1099,1139511323186667673),(1110,631425893043112647148128452768),(1116,73753035317191153793925252),(1121,1148557009375518910),(1133,9445881522748665929948),(1138,604172472131475748123720278173),(1140,9445872508951535780027),(1142,9408979020804116619421),(1144,9335174024611331768473),(1146,11363649243757330898964),(1147,68009493773195773224362134),(1148,5192928263572203193806666691502132),(1149,56494340006370119309227482787038289940),(1151,1085494517078286505),(1153,76473745654667421699965096),(1155,126039925673850290874024004),(1157,633901773084911518939671339176),(1159,107598382910851808959569961),(1160,3246928728936388149268),(1162,76472859994754360032903313),(1164,995384038536683655),(1166,633892100386920383311192031389),(1172,15385039454025237831721),(1178,32039854962522750940889106),(1186,1134992872366907445),(1192,633901771793477301443631530144),(1199,136354073264332),(1205,1022421581300023446),(1210,1148557009912266936),(1211,9445881522748665897167),(1217,1144053405719953432),(1222,9408663734191356371094),(1223,1116993323170717828),(1224,633901773896676373163666931885),(1225,6004209810874544182295957709594641),(1227,1121506820281933977),(1229,1148541615004549255),(1230,1031424932129874068),(1231,633883637574137181230851162269),(1232,69822882502617717389164677),(1233,633901773896676373164203933900),(1235,6789226075724398706840),(1237,316946805938140664084956717085),(1239,633901773896662832675353378978),(1244,106113073053720),(1252,9408708772937214402710),(1259,262472608211071987802104184836),(1265,138551418339380),(1270,4868347825001402327449249549844553),(1272,9445872498502885965876),(1274,824258248752439446),(1276,9408924972109151125670),(1283,67102172214685994126139542),(1284,2892057),(1285,855785096552554646),(1286,4868332962467376102307160998584408),(1287,77380439974326451905659049),(1288,3416421),(1289,1265563178243768342),(1290,232759326336479403015212810248),(1291,3383639),(1292,8855121781692070961176),(1293,5192928284428129117191315299475606),(1294,544759509646406076895413289100),(1295,9335097462319832473764),(1296,16913072217),(1297,186923151335444),(1298,5213205739551393018541605312037012),(1299,101709120864280),(1300,129757137502260),(1301,2007221),(1302,1157564209166024768),(1303,141303955062848),(1304,631425893781212124466986320044),(1305,119303454654488),(1306,9408979022452780179644),(1307,633883637795502616463772221585),(1308,9445881522748867182780),(1309,141304358969408),(1310,17249017920),(1311,1148557007965921461),(1312,100066028355605),(1313,8265114223702903947304),(1314,89464680070542517336350758),(1315,1099001468877013064),(1316,2105408),(1317,9408668240539762811030),(1318,3023157),(1319,9408668240540568117398),(1320,3416405),(1321,1589826199973724233),(1322,29319919527915765629190164),(1323,1049422282772512792),(1324,8560329705973257527465),(1325,106692426240240859199438880),(1327,21269615559049534883946869228933873696),(1328,2596428234244067602451461721817108),(1329,5192923329041194566386265514852509),(1330,1139547610023657656),(1331,9445881522748867313852),(1332,9408979022453115945148),(1333,75264155684696199169122438),(1334,623994324093810174514053849224),(1335,42540427933790804520439880442526998706),(1336,869296994543542434),(1337,977380085454143540),(1338,8781695141208057831625),(1339,732891938021731965830582009881),(1340,75264155698206998051233926),(1341,16712114228),(1342,1121530461124108441),(1343,9445872508951536042172),(1344,9445872510601272983731),(1345,141304157642977),(1346,262470492037476332793191841836),(1347,16980549684),(1348,9002857885867424587923),(1349,9445854485755054194857),(1350,77380587498735597457416340),(1351,106390194929467784755159071),(1352,3837377681477392171044),(1353,633898145016018457555637633181),(1354,77075810226508334890238102),(1355,9445872513898734067869),(1356,633901773675207329297907171490),(1357,1103483076057809046),(1358,93089686439286747905204244),(1359,55616491367525793297137797),(1360,8892344063958369771673),(1361,3416373),(1362,136349240836228),(1363,12416524441),(1364,9445872508949925167261),(1365,12580949705037439074324),(1366,1535758262815981588),(1367,3246933232537424920596),(1368,26598876928343399387545608),(1369,73753035317191153793925269),(1370,3837377679277026476052),(1371,9408965514402811355295),(1372,8781695141206178586793),(1373,9334881264245931221140),(1374,7010591510958125162646),(1375,1148522920622260386),(1376,3514709),(1377,1148557009912398008),(1378,1153058409375244457),(1379,75262384554053699334561942),(1380,9445872513900344737885),(1381,1153058408301527221),(1382,73752887558569537844977832),(1383,9445872513899069612189),(1384,347127895805225232848442309977061838684296),(1385,347127895805321794589395165407953789517960),(1388,77378373745326614956466321),(1389,34155880939183128199897126),(1390,77380587593332631719485609),(1391,70124818809619494066241672),(1392,9408884439714182586569),(1393,59157542465595771808839854636801916996),(1395,77380587377133459179020441),(1396,136901613223960),(1397,136901614051380),(1398,9408924972108614082722),(1399,2793769),(1400,2531625),(1402,9445881521099398504670),(1403,628941247145531512119742349454),(1404,711652310518341665),(1405,3449161),(1406,21269757543346214365297005674463756296),(1407,21269757543346214365297005674597974024),(1408,1153061709319880926),(1409,900803498021822473),(1410,69520245219352135872135336),(1411,623995533130310267332200071364),(1412,633902378470167539338148495518),(1413,1139514621721690274),(1414,3449129),(1415,139653279187013),(1416,15053020599040051101762),(1418,9408924972110828724393),(1419,1387144423116546077),(1420,1144046262788145329),(1421,77380661434355418943291554),(1422,38689205310397982842585120),(1423,76473561146694288360972484),(1424,9408924972111030050985),(1425,62871706505693199774892168),(1426,1139514621251829917),(1427,3984965149813753020436),(1428,9224471039422762541239),(1429,129662016957052695708631120),(1430,1391671665465532452),(1431,732891939054749636707565772838),(1432,732894659137843769623208861734),(1433,77075810226505036154028182),(1434,9334881264245931221125),(1435,1531277205525930013),(1436,13134536684180303421481),(1437,77380587521266241387438240),(1438,1139536056761974814),(1439,1026930679088717888),(1440,38689205319405180285067289),(1441,9445818464106941382829),(1442,594282856124500891624589729940),(1443,5192923328738667914020240177209492),(1444,633883637721715641268445642897),(1445,1067452079008948356),(1446,3514697),(1447,2695465),(1448,5192928284426210489173364251574420),(1449,633883637758609121719283343517),(1450,1531279404817907785),(1451,98966515687445),(1452,136351724150951),(1454,9187541525778134745284),(1455,9445602263833815408807),(1457,9445602263833211363488),(1458,8449478083853298245780),(1459,4503148070659668846165739286274198),(1460,693273020434064477219409018897),(1461,1026930678283411508),(1462,125357748830277),(1463,7047444454062500708488),(1464,9002857885867424759941),(1465,9002857885867559002276),(1466,17281748995341499385625023305551626248),(1467,77380440032886442341892248),(1468,15100870713),(1470,1040433780048076967),(1471,812122821504678280811744927752),(1472,9408961008055076266200),(1473,12544812889798481444884),(1474,9003056068993060470853),(1475,9003056068993059692581),(1477,4949482415780776796520441406890021),(1478,1080989261941514281),(1479,76473007717346079250292900),(1480,136904835407944),(1481,5192923325110599020957758645354656),(1482,106692426456441132325404720),(1483,21269940112270350741253668589885849632),(1484,5192891141994123632034088530215056),(1485,31060567269319490262852542161186510347564546015285),(1486,141303956144228),(1487,604183654732200676539210301572),(1488,17249017968),(1489,9335151503865019850935),(1490,9408830389920510238877),(1491,93392766444406249623830548),(1492,120953460228148),(1493,9445881516149314142367),(1494,5192928283521324121560996096958642),(1495,812122821762973238486863740936),(1496,1387139475112755225),(1497,21269940112270350741253668589684523040),(1498,77075810226509984157679766),(1499,18777313052093003310028687415124893716),(1500,229254080528404),(1501,9372067486919019536534),(1502,1153061709319749822),(1503,841872979749375778082781855764),(1504,864776896871931929),(1505,9372067469872964968513),(1507,1139547611097129129),(1508,9187564043226247266488),(1509,9187577559523090243768),(1510,111229993524735999197642800),(1511,38689205319407381657157652),(1513,3481897),(1514,17281748935912820717339926705188536328),(1515,138553968631975),(1516,9445854496202495025321),(1517,1044962122512515238),(1518,1121523316177813670),(1519,636378258401204875296668721302),(1520,89466672332408328712167460),(1521,86871620378757),(1522,869296994543485073),(1524,75564874335441879278280861),(1525,633898145016036472505312231584),(1526,9408708773487305965734),(1527,8523251547150365376687),(1528,123314603042287727034376258),(1529,1116992225001381988),(1530,1135039057156775977),(1531,9445872513900143747260),(1532,77380661308244735986753693),(1533,1153061708313157822),(1534,1387199398697934873),(1535,812122821762932697843544236040),(1536,69823915520293541906776200),(1537,77379997225458082443272352),(1538,812120101089506725772176728081),(1539,77380587593332631719485585),(1540,77378373727311667765043360),(1541,67102393539577835217404049),(1542,792320314938127971692275114016),(1543,42540427933790804630485264760765186068),(1544,1116998822943662096),(1545,8449437547608159715461),(1546,1076461478293684399),(1547,77380661434325732129390767),(1548,828762948898250902),(1549,66497856797758229383905413),(1550,1117018059497611305),(1551,12953575454),(1552,62871780364728738858016908),(1553,1153060607526084765),(1554,981897982156210240),(1555,9335174030108285902912),(1556,1148557008100139191),(1557,77380661434346623991013448),(1558,1139547611097137321),(1559,1144053410419032268),(1560,1148557009375060127),(1561,9408979025201894645919),(1562,9445881522747390484639),(1563,9372085504066308186279),(1564,1139542110049312935),(1565,84628054252205136379322373),(1566,106115557138460),(1567,1139516820879220884),(1568,1139516820879220900),(1569,633902378470248620623913680926),(1570,9445872513900345000045),(1571,129660541073390716053561364),(1572,1878041181351747609),(1573,1603340298196131908),(1574,1153060606586691772),(1575,9335178538108174377117),(1576,631425893006340754539971584148),(1577,8892375605650314944687),(1578,1148557009375109293),(1579,141304224743649),(1580,21269432945554720984623190829835665428),(1581,1139547059999326365),(1582,4722803376018327773213),(1584,42540427918934617317766142816817741986),(1585,633898146676459638311846748357),(1586,75264044833085625088704680),(1587,9445854496201421283509),(1588,77379554481080115246923921),(1589,604186074354943536047626715333),(1590,96721113076657193704947760),(1591,1098981675520925859),(1592,462801633332184017381191570540257448730630),(1593,84931761631311415976001568),(1594,21269615559049534883906320337264082952),(1595,125731864331660682236395552),(1596,21269940062743378814000690716452487185),(1597,8560262140434175893637),(1598,9002857887516692086932),(1599,70126220951332925597876358),(1600,8560262142083443769477),(1601,1135039056150536257),(1602,1135039060378656865),(1603,1080995317645164735),(1604,9445881521099398045855),(1605,631425893781140035533712720034),(1606,8523224525002509770911),(1607,9408961008055680303320),(1608,9224471039423501000882),(1609,9187564044325691793560),(1610,1144046262788169902),(1611,1265544484398473236),(1612,9445854496203099005097),(1613,217895582867795192449450819604),(1614,1121527164670107874),(1615,122608969900183),(1616,217897094172657185669752496148),(1617,9187564043775398912184),(1618,855785096552431639),(1619,26598766378496540866191380),(1620,72241878047170969931948228),(1621,77379554490087314904653984),(1623,1121526065091354820),(1624,9408956494009484296396),(1625,1121524413810147368),(1627,9408961008054606430392),(1628,9187325324955051303060),(1629,693273020766173423990835691540),(1630,77380661434358717813727397),(1631,9224471039423299338386),(1632,55616823417926319323906193),(1633,1139547610023395481),(1634,9408979013656820613184),(1635,5192923328738372621993826374189200),(1636,1148557009912316094),(1637,9408960999808268959897),(1638,9408961008054002262200),(1639,65288783485265699161669767),(1640,1153058409173934249),(1641,77078355922229802355146912),(1642,1148557009173881022),(1643,1139547609419489464),(1644,1121528814004142120),(1645,38689205319405178875781140),(1646,1148554810352246968),(1647,9445854496203099398360),(1648,9187550532977523703905),(1649,9445854496203099398328),(1650,9445854496202428293336),(1651,9445881521098122977439),(1652,792320314347832162433081147423),(1653,633901773564436797811642835076),(1654,9372067486368324116504),(1655,77379554490089514531528857),(1657,77380661420845722727334094),(1659,9408979022453182972082),(1660,9003051565391419875492),(1661,3246933234736649642004),(1662,138555177115817),(1663,9187577554024525136041),(1664,911162558709727164256689332265),(1665,1153058409375342773),(1666,9335079445721964462180),(1667,77380661380308926490812592),(1668,9445818463007429746864),(1669,1062977070777794597),(1670,106390194929469984315007001),(1672,633902378470266645470804451428),(1673,70126220762173494038659208),(1674,38689205319405180285083677),(1675,9408924972660920205478),(1676,104465954168995),(1677,1148522920622301349),(1678,1139547611097530552),(1679,855785096552554662),(1681,5192923328738667936540987093131412),(1682,9445854480807251861673),(1683,1040457421293019305),(1684,1153058409375637688),(1685,70124486763723117422649479),(1686,1013429776953188487),(1687,136904835407972),(1688,633901773896676362166604251298),(1689,138541955006488),(1690,1153058409173942441),(1691,73751264213560905472090245),(1692,131957436235919),(1693,77380513590157164810723488),(1694,1121526065091354693),(1695,70124486763719268796407943),(1697,9408961008054606168217),(1698,1603338648727134244),(1699,136904835407984),(1700,348491517940486933374328917591448708456600),(1701,693273020434064477219409002513),(1702,5172640916414822477991840629104788),(1703,9335097462319832539309),(1704,76775645023141753464930473),(1705,98966516703367),(1706,633883637574105654933947916441),(1708,9408961008055076266168),(1710,139648580722783),(1711,9187577554574280941737),(1712,9445854496202495369417),(1713,9445854487955688202424),(1714,9408884439712303276198),(1715,5192923330250267910396295674830996),(1716,614085966120610051017088876692),(1717,1607840598483206217),(1718,1139547610023387289),(1720,75564874335441879613825181),(1721,9408965504507206557855),(1722,1148554810352263352),(1723,631419243840446821342454792354),(1724,1080973868241920017),(1726,1148557009912447198),(1727,77380661308244735383117984),(1728,9445881521098324451487),(1730,911162558709727164257830248496),(1731,1116979029519540358),(1732,5030626911290534868323264340721817),(1733,92363339276341),(1734,1071983720276615337),(1735,136352864411737),(1736,262470492037476332792856092678),(1737,9150634525178538500177),(1738,1134991228871524484),(1739,4722803382067185057812),(1741,1144046261780881473),(1742,1008926177124515936),(1743,77380587593335931865243849),(1744,77380661434346623453364254),(1745,9335047910074916995096),(1746,99135754568064471581401156),(1747,77380587593332633129058480),(1748,633901773675279406684966453404),(1749,628946084029451144145503854742),(1750,8744747577974843482260),(1751,824258249356419222),(1752,864795044384989340),(1754,14610298741271156064322),(1756,8449433044008532385925),(1757,77078245444448234050519202),(1758,828762948092846230),(1759,10939662436),(1760,113263121064073),(1761,9445881521098123124919),(1762,732891939054749636707565772808),(1763,99135754527523827859398663),(1764,111528129662833258088038480),(1765,9187491977934352736390),(1766,631405037375529256173798940825),(1767,792320314347832162433081147417),(1768,55616823417928518548480145),(1769,56494218279718499890382126584065835014),(1770,11363937476332707291156),(1772,9261364533069216522436),(1773,122057870802996),(1774,9408979015306290380975),(1775,76473302878739515617616004),(1778,7010591510957722427527),(1779,911162558709718157057434591273),(1781,42540427918930686869812682946327675040),(1782,9445881521098660044934),(1783,1135039051855175721),(1784,138553096519884),(1785,1135030815786934473),(1787,138550545940501),(1789,633902376256405123706685505696),(1792,77380661294714143680749721),(1793,633901771793477300343515807772),(1794,83567179104280),(1795,77380661434347724710854814),(1796,633883637795511625312764182688),(1797,77078355922229801415622816),(1798,100067638968341),(1799,138548666081301),(1800,14905446628856040955950),(1801,1008905282778824725),(1802,5172640920344052766212058084737048),(1803,77078356138432821441503394),(1804,1098979476296196244),(1805,1080962876816883733),(1806,98966516727829),(1807,1026919681288339477),(1808,102767107085157615367028789),(1809,1040457421158785193),(1811,84628054252211733382012953),(1812,12349366422),(1813,1148541611312218142),(1814,1148539962044973096),(1817,9371770241089893097541),(1818,76472712479359561232523328),(1820,9408843892471847182400),(1822,9408848406517640323168),(1824,1135033013467799721),(1825,5172640916414970065475021000949917),(1827,62870599701049876713406600),(1828,76776124426793198523981845),(1833,8523251547150365376681),(1835,1067455377946484898),(1839,633883637574137177382560440473),(1840,100616253898804),(1841,1116993323573371012),(1843,136349912072213),(1845,347129557583727735385108465592195320496274),(1848,76776124426793198525022229),(1849,136350045839455),(1850,139648446955541),(1851,42207938249538962397891187377676779541),(1853,9187491959239097901188),(1854,5172628522808001532572920202862724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25bc553818f1665 0xc148818f922e 0x286a11bca03021a 0x14e435d857b0cda) (w 0x20b44188a51109a 0x21cc17d850d0b92 0x237c68a88bd0402 0x27ec3a889170e7e)) (q (w 0x1d4411a896f038e 0x280c08d823713f6 0x4340018291010e 0x27ec0c78a028237) (w 0x294441685c50a1a 0x83459b858310e6 0x397c40288bd038e 0x38220c7c91712de))) (q (q (w 0x1dc41ed83cb07f2 0x289c0c7423583ee 0x6a4086811b130e 0x21c138801b009e) (w 0x6e44d80030522 0x13e2c98b2514d1 0x273444d81f90349 0x91460089e68237)) (q (w 0x2a9c4b7898f00ee 0xb9c501418f9136 0x6a64b789cd034b 0x257c4f3869f1b19) (w 0x1a0c39685890b1e 0x63c50187131666 0x25bc4e686f3122e 0x25a0c7c89b154e)))) (q (q (q (w 0x26f4519811b0146 0x25e4e6889b03f2 0x22f4079821f162d 0x63a08dc57b0b26) (w 0xa4400d89db0006 0x1cc46738b24831f 0x87e38986f3122e 0x11a11bc68314cd)) (q (w 0x63c00182910b36 0x8fc3738434808f 0x48c6e6873f149e 0x1dc275423d8de6) (w 0x2c6c12d898f05be 0x245c1f28b251666 0x96e55f8e0680ef 0x1cc434182898b1a))) (q (q (w 0x1bcc03b828f94ce 0x1de48b823d0e26 0x27ec155cb2113cd 0x1dc45e8d150ea2) (w 0x2a9c501823d11be 0x245c148808712de 0x6c4ed889b0006 0x11e023818f0b76)) (q (w 0xf4459282ff0d39 0x23a417f8d0880ef 0x1de325867500ee 0x87c396868104b9) (w 0x369a10fc7130de6 0x364c28689fb0626 0x168441685c509fa 0x160c46f887314a2))))) (q (q (q (q (w 0x71c0fb820d166e 0x245c72f8951117a 0x11c4c38a2712de 0x226c00d89db031e) (w 0xc148808704e2 0x27340d282908037 0x168c2d284c0808f 0xeec36c8a68831f)) (q (w 0x11dc19c864514b2 0x280c0c7854513ce 0x285c29d845f137a 0x1e843cf8aa314a2) (w 0x4540e881351042 0x6042c9804711be 0xdbc07889a50522 0x63e4e680870036))) (q (q (w 0x8f63d08aa3162d 0x11c46f81150876 0x6c1b7818f117a 0xa041564047810e) (w 0x10241b486e7064e 0xb3633e8a62831f 0x1d444f388c313f5 0x16216bc1e9094e)) (q (w 0x286c33d89fb0ea2 0x9742ca82d7021a 0x280c61a84130b36 0xc48b89a50522) (w 0x21c00d836f01e2 0x2c5a17dc96f008e 0x22f459b881d0fbe 0x11c043836f05f6)))) (q (q (q (w 0x2afa17dc01b12de 0x15ec16b89fb059a 0x208450189e70ea2 0x4542d084a1094e) (w 0x11c0f482fb11be 0x4c400189170522 0x21c00d836f01e2 0x6944b7404792de)) (q (w 0xce2166c9cd0522 0x29a455182d78776 0x74409a8a030f42 0x164c16688df022a) (w 0x21c00d836f01e2 0xa4402389db0de6 0x374c19f42fb939a 0xbfe5518a511772))) (q (q (w 0x1a042348dd90e59 0x8f409a43058de6 0x76c16688df022a 0xdbc07882fb117a) (w 0x280a11ec0870036 0x280a166c59b186a 0x171a10fc9db043e 0x1dc41689fb0ea2)) (q (w 0x163429c895f14a2 0xb3410f857b0b2a 0x7a44ed80f1122e 0x4542d0816e80ef) (w 0x8a426a860682df 0x974325867511b6 0x1f7c61a89fb067e 0x2d0440e8a030ea2)))))) (q (q (q (q (q (w 0x1dc45e83c1166e 0x8f40b788df059a 0xa444b7804713b6 0x6c1b780f10006) (w 0x1a844f34047810e 0x35243a3883900ef 0x4c450187130802 0x261c1be89510036)) (q (w 0xa4448b8003008e 0xb3446f400392de 0x1c4c6a4401b8b42 0x208210fc37d12a2) (w 0x2ee211ec58303ba 0x4d441087a10982 0x1d543b489d0859b 0x357217dc2910006))) (q (q (w 0xc1e3aa897319da 0x15944d08aa317f9 0x98467f880f0f42 0x27ac0948127026a) (w 0xdbc0f48bbb0a86 0xe14183813101e2 0x1da4376808712e6 0xbec51e87551aba)) (q (w 0x123a093c2910006 0x24d457f4307870a 0x7ac0648afd1b2e 0x56443788410096) (w 0xbec3a78cc1027e 0x36f418389b5024e 0xa443768a7d0eaa 0xc1c2848703da)))) (q (q (q (w 0x34ac15c8d3e8193 0x210403581610dfe 0x121c28380c901ee 0x2b1c45a89b503da) (w 0xbec3aa8dbd060e 0xa443768a7d070a 0x59c29a406b8006 0x38cc23d847914a2)) (q (w 0x7645478787105a 0x48c18389ea8193 0x247c09380c911c6 0x1bb453e89c10a0e) (w 0xbec51e874f1742 0xc1488755010e 0x20b47198bb88193 0x4fe0ec8a8f0f0e))) (q (q (w 0x4fc471812300d5 0x317406981270192 0x25cc53e89c10a0e 0x1d3c5d0889f0dda) (w 0x1d5404382fb147a 0x2eea035c0030522 0xe6c03580c9821a 0xa443aa889f12e6)) (q (w 0x143404d406b8006 0x159467f89ea827f 0x2b1a184c3850916 0x143447188770b6a) (w 0x43408a804b09fa 0x20b409a813b0b92 0x247c40e8a510f52 0x1724280847e8637))))) (q (q (q (q (w 0x1ea450b88370a8a 0x324197c1350f3e 0x21da064c385135a 0x8a42868d130102) (w 0x2a8c41b8bb10b92 0x4d43d087a913d6 0x14e42c080c9022e 0xc244e086590636)) (q (w 0x2e844b988c1070a 0x1bb41b781e91b2e 0xc14887550ed2 0x1ac5a080f10262) (w 0x21c3a782fb024e 0x2c94630406b9492 0x35b44e2408191fe 0x157c2f140c992ce))) (q (q (w 0xe6c1ef80c8824f 0x283c44942fb8dda 0x1bb41cd870a8613 0x2f644b3431b9466) (w 0xe6c1ef435f9a8e 0x25841c4888486fb 0xfde32c8bd88797 0x22121ffc3891369)) (q (w 0x1c2a17dc2fb0612 0x28cc1e58309870a 0x258c6b089608817 0xbea211cb9117b2) (w 0x25b217dc48b065a 0xd7c5ec897309d2 0xb321afc6ed1a8e 0x4540e885a30876)))) (q (q (q (w 0x26644e282e711ae 0x3c41968a0f13d6 0x163c41a42cd86de 0x1a7c6ee8d310b12) (w 0x1edc4b38713177a 0x1bb44b988ef12c6 0x20743d482cc8853 0x1c4c679853b09c2)) (q (w 0x283c4e989eb08be 0xd7c355842919a2 0x166c078848b065a 0xc03582fb059b) (w 0x32ea21ac0870522 0xb9c46b443b822a 0x283c4f589c50887 0x258c42a842888ff))) (q (q (w 0x33a23fc47f12e6 0x11ec23382390ad6 0x14ec2a2846108be 0x2a8c5288a17162e) (w 0x244441087a10f3e 0x3c408a81d10876 0x10d423f80cf86de 0x21c196827105f6)) (q (w 0x122c03582910006 0x10d6091873e8473 0x268c1f284b904b5 0xfac416857b120e) (w 0x10d446b81d9151e 0x117c3a885070e26 0x224c4f58909116a 0x2f6450789d31a8e))))))) (q (q (q (q (q (q (w 0x122c3768bc719a2 0x1d444f6425b8b76 0x96c4e98d470302 0x2f1c6688bd9141e) (w 0x16ec245841f0dda 0x22141be896684b7 0x259a12dc6ed04b6 0x1c2c38383850c86)) (q (w 0x1bb412d81310aca 0xcb412dc5bb0916 0xcb412d823886fb 0x1ac1488003010e) (w 0xf2c5c88bd88473 0x1ac14880030dda 0x1bb4211425b8472 0x16c42d98834886b))) (q (q (w 0x20423b873688c3 0x1e7c454857b142e 0x45421d823d1042 0x1a4c6cf84611196) (w 0x25cc0f4835f12da 0x1bb45ec896711de 0x44408b87aa8103 0x34c42bd85391042)) (q (w 0x23bc4ae859b177a 0x2043a889730e26 0x2e443768bd912c2 0x3c41b7843503d2) (w 0xc035823904b6 0x1cc21afc0870522 0x119e454857b164a 0x7a41af8b41179e)))) (q (q (q (w 0x1d444b9871311de 0x1bb45ec89610102 0x3c41b784351722 0xc035823904b6) (w 0x31621afc0870522 0x232c1dd83ef022a 0x1a840ef8a310f0a 0x7a42f5835f053a)) (q (w 0x1d44355896712e6 0x1bb45ec89610102 0x3c41b784351722 0xc035823904b6) (w 0xc121afc0870522 0x166c2308bcf0af6 0x2082230c8ef04f6 0x4542d08d1508ce))) (q (q (w 0x1a8403d84611196 0xd7c4b280c10bce 0x258438980810ea2 0x2f644b988ef12ce) (w 0x10d40f486ed1722 0x1ac11c80f106de 0x96c04382910006 0x387443f804e8473)) (q (w 0x1624698425b9c26 0x1c4c5de8e151bba 0x1a7c6be429190fe 0x11862d9827a86bf) (w 0x1cc43978da30cfa 0x21fc3898c89164a 0x368c341846088cf 0x1c4c59287310e5e))))) (q (q (q (q (w 0x368c182446190fe 0x33242d885b3108a 0x11863768461082a 0x102e37682fb0815) (w 0x121e44285650611 0x51427b8abd0b31 0x334c61487130e8e 0x25fc48484010612)) (q (w 0x1c2432a896713d6 0x289c1ef848b090e 0x102c2dd86ed04e2 0x31da243c08700d6) (w 0x21ac2d08a511af2 0x8344688583166e 0x254411a88af038e 0x15944bc88fd1cbe))) (q (q (w 0x32645ec83090cb2 0x102c2dd84870796 0x289c03580870dda 0x165471a43cb84e2) (w 0x113438b8a708817 0x1bb41ee820b02ca 0x230432c8ac2890f 0xfdc457448d915e)) (q (w 0xa3418443f79152 0x16ec18f828d97b2 0x256a184c6ed0262 0x16ec1468309072e) (w 0x258a184c1310dda 0x117c1ea431f851a 0x235c697886f022a 0x7fc29f8bd9122a)))) (q (q (q (w 0x25fc48489670846 0x4c418f8a8b07be 0xf2c184832d0dda 0x2efa0ffc08700d6) (w 0x256a18fc6df0452 0x7fe0ff8397070a 0xf2e118845f155d 0xf564e2830d1385)) (q (w 0x22ca211c3dd02c9 0x14e2247c8b5061a 0x23c445a4491955a 0x190438444c1915e) (w 0x1c1a273c88d1126 0xec2274c6410ac2 0xec635184f709f6 0x13ae1758af717b9))) (q (q (w 0x142635382e505d2 0x2c0c50c812d0929 0x8c422f806d122a 0x18ec32088910aca) (w 0x21fc44984e70c6a 0x1bb41c0870919ae 0x259c2748960825b 0x143e52985c2892b)) (q (w 0x14fe4b3863512c9 0x274a030c06117fd 0x22122a1c63b0c8e 0x139e37684e70702) (w 0x7fc440812d1109 0xfec15f8a66825b 0x158422388fd1382 0x1f041ee8ae70406)))))) (q (q (q (q (q (w 0x13061cc86ed0982 0x2a422a2c2031bf5 0x18d44ef8b0f0462 0x2a642bd89eb0916) (w 0x2b9c101844705b6 0x24f448f88c107ba 0x1bb438480f30982 0x35ac487456b8732)) (q (w 0x28d4336857b0af3 0x1d1a2d1c45f14ce 0x169641c83fb0d42 0xf6c1ee88b51146) (w 0xafc51845b58e26 0x22946ba85d395ce 0x1bb453383991262 0x150c2e9848e8bbb))) (q (q (w 0x299c1cc85dd0b46 0x24242a245d38dda 0x1a0c2f58635091e 0x1c242da8a670ba6) (w 0x2b9a247c3990dda 0x151632e88b30d96 0x16d600a8225197d 0x80c2c6844707f6)) (q (w 0x2ef22e9ca350e26 0x228c2cb83fb0ada 0x151444485fb0ba6 0x1c245338325146a) (w 0x15161cc8cc30dda 0x3cc260848f0ad5 0x370c24a456b83fe 0xc9451a85970ada)))) (q (q (q (w 0x16922e9c7130dda 0x330c4da85d307b6 0x1f042b088fd0732 0x1af467945d38e26) (w 0x165c25f856d0e8a 0x1bb45338325146a 0x174c4e045dd8e26 0x13040c087c10ac2)) (q (w 0x174e1188ab48983 0x122c31a89df161e 0x1c24260893d13d6 0x33122f1c3990dda) (w 0x18d42b68e2d0b46 0xc9451a85dd0b2e 0x117c2e945a38dda 0x274c48285a48ba7))) (q (q (w 0x1712325c3db0e26 0xb7c2cd844b038e 0xfec2838747177a 0x18d448489e51072) (w 0x160c528864b105a 0x1c242a183d5166e 0xf561ed87130dda 0x174c49888e70b49)) (q (w 0x6042d183db07aa 0x330c3768709091e 0x19721eac7130732 0x2b9c2a286cb0bd6) (w 0x1c2453385dd0302 0x6061cc8cc30dda 0x15ac26083d50bc5 0x25fa096c12d03fe))))) (q (q (q (q (w 0x256a247c6ed09d2 0x2cfc2bc44c1870e 0x2ef22a2c97912fa 0x15ae389874709ee) (w 0x130456187d70a89 0x299c398866d0af6 0x249424787130dda 0x1e6c4ad454583fe)) (q (w 0xf94592897f0d42 0x23cc07988ab0a8a 0x1d241d786ea8a8b 0x3094156856d0ade) (w 0x299c19287310d06 0x15e638988f30dda 0x168e4bc85d312f9 0x25fc26086351585))) (q (q (w 0x262c2a2848f0b46 0x7fc0968887124a 0x1f042b089c0825b 0x1592247c12d1372) (w 0xd445468cd70bb2 0xd4643f8883071a 0x2a02260c45f0f5d 0x1bb41a38cb90c02)) (q (w 0x256426089df0a8b 0x13061cc86ed0e12 0x13042d2c3d712b1 0x242a1a8c48b06a2) (w 0x13061eb8b930bb2 0x17163768deb12b1 0xab438b832314dd 0x17144ac8c6f10b6)))) (q (q (q (w 0x1c24223844d05b6 0x1f040a585a50dda 0x123c1a889b90732 0x376a1a8c12d03fe) (w 0x165c0a5856d068e 0xafc1628ae7089a 0x60431a8d751462 0x1bb45338325146a)) (q (w 0x2b0c3e085610abe 0x1a844a6414b8732 0x23ac41c83fb0e8e 0x38140a583db07ae) (w 0x4b40ff83510e26 0xd46645895a8303 0x1f5c4c5844d91e6 0x25041c986ed0e12))) (q (q (w 0x7fc0968181110e 0x6061d88508825b 0x4b2099c13318fd 0x79c5b4412d947a) (w 0x123e0f38d4a8763 0xd92284c3710079 0xa74082826f01a2 0x202c485818d1232)) (q (w 0xc8461f8b9318ca 0x1dac37683d718de 0x163c3f445a58702 0x19d44818caf0c0a) (w 0x174e3208d608b8b 0x19042e98d031291 0xab45b182808bc7 0x1b7c38b8b471b5a)))))))) (q (q (q (q (q (q (q (w 0x5942c9820b054e 0x1c144758b5707ba 0x3843b586ed071a 0x380c6918b568503) (w 0x2d5a300c0ed01c2 0x18042ec820b0df6 0x1dac37682811796 0x164c1058b468503)) (q (w 0xe3431d8b5707ba 0x1bb41408cd70e0e 0x1122140c0e10ed6 0x2d8c30f82df05d2) (w 0xa9c38b8683055a 0x2d5c1ee81650416 0x18d42f38d0311d6 0x82e3b586ed0502))) (q (q (w 0x1692140c4c10e15 0x25242b285e30c9a 0x1bb41c087090e16 0x200c03042a78ed6) (w 0x245429d88651032 0x23ac4a38b6b12a6 0xf5c63784c08bc7 0x82c5e586350bc6)) (q (w 0xe04385855b0e12 0x23d2105c76b0dda 0x28d22f1c81d0fbe 0x2cdc29c857b0b0e) (w 0x18064b989650bc6 0x192e1b08b5f1609 0x277a32ac71313d5 0xafc2f184450802)))) (q (q (q (w 0x15ec26d86890a72 0x2cb232dc7310e5e 0x303c335c33f0cda 0xeec4e9866f8462) (w 0x194c32086550cb6 0xe0438587090aca 0x1dac09886ed0c02 0x4b428480f10b76)) (q (w 0x15b441a460183fe 0x1c4c3768731064a 0x161c4318b368d3b 0x2ef42b5869d0776) (w 0x25cc477888907f6 0x15922c3c0f10ed6 0x1c2c38486c18c9a 0x18042c386c38702))) (q (q (w 0x16ec3b581310dda 0x18060ff812d0a12 0x1c2c3848cb30ac9 0x1bb430089230702) (w 0x1dac096813103fe 0x19042b246018b76 0x190448e85dc8d97 0x1b6e2b282c5057e)) (q (w 0xe3468186c11595 0x15b442c46f98ed6 0xfec5de856b0df7 0x23ac1928a351112) (w 0x1dac37686f912b2 0x381c0f885968dff 0xe0466984010ada 0x24fc4f88325146a))))) (q (q (q (q (w 0x1dac376895911d6 0x19042d2896683e3 0xe34681870b0aca 0x1dac09886ed03e2) (w 0x329408347058b76 0x2afc1c0879b05ca 0x23ac49f81dd1072 0xf741eb88a712b2)) (q (w 0x41e3b5870507b6 0x1bfc1eb86c3127d 0x4c40ff86ed020e 0x18042dd876b025a) (w 0xb140c68346820f 0x25cc5338a310bba 0x31bc5c9890b0b4a 0x1904326865303e2))) (q (q (w 0x1bb4384870b0aca 0xf5c4a6418d8ed6 0x1c242b28641031a 0x1bb4083836b0e16) (w 0x1dac096813103fe 0x1a22083c6010b76 0x299c38586f90db6 0x156c385418d864a)) (q (w 0x25cc1e583811382 0x20920f8c9d113be 0x178c3d48b3d1c4e 0x28d42bd8539103a) (w 0x1a844b3434781e2 0x10c447787471072 0x10c6389876b0702 0x25942ad83cb12c1)))) (q (q (q (w 0x17444e245dd92c6 0x346441c8cd30946 0x1c2c2ee8c290802 0x1bb40f883470862) (w 0x27aa0f8c0f10ed6 0x25cc1c087090c6a 0x20d21a3c76b0dda 0x258c1fd85890ad6)) (q (w 0x17346ce45dd91de 0x1004385856d0ad6 0x28d42ee83811852 0x17763b586ed064a) (w 0x10042e88d1919a5 0x19341a2853f1852 0x1774218870b0e12 0x7c42f583471112))) (q (q (w 0x4c40ff86ed0a12 0x7c6083876b025a 0x27444ac838d0501 0xa063b586ed123e) (w 0x24fa1a2c6ed0845 0x258a211c38d0702 0x130449f42a7854e 0x1d8c32e460191de)) (q (w 0x1804200820b1a32 0x1c2c2ad87090502 0x82e3b586ed0846 0x30a447585d119a5) (w 0x22242ee853f07ae 0xa9c10585eb068e 0x1bb4211870b0e12 0x1dac096813103fe)))))) (q (q (q (q (q (w 0x29a20f8c1f1020e 0x1bb429c857b05ae 0x4d43d08a511546 0x2294076803d0392) (w 0x36044638115068a 0x7263b5892d0e26 0x1c2c2ec88ad0981 0x724490838d147e)) (q (w 0x7c449e88e7125a 0x7fc376876b020e 0x1a844bf4107825a 0x1cc459283e50f36) (w 0x2cdc29c88ab0af6 0x72638988f30bc6 0x15e20f8c6810e59 0x30434f86a1164a))) (q (q (w 0x25fc105c8f30bce 0xa9e11e88ab0503 0x32bc30386470b31 0x102c26a82291b62) (w 0xc94340872d181e 0x104c2d98e390e8e 0xa9c08a88cd1b42 0x262c38981c912fa)) (q (w 0x2494376895b147a 0x1424078832d020e 0x35820e4c1ff025a 0x174c4bf42a78c9a) (w 0x249437685eb0b46 0x28b40ff812d01e2 0xd1608381c912f6 0x2ec429d845b1715)))) (q (q (q (w 0x2a8c52886350bce 0x18c09b87a112fe 0xd144be82a712f2 0x142407889250dda) (w 0x25ec51681ff025a 0x154a1a2c1070392 0x4b40e48345022a 0x7fc1a841c9820e)) (q (w 0x41c0e4894111e6 0x4b407688ab0502 0x256a140c1071316 0x15ac0e988cd0826) (w 0x2a5c2bd840b1042 0xd16389823d1156 0x1054585823704f5 0xa041a24237977a))) (q (q (w 0x262c0e48941025a 0x2c2c5344281820e 0x14e464e857b0d42 0x25fc52885e70c6a) (w 0x25e403181370f42 0x2494376844d054e 0x2b3c45580ed11e6 0x4b4140871312f6)) (q (w 0x262c0e4894103fe 0xdec3084281820e 0x4b44c5828112b6 0x72608381c91282) (w 0x1c242b2864112fd 0x7241b58b790e16 0x7fc09681310dda 0x34f429a4107820e))))) (q (q (q (q (w 0x41a096c57b0e4e 0xafc1fd4107947a 0x80c5738a67088e 0xf7c1ea41c987ba) (w 0x15844db80f313c2 0xe640e488b70f82 0x1bb448689810ed6 0x100c0a541c9820e)) (q (w 0x7244a783d70297 0xe643e089f703ff 0x41c4c0876b121a 0x1594326865a8503) (w 0xf7466b87090ec6 0x25a445b83810802 0x3c4184823d1266 0x1c4c44a85bb121a))) (q (q (w 0x26043b5828113ee 0x6321a2c1070dda 0xe341eb8d030362 0x27dc1a2894f1752) (w 0x1dac48686ed0502 0x6362dd81071302 0x2754140c45f164d 0xd1e1728598868b)) (q (w 0x15ac3b1809d0e11 0x307c1c08a4b0e8e 0x1bb408a896911b2 0x1c4c086876b121a) (w 0x7fc3e0409d93ee 0x27dc04e88950732 0x26043b5890d031a 0x157c3e0409d820e)))) (q (q (q (w 0x334c2e88cd6831b 0x25a44fb83811852 0x2604486809d138e 0xc24284409d820e) (w 0x7fe08389810ed6 0x7fc44a81c913ed 0x27da0e4c107013a 0xdac66b890d0296)) (q (w 0x253c1eb876b013a 0x52e08389810392 0x196432085a512d1 0x253c0a585650df2) (w 0x1c2466b85bb0392 0x1dac376809d06d6 0xa020a5c1071302 0x26dc45b89d501da))) (q (q (w 0x156c2438d35112a 0x52c4e38b79031a 0x198404e836b19ae 0x41c4c0876b121a) (w 0x41e34a8622813b 0x1c01c84750955 0x122c3b584e68297 0x7fe33e83fa8393)) (q (w 0x18ac607896d1186 0x259c4b287130462 0xdac2c3897311de 0x15940e480f10702) (w 0x1c241cc85bb0e0e 0x274313876b0dda 0x1c241cb83811246 0x274313876b0dda))))))) (q (q (q (q (q (q (w 0x1bb43b587090846 0x25f20e4c09d0c4e 0x18b44c2897f08b2 0x289c2b089790c5e) (w 0x28f44c587090e0e 0x27431386ed110e 0x2fa415642818392 0xd4627b8b668613)) (q (w 0x1a9a1eac26709d5 0xd4620483d506a2 0x303c461867d157d 0x24943158231130a) (w 0x1bb4078895b051a 0x4c447985bb013a 0x18ac49243d58e26 0x25046138ac5130a))) (q (q (w 0x1bb4384836b07aa 0xcfa1eac09d0c4e 0x1f7c492813b04f2 0x256c40e828d0f52) (w 0xeec5858941166e 0x1a7c35080ed0af2 0x179c0608bc11156 0x16ec1ea897d0416)) (q (w 0x1c241b5813111e6 0x25fc04e86270dda 0x7241408a3d1316 0x10c42d5869c8393) (w 0xe044b989630852 0x189c3768a2d0e12 0x256a105c09d0392 0x18b413cc92517b2)))) (q (q (q (w 0x1712140c9790c4e 0x9c43178985184e 0x179c4bc86270dda 0x156c140897d04f2) (w 0x28b4313870712f6 0x82c376809d0392 0x24aa04ec20b12fe 0x9320e4c8810ac2)) (q (w 0xdfc4b7420b8582 0xa062b6895e84f3 0x20e45338a3509b6 0x2ef466a856b0d42) (w 0x1bcc48b888907f6 0xa439381a087ab 0x226a014c6090c06 0x331a13cc09d04f2))) (q (q (w 0x20e470384450ada 0x128c0fb820d1186 0x280c0088c290802 0x279c48b889b12de) (w 0x16ec13c809d0006 0x100e1348aa487bb 0x245c4b78cd31405 0xf7444d89cd0422)) (q (w 0x2a7a1eec279013a 0x9a41948aa500f2 0xa2205c36706c6 0xa6379846d01fa) (w 0x18221eeca4907b9 0x108e37986031bbe 0x1a4c46181ff0da1 0x143463b41ff95da))))) (q (q (q (q (w 0x21cc218c5a114a2 0x83446f8b370b06 0x382c11a88bd038e 0x24e444d827905fa) (w 0x245c0ff89fb183a 0x8d604e83d50c4e 0x289c70582111399 0x27ec60e8939046a)) (q (w 0x292450183d503fe 0x245c44d83dd0c4e 0x207a11ac09d13ce 0x136c49c86890106) (w 0xf5453389fb183a 0x189c5018a3f0362 0x226c1c583d7122e 0x92c30441b1937a))) (q (q (w 0x29240d8427988da 0x255454389e707ba 0x2aca0d8c09d046a 0x276c2f38b650486) (w 0x189c31786291272 0x7fc501438b8916 0x6c41c589fb0ede 0x8d4543895507ae)) (q (w 0x189c04e891713ce 0x1a8466a41b187ba 0xe2e2d08d14846b 0x33e21eec6a10c3d) (w 0x6c2226c46d048a 0x1b520d8c09d13de 0x19d453f8da9099e 0x2a8c47a44598de6)))) (q (q (q (w 0x11d616f846e88db 0x381c0bd85191645 0x6d405b80d712be 0xc9c1dc87d30aea) (w 0x1744398c110616 0x2cbc14282570096 0x1c4c05d82ef087a 0xe7c200856b1852)) (q (w 0x8c40988271065a 0x21cc0fd88de816f 0x4ec09a805d022a 0x1efc05b8449038e) (w 0x27ec60e846d0f42 0x33544ed88c30d42 0xe7c50183d50802 0x9c407889e7137a))) (q (q (w 0x4c404e832d0176 0x18f40ff40b78362 0x95c652896e81af 0xbbc0e38b2f026a) (w 0x2ec0788445088e 0x25ba0bdc131065a 0x1e843df817b0802 0xcb405d80f108da)) (q (w 0x35c4fd8c1d0262 0x2dc50183d513b6 0x279c4de89170362 0x87c4b740b7813a) (w 0x4c405b89391406 0x2de04e89170362 0x25ba0bdc0ab017d 0x136c34482c51882)))))) (q (q (q (q (q (w 0xf5451f80d714ce 0x279c4de89171406 0x27405b8955150e 0xf6c1fd8234816f) (w 0x2dc50180d79072 0x2de04e89e7122e 0x6d61b482670611 0x303a05bca49016d)) (q (w 0x4c3fe41ff8462 0x14c211ac017001a 0x1f7c6ea42ef8ade 0x276c1ea89e68613) (w 0x3c409880bb0796 0x35c4f340bb92aa 0x2ec49c896f043e 0x99205dc9170262))) (q (q (w 0x30fc1da8cd31232 0xf5c37a891706ea 0x280c05d896f147e 0x6c4098809d1492) (w 0x120408340b7816e 0xab45be83dc8177 0x6c62348b1e820f 0x27604e80b7130d)) (q (w 0x2de274839d0e11 0x1a4c10fc67d1635 0x21fc44f826590fa 0x1cc2185c4e9016e) (w 0x2c6c4b7439f8b1a 0x1a4c533867d07ab 0x107c18589171406 0x1314156430b813a)))) (q (q (q (w 0x1c5c67086970d2a 0x19ec33e86df0e2a 0x1a4c34a845287af 0xf7620481b487b7) (w 0x14e21fdc6931635 0xdcc11880f10e72 0x256221ec57b013a 0x10f4222c8eb07f6)) (q (w 0x10f633e83d70e62 0x1ea4603848f10ed 0xf6c40e82ad0a36 0x3c467085390d2e) (w 0x15ec36f87150e2e 0x1ccc397891f12b2 0x2741b9843d10fa 0x27444808264887b))) (q (q (w 0x107c2e980b7087a 0x744410443d813a 0x1cc446f857b022a 0x280c07887130356) (w 0xc2c1b9843d12aa 0xf0455541ab813a 0xc2e2bd88270a72 0x314c399867d0559)) (q (w 0x10f639886df0e2e 0x15941ce85bb0616 0x27420f813101e2 0xab2224c94711fa) (w 0x230c0ef867d081a 0xe1c4b0440d90fa 0xdb41188449111a 0x26f44a387090e0e))))) (q (q (q (q (w 0x26f20d5c09d0356 0x277a224c63b0c7a 0x276c48280b704ca 0x112404e841f0356) (w 0x63c00f84aa84cb 0xfec43b88e30a4e 0x247c4c688c4831f 0x116c0c782250446)) (q (w 0x4d429d804b021a 0x2b04247843b0276 0x3c419f87dd0f4e 0x111404e81e90462) (w 0x256438a81fe831f 0x1b4428d869307b6 0xf9415d8b570daa 0x24041fd41ff8cfa))) (q (q (w 0xeec0ff818f13a2 0x63e384836b0ba6 0x27e20ffc4990da5 0x88e5a183570932) (w 0xfee34988c31636 0x2dc0c7887f113e 0x107c27487090e0e 0x1b420c7c449013a)) (q (w 0xf54222c67d0576 0x280c1eac9170d26 0x277a0c7c449031e 0x1c2438380b707f6) (w 0x9940c789db120a 0x63e224809d083e 0x1114132cb1b12c1 0x270447e84490d26)))) (q (q (q (w 0x11240c789b30356 0x5c404c895e831f 0xac204cc19b0342 0x1cca0c7c18f0ece) (w 0xb842b6826b043e 0x367c30f848312be 0x230c1ea8ae10c3a 0x245c3ab8af50d26)) (q (w 0x87e34a8a748357 0x1bb44de81ab1405 0x11240c786d70db2 0x6ae6b882ac831f) (w 0x104c61885b3098a 0x9ae5548713186a 0x2afc37580150a61 0x16341358e0706a6))) (q (q (w 0x1d9c37687130e62 0x1baa135c87d0cfa 0x15b42b78cc906a6 0x1cc413583250b2e) (w 0x17a438489eb0e26 0x11262dd87670dda 0x323c1ce85611369 0x107c22489eb1586)) (q (w 0x26d2224c09d0dda 0x156c4e844878ca6 0x156c4e244999382 0x10ec47a8b3c8983) (w 0x14e440e87a90fbe 0x126438987310af6 0x1bb43838a3301e2 0x121c224809d06da))))))))) (q (q (q (q (q (q (q (q (w 0x3322224c767031e 0x9ac55f85970ada 0x29cc2ad867d073a 0x323c43e83250e62) (w 0x256432987131586 0x107c22488eb128e 0x1bb40c785e9013a 0x3c410b426b8ece)) (q (w 0xb9416c86d2842f 0xb66156840906d2 0x119c43f83e50511 0x303c0788e1d113e) (w 0x2cdc45a42898e56 0x1a6c3ee8b251582 0x24240788b1b067e 0x11261dd889313d6))) (q (q (w 0x1122233c69b1635 0x1cb2224c2310cfa 0x8c422486550512 0x274c2dd809d06da) (w 0x1d9c3768709070e 0x2c941f284668513 0x22bc079866e8893 0x26cc4e087130892)) (q (w 0xa24313865311fa 0xdb41dd87670dda 0x13044da4289813a 0x119c243870688cf) (w 0x1d9c376818f0512 0xfbc19a426b84d6 0x119e561889e8513 0x9ac4b34487873a)))) (q (q (q (w 0x9ae0c7894d031e 0x2afc34c82810e91 0x1cc433e867b1636 0x1d5c389891714ce) (w 0x130612e8c348503 0x1e8226dc6bd1635 0x3c421d84e788da 0x279a275c09d06da)) (q (w 0x1b520c7c18f04d6 0x181424f826b8572 0x191c2f38caf0872 0x15b41298596893f) (w 0x303c2248c350452 0x10ec3898a6711ae 0x159424f889313d6 0xe1c3838675013a))) (q (q (w 0x1bcc3b386470e12 0x15ec29c881d0f52 0x17ac3558dbf1206 0x1eec21d8a3284a7) (w 0x27412985bb054e 0x191c37987670e0e 0x15ec29c881d0f52 0x127c44642539206)) (q (w 0xe1c12980f11126 0x19d437987090e0e 0x31aa129c6470ece 0x179c6578707093e) (w 0xdb4129449f8c8e 0x127c4b3818f013a 0x1bcc3b386751206 0x240c24f894d031e))))) (q (q (q (q (w 0x63c33a86f30ece 0x299c1ea89e684a7 0x149e32486750de6 0x9ae21c826b0c09) (w 0x1812293c5271405 0x280a29fc4390572 0x149c4de45538892 0x1cd20c7c18f04a6)) (q (w 0x63a293c7150b1a 0x24c20c7c2530562 0x1c1c38488e707f6 0x24ac32986ed0ece) (w 0x63c49c8923127a 0x1c1c1c38564831f 0x19f426d42538e12 0xdb41e5854287f7))) (q (q (w 0x24241fd44db813a 0x16ec129863b10fa 0x150e24586ed0ece 0x89437585710a61) (w 0x1af41fd8d7d002a 0x15c638987670dda 0x22d4224858d0b69 0x1c4c2a185710e5a)) (q (w 0x17a426d80f313d6 0x1d9c2dd82530c76 0x64a26dc48b0dda 0x136c4a641938462) (w 0x63c24582530c76 0x136e2dd87670dda 0x2741b683cb12c9 0x64e31681928a87)))) (q (q (q (w 0x1bb433683d71592 0xf6c67043d78ece 0x230436f87151552 0x25941eb8a670e5e) (w 0x150c07987670dda 0x27ac2bd8a3887af 0x1bb433689650326 0x299c4f543db8ece)) (q (w 0x1d9c37683d707b6 0x20fc3ef833687af 0x18b4118845f0bf2 0x10645888a908ae3) (w 0x19843ff8da51b8e 0x8c422f85711252 0x3a407a895d0c5a 0x2741b683bb12ca))) (q (q (w 0xf6c43e45438a86 0x150c1eb863b13d6 0x19b423b85f287af 0xcc3688d1709fa) (w 0xe9c15682db05c2 0x18ec34988c3088a 0xf5c49f40338ece 0x29a21ebc18f09b6)) (q (w 0x227c70e83db8b26 0x21f2222c6ed1ada 0x240412989d107f6 0x111226dc7670dda) (w 0x34444ef444581e2 0x136c22283cb0a87 0xdb43b386ed0916 0x3244494445813a)))))) (q (q (q (q (q (w 0x21fc2248e1c8193 0x112445844db913e 0x136c6b6890113a2 0xf2c07880f30ece) (w 0x270a224c09d06da 0x1bb422284490a86 0x15ec0c944458ece 0x1c4c43e87310cda)) (q (w 0x13b461741938dda 0x164c10281651552 0x227c4e888c10abe 0x22d2224c7670dda) (w 0x64c22444db8b26 0xf2c07980f10ece 0x1c1a224c09d06da 0x27420f84870abe))) (q (q (w 0xa8a2a1c7670dda 0x1af42f28785038e 0x25cc389872d0d92 0x18ec26d88850abe) (w 0x1aac3a989630a86 0x3cc07887670dda 0x371c10d885f0fd6 0x11241dd89290ffe)) (q (w 0xf5c222895d08be 0xdb40c7862d0796 0x63c2228965013a 0xcc53442a387ae) (w 0x25644bb8585129a 0x252447587670dda 0x252c316848b16d6 0xa8e0c783d70546)))) (q (q (q (w 0x2d743028c4d0fd1 0x1d9c3768bf70dbe 0x2fa1ebc6470cea 0xac012800d09f6) (w 0xc54114860708e2 0x1b3c36a8c0f0576 0x17542ec8e1d1b62 0xe1c2c785890b26)) (q (w 0x19d404e841f04a6 0x191c384836b0e0e 0xf5c39287670dda 0x127c4b383159206) (w 0x1d9c37686751206 0x240c24f894d0916 0x1bb40c782a30cea 0x336412942a38ece))) (q (q (w 0x1d9c376848b0b76 0x10ec715893c87af 0x14ec04e881d0f52 0x220401e845f01e2) (w 0x248c1eb892d1ada 0xc5449143d79242 0xa8c49083d7125e 0x31c2151c18f0916)) (q (w 0x2d345608da51b8e 0x2ce218ac45f0c5a 0x26944f78315107a 0x245c2a943d788be) (w 0x13c430e44458eda 0x5dc4af86950a2a 0x19f436c8c53055a 0x2aa4399843d0336))))) (q (q (q (q (w 0x164c3b68917088a 0xf5c22289cc887b 0xdb41e580f3117a 0xfec5014445813a) (w 0x245c21e84450e66 0x8142c9876d01c2 0x3cc45e83d7139a 0xdb41e580f11136)) (q (w 0xf5e4f3896f013a 0xb040188ceb08b1 0x10e430186050a7e 0x19d437986330bce) (w 0x24e41eb89db13ce 0x63c24582a312aa 0x236a158c2a30562 0xac43b68a030236))) (q (q (w 0x24e41b683d713b6 0x2740c782a312aa 0xa8e2f189de831f 0xac64e084e9113d) (w 0x4c42284e90ff9 0x10b21ebc00d002e 0x386c57c82f70ea2 0xbdc3a88ce887f7)) (q (w 0xfec27489bb11a2 0x10f65198a4687f7 0x11164d984e91c3d 0x2914142803500c9) (w 0x1126118849080cb 0x158422cc3870e15 0x127e4dd889912da 0x116438485610cb9)))) (q (q (q (w 0x1a8459244db870e 0x21245e645159636 0x18ac320846d19c2 0x27044e88d9b05ee) (w 0x19b436f871313fe 0x150e37687330e62 0x366c15881e914c1 0x17046f3455393fe)) (q (w 0x15c63a8862b14c2 0xbfe21782ff0fd5 0x298426d81e9113d 0x15d64ff8d9b12e6) (w 0x1cb4336857113c9 0x112437685750e26 0x362c19f87db109a 0x6cc0cc45718462))) (q (q (w 0x1e146be85b7036e 0x1c241ab86228367 0x190434f856b0902 0x26cc4ef89650ff6) (w 0x16342ca84910462 0x2c6a0dbc6ed0af6 0x14544b644918d42 0x15d61f2891313fe)) (q (w 0x1cb4389855313a1 0x15d431585f50cda 0xcec1dd87db1076 0x154e37682310a86) (w 0x145639883e50a29 0x24144ef89650e26 0x6de37681b70aa6 0x15ec39883bb0ae1))))))) (q (q (q (q (q (q (w 0x27144f584490e26 0x362c37681b713a6 0x2c3403241b7813a 0x16cc44583fb0fda) (w 0x15ac6be83ef0b36 0x3a407a86ed0d3e 0x1d4417b80f101a6 0xf5a032c62b0462)) (q (w 0xf5e376858d0b2a 0xeec3368b2d066d 0x1941eb87310e5a 0xac4118862b0e26) (w 0x19607886ed088a 0x1944b384db1125 0x6dc078849f087a 0x2746c586ed031e))) (q (q (w 0xf040f1842e80cb 0x270c45982f70ea2 0x20743f985e313b2 0x272c59b88ba836f) (w 0x7a4274887887af 0x1d4459b8a61115e 0x111671089c287f7 0x20ec3898c450be9)) (q (w 0xcfc1fd87db13a2 0x8c42a1862b0776 0x14e42bd83d7088a 0x63c376809d036e) (w 0xf5e032809d1b16 0x14e445a85831389 0xf5c04e8d8b036e 0x22d21ebc065031e)))) (q (q (q (w 0xfee70e88af09d2 0x1bb403283d701e6 0xf94350826480cb 0x23f44e08a69009e) (w 0x9962c986ed0ba6 0xb9c3ee8c4711ad 0x259c19d80c913d6 0x362c13285bb0462)) (q (w 0x19413289d3013a 0xc2c335872c84cb 0x18ac11887130782 0x26ec4d989c1115e) (w 0x16ec376809d0ba6 0x12d42cc87848617 0xcd44d18db107de 0xf040ed871314d2))) (q (q (w 0x1bb420f88b513d6 0x15ec4f282f70462 0xf5e185809d0892 0xc2c1eb85bb0191) (w 0xc2c4e9809d1b16 0x63c132809d1b16 0x300c4d140c980ca 0x1c4c10282658e5a)) (q (w 0x1bb42e982b1111a 0x2cec4d1430b8b26 0x27ac4498713040a 0x63c1858593136a) (w 0x3240788a330dda 0x3cc1fd80650b76 0xd7a032c6ed0192 0x16545e787f50b36))))) (q (q (q (q (w 0x1c4c28a857b0b1a 0x7a449e88e70dda 0x13a43208881016e 0x2743a886ed083e) (w 0x2de49b892b1262 0x166c2d08c35118d 0x2f3a185c9230193 0x22942c181e30662)) (q (w 0x24dc04e8751016e 0x24b42e98930816f 0x2de49586ed016e 0x22040e484591245) (w 0x63c03280b701e2 0xa8c29c40658dda 0x5c40558452816f 0x24415f819d017a))) (q (q (w 0xc5a0cec1ef0d12 0x1a1c06380bf05ba 0x7bc0ce851d0126 0x1a9c048817a833b) (w 0x2460f78c95055a 0x1a8c062851d08a5 0x338404882eb05be 0x149c39a86df0e2e)) (q (w 0x247c37681ef033a 0x45419740918c82 0x27dc4d688e31aba 0x5ec04889ea82f7) (w 0x21dc05b857b0b02 0xeec025805100ba 0x7a46cb8a6117aa 0xbdc4e08d8b083e)))) (q (q (q (w 0x246118862b013a 0x27ac478838712e5 0x270404880b7913e 0x1d3c5d08b9d13a2) (w 0x2f52048c7550ed2 0x14ea0cec05d03ca 0x8ce232823315de 0x2440db824f13a1)) (q (w 0x1da404e8d8b031e 0x27aa048c0650eaa 0x2dc4e040cd819a 0x19404880f10eaa) (w 0x1960328755127a 0x2462cd85a11885 0x1a0426a8d0b181d 0x16cc41440b7860a))) (q (q (w 0x1cc20dbcc350b62 0x279445d857b0aea 0x237408a823d1042 0xe740f480b7036e) (w 0xa9c2b089cb1132 0x19343898ac30e0e 0x1bb420f89bb13fe 0x2a120dbc09d1b16)) (q (w 0x114c15684e1059e 0x1ccc38a87170d06 0xeec1df83bd0e62 0x247c4d689f705fe) (w 0x2ee43f5424f8bd6 0xa8e17f842f089e 0x93c38987310776 0x17ac04e81170222)))))) (q (q (q (q (q (w 0x1cc418f8bb0849f 0x1e841dd8aa314a2 0xc14127813509ea 0xb76376809d0c9a) (w 0xeec340824f09e9 0x270438987310e5a 0x85c2bd858105ba 0x2740f48d970dda)) (q (w 0x20b461d850285bb 0x294408b81110f52 0xbfe29c8821103a 0xb3c18bc71708c5) (w 0xeec70887310e66 0xc143ce824f09ea 0x27dc17f857b0b02 0x365c17b891f135a))) (q (q (w 0x167c04e875103d2 0x34c42bd82fe849f 0x104c46788c511b2 0x2b0c664839d0822) (w 0x107c326824f0e26 0x166c0f481310dda 0xbdc3a882dd0b42 0x2342127c09d1b16)) (q (w 0x168412789c11856 0xbdc6c582dd0b36 0x27aa127c09d0ea2 0xc1637682dd8562) (w 0x78c57c846110f1 0x193437687070ac2 0x2c6c3508892863f 0x264443c8b250663)))) (q (q (q (w 0x2f3c2bd85830e62 0x158443f8487063e 0xc1438980b70e0e 0x362c376841f0c9a) (w 0x6dc127809d0ea2 0x16cc1a38784863f 0x30d42098a4b0c6a 0x1bb41c3812304a6)) (q (w 0xd7e4688961068f 0x1d442dd8bcf03b2 0x293419c43d7813a 0x2c6c313868d0d66) (w 0x19b44b086ed04a6 0x1cb445783bb07ca 0xf5c2bd85830e62 0x23f44e0888d0e26))) (q (q (w 0xbdc6c586ed063e 0x93c04e87510b76 0x21ec243431f836e 0x193418287070ac2) (w 0x166c04e86ed083e 0xd7c44643058b42 0xc7c2d083051382 0x6de0db85bb049e)) (q (w 0x30d2127c2a713a1 0x2b0c4e843059c7a 0x1cc218fc64d1ac6 0x2084551857b05ae) (w 0x10ec08a81d10f42 0xa9c18288d306bf 0xc7c389839d016e 0x1bb420f864d049e))))) (q (q (q (q (w 0xc16098809d1b16 0x27043dd871306bd 0x362c37683051362 0x19343834305813a) (w 0x35b44b0431f8dda 0x28cc18f89b1111a 0x1940c781b7060a 0x743d0848e836f)) (q (w 0x3041a881ef10ee 0x247c4d689d10bd6 0x760888117021a 0xa1c35b84e3035d) (w 0x4028884d142a 0x1a3409a832f0f4a 0x26b42f580c1003a 0x2d044608d9713ee))) (q (q (w 0x444151401d93a2 0x744f542a3822e 0x1bb439a866d0d06 0x15ec4b981e905ee) (w 0x274404e82170b02 0xa8e15184f4803b 0x2854143847d035d 0x5ec08a800100a2)) (q (w 0x365c4fb89ad11c6 0x30ec07581348003 0x138440e8b110f52 0x116c23481130a76) (w 0x1c543908b5d0c0a 0x1604000801d0dbe 0x27dc4d686ed042e 0xa8c1dd89c10c9a)))) (q (q (q (w 0x1da43aa89d103d2 0x17ac3a78ba105ee 0x10240d54001813a 0x1ada00ec7350d06) (w 0x1fcc4268dcf05aa 0x116c29d881d1032 0x7436f872116ba 0x16f43e78673059e)) (q (w 0x2304588857b0b02 0xf042cf8d5d05fe 0xeec1df83bd0002 0x7a46cb89730546) (w 0x27443a785eb0dda 0x27dc4d6891f0ed2 0x193404e8ba105ee 0x25ca000c7551382))) (q (q (w 0x40bdc89f1046 0x63c0db87551382 0x6032809d1b16 0x368c3418abf0ad5) (w 0x21fc38987310e5e 0x2c941f283308357 0x387443f8e0d0356 0x1bb432687070ac2)) (q (w 0x6de389828e8357 0x258412986351369 0x6ae37685bb0356 0xa3e34085950e59) (w 0x1bb416e80f10355 0x93c4e041ab81e2 0x169c11a424f8dda 0x81414784ed0bbe)))))))) (q (q (q (q (w 0x295c4d888af104e 0x93c38987070c9a 0x17ac37681ab1466 0x407980f100ca) (w 0x1d540bd89c08357 0x19400080f10356 0x231c2d887f48003 0x2afc6538cc90ad6)) (q (w 0x15ec39889910776 0x1d5438988e70dda 0x85a0bdc0f1013a 0x1d4405b817b0192) (w 0x72449680f11246 0x1c4c3aa8707054e 0x24ac49b893d0c9a 0x362c376818f0002))) (q (q (w 0x1162000c065013a 0x77c703406594e6 0xb2425c8b25157e 0x28a44d18731114e) (w 0x2f3c4a6857b0b06 0x16ec4ac871311d6 0x2740f489530ea2 0x168461a88c88193)) (q (w 0x220c064817b8b36 0x24fc4ac86ed00ca 0x25d4539888280cb 0x10da064c36b06e6) (w 0x30ec2e385c901d6 0x1fc404f8833026a 0x1bec39841ab8fda 0xeec664856b064a)))) (q (q (q (w 0x1bb46e7842f07de 0x6aa0e4c1e90e26 0xe740f481c902f6 0x2b0c3838a731106) (w 0x107c3a880650c9a 0x250c4a789470dda 0x3240c7895305ee 0x274000892112b2)) (q (w 0x5ee2e9894c80cb 0x251c37680651292 0x14cc57140658002 0x294450888330b8e) (w 0x7a40e487eb0fe2 0x2743a887130dda 0x220c274894c849f 0x251c376862b049e))) (q (q (w 0x254c04e80c905ee 0x4e60288138849f 0x14045f880e501d6 0x14142e385c90afa) (w 0x1fb43f8809f1066 0x220c0f481c901de 0x252c326870714e6 0x253c4a386ed049e)) (w 0x1d4406482f71286 0x64c953013a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76473745379914300466462773),(1,1116985623434821720),(2,1805979735667294212),(6,119860593524869),(8,77078355922229802355130521),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(13,9445872512796738723935),(14,344407298648332989972820513131335897047197),(15,1121523314164293729),(16,616567891123494356532786962532),(17,8560118009301034123397),(19,1134993974026051617),(20,349852314736177511301735167968686208393349),(25,2843689419945088441776241483604541086513045572),(30,11274756136),(35,9150346227178059530305),(39,77078356151935922735431837),(42,77078171490817311583182999),(44,11693273235047945913023646594075013598600302370839),(48,812122821762932697843544432657),(50,633901773859494615048818065428),(53,1157518020081156184),(54,15099961385),(55,42207857218949957472717436195311771780),(57,70124486732194071404748933),(58,7969916788280344584325),(59,140204377497775),(61,9335097462319832473769),(64,23386847580521849957401621682423565397749747884052),(66,8892344073304956797065),(67,11342250036),(69,77078171670961847373471880),(70,136904701436071),(71,77380661380303427791585442),(72,633902378470248599178672087135),(75,77380587624817689419644952),(76,5030582337589516297595698359279764),(77,4722803376017522294813),(78,16979263552),(79,3449113),(80,71939609680759268614389894),(81,633901773822713712494573584408),(82,12857055425156926830041019912364576834797666425760620760735878),(89,131401304367238),(91,2854839792710568102536905705488852187003396116),(92,9187519006128649724039),(93,8892375605649040023718),(96,1121527164602982497),(97,1878056575856877588),(100,23386869886714391759292026269482673239559581802517),(101,86441664369572614550757395),(102,9372085537052864995481),(103,17614218288231412323536553884833275929),(105,548888),(107,9408979015304142626978),(109,42208100637574250414168774627279741083),(111,1099002567986733211),(115,15237249312708716838931),(117,1842008533156159492),(128,4888635188481126597756107506335894),(131,631419546256495266526410383522),(135,8052809885670516225224695043317785),(137,981897982156251301),(140,5172628522505253474251359925756001),(141,626472621581248703177609904181),(142,614086268352119002818116001864),(144,1134994527540666500),(147,77380439947316950446899353),(150,841876909533142851469090463832),(151,337600654003482264024475929772426081280148),(153,591805464999363105426890883206),(156,693273020434064477219409018887),(158,5152336212101924120836326584139924),(159,38689795628707095010058257),(163,9335169524311380312237),(165,574473094674898860917516460167),(169,9187577554573274316953),(175,68009493773195772754575508),(178,76473782584192612810850461),(179,262472608211071987804453117958),(181,22654457455614712306326412996349500236627641024518),(183,5030604609324301912725709295706137),(185,9298023808193998979227),(186,68009493773195773224362132),(188,42540468506038860689957543406214520982),(189,77380440032886992164782132),(191,9187383865151929393300),(192,2832533601332530335124912096105639894144245910),(196,349852646556287192490701929761965796819079),(198,1139547610023469209),(199,1139543208956854360),(201,42540468506039161555984045903698108457),(202,21269432945554116374103402128552919048),(203,77380144655275140729553056),(206,17281748958198159534392938140816015377),(210,1139547060267573407),(211,2292179711696774792755624393572369),(212,139104865214560),(213,29322804000469189843177311743502112157948658786324),(215,2150183033198643116711202311913476),(216,76473561146694288360972489),(217,2854842515468065395365744990805752320248414348),(218,340320752233440098372717451361705985810582),(219,348491518001460444462256450752870696075421),(220,138554573168781),(221,614087478458620317854501904535),(222,9445881521098324369567),(231,896317493198864519),(239,9445881522747994398879),(248,77380587633871626845257933),(254,68010268423848631332905102),(255,633898146676441615665926299824),(261,851279296895164548),(266,13135149190774270754852),(267,316941969976585270537650348057),(269,1842008535035191302),(270,1148554810352263394),(271,8892375605650315141321),(273,2854842513474000280329566051078106731949514925),(277,93089354384378223936118804),(281,2109620689266143653959464850194437),(282,981897982156275784),(283,5192928284428424305650333050486943),(284,761166618121928769),(286,29319698004829254096961556),(291,1148518522441425049),(294,810742502202318980),(296,1026915284316102788),(297,77380440032890841999147191),(298,1026919682631049348),(300,161631296610310),(301,5172640920342170968594467619274773),(302,1148554259388268703),(303,42208039790346949657205826791880802454),(305,9408979025202364457129),(306,42540427933790804778689814218214670496),(309,42540245369819033059736523455644205224),(310,7969822193993922060423),(311,1035923583082487942),(313,3547423),(314,138555176788153),(316,73753035317191153861173381),(317,77380661294708645384437919),(319,1144046262788087982),(320,77078356169960771101884599),(321,61150491679155904760929236365452058632),(323,26598877040931190847209480),(324,3874101184638529718682525918035988),(325,9224493560170953719986),(326,77380440032886441200918680),(327,77380587633871626845135005),(328,5192928284428424314659184324050968),(329,1139547060267884750),(333,32038784983802034472189980),(337,1427383820275696704519549902172578309497626644),(339,9445854496202294042825),(340,40545348567032547517528142249213526164),(341,9408956502805979783337),(342,102266259734690),(344,77380624522856174769995800),(347,126941195826498353548787724),(355,2865992888066742328871473610975229720875139217),(358,2854839792542893110342426603883453346256166937),(360,111225898279992691584786471),(363,1387212592837468180),(364,348489191426448074502500003894478792548502),(371,1148557008301383839),(375,14832787602),(376,1148550411634647238),(381,633901773859445035869491601432),(382,633902376256387101061167685785),(383,11693273235046782716820495956182915210611253256212),(385,5111702065834015653545581921583238),(387,76775977064509790529798294),(388,15975623494760095195156),(389,77380661434316930264326184),(390,9445854496202428293304),(394,8701416193783851122468239543017513),(395,9335183035111000359074),(397,633901773859445067207116652568),(398,1080969475564830864),(402,9408979025203169960124),(405,619043772456560809334480994450),(407,6428444944347910747088448723993335976608964018900070685638662),(410,1318510146938183532983522861252628),(418,68912756696696124860866580),(419,348491518001472827187379938075520856744089),(422,76473118411300978417803400),(426,100066161532951),(429,631406246227570903356657623197),(430,9003074083391569952837),(446,5192923331456573738354722506022965),(452,1153058407294771353),(453,4722803380415568797725),(463,77380587633871626173907101),(464,5030641754480161663230886806749332),(469,75263048690883548272599190),(472,693275741697817789794676293649),(474,1148524020133961878),(475,138553767559237),(483,6752269527285920596103),(484,77078319285482568494620767),(485,30528623901019922223144980),(486,851279847053607069),(489,614065413200738164844075089942),(490,633902378470284659869582418109),(492,869298643609600157),(493,9408979022453115682973),(494,41543060570417834259477853543242899606),(495,9445854496202427924649),(496,9298280543613422600361),(500,9408960974516347199641),(501,316946805938140666284986671136),(502,125355601207437),(507,77380440032856202818420764),(508,869299742987010207),(510,262470492037462823644113813510),(511,9445854488501685526600),(513,9150625492690382504068),(514,633902378322674673532467077289),(515,41210753561568084644873420307497664646),(516,860288145685758111),(517,41210753603660162154266581907375595670),(518,5192928284428608827139213946536095),(519,6752310067929776644246),(524,1842008532686258180),(526,125359158239381),(528,2157849512833513015812402573046927188184128207316802977812),(529,626467786025566774630070681732),(532,9445872513349112479840),(536,844309262526116190601418629137),(537,874024357531165756010856521776),(538,9445872513345555005512),(540,604186074354943536044875022504),(541,84628054292745779295756308),(542,1099001460823752728),(545,9408979014756534247454),(550,9003051565391755419781),(553,139652608147660),(554,896305396087570564),(555,9334881263145278742681),(556,9445854496201421283481),(563,9335174025159946469400),(566,15385039451826013151252),(567,8781695141208258961583),(568,112163609419908),(569,574474002033328334246881050758),(570,8560329707621518287023),(575,633901773859584693643871256606),(578,113263121064070),(580,126457663250566),(582,76473745397929253295161372),(584,633902378470208066786254225570),(585,128452205653182433972502536),(586,9445854496199139336264),(587,9408965508355497320607),(588,1144051209113174088),(589,9187577554025129255096),(592,614065413200760682842211942422),(593,77380661335251488196714671),(595,2765522456767532520069133717220645600831389716),(598,262470492037476332790977060868),(601,15053020595190753755202),(603,65289410679057909577621637),(605,112163609419913),(606,932334193106534532),(608,77380661434360917910806687),(609,6567788573550717419548),(610,119860593524899),(627,10367525063777015111700),(628,9445854496202428063897),(629,76468284729274091648049177),(630,9445746396616225054880),(634,21269432945554116374103402128552935444),(636,229261395558420),(642,106390195001530327132381216),(644,92362802372633),(647,316943179013094359008904085577),(649,1153058409173917865),(664,14631461010),(667,1121500773102297223),(671,604186074354943536044875063464),(674,42540427931311599748106577288874893460),(693,1153061709319626942),(697,138555176722496),(698,77380587588828481061101680),(703,262471398547351086679644676114),(706,9335065932723052249140),(716,1080995317645164718),(732,348491351847975831162306061872583793115289),(745,9445854496202428260553),(753,12581134352622161305620),(756,15436906723),(766,27808540622222377347088392),(771,1062977070777794724),(774,1071984270166614182),(779,633902378470018916152197423266),(780,18777130473263230519975806581998821396),(781,131404995559591),(805,5192866369290580309388714533339304),(808,1040457421494231175),(817,13577380161132121882672),(818,1135006621966532638),(819,9335174021312796885161),(820,1328598175166021636),(825,32946918338680239438708780),(836,1080994217999302828),(837,1135039063399170220),(840,201218077605934),(846,633902378470289153571859955894),(851,1144046262788145326),(852,1121499673590669476),(854,1134988476669132824),(856,1135016517638963332),(863,69823878703367138647023751),(864,9187528013329649574040),(867,1148557009174143166),(869,9187528014429161201816),(882,70126147096801536703266948),(894,824257694298177566),(896,762601591975068479025706147860),(904,1121528813467279513),(911,136905639665701),(913,1153058409375260853),(921,1153060608667254972),(941,631424380852779927786717651095),(946,9002839869819446468756),(952,5192774760216294470220711923540121),(955,4706091024657652984521996463636649),(958,1135044007711547416),(959,77380439762647372874383432),(961,176477790994452),(962,1153061709319880894),(963,316941969976567251741429727254),(964,77077913371508819166044296),(965,1823994134176776196),(966,7748447747163028619411),(967,1135007722082852996),(968,833265998501306502),(969,103065648781396971675320352),(970,125733008043305150622335008),(971,732891938021772498227228360729),(972,76473450434699699231654041),(974,14942340130748496445506),(977,1157564209166712884),(979,3514649),(980,3547417),(981,2090419709035413911489651777117085232234650475755416469510),(982,3416349),(986,1121496924677243028),(988,218256145440774),(990,2150158270166432550492466906980358),(993,9445881521098324426911),(995,3547433),(996,14610298723676822274079),(997,7969822190145161552008),(1000,3252585),(1002,1148555905367113890),(1004,3449141),(1007,3547445),(1009,3350845),(1010,73753367372096930460573897),(1011,3350847),(1017,3547457),(1018,981897982156013608),(1019,247610980104290664207699984388),(1020,1153060059783930025),(1024,111527244178577625526616072),(1025,3481929),(1028,604184865318429931882050519172),(1029,1121499673590669445),(1030,138548264091780),(1031,139647775719556),(1032,138548934877277),(1034,9408979012007419617453),(1035,77380144848956864352297136),(1037,1135044010865860789),(1040,27808540730312616896020500),(1041,1121522214787014809),(1044,1080983771162443888),(1045,1531279404549349396),(1049,3514721),(1050,119860593524918),(1053,3481957),(1057,7121271975400583717014),(1058,981897982155882520),(1062,3481969),(1067,77378373754333815083688096),(1070,1139547611097522360),(1072,139648245620868),(1076,9335097462319832735908),(1078,1121523316177961144),(1080,73752739962095649416200288),(1086,1148557009912430780),(1092,1148557008569901229),(1099,1139511323186667673),(1116,73753035317191153793925252),(1121,1148557009375518910),(1138,604172472131475748123720278173),(1142,9408979020804116619421),(1144,9335174024611331768473),(1146,11363649243757330898964),(1147,68009493773195773224362134),(1148,5192928263572203193806666691502132),(1149,56494340006370119309227482787038289940),(1172,15385039454025237831721),(1178,32039854962522750940889106),(1186,1134992872366907445),(1199,136354073264332),(1205,1022421581300023446),(1210,1148557009912266936),(1211,9445881522748665897167),(1217,1144053405719953432),(1222,9408663734191356371094),(1223,1116993323170717828),(1224,633901773896676373163666931885),(1225,6004209810874544182295957709594641),(1227,1121506820281933977),(1229,1148541615004549255),(1230,1031424932129874068),(1231,633883637574137181230851162269),(1233,633901773896676373164203933900),(1235,6789226075724398706840),(1237,316946805938140664084956717085),(1239,633901773896662832675353378978),(1252,9408708772937214402710),(1259,262472608211071987802104184836),(1265,138551418339380),(1274,824258248752439446),(1283,67102172214685994126139542),(1284,2892057),(1285,855785096552554646),(1286,4868332962467376102307160998584408),(1287,77380439974326451905659049),(1288,3416421),(1289,1265563178243768342),(1290,232759326336479403015212810248),(1294,544759509646406076895413289100),(1295,9335097462319832473764),(1296,16913072217),(1297,186923151335444),(1298,5213205739551393018541605312037012),(1300,129757137502260),(1301,2007221),(1303,141303955062848),(1304,631425893781212124466986320044),(1305,119303454654488),(1306,9408979022452780179644),(1307,633883637795502616463772221585),(1309,141304358969408),(1312,100066028355605),(1313,8265114223702903947304),(1314,89464680070542517336350758),(1315,1099001468877013064),(1316,2105408),(1317,9408668240539762811030),(1319,9408668240540568117398),(1320,3416405),(1322,29319919527915765629190164),(1323,1049422282772512792),(1324,8560329705973257527465),(1325,106692426240240859199438880),(1327,21269615559049534883946869228933873696),(1328,2596428234244067602451461721817108),(1329,5192923329041194566386265514852509),(1330,1139547610023657656),(1331,9445881522748867313852),(1332,9408979022453115945148),(1333,75264155684696199169122438),(1334,623994324093810174514053849224),(1339,732891938021731965830582009881),(1340,75264155698206998051233926),(1341,16712114228),(1342,1121530461124108441),(1345,141304157642977),(1346,262470492037476332793191841836),(1347,16980549684),(1348,9002857885867424587923),(1351,106390194929467784755159071),(1353,633898145016018457555637633181),(1354,77075810226508334890238102),(1355,9445872513898734067869),(1357,1103483076057809046),(1358,93089686439286747905204244),(1360,8892344063958369771673),(1361,3416373),(1362,136349240836228),(1363,12416524441),(1365,12580949705037439074324),(1367,3246933232537424920596),(1368,26598876928343399387545608),(1369,73753035317191153793925269),(1370,3837377679277026476052),(1371,9408965514402811355295),(1372,8781695141206178586793),(1373,9334881264245931221140),(1375,1148522920622260386),(1376,3514709),(1377,1148557009912398008),(1378,1153058409375244457),(1380,9445872513900344737885),(1382,73752887558569537844977832),(1383,9445872513899069612189),(1384,347127895805225232848442309977061838684296),(1385,347127895805321794589395165407953789517960),(1388,77378373745326614956466321),(1389,34155880939183128199897126),(1390,77380587593332631719485609),(1391,70124818809619494066241672),(1392,9408884439714182586569),(1396,136901613223960),(1397,136901614051380),(1399,2793769),(1400,2531625),(1402,9445881521099398504670),(1403,628941247145531512119742349454),(1405,3449161),(1406,21269757543346214365297005674463756296),(1408,1153061709319880926),(1410,69520245219352135872135336),(1411,623995533130310267332200071364),(1412,633902378470167539338148495518),(1413,1139514621721690274),(1415,139653279187013),(1416,15053020599040051101762),(1418,9408924972110828724393),(1420,1144046262788145329),(1421,77380661434355418943291554),(1422,38689205310397982842585120),(1426,1139514621251829917),(1428,9224471039422762541239),(1429,129662016957052695708631120),(1432,732894659137843769623208861734),(1433,77075810226505036154028182),(1434,9334881264245931221125),(1435,1531277205525930013),(1436,13134536684180303421481),(1438,1139536056761974814),(1440,38689205319405180285067289),(1441,9445818464106941382829),(1442,594282856124500891624589729940),(1443,5192923328738667914020240177209492),(1444,633883637721715641268445642897),(1445,1067452079008948356),(1446,3514697),(1447,2695465),(1448,5192928284426210489173364251574420),(1449,633883637758609121719283343517),(1450,1531279404817907785),(1452,136351724150951),(1454,9187541525778134745284),(1459,4503148070659668846165739286274198),(1461,1026930678283411508),(1462,125357748830277),(1463,7047444454062500708488),(1464,9002857885867424759941),(1465,9002857885867559002276),(1466,17281748995341499385625023305551626248),(1467,77380440032886442341892248),(1468,15100870713),(1471,812122821504678280811744927752),(1472,9408961008055076266200),(1473,12544812889798481444884),(1474,9003056068993060470853),(1475,9003056068993059692581),(1478,1080989261941514281),(1479,76473007717346079250292900),(1482,106692426456441132325404720),(1483,21269940112270350741253668589885849632),(1484,5192891141994123632034088530215056),(1485,31060567269319490262852542161186510347564546015285),(1487,604183654732200676539210301572),(1488,17249017968),(1489,9335151503865019850935),(1490,9408830389920510238877),(1491,93392766444406249623830548),(1493,9445881516149314142367),(1494,5192928283521324121560996096958642),(1495,812122821762973238486863740936),(1496,1387139475112755225),(1497,21269940112270350741253668589684523040),(1498,77075810226509984157679766),(1499,18777313052093003310028687415124893716),(1502,1153061709319749822),(1503,841872979749375778082781855764),(1504,864776896871931929),(1505,9372067469872964968513),(1508,9187564043226247266488),(1509,9187577559523090243768),(1511,38689205319407381657157652),(1513,3481897),(1514,17281748935912820717339926705188536328),(1515,138553968631975),(1516,9445854496202495025321),(1517,1044962122512515238),(1518,1121523316177813670),(1519,636378258401204875296668721302),(1520,89466672332408328712167460),(1521,86871620378757),(1522,869296994543485073),(1525,633898145016036472505312231584),(1526,9408708773487305965734),(1527,8523251547150365376687),(1528,123314603042287727034376258),(1529,1116992225001381988),(1530,1135039057156775977),(1531,9445872513900143747260),(1532,77380661308244735986753693),(1533,1153061708313157822),(1538,812120101089506725772176728081),(1540,77378373727311667765043360),(1541,67102393539577835217404049),(1542,792320314938127971692275114016),(1545,8449437547608159715461),(1546,1076461478293684399),(1547,77380661434325732129390767),(1548,828762948898250902),(1549,66497856797758229383905413),(1550,1117018059497611305),(1552,62871780364728738858016908),(1553,1153060607526084765),(1558,1139547611097137321),(1561,9408979025201894645919),(1562,9445881522747390484639),(1563,9372085504066308186279),(1564,1139542110049312935),(1565,84628054252205136379322373),(1566,106115557138460),(1572,1878041181351747609),(1573,1603340298196131908),(1575,9335178538108174377117),(1576,631425893006340754539971584148),(1578,1148557009375109293),(1579,141304224743649),(1581,1139547059999326365),(1582,4722803376018327773213),(1585,633898146676459638311846748357),(1586,75264044833085625088704680),(1587,9445854496201421283509),(1588,77379554481080115246923921),(1590,96721113076657193704947760),(1591,1098981675520925859),(1593,84931761631311415976001568),(1594,21269615559049534883906320337264082952),(1596,21269940062743378814000690716452487185),(1597,8560262140434175893637),(1598,9002857887516692086932),(1599,70126220951332925597876358),(1600,8560262142083443769477),(1601,1135039056150536257),(1602,1135039060378656865),(1603,1080995317645164735),(1605,631425893781140035533712720034),(1606,8523224525002509770911),(1607,9408961008055680303320),(1608,9224471039423501000882),(1609,9187564044325691793560),(1611,1265544484398473236),(1612,9445854496203099005097),(1613,217895582867795192449450819604),(1614,1121527164670107874),(1615,122608969900183),(1616,217897094172657185669752496148),(1617,9187564043775398912184),(1620,72241878047170969931948228),(1621,77379554490087314904653984),(1623,1121526065091354820),(1624,9408956494009484296396),(1627,9408961008054606430392),(1630,77380661434358717813727397),(1633,1139547610023395481),(1636,1148557009912316094),(1637,9408960999808268959897),(1638,9408961008054002262200),(1639,65288783485265699161669767),(1640,1153058409173934249),(1645,38689205319405178875781140),(1646,1148554810352246968),(1647,9445854496203099398360),(1648,9187550532977523703905),(1649,9445854496203099398328),(1650,9445854496202428293336),(1655,77379554490089514531528857),(1659,9408979022453182972082),(1661,3246933234736649642004),(1662,138555177115817),(1663,9187577554024525136041),(1664,911162558709727164256689332265),(1666,9335079445721964462180),(1667,77380661380308926490812592),(1670,106390194929469984315007001),(1673,70126220762173494038659208),(1674,38689205319405180285083677),(1675,9408924972660920205478),(1677,1148522920622301349),(1678,1139547611097530552),(1679,855785096552554662),(1682,9445854480807251861673),(1683,1040457421293019305),(1684,1153058409375637688),(1685,70124486763723117422649479),(1686,1013429776953188487),(1688,633901773896676362166604251298),(1689,138541955006488),(1690,1153058409173942441),(1691,73751264213560905472090245),(1692,131957436235919),(1693,77380513590157164810723488),(1695,70124486763719268796407943),(1697,9408961008054606168217),(1698,1603338648727134244),(1702,5172640916414822477991840629104788),(1703,9335097462319832539309),(1704,76775645023141753464930473),(1705,98966516703367),(1706,633883637574105654933947916441),(1708,9408961008055076266168),(1710,139648580722783),(1711,9187577554574280941737),(1714,9408884439712303276198),(1715,5192923330250267910396295674830996),(1716,614085966120610051017088876692),(1718,1139547610023387289),(1721,9408965504507206557855),(1722,1148554810352263352),(1723,631419243840446821342454792354),(1726,1148557009912447198),(1727,77380661308244735383117984),(1730,911162558709727164257830248496),(1731,1116979029519540358),(1732,5030626911290534868323264340721817),(1733,92363339276341),(1734,1071983720276615337),(1735,136352864411737),(1736,262470492037476332792856092678),(1738,1134991228871524484),(1739,4722803382067185057812),(1741,1144046261780881473),(1742,1008926177124515936),(1746,99135754568064471581401156),(1749,628946084029451144145503854742),(1750,8744747577974843482260),(1751,824258249356419222),(1752,864795044384989340),(1754,14610298741271156064322),(1756,8449433044008532385925),(1757,77078245444448234050519202),(1758,828762948092846230),(1759,10939662436),(1760,113263121064073),(1761,9445881521098123124919),(1762,732891939054749636707565772808),(1763,99135754527523827859398663),(1764,111528129662833258088038480),(1765,9187491977934352736390),(1767,792320314347832162433081147417),(1768,55616823417928518548480145),(1774,9408979015306290380975),(1778,7010591510957722427527),(1779,911162558709718157057434591273),(1782,9445881521098660044934),(1783,1135039051855175721),(1784,138553096519884),(1785,1135030815786934473),(1787,138550545940501),(1792,77380661294714143680749721),(1798,100067638968341),(1799,138548666081301),(1800,14905446628856040955950),(1803,77078356138432821441503394),(1804,1098979476296196244),(1805,1080962876816883733),(1806,98966516727829),(1809,1040457421158785193),(1812,12349366422),(1813,1148541611312218142),(1824,1135033013467799721),(1825,5172640916414970065475021000949917),(1827,62870599701049876713406600),(1828,76776124426793198523981845),(1833,8523251547150365376681),(1835,1067455377946484898),(1840,100616253898804),(1841,1116993323573371012),(1843,136349912072213),(1845,347129557583727735385108465592195320496274),(1848,76776124426793198525022229),(1849,136350045839455),(1850,139648446955541),(1851,42207938249538962397891187377676779541),(1853,9187491959239097901188),(1854,5172628522808001532572920202862724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16844648c35127d 0x256403280c90b36 0x196000818f1242 0x1944a486ed02f5) (w 0x43d18001128e 0x18d4129896c8003 0x1962dd848b0dda 0x3261e589d913ca)) (q (w 0x3960f4806318e9 0x15944488ce51125 0x3be2dd848b0dda 0x294416b8ac91445) (w 0x5ee42988490fbe 0xb5c2bd8b2b0fb9 0x1aec336887d0e5a 0x1bb44ef871302f6))) (q (q (w 0x141c17b862f0796 0x4ca0bdc09d0ea2 0x14ec22d8423000e 0x1a34680884914a2) (w 0x18d42f380c104a6 0x362c24586ed02f6 0x1d44283862f0b76 0xf2c4e94133813a)) (q (w 0x259a0bdc09d1b16 0x2a3c4f588d7068e 0x122c04e88511066 0x76446b41c98b76) (w 0x2c941f7841514be 0x242443e87850776 0x19b434689eb116a 0x5ec0e486bb0d72)))) (q (q (q (w 0x317407280ef0266 0x18bc283875105ee 0x2746c583cb0192 0x27642ba81928193) (w 0x22ec4f289ff00ca 0x19a412c406581e6 0x291414282d100a6 0x8c418a87c510a2)) (q (w 0x3d44ef89f70267 0x18bc07880d301d2 0x27417b87510a0e 0x170c331816682f7) (w 0x20b44248dc71b4a 0x64c1dd89290ffe 0x18bc07880d308be 0x27417b87510a0e))) (q (q (w 0x93e0ef8b248393 0x15ec46a8259968e 0x17242e18a8f038e 0x31b43c242cf920a) (w 0xb46336868d10fa 0x1fcc42686bb0d72 0x22cc16788371062 0x3cc070817b0392)) (q (w 0xbdc3a885070c5e 0x25a458842cf813a 0x14cc6e38da50436 0x214457d88330b86) (w 0x94c3468d011096 0x1bb416786350182 0x3c406985bb0916 0x2743a885070c5e))))) (q (q (q (q (w 0x94c0e489648437 0x122c376865d13d6 0x2746c5821b0b76 0x2a3c1dd8a5a8393) (w 0xd1c46b81b703b2 0x6de48485bb0dda 0x19b42bd8dc90d75 0x1c4c376887d0e62)) (q (w 0x22d40db8966859f 0x7242f580ef13d6 0x141c3a882f70436 0x32407880f300ca) (w 0x19604e8d8b0916 0x2464ff809112d9 0x1c240f681490301 0x18d4060856504a6))) (q (q (w 0x277c4608d5d19ca 0x16fc51140c98b76 0x21243f98a51085a 0x1a341f78d0110a6) (w 0x324077cd7d1992 0x122c376841f0796 0x317417b862f0b36 0x27404887510a0e)) (q (w 0x5ec2f580c88293 0x317424586ed083e 0x27404887510a0e 0x1a0c13d40c98292) (w 0xff448689d511b2 0x14d443e828500a6 0x16fc1dd833316aa 0x1f1c528842d084e)))) (q (q (q (w 0x340442988490fe6 0x1a3435083ef0303 0x34c0648d7d1992 0x166c0a480f101d2) (w 0x18bc2d0859d0b3e 0x24417b87510a0e 0x7a45db40c9813a 0x362c07789ea8293)) (q (w 0x1d44283862f0b36 0x602077c09d05ee 0x332434683ef05d2 0x3a406989eb1afa) (w 0xbdc06480ef01e2 0x24431785070ea2 0x166c2cf859d0b42 0x19604e8d8b00ca))) (q (q (w 0x15ec463824f0e61 0x1c4c47385c3151e 0x18a422f8b9a8123 0x2bec4168a510a0e) (w 0x2c941cf40c9905e 0xa3c34f86a10fea 0x244064892f0182 0x249c47389330dda)) (q (w 0x141c62e88a50e26 0xc2c498809d0ea2 0x1960328937127a 0x22ec21d83c1192d) (w 0x1a84173804f11ba 0x356464e8899073a 0x339431a85e70abe 0x1bb420f83cb13b2)))))) (q (q (q (q (q (w 0x246489809d1b16 0x992064c4d11345 0x157c2c9820519ca 0x1bb40798e1b1176) (w 0x27fc4e587130122 0x1a8c237409180ca 0x1a043418453055a 0x1cc439987150e2e)) (q (w 0x247c2c98b25123e 0x11dc40086b481a7 0x10e45ee868d0cda 0x18d414e826708de) (w 0x2e1462440ef8bce 0x4ec5ea87a10452 0x18c17b862f03b6 0x6de10480c48303))) (q (q (w 0x13f42858dc110ee 0x3bc5ee86a305d6 0x34c133846f08ea 0xe7403181811182) (w 0x179c2af8709113e 0xf2c4ef8ce50c6a 0x362c24586ed083e 0x34e04e82f70c5e)) (q (w 0x14843ff806110ed 0x1c541dd84531252 0x17945a389df161e 0x8142768ce50b72) (w 0x227c460855f0b26 0x34c07080f101e6 0x362c24586ed13a2 0x2443178065013a)))) (q (q (q (w 0x1a8458d896480c3 0x2414376804f053a 0x2854073857e81a7 0x4543cf88211562) (w 0x22440e580630876 0x270c04e8d6d167a 0x25941e589d5132a 0xf2c4e180d31166)) (q (w 0xa2c23886e481a7 0x39e31a82250016 0x13c592839f1b39 0x1c4c376828f01ce) (w 0x179c64e86a10d3e 0x94c4b140e78c6a 0x72631a848b01df 0x7441438b8717a9))) (q (q (w 0x228443c8063022a 0x211210dc2f70c5e 0xa442d385cd03e2 0xe74173821b0302) (w 0x1a7c07381c90abe 0x18d42f38709193a 0x1bb420f80d319ca 0x1c4c04e8d8b0916)) (q (w 0x1a8458d896281a7 0x24040c98b2507ca 0x124412d41939386 0x7263768d6d10fe) (w 0x7c62af82050bc9 0xf9426881c91c1a 0x164c0b2872d1346 0x3c438986ed0326))))) (q (q (q (q (w 0x22c46b688a88327 0x72607981931c3a 0x93e70e855f1161 0x3cc0e48ce501ce) (w 0x19424586ed01a6 0x34c2069c0610122 0x7264e189051a0a 0x34c42c4858f0031)) (q (w 0x3cc0c988b11146 0x1c4c37681c90796 0x122c37680ee8033 0xb9c0c0821a81df) (w 0x3bc2af839d0522 0x339404e8d8b083e 0x1c2424580e70bce 0x93a077c6ed0c6a))) (q (q (w 0x339407380ef01e6 0x332434f86a10032 0x184069859b1afa 0x362c24586ed0122) (w 0x1cca00cc065013a 0x1865928731062e 0x235a048c01913d5 0x13c61988931942)) (q (w 0x5941dd809d1212 0xcaa069c6ed0e26 0x17ec2d380170a62 0x2e045fc84ed1612) (w 0x1cb42af8d6d040a 0xa3c0b283d10b26 0x34c077c6ed0e26 0xf2c20f89c513a6)))) (q (q (q (w 0x110a069c09d1b16 0x22d41e089671942 0x34c20b2c09d1126 0x35b44b341818af6) (w 0xf9a0b2c9c502ca 0x1c4c5348991074e 0x362c06981648327 0x3c444940d3813a)) (q (w 0x3bc32e8b8082cb 0x107c4e281650abe 0x34c04e848b0dda 0x24406980f3116a) (w 0x248a00cc0650032 0x13c14e86a11636 0x602048c8e70dda 0x166c4108cc91bba))) (q (q (w 0x76c71580cf022a 0x239c4998d8b0dda 0x24b404888a50e26 0x35b44914091813a) (w 0x24c449680911102 0x24600c893d00ca 0x8142c980ef04c9 0x3cc44088a50abe)) (q (w 0x24b4389809101e2 0x107c0328019127a 0x103a00cc6ed013a 0x76c0ca406584ce) (w 0x2f744f5409180c6 0x52430c847704ae 0x306a069c2f703d2 0x18240f6872901fa))))))) (q (q (q (q (q (q (w 0x116c4718caf0846 0x20cc29d812d151e 0x3404424885114a2 0x18d42f380c10d1a) (w 0x2e843a786ed013a 0x27ac3aa876913a2 0xf2c4ef80d3113e 0x3174460862f1b16)) (q (w 0x274404e8ba10a0e 0x34e3aa874f0ed2 0x15f46e38da51b21 0x2dfa096c5330b02) (w 0x16741fe893500a6 0x4b429a85c30b3e 0x21445288afb1066 0x141c31788491096))) (q (q (w 0x3040bd412d81d2 0x4b46c2868d13d6 0x27dc31782f701a6 0x362c5d089d1135a) (w 0x1d543b4874f013a 0x643aa893d0032 0x34041688de68033 0x207440c87f3109a)) (q (w 0x2e0a069c75505ee 0x78c453412d8bd6 0x23ac16785c9164a 0x1c220b2c7510eaa) (w 0x339431a856515d6 0x5ee2dd87550dda 0x18bc24580d31706 0x60604e87510a0e)))) (q (q (q (w 0x2a3c0b281df1191 0x252c0968a51105a 0x2b0c49f863511f2 0x25340c0836b16ee) (w 0x1bb42dd85070ea2 0x27417b862f0916 0x1bf20b2c9590eaa 0x60604e893f0876)) (q (w 0x220c0cacae91a85 0x4b440e87a90302 0x4b64a489590dda 0x2f740c0c99b0909) (w 0x34c412b86811992 0x76c2c286191452 0x3274441869f0d42 0x18d42f388a70abe))) (q (q (w 0x4b44a580e719ca 0x5944a48b79129a 0xbdc475848b0dda 0x1c4c490809d12a6) (w 0x400c89590eaa 0x1a840d940e7831e 0x12d425c84dd164a 0x28a439889a3114e)) (q (w 0x252c5aa857b0b06 0x122c37680d302f6 0x1d54389862f11d6 0x1d4428385bb12b2) (w 0x34e04e8953129a 0x48c3c286151495 0x854514412d8826 0x20b42bd82771422))))) (q (q (q (q (w 0x76454783eb15fa 0x252c5b5812d1192 0x2b0c49f863511f2 0x2534069836b16ee) (w 0x2742dd85070ea2 0x254c317848b0dda 0x24fa069c9590eaa 0x13c14e86a11636)) (q (w 0x1d5447586ed1c3a 0x4b40988194825b 0x34c4a4894d0dda 0x24844ac80e701c2) (w 0x6000818f0032 0x11ba00ccb4f175d 0xbfc10b40d38d42 0xee2073c1e90ea2))) (q (q (w 0x2afc4af832702ee 0x1cd43418681055a 0x34c073857b025b 0x25bc1dd83c1117a) (w 0x26944f781e90546 0x1d4438982f7122e 0x2b84379862b013a 0x26f43138c1d0bce)) (q (w 0x13044b7416593ce 0x5de3798713016e 0x16342ca81130c09 0xa400e84230e4e) (w 0x1bcc38980d3164a 0xa60f685e715c2 0x165430281130c05 0x44e37987270b1a)))) (q (q (q (w 0x226c0bb802912dd 0x279c04e8d8b02ca 0x63c4fd8939183a 0x255448b89bd0c4e) (w 0x78c3c940298002 0x25ba0b2cb370782 0x1bcc48b806101a6 0x34c592812c80c3)) (q (w 0x4b63798713122e 0x2f3c2bd817b92de 0xa446f85a103b2 0x30744f385e715c2) (w 0x59445e89bd0c4e 0x63c4fd82f70ea2 0x2744aa8d8b1272 0x16419740298002))) (q (q (w 0x1d440f48d97134a 0x3ac0b5405993de 0x14402c859f1622 0x8cc6cb8bd50b02) (w 0x26944f781e901ce 0x8c43a882f71b16 0x125a02cc93912aa 0x16544af825d0d3e)) (q (w 0x14b2073c7130b1a 0x12426880a7015e 0x54424182690952 0x116c5a28d87029a) (w 0x7b44ed85e30a76 0x25425e40a78246 0x66c0d0809902da 0xda40da82691b0e)))))) (q (q (q (q (q (w 0x245c05387350dba 0x2660f681230816 0x1fc28e80931c8d 0x35cc0f5825d10e6) (w 0x245c1dd8b2514c2 0x24e0f687510e26 0x1c4c20980e70131 0x16444d809312de)) (q (w 0x22f42dd89bd13b6 0x27ec17b875102ca 0x25546c58939031e 0x68c0148001013a) (w 0x2b84089817a80b3 0x1642f3863702ee 0x1d440b288bd137a 0x24e40c789fb05ee))) (q (q (w 0x404e89551b16 0x2f54028832e80b3 0x1082049c5a1022a 0x20cc3f7842d07e6) (w 0x16843a887c517a6 0x1f2204cc3bd03b2 0xcea053c3f30f72 0x1d4421687eb1546)) (q (w 0x29141428035014e 0x8c453083bf0132 0x2663a881d905ee 0x179c31b8ae102f5) (w 0x2f3c2bd809913b6 0x16446f85a103b2 0x22f44de89a513de 0x27ec17b875102ca)))) (q (q (q (w 0x25546c58939031e 0x279c0148001013a 0xb9c4b740298002 0x35fc6584059939a) (w 0x28cc10285df0146 0x26f42c984eb1136 0x16446f89cd0eb2 0x184c25440999406)) (q (w 0x169c4af85190962 0x1d645de856b0f0a 0x2bc0e58288815f 0x14ec0258a3308b6) (w 0x1e9c56082850876 0xcfc3ed87dd17a6 0x18ac04c88bd0782 0x26f404e82f70462))) (q (q (w 0x280c02c88df139a 0x2ef403081928133 0x2b844af85a70b12 0x1bcc2f38637016e) (w 0x24e420f809913b6 0x2746c5818f13f6 0x27343ac8713137a 0x44aa8a030052)) (q (w 0x18665885de8053 0x22f4439859318d1 0x7440e581d51466 0x2664e689bd038e) (w 0xa6000802913cd 0x6d44c680950805 0x68439a816d0dba 0x1c4c48b8b450336))))) (q (q (q (q (w 0xcda04ac41301ce 0xeec21787eb1546 0x2de0f68123012a 0xefc01ac035014d) (w 0x10bc2168a45050a 0x8c417b87f30f8e 0x14cc2fb41138c56 0x44c41b883f0b8e)) (q (w 0x27bc05b88df0b42 0x3c444d80e105ee 0x2743a880f3117a 0x27ec31582310bd6) (w 0x147405f40b792de 0x35cc054818b04ba 0x25412c8b25058e 0x237c03f812301ce))) (q (q (w 0x71c0f581d910e6 0x245c2f5896f016e 0x226c0708a030e26 0x27407988bd01e2) (w 0x2b8462d817a80ff 0x1fc4ed85e70c6e 0x2746c58939031e 0x255407988bd1406)) (q (w 0xa44de89e70002 0x28c658407f8002 0x8142c985df09da 0x1fc4e68a330eb2) (w 0x3c4079889b117a 0x44aa8a030052 0x1814184881c8053 0x1bcc2bd87270a72)))) (q (q (q (w 0x2f3c0ec88de80ff 0x35ca054c57b01ce 0x2a3c46f801d04ba 0x1a046f388511066) (w 0x1bcc48b87350cda 0x2a2089c7510e26 0x1d4408980e71ce6 0x141c4b7814d813a)) (q (w 0x276c0c789fb0c5e 0xa46c589390796 0xf0445e83bb1406 0x5460008955013a) (w 0x22f40a883db1399 0x276c37983bb0782 0x25546c589390796 0x45018029013a))) (q (q (w 0x3942a084f482a3 0x141c17b81e90292 0x9341ae416b8ea2 0x13c4242800719f6) (w 0x1d343c286250e52 0x2c9455f86a104ce 0x122c48b814d07ca 0x179c38986f30c5e)) (q (w 0xa428383cb13b6 0xbdc3a88165117a 0x362c49c818f13f6 0x25bc000809d12aa) (w 0x5360a880011406 0x16ac2d38b1b1069 0xa3c14e8ddd0d42 0x1c4c3798917009e)))))))) (q (q (q (q (q (q (q (w 0x15ac65841518eb2 0x1a0469881658e92 0x245c534872d1b62 0x5b63ac87130de6) (w 0x5344e681510236 0x24e41e589db083e 0xa404e89551b16 0x44f380011406)) (q (w 0x3742bb85308237 0xc9c59483b901bb 0x48c0f68094829b 0x2740ec80b6812b) (w 0x164c1028b46816f 0x237c05b89cd0eb2 0x226c07085eb012a 0x25607988bd01e2))) (q (q (w 0x39c4e685070225 0xa1205bc62f05ce 0x1f1c216827d006a 0x76454788370fe6) (w 0x1d4431782f70a0e 0x2dc46f83db139a 0x27bc04a89db0de6 0xeec07988bd13f6)) (q (w 0xd604e83bf0666 0xf6a089c00112dd 0x27342c982051ace 0x5464fd874f0ea2) (w 0x362c49c80350225 0x46c4aa8a030052 0x279c04e818f0002 0x327c1b440358002)))) (q (q (q (w 0x99c6b2874d0c1a 0xf945928abf0d42 0x245c32f89db012a 0x22f404e8d8b1272) (w 0x2a3a04ac71301e6 0x273428381d914b6 0xbdc05b83db11be 0x80418e40b78de6)) (q (w 0x158c020815b05da 0x1d6464f84851b82 0x1d343c28d7709e2 0x2c9455f86a104ce) (w 0x44e38983e507a2 0x179c0898151016d 0x24e448b841f012a 0x122c04e8d8b13f6))) (q (q (w 0x22f4078889b01c2 0xa40c7896f01e6 0x280c01a89550236 0xa600089e70002) (w 0x2c405682eb0141 0x2563768324806b 0x2ea050c3211b71 0x1bbc67240ad8c7a)) (q (w 0x2de1c18d3e8163 0x34aa05dc75912ed 0xdb454e41138706 0x56e37782a682a3) (w 0x9e20bbc39b0755 0x18f410f417b8dee 0x63e379828e8317 0x1fda0c9c5511a19))))) (q (q (q (q (w 0x153c6d24195889e 0x6ce11289a68337 0x28c20dac3cd06b5 0xe145ef41c98dda) (w 0x8561ca82fc83ab 0x6ba10dc7610809 0xe3c08e41af889e 0x87e1bb8b50823b)) (q (w 0x69a126c1f70ee1 0x19143bb41a783d6 0x94e3aa840c849f 0x4f201ac2e30069) (w 0xe0c6c4413d9c32 0x96e70c82a884b3 0x622080c63f0201 0x11ec3de418983de))) (q (q (w 0x76379801c84bb 0x99637a83e31511 0x932008c37f0021 0x15246cb424d872a) (w 0x19e033818884ef 0x720c4c45104b9 0x1904561401d964a 0x21744ff89bb04bb)) (q (w 0xd94094841a84f3 0x203c14e82690a6e 0xc845668c8b18ca 0xf8c6378265166a) (w 0x2e2094c6ed06f6 0x18d4561880f039e 0xdec59a82650252 0xbfc5e740b98642)))) (q (q (q (w 0xdcc5e085830253 0x126c44f89d11b36 0x27044fb88c111e2 0x21743768c8b135a) (w 0x9e404e841f0172 0x3545d1427b86f6 0x208c60a8105055a 0x2b0c24c89c10182)) (q (w 0x18d42f3824910da 0x2dc45b98c6f04f6 0xc841bd86ed0696 0x9f604e841f0172) (w 0xa2648f825d11f9 0x2c2c31a8c1508dd 0xa24190827d04f6 0x97449e427b86f6))) (q (q (w 0x9761bd827b1256 0xdcc0ed806317a9 0x21844d5887084f7 0x9ec44f8d6d1786) (w 0x277c4ff88c105ee 0x2dcc63782291916 0xc841bd86ed16e2 0x244c645427b971a)) (q (w 0x2de46cd427d93fe 0x1fcc0e5842b084a 0x32341f7881d11c6 0x2c3c58583610a76) (w 0xc8448f88c1186e 0x50408241cb8776 0x540058e611c52 0xbdc0e589751916)))))) (q (q (q (q (q (w 0x2174196827b04fa 0x122c20f80b906f6 0x1a3421985ca8017 0x78c06085830a0e) (w 0x23044e8862f05ee 0x2b0c3a787691742 0xdec00586350e46 0x322a005c41f0172)) (q (w 0x24f44738ac30c6a 0x2741bd825d0016 0x1da42e9400b8002 0xe4c47841058dda) (w 0x2b40a587908397 0x16dc28884811a0e 0x2bd42b2822704a6 0x1bb431d8c8f043a))) (q (q (w 0x15b404a87550e26 0x1c4c57a86ed0e62 0x7fc68b40ad8eaa 0x2b458582e105b6) (w 0x8744618565044e 0x1bb431d8c8f0d26 0x25b4056c3930eaa 0x7fe2e989608297)) (q (w 0x1d5437682790296 0x25744b481288297 0x274113c75103d2 0x15ec4b1888504a7) (w 0xdac3aa8713152e 0x1e0c216425d8726 0x1d44113887903c6 0x2ef41f7896305ee)))) (q (q (q (w 0x1cc42bd85970ada 0x1c4c04e86ed012a 0x77c58542278eaa 0x13d408a88cb11de) (w 0x1d4444283bb03d2 0x89c4b18279813a 0xdac1c9825d044f 0x97604e82f70eaa)) (q (w 0x115c43e82c50391 0x19044b0427b87c6 0x1d54376825d0e12 0x25cc3aa814b03fe) (w 0x3244414414b8dda 0xab404a87310646 0x1c4c3768dbf1616 0x31fa0ffc21d0eaa))) (q (q (w 0x5c00684c508aa 0x179c611818f0026 0xc8c6488834801b 0x2c2c15680950e62) (w 0x1d5438986ed11de 0x8941d782ac84bb 0x15b42b78bbd0516 0x1bb404a87310b2e)) (q (w 0x327435087550e26 0x2c2a112c6350bce 0x353c11282791202 0x2b0c1c9836b0eaa) (w 0x18d42f38c9d0d42 0x2542c48234844b 0x174c47e8b0b14d2 0x7fc17b800d044a))))) (q (q (q (q (w 0x1d5464e869f0d42 0x179c6a789730e26 0x1bb40a585eb0c6a 0x25b2006c923013a) (w 0x52e2b287070c76 0x18b405d80330d39 0x25945b6896d0852 0x16ec3aa848b11de)) (q (w 0x1d5424586ed0296 0xe4c42e896c8067 0x94c4b140338066 0x15ec385836b15d2) (w 0x1bb46278a970aca 0x1d54389848b065a 0xdac113414b8066 0x122c37685650e16))) (q (q (w 0x7fe04e82f70eaa 0x18c2d78355050d 0x122c5b688850852 0x7fc03685bb0eaa) (w 0x28320a5c0330296 0x107c4b289630ea2 0x350c13d81ff8d56 0xcc355814b0726)) (q (w 0xce245809d0dda 0x327434f86a104b9 0xcc31a85e71a9e 0x2c491800d12e6) (w 0x194c68e400b8002 0x1fc41f78dce801b 0x38a40a081b28067 0x1a0c43e41419cc2)))) (q (q (q (w 0x5046458617157e 0x25d460b8b050826 0xc841bd832d0eaa 0x2c00089eb0283) (w 0x1c2a005c00b12ce 0x52e1bd87230d96 0x232a0d9c5610e1d 0xeec5928ca103be)) (q (w 0x85c1fb857b0e62 0x23bc04e86ed1682 0x172a0efc7550e26 0x1fcc4168dcf0d5e) (w 0x15ec29c881d14a2 0x2ef435083ef1a62 0x1d440ef859b1afa 0x1d5411c81e90102))) (q (q (w 0x258444289630e26 0x24fc4b988ef12d2 0x1bb41b5839b070a 0x2ec2040c643013a) (w 0x294429d8aa30bde 0x7a409a81df8f42 0xb7c127422586de 0x277c6c685e71aa2)) (q (w 0x1ac086889f044a 0x25cc4e883070ac2 0x33fc4fb89591382 0x2b0c42e87090512) (w 0x27437686430102 0x2041c289668103 0xa3432c8960844b 0x1d544f542278e12))))))) (q (q (q (q (q (q (w 0x2043768227046b 0x26dc11c4225844a 0x8d611a83fe844f 0x10d2040c081044a) (w 0x20604087690b76 0x2a112c6270471 0x196411340818102 0x1ec15642278c4e)) (q (w 0x94e00e86df0e2e 0x16ec3b48bd90efd 0x1bc095425d8dda 0x36ac59a826511ca) (w 0x102411d8d1280df 0x2f3c2fe8d5d0096 0x434037848d0b06 0x27ac1308dab06c2))) (q (q (w 0x8419081e90bd6 0x30b44b989d11b36 0x107c376891f1382 0x89c1c8825d04c6) (w 0x227a010c131013a 0x1bb401089c114fa 0x20404e822704c6 0xb3406740218016)) (q (w 0x1c1c2b285bb08fe 0x25a43aa82390c4e 0x274376893f12e6 0x1be098848b04e2) (w 0x25d46af89f70449 0x2061c2809d0dda 0x33e11c86610689 0x1da43848cd10c4e)))) (q (q (q (w 0x1bc1c280810aca 0x4c4245809d0dda 0x206625823880df 0x8961cd83851109) (w 0x27dc4ff86290471 0x2b0c313808084bb 0x20ac40c883b04ba 0x29e2040c09d08be)) (q (w 0x227c4f58307024a 0x122c48f897313be 0x189c4ea823884cb 0x9943aa8ac31a6a) (w 0x2741128c2d0102 0x1be005802100de 0x2060f2805f0275 0x33a13cc7690ac9))) (q (q (w 0x972067c6270c9e 0x9e212ec09d185a 0x144c512870d029e 0xe44376834d0486) (w 0x53c12e89de829f 0x1bc0a7c2630722 0x2c010848b019e 0x1bb421e400b813a)) (q (w 0x223408288928043 0x33e2a6854b00df 0x35b43b486ed0929 0x2e02067c54b019e) (w 0x82082c89f14ae 0x15242a6854b019e 0xe4c532400b8016 0x223c11286668043))))) (q (q (q (q (w 0x15242a6854b111a 0x2234333888e819f 0xe4433389c484f3 0x32a426a872c84fb) (w 0x13043c2851b0cf6 0xf5465088df0826 0x1c4c3ab82810776 0x153404e896f06de)) (q (w 0x11c3138a030016 0x153404e800b13de 0x2c9403b8b1a850f 0x22f439687310592) (w 0x6c10b8b410af6 0x1d44005896f122e 0x6e389854d013a 0x44408b87ab11f5))) (q (q (w 0x1ada03bc59f0a9a 0x16f44268a8505e6 0x4d441087a50b02 0x167c24b868d00ee) (w 0x9dc1b7854d0b36 0xef41df81e90ea2 0x2e940a381068513 0x1b9c374832715c2)) (q (w 0x129a0a3c0e7122e 0x398c22689db0512 0x19b40a3898d021a 0x7a431380e70e6a) (w 0x11c50187130ea2 0x25bc13089a506de 0xf0445e83bb13de 0xa2e005854d013a)))) (q (q (q (w 0x4542d084a713b5 0x7a41b7854d02de 0x1a04352895e851f 0x61c0b88735003a) (w 0x104c48b81c3038a 0x279a00ec713092e 0x1d4414788df0516 0x2c2a6809d13f6)) (q (w 0x1cd40a3898c830f 0x129c2bd88bd021a 0x189c1b782171682 0x237c38981e9008e) (w 0x27bc4b78261051e 0x51e005854d013a 0xdbc2a680771935 0x41a03bc75103d2))) (q (q (w 0xf441f2898d0dce 0x129c0a388bd021a 0x189c48b80771682 0xdbc0238a0303d2) (w 0x1d4414788df134a 0x2744f7896f04c2 0x130a0a3c00b0a9a 0x1fc62e812d0652)) (q (w 0x1abc24084551cc6 0x349c22686510bce 0x9840a389db0546 0x25bc0f48627122e) (w 0xdbc0238a030036 0xa3c46f89ef0916 0x2c2a6809d0ea2 0xa1c4fd818713ce)))))) (q (q (q (q (q (w 0x2c54501401b8016 0x1b644b789e700ff 0x14ea0a3c00b0036 0x1dc52882890bda) (w 0x43409a84a70f42 0x280c4f38261131a 0x26940a389fb0ea2 0x25bc0f4804706de)) (q (w 0x1b5c2a6809d13de 0x6c37989db0dba 0x2c544fd40778016 0xa3c50189e70ea2) (w 0x6c36c807711be 0x2744e6856712de 0x6e005889b0a9a 0x328203bc00b1405))) (q (q (w 0x20842bd8a690776 0x16446f8099022a 0x2741b780770eb2 0x46c00d85bb0916) (w 0x2c4aa889b0a9a 0x51e371836880b3 0x10ea0c3c00b0351 0x276c0c388df03be)) (q (w 0x6c2dd80590de6 0x46c023895506de 0x27bc44d854d013a 0x39c129401b8016) (w 0x276c62e80d3117a 0x27ec31487510a0e 0x104c31389171186 0x11c4aa8a0313ce)))) (q (q (q (w 0x27bc44d854d013a 0x226c2a6811b139a 0x166005801b137a 0x16602c800b0349) (w 0x34c4e6804f02d9 0x20ac4ed89e702de 0x1e844108a510af6 0x45421d81d11406)) (q (w 0x107c48b805911be 0x46c023862706de 0x26f44f7854d013a 0x255444d896f0036) (w 0x1fc4fd404f8016 0x1bcc4ed862913ce 0x26f44b7804f0db2 0x27408d80470036))) (q (q (w 0x2c4f7889b0a9a 0x280c5ac8a4a8037 0x48c08d83830016 0x13e005896f0036) (w 0x2c4b780830115 0x1dc08d801b154e 0x2bd464f8d1680b3 0x1644f3810104c2)) (q (w 0x11c31389170eae 0x1dc38989ef013a 0x6c553800b12de 0x80456840598236) (w 0x20c3ad88bd080e 0x26f468a86bf04c2 0x27ec314875113ce 0x107c4b78aa700b2))))) (q (q (q (q (w 0x11c313801b12aa 0x1dc4f7809d0236 0x13c46f89cd0b42 0x46a02cc5eb0016) (w 0x276c4b780770556 0x4b203fc00b00b2 0x15ec4f38d8d0d3e 0x1d4468a8bcf117a)) (q (w 0x1644ed807f13f6 0x27342d081d912de 0x189c02788df12aa 0x27bc04e811b008e) (w 0x2cca027c0770016 0x2b742448059808a 0x20c2918aa10f12 0x96203fc0bb0eb2))) (q (q (w 0x230c4c780231a36 0x279c08082610d26 0x25bc313891700fe 0xc4057408b954e) (w 0xae455f82550063 0x279c1308d13052a 0x2be31389170bd6 0x176c6898ded095d)) (q (w 0x23dc6a9823f02da 0x6ec0af8b3302f2 0x20c2ae80af13b6 0x1d643898627122e) (w 0x1212057c96f154e 0x349c03d869f00b2 0x279c4ed85e71b1a 0x27ec05789bd0c52)))) (q (q (q (w 0x245c4b78aa70116 0x11c03b804f0c4e 0x2c4f7811b0036 0x53200dc09d083e) (w 0x2c2c20482ad0e2e 0x1bd42f380651a9e 0x2d9a027c6370642 0x12ea02cc4091816)) (q (w 0x90c711834d10d2 0x385c58d40af8bce 0x1d5c37a89170502 0x5be4b7811b98aa) (w 0x1dc00d800b13f6 0x6d415783c482f3 0x1403288bd0fc2 0x2f3c11989e70b06))) (q (q (w 0xcb448b89a50c56 0x25bc123889b0642 0x276c02789e6800b 0x373c21783a5000a) (w 0x245c4d289ef0356 0x91c44d81e905ee 0xb9c4e687510036 0x5e4005807712de)) (q (w 0x8cc4eb4005813a 0x1cd2032c62b0252 0x165c2548e6b0bfe 0x13bc00e800f0072) (w 0x34e413784b5097e 0x1944ed804f0b32 0x125c1728c390c36 0x1d44002859b0b3e))))))))) (q (q (q (q (q (q (q (q (w 0x27340f48111022e 0xb9c4c6889b0ace 0x26944f782470826 0x1aac38986f5122e) (w 0x5e404e893905ee 0x25bc00d8321021a 0x33da002c0770016 0x9a439a85e905de)) (q (w 0xd245528249058a 0x96c5858d3701f2 0x27d46d78bb506c6 0x45444d8379112e) (w 0x25bc190800511be 0x27420f800b122e 0x1dc389801b0dea 0x1600589bd021a))) (q (q (w 0x1f8c1fa82990789 0x160c2be8bf10fce 0x761d285c70b92 0xfd414c823d0789) (w 0x167425987e70fc6 0x14141d2801d0b3e 0x13d43f888371b9e 0x4d43a887a70f52)) (q (w 0xb9c44d89cd03d2 0x26944f781a3048e 0xbdc03b801b065a 0x2c4b78179013a) (w 0xfc41f9829a803b 0x6ac0498dcf045a 0x22f444b889b09ea 0x9dc5e785830b02)))) (q (q (q (w 0xcb44d289ef0c56 0x1d444b782f70036 0x2740ec85a102f2 0x24e4002801d11be) (w 0x2b84096404f8016 0x128405486370bce 0x1d4403b800b13ce 0x1962d0809d02f2)) (q (w 0x19444b8cdb1179 0x16840ec804f13b6 0x5e400d809d0ea2 0x1400e88df12de) (w 0x7600589bd1272 0x29a440a84911615 0x245c1e9857b13ce 0x2b3c37a809d0016))) (q (q (w 0x6c03b87590e26 0x299c5668e56809f 0xde460b86170692 0x245c2f5804f00cb) (w 0x6c19086f50016 0x2ed2049c0770eb2 0x185c4c783490492 0x13c054c3790142)) (q (w 0x2c48b809313b6 0x1d6400d83210dea 0x74027c9cd00ee 0x16002800b12de) (w 0x2afc585823b16e5 0x279c13083610822 0x1bd448b832106ee 0x6c03b801d92de))))) (q (q (q (q (w 0x2c00e80048127 0x2dca002c0770036 0x22f458589ab17e6 0xde444b8daf176a) (w 0x3e63a886f5122e 0x226c07285410291 0x2c3a8850701f2 0x5e403b801b013a)) (q (w 0x2dca094c10d000a 0xde45da8617197a 0x1d6446f81151136 0x245c09489cd05ce) (w 0x1dc00d86f50016 0x4a6005896f021a 0x21340c486730505 0x117c22e82b317a6))) (q (q (w 0x16745ba8bd50f4a 0x4d40a486190b3e 0x7a4072816b00c6 0x141c3a882f70c5e) (w 0x26ac05089da81cb 0x225c07c88bd131e 0x27bc3a880e51136 0x1dc00d809d134a)) (q (w 0x25bc094800502f2 0x4a44b7804f0016 0x31f2027c00b1272 0x287c5598107079e) (w 0x276c4f382430bce 0x13c02386270c52 0x27bc0bc80050916 0x1bd404e800b122e)))) (q (q (q (w 0x2f3a002c0770036 0x237c0f185830b42 0x225c1238751117a 0x273408d889b13f6) (w 0x24e45bc896f06e6 0x1dc00d809d0016 0x160058093000a 0x18a44ed80af13cd)) (q (w 0x12a200dc48b0c4e 0xada023c163083a 0xf0c33880890fb2 0x13e11882f90456) (w 0x2263cc80bb0525 0x177c6c385a71a59 0x22f42c98b470bca 0x24e3ac83bb0782))) (q (q (w 0x24c19a83ef02c9 0x26404489fb05ee 0x226c00880a3130e 0x25c46f8713137a) (w 0x8c42f589cd0eb2 0xa1402680a68023 0x27ec315804f1662 0x2f4c3a389e70d26)) (q (w 0xcfc19a87db07de 0x21cc4c383c105ea 0x8141078211117a 0x151c4f78011038e) (w 0x237c3898b791136 0x273403b8759012e 0x142a5854d0a92 0x25bc00589390462)))))) (q (q (q (q (q (w 0x13b403040118016 0xa4c2d58caa809b 0x1d644de80a3009a 0x5a40d7404d939a) (w 0x6140c1853d0996 0x8bc3f587ad14a2 0x15ac1f78335084a 0x5b42bd829309c2)) (q (w 0x255400889db0782 0x25c46f8b7913de 0x81445e81c70eb2 0x261c107887305ea) (w 0x152c03b804d0422 0x27342a6889b0a8e 0x2c49c80050a92 0x1bd419080648023))) (q (q (w 0x17ac030c96f009f 0x226c03b8759122e 0x142a489cd0a9a 0x2a2032c0110016) (w 0x25bc37a89170642 0x1d64008806513b6 0x27342a6889b00ee 0x4600580050a92)) (q (w 0xc2032c65700fd 0x2b4415c898f157e 0x19141308d13052a 0x1944f38083122e) (w 0x8444b78aa7122e 0x4403b804d041e 0x15244e6854b137a 0x142a3854d1136)))) (q (q (q (w 0xdec73840058016 0x4601c84aa8017 0xc62a68549111d 0x25ca01cccdf12cd) (w 0x1401880010016 0x2742018c0cd0017 0x72c4b340658a92 0x194018800b0002)) (q (w 0x19642e89ea8063 0x39dc4d580a113bd 0x4c44e089ff1306 0x38470c8897083e) (w 0x1bb404e80651b36 0x1400089d1070e 0x26c2005c00b0062 0x25ca032c5490a96))) (q (q (w 0x280c01880650016 0x159463380388017 0x259a018c7550dea 0x194c0068723015a) (w 0x228a006c7550062 0x3082018c87f01da 0x13f4433841703de 0x18ac5cb81a70ad6)) (q (w 0x20d40f4875105ee 0x322c442896512da 0xa7c15082bf0596 0x7242bd866d053a) (w 0x308c54b8a67012a 0x1bd420f871307c6 0xc464540398eaa 0x3401c80779482))))) (q (q (q (q (w 0x318a006c549013a 0x26bc30385650d36 0xf3c1a087070062 0x2fdc66e864711da) (w 0x1d5437a87130cea 0x232c2cd82368063 0x1fc441981930b8e 0xbdc2b583ef085a)) (q (w 0x23bc4b688350ea2 0x15ec0c78c230dea 0x7a43aa8713152e 0x2e40a0403986e6) (w 0x1fc01c888480ff 0x52c0a04039883e 0x290203fc7550dea 0xa404e80050072))) (q (q (w 0x34018807f0a92 0x2c2a48029000a 0x1bd41e78acc801b 0x13c42e89668063) (w 0x1d5407086f51c32 0x7fc4b640398726 0x274027803904f6 0x1bd470c87550a92)) (q (w 0xe4c4ba856101c2 0x18d430b89668073 0x1c2470c80390a8a 0x14070800d0726) (w 0x1d542a480290dea 0x1fc491400d8016 0x3400585490052 0x239c02789228073)))) (q (q (q (w 0x13c31a8930809f 0x3401c83930e12 0x152401486f50eaa 0x5bc014400d8016) (w 0xb141ee40398a92 0x31440cf8735035a 0x245c37a871301ce 0x1f22027c32107c6)) (q (w 0x10bc08785f5056a 0x1fcc3d48a111b9e 0x15240c98837105a 0x1d203fc37303d2) (w 0x9443448c7b0c1e 0x86406e82c519ee 0x15ec628819f0e6a 0x1c4c02788df00fe))) (q (q (w 0x159c44d89a513de 0xe841f689db0452 0x1bd420f8e6707c6 0xbdc3a8800501c2) (w 0xe44fd8c1d013a 0xa4190800d1272 0x344f3800b0a92 0x117c00c8284809f)) (q (w 0x13c4b7401980c6 0xbdc60e8019137a 0xdcc4ed803913f6 0xe8411489391136) (w 0x27420f8e6707c6 0x2c2a480290dea 0x66006800501c2 0xda43128c9f1b75))))))) (q (q (q (q (q (q (w 0x34c13386a10c6e 0x2afc2f3814d055a 0x1c4c19089e70073 0x25bc1f189170dea) (w 0xf8c1d080190492 0x107c00280e11cce 0x152401486f5013a 0x279a00cc00d0016)) (q (w 0xab455f836104ce 0xde419080310eca 0xa437a800501c2 0x2c4b789170a92) (w 0x39f2018c019001a 0xde419080a10eca 0xc4027c96f122e 0xa437a800d0032))) (q (q (w 0x2c00280e10a92 0x24046458962801b 0x2c014800d139a 0x50431a87228033) (w 0x1a7c64e40318eaa 0x258a03ac5e70c6a 0x273401480190062 0x291a005c00b001a)) (q (w 0x1bb400585470a96 0x330a005c00d139a 0xdec4b9400d8726 0x313c1f186e30696) (w 0x660708e750dda 0x1203fc1f30bc1 0x34000800b0032 0x1da00cc0010016)))) (q (q (q (w 0x1de3898c4f001a 0x2263898c4f1481 0xc404483931995 0x14000801900ee) (w 0x1da415840018016 0x227c6b689670dda 0x22a200cc54d0a96 0x251a018c93f01e6)) (q (w 0x2a03bc8af01e6 0x32200cc0010032 0x1cb403781f10d92 0x2e0438987690b26) (w 0x35b4018406f8dda 0x2c00c806f1c3a 0x42a5854d0a8e 0x344424031800a))) (q (q (w 0x2c3b4803118ce 0x42a685470dda 0x6340778076801b 0x1400c810502b6) (w 0x151c376800b0ed2 0x17ac000854b0a9a 0x17ac0824019801a 0x3400c80210dda)) (q (w 0x42a3854d0a96 0x13450140018016 0x81401485470a96 0x3cc07888bd1136) (w 0x2c2dd800512aa 0xf6c501400d8002 0x4005801987c6 0x182010c00d0dea))))) (q (q (q (q (w 0x84733800d122e 0x450180050002 0x86000800b18ae 0x399c078801912a9) (w 0x400580051136 0x13a005c0210de6 0x84379800501c2 0x280c000800d0016)) (q (w 0x2f6470640018002 0x3607889588017 0x189c37687550015 0x140788001010e) (w 0x189c11284668017 0x27400088950472 0x64005800c8033 0x2e00080cf000a))) (q (q (w 0x400586ed14f9 0x8d41be82fa801b 0xe6c09886ed07be 0x9741324019813a) (w 0x4c400c87551382 0x2b0c4e040198736 0x2a010c09d044e 0x3600680010032)) (q (w 0x21c3138ac312b1 0x4005839b001a 0xc6c3b48a42801b 0x342a385490a96) (w 0x9c400581310736 0x39244b9400b8002 0xe44006c005113e 0x2c04e822704c6)))) (q (q (q (w 0x25d400640198002 0xe4400c848b0aca 0x82006c0010016 0x2c0008391132e) (w 0x53c005400d801a 0x36006848b0002 0x190c00cc9e10471 0x274000800d0c4e)) (q (w 0x343b48ac4801b 0x62010c0010016 0x1da41ef80210c4e 0xe44376809d001a) (w 0x192006c0010016 0x9e413e89611ada 0x15342a4854b19fe 0x2c1c8800d0a8e))) (q (q (w 0x2005c0010dda 0x36078889b154e 0x66005800512aa 0x226c041878912dd) (w 0x4005800501e2 0x2c4aa89bd1406 0x8600589e70032 0x35a41008ad313cd)) (q (w 0x27420f80e100aa 0x22f44f780030c4e 0x3c444d808301e6 0x25bc0058001000a) (w 0x84501800b12aa 0x6600589bd0032 0x2c000837712dd 0x1d5c10f896e8043)))))) (q (q (q (q (q (w 0x6400e8a028053 0x1200cc00b0002 0x462006c00b001a 0x245c08087890286) (w 0x3c444d848b139a 0x22f40068a0313ce 0x64000800501e6 0x76005896f0016)) (q (w 0x744aa80291405 0x448b800501c2 0xc9c01c401d8016 0x1c4c08383d112de) (w 0x255407988bd1406 0x1ec3798917000a 0x18a44ed89e70bce 0x189c00c801d13f6))) (q (q (w 0x2c4f780010006 0xa44ce896e8053 0x744fd862913b6 0xc00280e10032) (w 0x6600589ef0002 0x29401186cd0bc1 0x298c0808261131e 0x1db42c98205122e)) (q (w 0x5d431383c713ce 0x27bc001896f040a 0x6407988bd001a 0x3c444d80e10002) (w 0x60200ec00b000a 0x3534721818f0b56 0x279c50187130eb2 0x744fd862913b6)))) (q (q (q (w 0x8140068175137a 0x3cc07888bd1136 0x245c00280e112aa 0x2c4f780010006) (w 0x76010800d8032 0x140708abb12dd 0x8600e800d0016 0xc045800b1405)) (q (w 0x399c00c89ef0002 0x8e002800b0042 0x4bc120898f12dd 0x26f408e815f0053) (w 0x399c01189fb0036 0x3437a801d0042 0x1407080030032 0xe00589ef0002))) (q (q (w 0xc2a68aa71135 0xa2006c0010016 0x22f40798955150e 0x5d40af820503f2) (w 0x226c4e689bd001a 0xc2a685490a96 0x1407080010016 0xe37383628003)) (q (w 0xcea002c2051aa5 0x4d2005c111174e 0xdcc441400d9426 0x172200ccd8b007a) (w 0x282409a401b972a 0x762d081150b92 0x31d2010c0d71469 0x97a011c0630a0e))))) (q (q (q (q (w 0x9841c281d51b7a 0x29ac0228a588053 0x98423940318c86 0x142c24987a48073) (w 0xce201ec08100be 0xe5c1ef404d9c22 0x15608b8138809f 0xa6321802917b1)) (q (w 0x17e0158025017d 0x3841428af1067d 0x1860b0815d0096 0x180a037c639020d) (w 0x1de29584d1099a 0x20613083771a3d 0xa12044cd8f1399 0xbdc5d78de70be2))) (q (q (w 0x21344018bd30a0e 0x75454d87088117 0x24e1308643070a 0x1b741b3873d0e11) (w 0xe0466640978c1a 0x18b422f8ab48133 0x1d64698409d8462 0x28e3788c668143)) (q (w 0x4d2052c3811085 0x328a053c55501e2 0x1dcc4fe40a98702 0x73c24240ad939e) (w 0x2be30f86210d2a 0x10e205cc2e110ad 0x1a9a05dc6050586 0x18d430440bf8e86)))) (q (q (q (w 0x1f541d48bac8193 0x112c22382bb055a 0x2f22066c4010946 0x1dd454940cf8abe) (w 0x9b206bc3870406 0xb841378ccf000a 0x116436e836306ca 0xe1c2af87730e22)) (q (w 0x960128a6c800b 0x6ca049c093060d 0x191c69440e58ca6 0x3be000891a81cf) (w 0x3e61cc877501c9 0x4060f482f717a9 0x11c426c84cd018d 0x187417286a6818f))) (q (q (w 0x440641058c42 0x43e3278b06820f 0x280208bc55f08b1 0x3c44aa41198002) (w 0x10c5f6411b9136 0x4761908375076a 0x38c28482310015 0x38e3ba80e68017)) (q (w 0x1e1a073c30107b1 0xfe2094c59f09fe 0x2b64188844b0582 0x1a4255412d83f6) (w 0x5cc0d040698906 0x179c064412f8332 0x19fc40b40c98dde 0x7c6e08ade8273)))))))) (q (q (q (q (w 0x1cec08287790d4e 0x6a00fc4f70e06 0x255a0a0c2f703d2 0x2e643a341438002) (w 0x53e0868b748297 0x8720afc5071a01 0x1ca0b1ccdf0db2 0x135c01240738622)) (q (w 0x9612286050c12 0x79c1d8850d18e5 0x5a65fd8ce082cb 0x5ae67086d90e19) (w 0x2d220b6c6ef0619 0x1c3a073c99f01ce 0x36a0b7c55b0c82 0xba458040db81ba))) (q (q (w 0x37638987491a62 0x1ea0b9c2e90d4d 0x11c203dc5e70c72 0x24ea015c02b09b2) (w 0x131c0ca41758efa 0x28020bcc53b0a72 0x92430282c90d52 0x60631b86f70bce)) (q (w 0x2afc0c1c1730c3d 0xc840a6834b06ae 0xd2c1ac878c830b 0x60445c41878642) (w 0x60637b85e70492 0x99c23782e906d1 0x12143f281848313 0xda427983a7002e)))) (w 0x1bdc19085e70c42 0x1b841508015001e 0x61629780d901aa 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,1022421581367271574),(2,616566985831266842747486806166),(5,415978381823698712048034848787),(6,232759326336479403015212810260),(8,70125372288515545213755527),(9,119860593524871),(11,119860593524883),(12,810740302104502329),(13,21269940117222110898404196888737087520),(14,2596388616234354940831387365875732),(15,192333252874106979314574520209396045223093602807521377),(16,77078356151939224357576866),(17,174243349176587446110611756275080901107732),(18,5111771407403501709985381642215557),(19,1134993974026051617),(20,9187577554022310420630),(21,13423386765),(24,75264155684696199169122455),(25,1059734404558975481628129099801),(26,8523413685532506710159),(28,70126220951334025176621190),(30,18777455028960228871762195688397635601),(35,37887480827245477927309364557297950856),(38,1000348642941700096957031497748),(39,9445854496202427998377),(42,84628054252205136379322375),(44,4503148070054836992469201363058833),(47,7674732831760427630725),(48,2408730955851024605776088851593680351941435428),(50,15034024025),(51,5213210680429446580833147017109639),(52,70126220870269782511984775),(53,1157518020081156184),(54,15099961385),(55,631419243951253386574278500514),(57,70124818809616195195641989),(58,1148554809681158351),(59,4949502224636011730346007116497096),(61,1139537714687090857),(63,77379554490089513994674333),(64,1040435979809628329),(66,8892344073304956797065),(67,11342250036),(68,136354475868249),(69,4739082598037075999223557492955372896613900296),(70,136904701436071),(71,77380661380303427791585442),(72,174239194852250978775482327017631776972820),(73,9187518980837935956118),(74,1148557009912176828),(75,5172631013196960839656943551561878),(76,9408961008054002262199),(77,4722803376017522294813),(78,3726638659792269549588),(79,3449113),(80,5172640922157921110978816971751586),(81,1153058408301519029),(82,9187347844052699832470),(83,84628386293605060221018134),(84,9187564043775398912183),(86,1157563659410341984),(87,4888635188482085900506085136416934),(88,1153058409308528856),(89,131401304367238),(91,8560113501852780404871),(92,9445602261634188107936),(93,604186074354943536044874989709),(95,8855513638300898812078),(96,1121527164602982497),(97,1878056575856877588),(99,60453559790618005377974404),(100,1121523316177797284),(101,86441664369572614550757395),(102,5192928278383315430080793556566176),(103,9187564043226247004313),(105,9408884439714383716527),(107,75264524470949538398707865),(109,5152356034860137863908946259189915),(110,77380661434358720095813794),(111,1099002567986733211),(113,1121528813735911608),(114,9445854494551147217049),(115,633883637574137173534135525521),(117,1842008533156159492),(119,163),(124,1121528811856863385),(128,153824911779821018040030118843565664796680),(130,76775645027646455489872070),(131,9798992004),(135,5111783788013115531307940503388329),(137,8560113505701406646407),(139,9445854496202025263257),(140,248),(141,136351522684949),(142,1148524020133961863),(144,1134994527540666500),(147,77380439947316950446899353),(148,316941969755165786611978076182),(150,633883637574074124788754014353),(151,5111711971772587458231506138464396),(153,52661820984103323501501784844141768502233360285286207299447308292),(156,77380144830927622167199917),(158,628947291516348159281778049172),(159,38689795628707095010058257),(160,174243349440283532479727180912535361888281),(161,1474612),(163,1130507972356915350),(164,18777313052093003310069228058712416276),(165,42540468498608801422045945225526116496),(166,75566866754940275688693943),(167,25091288008940694998933580067394232328),(168,11363487112520941248532),(169,9187577554573274316953),(173,1153058409174278345),(175,7464243680950084929600145395818537),(177,9445881520549642690776),(178,21269940085032647230222717213596631057),(179,262472608211071987804453117958),(180,633902378322665666335762530401),(181,75264413966151873512013921),(182,1153058409308528824),(183,9445854489055199830200),(185,1144046262788145343),(186,1135044007710490648),(187,9187383865151929393302),(188,841829453106500179803148173316),(189,8560320698774204096645),(191,9187383865151929393300),(192,623991906020796494027234320516),(193,628946084066479763373031940262),(194,39715392465099925828926489065032040595),(195,4949427934933773288620487964000403),(196,70126220964835477874401430),(197,1085494518957596873),(202,30225949719762040749342724),(203,77380144655275140729553056),(205,12101532540046328537156),(206,17281748958198159534392938140816015377),(215,262473514794756239832910438404),(216,76473561146694288360972489),(219,68009751991577410062631048),(220,138554573168781),(222,9445881521098324369567),(231,896317493198864519),(239,695754040107787248955564433428),(248,77380439947315850935247001),(254,68010268423848631332905102),(261,851279296895164548),(266,77380661164101506740494489),(269,77078208559972784115474601),(270,1148554810352263394),(273,2854842513474000280329566051078106731949514925),(284,761166618121928769),(294,77378373745318368619258009),(295,571996610465446166234165280937),(309,42540245369819033059736523455644205224),(311,1035923583082487942),(313,3547423),(314,138555176788153),(315,576514084724539412),(319,1144046262788087982),(326,77380440032886441200918680),(342,102266259734690),(364,348489191426448074502500003894478792548502),(376,1148550411634647238),(385,5111702065834015653545581921583238),(410,1318510146938183532983522861252628),(452,1153058407294771353),(453,4722803380415568797725),(474,1148524020133961878),(475,138553767559237),(484,77078319285482568494620767),(486,851279847053607069),(495,9445854496202427924649),(496,9298280543613422600361),(500,9408960974516347199641),(524,1842008532686258180),(536,844309262526116190601418629137),(541,84628054292745779295756308),(566,15385039451826013151252),(568,112163609419908),(578,113263121064070),(580,126457663250566),(587,9408965508355497320607),(589,9187577554025129255096),(598,262470492037476332790977060868),(601,15053020595190753755202),(603,65289410679057909577621637),(627,10367525063777015111700),(628,9445854496202428063897),(634,21269432945554116374103402128552935444),(636,229261395558420),(642,106390195001530327132381216),(647,316943179013094359008904085577),(664,14631461010),(671,604186074354943536044875063464),(697,138555176722496),(766,27808540622222377347088392),(780,18777130473263230519975806581998821396),(781,131404995559591),(805,5192866369290580309388714533339304),(818,1135006621966532638),(825,32946918338680239438708780),(837,1135039063399170220),(840,201218077605934),(854,1134988476669132824),(856,1135016517638963332),(864,9187528013329649574040),(867,1148557009174143166),(896,762601591975068479025706147860),(911,136905639665701),(913,1153058409375260853),(946,9002839869819446468756),(965,1823994134176776196),(967,1135007722082852996),(970,125733008043305150622335008),(971,732891938021772498227228360729),(974,14942340130748496445506),(979,3514649),(980,3547417),(986,1121496924677243028),(993,9445881521098324426911),(995,3547433),(997,7969822190145161552008),(1000,3252585),(1002,1148555905367113890),(1007,3547445),(1010,73753367372096930460573897),(1020,1153060059783930025),(1028,604184865318429931882050519172),(1029,1121499673590669445),(1030,138548264091780),(1032,138548934877277),(1037,1135044010865860789),(1040,27808540730312616896020500),(1041,1121522214787014809),(1045,1531279404549349396),(1053,3481957),(1062,3481969),(1078,1121523316177961144),(1092,1148557008569901229),(1146,11363649243757330898964),(1172,15385039454025237831721),(1186,1134992872366907445),(1205,1022421581300023446),(1225,6004209810874544182295957709594641),(1252,9408708772937214402710),(1265,138551418339380),(1283,67102172214685994126139542),(1285,855785096552554646),(1287,77380439974326451905659049),(1294,544759509646406076895413289100),(1296,16913072217),(1301,2007221),(1303,141303955062848),(1307,633883637795502616463772221585),(1309,141304358969408),(1316,2105408),(1317,9408668240539762811030),(1319,9408668240540568117398),(1320,3416405),(1322,29319919527915765629190164),(1324,8560329705973257527465),(1339,732891938021731965830582009881),(1341,16712114228),(1342,1121530461124108441),(1345,141304157642977),(1348,9002857885867424587923),(1351,106390194929467784755159071),(1353,633898145016018457555637633181),(1354,77075810226508334890238102),(1361,3416373),(1365,12580949705037439074324),(1367,3246933232537424920596),(1369,73753035317191153793925269),(1371,9408965514402811355295),(1372,8781695141206178586793),(1375,1148522920622260386),(1376,3514709),(1389,34155880939183128199897126),(1399,2793769),(1403,628941247145531512119742349454),(1406,21269757543346214365297005674463756296),(1411,623995533130310267332200071364),(1416,15053020599040051101762),(1420,1144046262788145329),(1422,38689205310397982842585120),(1432,732894659137843769623208861734),(1433,77075810226505036154028182),(1435,1531277205525930013),(1436,13134536684180303421481),(1441,9445818464106941382829),(1445,1067452079008948356),(1446,3514697),(1447,2695465),(1449,633883637758609121719283343517),(1450,1531279404817907785),(1454,9187541525778134745284),(1463,7047444454062500708488),(1465,9002857885867559002276),(1468,15100870713),(1472,9408961008055076266200),(1479,76473007717346079250292900),(1487,604183654732200676539210301572),(1488,17249017968),(1493,9445881516149314142367),(1497,21269940112270350741253668589684523040),(1503,841872979749375778082781855764),(1509,9187577559523090243768),(1511,38689205319407381657157652),(1513,3481897),(1514,17281748935912820717339926705188536328),(1515,138553968631975),(1517,1044962122512515238),(1518,1121523316177813670),(1520,89466672332408328712167460),(1521,86871620378757),(1522,869296994543485073),(1525,633898145016036472505312231584),(1526,9408708773487305965734),(1527,8523251547150365376687),(1528,123314603042287727034376258),(1530,1135039057156775977),(1538,812120101089506725772176728081),(1540,77378373727311667765043360),(1542,792320314938127971692275114016),(1545,8449437547608159715461),(1546,1076461478293684399),(1548,828762948898250902),(1565,84628054252205136379322373),(1566,106115557138460),(1596,21269940062743378814000690716452487185),(1600,8560262142083443769477),(1601,1135039056150536257),(1602,1135039060378656865),(1603,1080995317645164735),(1606,8523224525002509770911),(1607,9408961008055680303320),(1609,9187564044325691793560),(1612,9445854496203099005097),(1614,1121527164670107874),(1623,1121526065091354820),(1627,9408961008054606430392),(1637,9408960999808268959897),(1649,9445854496203099398328),(1655,77379554490089514531528857),(1659,9408979022453182972082),(1662,138555177115817),(1663,9187577554024525136041),(1673,70126220762173494038659208),(1677,1148522920622301349),(1682,9445854480807251861673),(1683,1040457421293019305),(1689,138541955006488),(1693,77380513590157164810723488),(1698,1603338648727134244),(1703,9335097462319832539309),(1706,633883637574105654933947916441),(1708,9408961008055076266168),(1711,9187577554574280941737),(1722,1148554810352263352),(1723,631419243840446821342454792354),(1738,1134991228871524484),(1750,8744747577974843482260),(1754,14610298741271156064322),(1760,113263121064073),(1761,9445881521098123124919),(1762,732891939054749636707565772808),(1763,99135754527523827859398663),(1765,9187491977934352736390),(1768,55616823417928518548480145),(1778,7010591510957722427527),(1783,1135039051855175721),(1784,138553096519884),(1785,1135030815786934473),(1787,138550545940501),(1792,77380661294714143680749721),(1799,138548666081301),(1800,14905446628856040955950),(1804,1098979476296196244),(1806,98966516727829),(1809,1040457421158785193),(1824,1135033013467799721),(1833,8523251547150365376681),(1853,9187491959239097901188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc841d383570695 0x1a2c0c58016831b 0x181426b84710317 0x282c1e783410c12) (w 0x2437b85e7029a 0x14bc06c86e10542 0x6340c2861e831f 0x1bdc2f380d5031e)) (q (w 0x5c3f28484830b 0x188430f84f304fe 0x1bac3ea871d001e 0x1bdc2f38321030a) (w 0x63615082a5002a 0x182430284d70315 0x34450583431566 0x1c741d9818d030e))) (q (q (w 0x1bac06f8717075a 0xc842f382a1030a 0x353c0c040df8dee 0x242f38267055a) (w 0x5ca0c0c0df002a 0xd0c3a086050cf2 0xda41b286eb055a 0xc8406880d50312)) (q (w 0x13cc06f80150dee 0x179c0c0861f0c42 0x1814164834e81ab 0x5a0b9c6f70492) (w 0x1bac50081b10e2a 0x6241bd80d9090a 0x3540b982ad182a 0x604310861f09e6)))) (q (q (q (w 0x179c007801501be 0x304a00ac6f70642 0x1bdc125817b1566 0x3561bd8118802f) (w 0x179c1348621039e 0x400a880d0642 0x5406a8016802b 0x6da00ac3210bce)) (q (w 0x16a40fe40178a42 0x2a5409e40d582e2 0x41a06cc3210eca 0x280206fc0fb0206) (w 0x5600080150c6a 0x3ee39785d70e69 0x1cbc26a820b171d 0x1bcc3a1873d01ba))) (q (q (w 0x33da06ec6810e26 0x40e37985e70a62 0x28207dc0fb0ac5 0x82c305856309aa) (w 0x37430f863501f6 0x179c2088abf00f6 0x1a0438986f3002a 0x184c363856280f7)) (q (w 0x1bcc2f386050c6a 0x25407d40a18d02 0xb0403740958e26 0x1ec05080950416) (w 0x9a400a85e70906 0x3ea037c6810de6 0x1cec0e0407b8e26 0x1354063872d016a))))) (q (q (q (q (w 0xf9415d860b02fa 0x55c024807b0416 0x22241b383a302aa 0x35dc31b86a101ba) (w 0x18846938bdd0c4a 0x179c081832700de 0x1c4c3798269002a 0x15a2024c0130d02)) (q (w 0x4943108bdd0c6e 0x9a42f38049008a 0x1bac3a083688093 0x9a45ee8a0080df) (w 0x26fc0af89ce80f7 0x1ea04ac9fd1276 0x1ee08380ef0092 0x10041b383810ad1))) (q (q (w 0x2d624185688143 0x251c441803d10c9 0x3874557894112a6 0x24ec31789fc807b) (w 0x8a45bc803d137e 0x14fc05e8a1d08b6 0x173430186050176 0xab43a486850ba2)) (q (w 0x1b8c19383530f86 0x4240b680d300de 0x283c31a8c9d0a62 0x28405a86ef0ebe) (w 0x4c13480150bce 0x11dc07780490a8e 0x104022803b0906 0x32ba01ec10700f6)))) (q (q (q (w 0x1592037c0c91696 0x41c03d8483007a 0x18d404b81ce807b 0x25e0228269070e) (w 0x25c07780491401 0xf6083807b007a 0x12608380970231 0xe8a03dc86d0231)) (q (w 0x1be00a807b00de 0x1944ab8e0f155d 0x2e043aa86050452 0xe8c37780b10c6a) (w 0x116c00a85e706d6 0x4c037807b09ae 0x1240838483007a 0x84c2db8dc2807b))) (q (q (w 0x312032c1fb0882 0x2f9403280bd09a6 0x1d1c21f82ec80cb 0xe04500406f8d42) (w 0x1b74077802106ce 0x114134840106d2 0x79c0114021820e 0x226c4e6808910e6)) (q (w 0x24e44de89fb0236 0x1d1c2cd85cf0e9e 0x135430186130e9a 0xab434280210bce) (w 0xdac1c0806500de 0xda41b386dd064e 0x5401e8401028e 0x120c009826901de)))))) (q (q (q (q (q (w 0x41c02080450076 0x24c08c40138092 0x41c07780450026 0x863af80a28027) (w 0x58a011c2e9017d 0xdb4380403b8eba 0x126110812c807b 0x4a202cc1ef00b1)) (q (w 0x386406c406588f2 0x1ee2ac814880df 0x72044c2f50339 0xdcc048401d83a6) (w 0x25e3a881408123 0x4ba045c62d0115 0x1fa050c1b91b5a 0x23a03fc58b0b52))) (q (q (w 0x1c009408f957e 0x179c6938039001e 0x2022007c4b9096a 0x179c37b8e230486) (w 0xe62c58cee8027 0x161c380cf0009 0x2b6a05ac3811525 0x18244ee8a49128a)) (q (w 0x56407e802f005a 0x1a4c059807113fa 0x9bc24b880d0c2a 0xfc37186dd0652) (w 0x293c5038e0104ae 0x104c0e180031496 0xfe49d8123140a 0x7d445f813f10e9)))) (q (q (q (w 0xfc4e781c703da 0x28141c3875f1742 0x280201fca010e9e 0x281401f8e01070e) (w 0x29ec1c9870a807f 0x3b445f40718286 0x29605288e08167 0x394c3af87730305)) (q (w 0x156c692838504c2 0x2f62a5882a8177 0x296401884810175 0x33f436e86d912e2) (w 0x25c2018c93b13d2 0x246c01889e90126 0xe144b840319276 0xa601489708177))) (q (q (w 0xc449d83df13d1 0xc649d80bb1506 0x21d205dc62d1b89 0x71c0f285e10a42) (w 0x3161c38970817f 0x5bc03c8489008d 0x49473d80bd137e 0xf43ee89711582)) (q (w 0x31466589dd0062 0x17942c888bf01e6 0x1c42d585a71be2 0x9bc5f640478abe) (w 0x1e609280cd1812 0x246c023898912e2 0x1b74387803104e2 0x11e062855f196e))))) (q (q (q (q (w 0xfbc5e98be106c1 0xf419a87db12e2 0x262407982f5128a 0x83c10888bf10ea) (w 0xf603681c7040a 0x21d46028b4f1325 0x26fc51083b717ea 0x13f46f9851f0a42)) (q (w 0x2774313803d008e 0x332c38786dd0e3e 0x169c6f880c5196e 0x1c4018806d0b56) (w 0x3cc04e40478abe 0xe44df8a21117e 0x133c6438df10c82 0x49c2ef84ef0d8a))) (q (q (w 0x2774018870f00e2 0x1b5c3a487451996 0x189c01e855f196e 0x1c3c36e871f13ba) (w 0x1c40188cb71996 0x11c06280398abe 0x2774313803c808f 0x332c38786dd0e3e)) (q (w 0xc44b88387022e 0x27f201ec55f00e2 0x1844b882f7000a 0xcb4018806d128a) (w 0x27244b840058abe 0x1b7403880051312 0x189c0188cb70e3e 0x11c2af803d0e1e)))) (q (q (q (w 0x2f457780ba800b 0x21429089bf17ea 0x142c881f1094a 0x12c2d585a71be2) (w 0x58401c89dd01c2 0x9c4665870f02ba 0x157c038803100da 0x2814062803d008e)) (q (w 0xe3438540059506 0x27a201cc14314f6 0xf34037812b191a 0x22fc0048007187a) (w 0x3840768b9f0696 0xdec53d889d1236 0x1e5a003c1430642 0x19945e582571bde))) (q (q (w 0x43408a89e906ca 0x20743d487c7026e 0x27743168007017a 0x26fc031806d04e2) (w 0x151c002889d0062 0x50c190837b14f6 0x544f4400992e2 0x264b881430012)) (q (w 0x1c646f88591017d 0x74447085af037a 0x1d7c4b88005113a 0x8a45288bbe807b) (w 0x11e09d8bd50f42 0x11c0ed803d117d 0x27f44c4862f05ee 0x356410e80750702))))))) (q (q (q (q (q (q (w 0xc4031897100da 0x18d43778005113a 0x5c6f8403d8bce 0x11430f80d51632) (w 0x372c6e082690082 0x179c31a8971020a 0x2407889e9007a 0x26fc2a38005113a)) (q (w 0x37c433b826a802f 0x5c3b9852900fe 0x1bbc196803104e2 0x244f485e70c6a) (w 0x187c1ac8058802f 0x1dcc5e586951686 0x11c201ec5170b5a 0x2ac01e8b0700be))) (q (q (w 0x238400b84b50a2e 0x76c0e88875117e 0x1444e891b03ca 0x179c31a86ef12e2) (w 0x1c2200bc1c713d2 0x25c44c48a2f0702 0x324114833a807b 0x2a8c528853b08b6)) (q (w 0xf400b813b0f42 0x16ec37789e90c6a 0xc44df806300da 0x1444e80f10a8e) (w 0x2744ee40178012 0x151c00480f1002e 0x26fc002889d0062 0x155c078809c8013)))) (q (q (q (w 0x29dc06187be802f 0x2dba01ec5570c5a 0x37c60c8bef006e 0x22fc1048191079a) (w 0xeec63c809110ea 0xf41148b730f6a 0xdec53d85571236 0x227400b81430642)) (q (w 0xbdc4b8806d000a 0x1c3432e80070062 0x1d3c51780ad0ee6 0x50c53d80a306f6) (w 0x25c413885bb002e 0x1444e8031137e 0x2ea003c9dd0012 0xdec03740378f8e))) (q (q (w 0x27a201ec0e11bee 0x1d7c0de40418c6a 0x2c44f44059940a 0x240038a050ebe) (w 0x1c1c36b8058800f 0x156c4b889fd0ca6 0x262dd80ad000e 0x139c02cc54d0875)) (q (w 0x37dc4ee800911c2 0x28c0ad898912ae 0x27f405686530152 0x2274018806d0b76) (w 0x1c2ad8971000a 0xa1423687be8013 0x2abc22d84b10096 0xbdc31582310a9a))))) (q (q (q (q (w 0x17e32089e88097 0x22443a85250096 0x242a682310c56 0x1b4002889d0ab6) (w 0x292004c0070062 0x27a2018c10d022a 0x2624517838102de 0x1c4b885bb0012)) (q (w 0x19345c08a048013 0x277437780070ab6 0x8450240098012 0x156c4b880090286) (w 0xdec24d4009800e 0x25c40028df71456 0x164f48009000e 0x2812003c7751931))) (q (q (w 0x93c05740098436 0x189c004402184c2 0x1b7401089e88013 0x1c05483130db2) (w 0x1e1c286270012 0x278a002c0051401 0xae45994009821a 0x20346ca80b70226)) (q (w 0x4440ca40219236 0x14ec05380551876 0x1fac3f68a51013e 0x29443ca404b8a92) (w 0x444075817917e2 0x152405380551876 0x1a14583406184ee 0x294429d845b195e)))) (q (q (q (w 0x53415680610f42 0x16040258c0d0776 0x1bbc2f58549179e 0x1ada025c1e90bce) (w 0x14e428286730b7a 0x2944426883702a2 0x1e843d287a91546 0x20b4282406185ee)) (q (w 0x3ac0bc84b314a2 0x29c02a8c3b0222 0x9dc025859f00c2 0x37dc00c889d03d2) (w 0x54209882312ae 0x2adc4c48c8512e2 0x152448d89a913e6 0x1a8434685eb1276))) (q (q (w 0x2804060869313fa 0x664df8005139e 0x37c43428469195d 0x1d448d87d50e32) (w 0xe746fb804a80ab 0x246c4d489f312ae 0x22744fe893b1402 0x273c641841f06d6)) (q (w 0x1c8c4b84061800a 0x1a4c011859b00c2 0x1bbc39d870909d2 0x1a844df80550032) (w 0x1d400289cf0182 0x1cec38485731402 0x26fc02a86ef0032 0x144e780c10d42)))))) (q (q (q (q (q (w 0x9d438440199402 0x8e50089891492 0x29c02587a70065 0x25c400a89571bee) (w 0x8c64182f706e6 0x27cc44e811503a6 0x27f4377891b1352 0x1a844df80550d26)) (q (w 0x273c2d08a010182 0x208c4b84023800a 0x26fc00c88e10046 0x30434989fd0c5e) (w 0x189c49d8005139e 0x88c55f40199402 0x1a4c0b489710d26 0x2e844df8d750076))) (q (q (w 0x2774315862d13fa 0x144e7891b0032 0x27a4313893b1402 0x11457b4019940a) (w 0x13cc01a82e9090a 0x59c415402384fe 0x141c287403396aa 0xee3208152806b)) (q (w 0xc841da814500f1 0x1161c087230146 0x21d42c18431166d 0x7dc10688bf11c2) (w 0x273c2a481c70406 0x34ec18c404b800a 0x112c22382bb0296 0x1c7c19e40558802)))) (q (q (q (w 0x207403c87df0e12 0xc9c59b80f31392 0x1540738be5117e 0x12c22584470776) (w 0x152448d804512ae 0xe0449d8005139e 0x25c420089fd1402 0x12e1b88820808b)) (q (w 0x255c2c181dd0062 0x28dc45f8e1d064e 0x112c02a80e717ca 0x144e785491236) (w 0x100450083811276 0x156022889d12e2 0x4ac32680d1173d 0xc8408e8be30aca))) (q (q (w 0x29ec4f180390e46 0x160c076804b0286 0x81c47088bf022a 0x144e7854903f6) (w 0x25c450083811276 0x17f2025c1c7113a 0x192c61e858301da 0x1c8c19085650c82)) (q (w 0x15240a180390012 0x28041c08005139e 0x2772004c89d12e2 0x8c404c87090d82) (w 0xdc40788bd50e3e 0x21d45fa805d0012 0x227402a81c70096 0x152451d8401008a))))) (q (q (q (q (w 0x6449d8005139e 0x25c450089890702 0x2ce453d4009940a 0x27a440c8ce31076) (w 0xedc45f858316aa 0x246c07c80d7137e 0x24ec00289cf0a92 0x2407189dd0eea)) (q (w 0x262450089710702 0xdc41188aaa808b 0x255c1dd85830a72 0x65c5f588bf1c3a) (w 0x27743ba891b016a 0x12e44e838101c6 0x1b7401884e70269 0x5c4df86530e12))) (q (q (w 0x27743ba837101e2 0x71c44e838101c6 0x262400480450096 0x1524500893b12e2) (w 0x1c8a018c005139e 0xc40a180391926 0x26240048775008a 0x265008971000a)) (q (w 0xdec53d8ce313d1 0x2e8450089710286 0x2772018c6ab1402 0x27a455182f111ea) (w 0x4d423b87a1140a 0x144e78549001a 0x1d7434981688073 0x146c5a182d8808b)))) (q (q (q (w 0x16c4371871b1be2 0x2eac48d874b0e8e 0x16c43a4404b8826 0x4413740558e32) (w 0xc3c09c40118c36 0x441b48327055a 0x2abc044845b10ea 0x24ec1b6891b0462)) (q (w 0x444b5405d8a36 0x277433b846916ba 0x1546f8851b00ba 0x2eac022804b0d36) (w 0x46329875d0826 0x43408a88e1140a 0x22746fb81e90072 0x6400289cf0a92))) (q (q (w 0xc41b6832d12e2 0xe6500893b0012 0xe41c38ba101c9 0xe650086ab12e2) (w 0x2084235857b09bd 0x19fc086878f057a 0x7a4008851b0272 0x22746fb8bab1be2)) (q (w 0xfc209808f00aa 0x16844708a051742 0x246c32980390b36 0x6400289cf0a92) (w 0xcb43558a0112e2 0x24ec004803106da 0xe66ba89e88023 0x25c41c38045940a)))))))) (q (q (q (q (q (q (q (w 0x323c502404b9402 0x159400b89dd0dde 0x2804002804b113a 0x444df893b0062) (w 0x4431d89e88023 0xdc40340119402 0x351200bcdc700a6 0xc611888191076)) (q (w 0x2cc470882d30129 0x2d343e3892910a2 0xcc0cd88070ffe 0x3a400b878b0062) (w 0x122c22f8aaf01ea 0x642a489a913e6 0x144e7841f190a 0xdb400889fd05ee))) (q (q (w 0x24ec4ee82310012 0x5c02f89be802f 0xfc47040179402 0x144e7859b0b42) (w 0x10400b403392e2 0x20445e740179402 0x1bc44e80e101fe 0x32142a4810d022a)) (q (w 0xdec53d841f0022 0x168450089710286 0x144e7800903b2 0x32c1f98690806f) (w 0x1e7420c882b108e 0x14c02d827314a2 0x20b42be85811622 0x2bf400d8065106e)))) (q (q (q (w 0x76401b8a8f006a 0x15244d489f30b42 0xbdc20f8c850032 0x544ee80091276) (w 0x141c0a1897113d2 0x444fe8005139e 0x7a4031814e806b 0x23846998a4f06e6)) (q (w 0x26fc1db8507006a 0xc844f480150c82 0x281400b814306f6 0x280400289cf0a92) (w 0x244b880191276 0x277200bc01113fa 0x95c04589e917b6 0x1ec30c87a508ee))) (q (q (w 0x107c64285490276 0x5c00889fd05ee 0x273c00481e906e6 0xde49d8063000a) (w 0x37dc515837b0e19 0x1444e8565006e 0x122c00b8a0112e2 0x1ab422f8034806f)) (q (w 0xdc098832d1a66 0xbdc2a481328083 0x9a025c36d0a0e 0x1a3439d801b007e) (w 0x9e4ee816d0182 0x15244d489f30096 0xbdc20f8c850032 0x141c50280091276))))) (q (q (q (q (w 0x444fe8005139e 0xcc5008971070e 0x255c07480f5006e 0xfe4f480e10082) (w 0xcc01380310179 0x107c64280190a92 0x2814004893b05ee 0x27f400289cf0a0e)) (q (w 0x25c401b83870022 0x9e4f4803f1402 0x34cc00a83b70069 0x4c44f480270286) (w 0x9e4b8848b006e 0x22fc4058a891019 0x13f42c183bb00d2 0xbdc00e8bcf09ea))) (q (q (w 0x4540b2887503d2 0x158444e893b06e6 0x50c1bd8a7b0e1a 0x26fc500801712e2) (w 0x32142d08549004e 0x144e78009083e 0x2e7a00ec01113fa 0xdec070803d17c6)) (q (w 0x13e43d040318642 0x68c0188059003a 0x107c00289cf0a92 0x1c342b0889d06e6) (w 0x26fc00b837b14f6 0x54004893b004e 0x56500814312e2 0xeec1e680b309e9)))) (q (q (q (w 0x293c086878f1016 0x246c00a88e1191a 0xbdc20f8c850a92 0xc84502801113fa) (w 0x22740f4893b06e6 0xdec53d870d0ac2 0x280400b89710286 0x273c0048027137e)) (q (w 0x12b200ac9e9000a 0x1e2c026401d8a0a 0x20dc00687df0222 0x25c2e484e50d1e) (w 0x26a44f9859f0a02 0x32144fe80190a92 0x7a41b6841f0022 0x3c400289cf0012))) (q (q (w 0x24ec02b8051002a 0x12cc00584188063 0x13245d9400b835e 0x9dc2a4800b0b02) (w 0x74053400b81e2 0x207452887a9105a 0x15c018800b0a76 0x15244d489f300a2)) (q (w 0x9c4fe82f70032 0x3c413b893b06da 0x7a420f8011190a 0x5400289cf0012) (w 0x27742f380468017 0x2c080871f0462 0x273c2a481e901e2 0xbdc00c8a01000a)))))) (q (q (q (q (q (w 0xdb400b801113fa 0x27a449d8009002a 0x320427e801a8017 0x47c6ca808d03b2) (w 0xfa41b1836111c2 0x5ac36e868d0e7a 0x158401d80330e1e 0x27a4005889d070e)) (q (w 0x281401389bf002a 0x27f464282f7002e 0x25c4004841f0022 0x273c2a4893b0032) (w 0x2952004ca01000a 0x22fc2c180f30792 0x1b5c1db8a05042a 0x5d448d804f02da))) (q (q (w 0x141c11c898904e2 0x15240358389137e 0x24500889d13e6 0x2e4f48005139e) (w 0x18a44f4816d13b9 0x5d444e8389137e 0x1c4b8401184e2 0x5e0048a01002b)) (q (w 0x1814015823f025d 0x179c37780a1195e 0x3dc01089708033 0x28040a280288037) (w 0x15ec58e401d8012 0x2274196801b0032 0x179c1388175004a 0x3c4b840198dde)))) (q (q (q (w 0x7400c845b021e 0x277437785e710da 0x15244df862913d2 0x22fc313827102ea) (w 0x1de44e7874f0136 0x4400b80050d56 0x22740058a010012 0x663e58302801f)) (q (w 0x5ac39e8e5312e1 0x29f42b086dd13d2 0x273c00b8779001e 0x9c40ba889d000a) (w 0x2c00886270d56 0x2382007ca010012 0x8040fa88bf0716 0x5e00289cf0a92))) (q (q (w 0x5dc3e5802f0d61 0x12bc258801702fe 0x21d44df807d0ac2 0x3c27e850d0a0e) (w 0x2c31380110e9e 0x5d444e8005139e 0x2e500800904e2 0x2413881750089)) (q (w 0x2c4fe800f9402 0x262418888748017 0x238414a81d903ae 0x12dc00c81210086) (w 0x21d200bc083038e 0x784016898900e6 0x5c45f810b03c6 0x15840bf81770f96))))) (q (q (q (q (w 0x5e0e380830cb2 0x660048cfd1401 0x6414b8a490091 0x238443a807d0622) (w 0x78c0e681e11312 0x227413881750016 0x144e78a010012 0x7620f8a488037)) (q (w 0xa5400e80b91aa9 0x76004891b0622 0x6fa010cb530499 0x41406d812109f6) (w 0x21b4012801f0046 0x277406085e70dde 0x28ec003862913d2 0x246c4f9802100d6))) (q (q (w 0x280400289cf0a92 0x107c4fe89bf0012 0x21d403e801c800f 0x71c00388e103ae) (w 0x273c5008009002e 0x1dc0334007800a 0x179c3778025101a 0x27a44ee8dd100ea)) (q (w 0x18a443a88e10ef2 0x8e40f581d90022 0x27cc4fe80071312 0x5d400b89bf0a92) (w 0x2804004889d04e2 0x22fc0078005139e 0x33f4196800b0036 0x2622003c0091402)))) (q (q (q (w 0x1ac11c870f072e 0x144e7854913e6 0x25c2005c0091402 0x18a44ee86ef1abe) (w 0x1424585650016 0x6409880091402 0x1f44318400b800e 0x27cc41085811b6a)) (q (w 0x2413885491352 0x3c40f4836f0016 0x2e00289cf000e 0xc19480251019) (w 0x2c08683630007 0x168447084131bca 0xa343bc83850032 0x273c4fe898912e2))) (q (q (w 0x2450089dd0dde 0x2e00280070262 0x104c5278de50005 0xe086811511c2) (w 0xc00684771c81 0xa341c287790016 0x26241b781e912e2 0x2400289cf0a92)) (q (w 0x1c07880190262 0x5450089dd0dde 0x1fe2001c0091402 0x27cc4ee800300d6) (w 0x280400289cf0a92 0x86c4b840038012 0x640048a01140a 0x4340ef80a68017))))))) (q (q (q (w 0x7a44b889e90126 0x2c4c4823906de 0x152448d89f30006 0x245008005139e) (w 0xe2001c00701e2 0x28044b88a05070a 0x4a001c0030012 0x27a44ee85e7004a)) (q (w 0x27f431389bf0c52 0x280440d8142800f 0x2400180870c4e 0xe445eb82948017) (w 0x21c3138a010286 0x344a006c0090006 0x344b880811a36 0xf7c3bc80870c4e))) (q (q (w 0x29ec00481430722 0x140058a010006 0x20439e8ab8801b 0x189c006849d12e2) (w 0x1c1ef877919fe 0x50c1c88a7b010e 0x2c50080090006 0xe441f089e9000a)) (w 0x24001814314f6 0x11402 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h43 h59 h62
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u59 (R u57 (R u43 Z3002 43) 57) 59)
  have u63 := (R u59 (R u57 (R u43 Z3011 43) 57) 59)
  have u51 := (R u59 (R u57 (R u43 Z3013 43) 57) 59)
  have u27 := (R u59 (R u57 (R u43 Z3015 43) 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z814,(R (R Z4165 u60 60) u62 62),Z814,Z814⟩,Z1586,Z2580⟩,⟨⟨Z186,Z3922,Z186,Z186⟩,Z1013,Z1797,Z2796⟩,⟨⟨Z499,Z4000,Z499,Z499⟩,Z1216,Z2019,Z3096⟩,⟨⟨Z671,Z4073,Z671,Z671⟩,Z1427,(R u42 Z2340 42),Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z862 65) 85),Z1609,(R Z2644 u123 123)⟩,⟨⟨Z305,Z3940,Z305,Z305⟩,(R u85 Z1062 85),Z1859,Z2850⟩,⟨⟨Z543,Z4017,Z543,Z543⟩,(R u121 Z1265 121),Z2052,Z3186⟩,⟨⟨Z723,Z4095,Z723,Z723⟩,Z1445,(R u43 Z2389 43),Z3433⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,Z923,Z1651,Z2681⟩,⟨⟨Z402,(R Z3960 u63 63),Z402,Z402⟩,(R u85 Z1107 85),(R u101 Z1896 101),Z2888⟩,⟨⟨Z595,Z4035,Z595,Z595⟩,Z1325,(R u43 Z2188 43),Z3252⟩,⟨⟨Z773,(R Z4113 u63 63),Z773,Z773⟩,Z1512,Z2450,Z3510⟩⟩,⟨⟨⟨Z160,Z3895,Z160,Z160⟩,Z971,(R u42 Z1727 42),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z459,(R Z3979 u62 62),Z459,Z459⟩,(R u85 Z1166 85),Z1958,(R u121 Z2940 121)⟩,⟨⟨Z616,(R Z4053 u27 27),Z616,Z616⟩,(R Z1389 u123 123),Z2269,Z3297⟩,⟨⟨Z792,(R Z4148 u51 51),Z792,Z792⟩,Z1544,Z2485,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,Z818,Z1591,Z2591⟩,⟨⟨Z261,Z3926,Z261,Z261⟩,Z1019,(R Z1817 u107 107),Z2802⟩,⟨⟨(R Z509 u106 106),(R Z4004 u51 51),(R Z509 u106 106),(R Z509 u106 106)⟩,Z1221,Z2029,(R Z3100 u123 123)⟩,⟨⟨Z702,(R Z4077 u62 62),Z702,Z702⟩,Z1431,Z2358,Z3323⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,Z883,Z1629,Z2659⟩,⟨⟨Z334,(R Z3945 u27 27),Z334,Z334⟩,(R u85 Z1069 85),Z1866,Z2856⟩,⟨⟨Z555,Z4021,Z555,Z555⟩,(R u121 Z1277 121),Z2057,Z3199⟩,⟨⟨Z747,(R Z4099 u62 62),Z747,Z747⟩,(R u85 Z1478 85),Z2412,Z3439⟩⟩,⟨⟨⟨Z139,Z3827,Z139,Z139⟩,Z927,Z1656,Z2685⟩,⟨⟨Z406,Z3964,Z406,Z406⟩,(R u85 Z1111 85),(R u37 Z1911 37),Z2897⟩,⟨⟨Z601,Z4041,Z601,Z601⟩,Z1336,(R u43 (R u42 Z2224 42) 43),(R Z3260 u123 123)⟩,⟨⟨Z778,Z4136,Z778,Z778⟩,Z1529,Z2460,Z3521⟩⟩,⟨⟨⟨Z174,Z3903,Z174,Z174⟩,Z982,Z1750,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u42 Z469 42),Z3983,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u85 Z1170 85),Z1983,(R u121 Z2944 121)⟩,⟨⟨Z622,(R Z4059 u27 27),Z622,Z622⟩,(R Z1393 u123 123),(R (R Z2273 u106 106) u107 107),Z3302⟩,⟨⟨Z796,(R (R Z4152 u51 51) u62 62),Z796,Z796⟩,Z1548,Z2537,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R u65 Z26 65),(R u65 Z26 65)⟩,Z822,Z1597,Z2624⟩,⟨⟨Z287,Z3932,Z287,Z287⟩,Z1037,Z1842,(R (R Z2832 u51 51) u63 63)⟩,⟨⟨(R u43 Z516 43),Z4009,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1225,Z2043,Z3104⟩,⟨⟨Z714,Z4085,Z714,Z714⟩,Z1435,Z2370,Z3331⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,Z898,Z1633,(R (R Z2671 u51 51) u60 60)⟩,⟨⟨Z346,Z3952,Z346,Z346⟩,(R u21 Z1080 21),Z1870,Z2880⟩,⟨⟨Z565,(R Z4027 u51 51),Z565,Z565⟩,Z1302,(R (R Z2112 u106 106) u107 107),Z3207⟩,⟨⟨Z757,Z4105,Z757,Z757⟩,(R u85 Z1487 85),Z2424,Z3458⟩⟩,⟨⟨⟨Z149,Z3831,Z149,Z149⟩,Z932,(R u37 (R u1 Z1672 1) 37),Z2689⟩,⟨⟨(R u65 Z434 65),Z3969,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1130 21),(R u101 Z1934 101),Z2907⟩,⟨⟨Z607,Z4045,Z607,Z607⟩,Z1340,(R u43 Z2230 43),Z3284⟩,⟨⟨Z783,(R Z4140 u63 63),Z783,Z783⟩,Z1536,Z2468,Z3530⟩⟩,⟨⟨⟨Z178,Z3913,Z178,Z178⟩,Z989,(R Z1760 u106 106),Z2766⟩,⟨⟨(R u42 Z475 42),Z3987,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1189,(R u101 Z1995 101),(R u121 Z2976 121)⟩,⟨⟨Z648,(R (R Z4063 u27 27) u62 62),Z648,Z648⟩,Z1408,(R u101 Z2313 101),Z3306⟩,⟨⟨Z806,(R Z4157 u60 60),Z806,Z806⟩,Z1556,Z2560,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z828,Z1601,Z2636⟩,⟨⟨Z293,Z3936,Z293,Z293⟩,(R u21 Z1044 21),Z1849,Z2840⟩,⟨⟨(R u43 Z525 43),(R Z4013 u62 62),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1231,Z2048,(R u121 Z3143 121)⟩,⟨⟨Z719,(R Z4089 u51 51),Z719,Z719⟩,Z1439,(R Z2380 u106 106),Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3776,(R u65 Z117 65),(R u65 Z117 65)⟩,Z906,Z1643,Z2677⟩,⟨⟨Z365,Z3956,Z365,Z365⟩,(R u85 Z1103 85),(R u101 Z1891 101),Z2884⟩,⟨⟨Z590,(R Z4031 u60 60),Z590,Z590⟩,(R (R Z1311 u25 25) u58 58),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3241⟩,⟨⟨Z768,Z4109,Z768,Z768⟩,Z1496,(R Z2434 u107 107),Z3501⟩⟩,⟨⟨⟨Z156,Z3866,Z156,Z156⟩,(R (R Z962 u27 27) u51 51),(R u101 (R u65 Z1704 65) 101),Z2693⟩,⟨⟨(R u65 Z447 65),Z3975,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1156 85),(R u101 Z1938 101),(R u121 Z2932 121)⟩,⟨⟨Z612,(R Z4049 u63 63),Z612,Z612⟩,Z1375,Z2241,Z3293⟩,⟨⟨Z787,Z4144,Z787,Z787⟩,Z1540,Z2474,Z3566⟩⟩,⟨⟨⟨Z182,Z3918,Z182,Z182⟩,Z1005,(R u43 Z1770 43),Z2792⟩,⟨⟨Z488,Z3992,Z488,Z488⟩,Z1201,(R u101 Z1999 101),Z3090⟩,⟨⟨(R Z665 u69 69),Z4067,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1423,Z2325,Z3314⟩,⟨⟨Z810,(R Z4161 u63 63),Z810,Z810⟩,Z1582,(R Z2567 u58 58),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z815,(R (R Z4166 u60 60) u63 63),Z815,Z815⟩,Z1587,Z2588⟩,⟨⟨Z187,Z3923,Z187,Z187⟩,Z1014,Z1801,Z2797⟩,⟨⟨Z502,Z4001,Z502,Z502⟩,Z1217,Z2023,Z3097⟩,⟨⟨Z694,Z4074,Z694,Z694⟩,Z1428,(R u42 Z2342 42),Z3320⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z868 65) 85),Z1624,(R Z2645 u123 123)⟩,⟨⟨Z308,Z3942,Z308,Z308⟩,(R u85 Z1064 85),Z1861,Z2851⟩,⟨⟨Z544,(R Z4018 u27 27),Z544,Z544⟩,(R u121 Z1268 121),Z2054,Z3187⟩,⟨⟨Z724,Z4096,Z724,Z724⟩,Z1446,(R u43 Z2395 43),Z3434⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,Z924,Z1653,Z2682⟩,⟨⟨Z403,Z3961,Z403,Z403⟩,(R u85 Z1108 85),(R u101 Z1901 101),Z2889⟩,⟨⟨Z596,Z4036,Z596,Z596⟩,Z1328,(R u59 (R u43 Z2189 43) 59),Z3257⟩,⟨⟨Z775,Z4133,Z775,Z775⟩,Z1517,Z2456,Z3512⟩⟩,⟨⟨⟨Z161,Z3900,Z161,Z161⟩,Z972,(R u42 Z1729 42),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z462,(R Z3980 u63 63),Z462,Z462⟩,(R u85 Z1167 85),(R u37 Z1959 37),(R u121 Z2941 121)⟩,⟨⟨Z617,(R Z4056 u27 27),Z617,Z617⟩,(R Z1390 u123 123),(R (R Z2270 u106 106) u107 107),Z3299⟩,⟨⟨Z793,(R Z4149 u51 51),Z793,Z793⟩,Z1545,Z2486,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,Z819,Z1592,Z2592⟩,⟨⟨Z262,Z3927,Z262,Z262⟩,Z1020,Z1818,Z2803⟩,⟨⟨(R Z510 u106 106),Z4006,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1222,Z2030,(R Z3101 u123 123)⟩,⟨⟨Z705,(R Z4078 u63 63),Z705,Z705⟩,Z1432,Z2359,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,Z1630,Z2660⟩,⟨⟨Z335,Z3946,Z335,Z335⟩,(R u85 Z1073 85),Z1867,Z2859⟩,⟨⟨(R Z560 u107 107),Z4022,(R Z560 u107 107),(R Z560 u107 107)⟩,Z1282,Z2058,Z3204⟩,⟨⟨Z749,(R Z4100 u62 62),Z749,Z749⟩,(R u85 Z1481 85),Z2416,Z3449⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,Z929,Z1657,Z2686⟩,⟨⟨(R u1 Z408 1),(R Z3965 u27 27),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1112 85),(R u37 Z1912 37),Z2898⟩,⟨⟨Z604,Z4042,Z604,Z604⟩,Z1337,(R u43 (R u42 Z2225 42) 43),(R Z3262 u123 123)⟩,⟨⟨Z780,Z4137,Z780,Z780⟩,Z1530,Z2461,Z3522⟩⟩,⟨⟨⟨Z175,Z3906,Z175,Z175⟩,Z983,Z1751,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z471,Z3984,Z471,Z471⟩,(R u85 Z1171 85),(R u101 Z1985 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z642 u5 5),(R Z4060 u27 27),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1394,(R u37 Z2285 37),Z3303⟩,⟨⟨Z797,(R (R Z4153 u51 51) u63 63),Z797,Z797⟩,Z1550,Z2541,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,Z823,Z1598,Z2626⟩,⟨⟨Z288,(R Z3933 u51 51),Z288,Z288⟩,Z1039,Z1843,Z2837⟩,⟨⟨Z517,Z4010,Z517,Z517⟩,Z1226,Z2044,(R u121 Z3132 121)⟩,⟨⟨Z716,Z4086,Z716,Z716⟩,Z1436,Z2371,Z3337⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,Z899,Z1634,Z2674⟩,⟨⟨(R Z349 u69 69),Z3953,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1081 21),(R u37 (R Z1888 u5 5) 37),Z2881⟩,⟨⟨Z587,Z4028,Z587,Z587⟩,Z1305,(R u42 Z2135 42),Z3208⟩,⟨⟨Z760,Z4106,Z760,Z760⟩,(R u85 Z1488 85),Z2428,Z3462⟩⟩,⟨⟨⟨Z151,Z3832,Z151,Z151⟩,Z933,(R u101 (R u65 Z1692 65) 101),Z2690⟩,⟨⟨(R u65 Z437 65),Z3972,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1142 21),(R u101 Z1935 101),Z2910⟩,⟨⟨Z609,Z4046,Z609,Z609⟩,Z1368,(R u42 Z2234 42),(R (R (R Z3285 u60 60) u62 62) u63 63)⟩,⟨⟨Z784,(R Z4141 u51 51),Z784,Z784⟩,Z1537,Z2470,Z3536⟩⟩,⟨⟨⟨Z179,(R Z3915 u60 60),Z179,Z179⟩,Z1000,(R Z1762 u106 106),(R Z2778 u62 62)⟩,⟨⟨(R u42 Z478 42),Z3988,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1191,(R u101 Z1996 101),(R u121 Z2977 121)⟩,⟨⟨Z650,(R (R Z4064 u27 27) u63 63),Z650,Z650⟩,Z1411,(R u101 Z2316 101),Z3307⟩,⟨⟨Z807,(R Z4158 u62 62),Z807,Z807⟩,Z1561,(R (R Z2562 u49 49) u58 58),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,Z830,Z1603,Z2639⟩,⟨⟨(R Z296 u69 69),(R Z3937 u60 60),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z1852,Z2841⟩,⟨⟨(R u43 Z530 43),(R Z4014 u62 62),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1232,Z2049,(R u121 Z3144 121)⟩,⟨⟨Z720,(R Z4090 u51 51),Z720,Z720⟩,Z1440,Z2382,Z3401⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3780,(R u65 Z118 65),(R u65 Z118 65)⟩,Z920,Z1647,Z2678⟩,⟨⟨Z393,Z3957,Z393,Z393⟩,(R u85 Z1104 85),(R u101 Z1892 101),Z2885⟩,⟨⟨Z591,(R Z4032 u62 62),Z591,Z591⟩,(R (R Z1312 u25 25) u58 58),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3245⟩,⟨⟨Z770,Z4110,Z770,Z770⟩,Z1500,Z2435,Z3505⟩⟩,⟨⟨⟨Z157,Z3875,Z157,Z157⟩,Z967,Z1712,Z2694⟩,⟨⟨(R u65 Z449 65),Z3976,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1157 85),(R u101 Z1939 101),(R u121 Z2933 121)⟩,⟨⟨Z613,(R Z4050 u27 27),Z613,Z613⟩,Z1378,Z2266,Z3294⟩,⟨⟨Z789,(R Z4145 u60 60),Z789,Z789⟩,Z1541,Z2476,Z3568⟩⟩,⟨⟨⟨Z183,Z3919,Z183,Z183⟩,Z1006,(R u43 Z1774 43),Z2793⟩,⟨⟨Z491,Z3993,Z491,Z491⟩,Z1202,(R u101 Z2000 101),Z3092⟩,⟨⟨(R Z666 u69 69),Z4070,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1424,Z2329,Z3315⟩,⟨⟨Z811,(R Z4162 u60 60),Z811,Z811⟩,Z1583,Z2568,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3658,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z816,(R (R Z4167 u62 62) u63 63),Z816,Z816⟩,Z1588,Z2589⟩,⟨⟨Z190,(R Z3924 u27 27),Z190,Z190⟩,Z1015,(R Z1813 u107 107),Z2798⟩,⟨⟨(R Z507 u106 106),Z4002,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1219,Z2025,Z3098⟩,⟨⟨Z697,Z4075,Z697,Z697⟩,Z1429,(R u42 Z2347 42),Z3321⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z873 65) 85),Z1627,(R Z2646 u123 123)⟩,⟨⟨Z309,Z3943,Z309,Z309⟩,(R u85 Z1066 85),Z1863,Z2852⟩,⟨⟨Z546,Z4019,Z546,Z546⟩,(R u121 Z1271 121),Z2055,Z3194⟩,⟨⟨Z731,(R Z4097 u60 60),Z731,Z731⟩,(R u21 Z1449 21),(R u43 Z2400 43),Z3436⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,Z925,Z1654,Z2683⟩,⟨⟨Z404,Z3962,Z404,Z404⟩,(R u85 Z1109 85),(R u101 (R Z1904 u69 69) 101),Z2891⟩,⟨⟨Z598,Z4037,Z598,Z598⟩,Z1331,(R u43 (R Z2192 u41 41) 43),(R Z3258 u123 123)⟩,⟨⟨Z776,(R Z4134 u51 51),Z776,Z776⟩,(R Z1525 u62 62),Z2457,Z3514⟩⟩,⟨⟨⟨Z163,Z3901,Z163,Z163⟩,Z979,(R u42 Z1732 42),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u42 Z463 42),Z3981,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨⟨Z619,(R Z4057 u27 27),Z619,Z619⟩,(R Z1391 u123 123),(R (R Z2271 u106 106) u107 107),Z3300⟩,⟨⟨Z794,(R Z4150 u51 51),Z794,Z794⟩,Z1546,Z2487,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,Z820,Z1595,Z2593⟩,⟨⟨Z284,Z3928,Z284,Z284⟩,Z1022,Z1839,Z2806⟩,⟨⟨Z512,Z4007,Z512,Z512⟩,Z1223,Z2031,(R Z3102 u123 123)⟩,⟨⟨Z710,Z4079,Z710,Z710⟩,Z1433,Z2365,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,Z896,Z1631,Z2663⟩,⟨⟨Z343,Z3948,Z343,Z343⟩,(R u85 (R Z1075 u69 69) 85),Z1868,Z2875⟩,⟨⟨(R Z561 u107 107),Z4025,(R Z561 u107 107),(R Z561 u107 107)⟩,Z1288,Z2061,Z3205⟩,⟨⟨Z751,(R Z4101 u63 63),Z751,Z751⟩,(R u85 Z1482 85),Z2417,Z3452⟩⟩,⟨⟨⟨Z147,Z3829,Z147,Z147⟩,Z930,Z1658,Z2687⟩,⟨⟨(R u1 Z411 1),Z3966,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1128,(R u101 Z1932 101),Z2901⟩,⟨⟨Z605,(R Z4043 u51 51),Z605,Z605⟩,Z1338,(R u43 (R u42 Z2227 42) 43),(R Z3263 u123 123)⟩,⟨⟨Z781,(R Z4138 u60 60),Z781,Z781⟩,Z1532,Z2462,Z3524⟩⟩,⟨⟨⟨Z176,Z3910,Z176,Z176⟩,Z984,Z1754,Z2753⟩,⟨⟨(R u42 Z472 42),(R Z3985 u27 27),(R u42 Z472 42),(R u42 Z472 42)⟩,Z1180,(R u101 Z1986 101),(R u121 Z2973 121)⟩,⟨⟨Z645,(R Z4061 u27 27),Z645,Z645⟩,Z1405,(R u101 Z2304 101),Z3304⟩,⟨⟨Z804,Z4155,Z804,Z804⟩,Z1551,Z2553,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,Z825,Z1599,Z2627⟩,⟨⟨Z290,Z3934,Z290,Z290⟩,Z1040,Z1844,Z2838⟩,⟨⟨(R u43 Z519 43),(R Z4011 u60 60),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1229,Z2045,(R u121 Z3137 121)⟩,⟨⟨Z717,Z4087,Z717,Z717⟩,Z1437,Z2375,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,Z901,Z1636,Z2675⟩,⟨⟨(R Z350 u69 69),(R Z3954 u51 51),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1889 101),Z2882⟩,⟨⟨Z588,Z4029,Z588,Z588⟩,(R Z1309 u25 25),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3209⟩,⟨⟨Z763,(R Z4107 u51 51),Z763,Z763⟩,(R u85 Z1490 85),(R Z2429 u107 107),Z3467⟩⟩,⟨⟨⟨Z154,Z3854,Z154,Z154⟩,Z934,(R u101 (R u65 Z1698 65) 101),Z2691⟩,⟨⟨(R u65 Z441 65),Z3973,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1144 21),(R u101 Z1936 101),Z2911⟩,⟨⟨Z610,(R Z4047 u60 60),Z610,Z610⟩,Z1369,(R u42 Z2236 42),Z3291⟩,⟨⟨Z785,Z4142,Z785,Z785⟩,Z1538,Z2472,Z3563⟩⟩,⟨⟨⟨Z180,(R Z3916 u62 62),Z180,Z180⟩,Z1001,(R Z1763 u106 106),Z2790⟩,⟨⟨(R u42 Z479 42),Z3990,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1199,(R u101 Z1997 101),(R u121 Z2979 121)⟩,⟨⟨Z651,Z4065,Z651,Z651⟩,Z1421,(R u101 Z2317 101),Z3308⟩,⟨⟨Z808,(R Z4159 u62 62),Z808,Z808⟩,(R (R Z1579 u27 27) u63 63),(R (R Z2563 u49 49) u58 58),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z836 1) 21),Z1605,(R Z2641 u123 123)⟩,⟨⟨(R Z298 u69 69),(R Z3938 u62 62),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1060 85),Z1853,Z2842⟩,⟨⟨Z539,(R Z4015 u63 63),Z539,Z539⟩,Z1233,Z2050,(R u121 Z3150 121)⟩,⟨⟨Z721,Z4092,Z721,Z721⟩,Z1441,(R u43 Z2383 43),Z3403⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3782,(R u65 Z125 65),(R u65 Z125 65)⟩,Z921,Z1649,Z2679⟩,⟨⟨Z400,(R Z3958 u60 60),Z400,Z400⟩,(R u85 Z1105 85),(R u101 Z1894 101),Z2886⟩,⟨⟨Z592,(R Z4033 u63 63),Z592,Z592⟩,(R (R Z1313 u25 25) u58 58),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3246⟩,⟨⟨Z771,(R Z4111 u60 60),Z771,Z771⟩,Z1501,Z2437,Z3506⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,Z969,(R u42 Z1723 42),Z2696⟩,⟨⟨(R u65 Z450 65),Z3977,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1158 85),(R u101 Z1941 101),(R u121 Z2934 121)⟩,⟨⟨Z614,(R Z4051 u27 27),Z614,Z614⟩,Z1381,Z2267,Z3295⟩,⟨⟨Z790,(R Z4146 u62 62),Z790,Z790⟩,Z1542,Z2482,Z3569⟩⟩,⟨⟨⟨Z184,Z3920,Z184,Z184⟩,Z1011,(R u43 Z1783 43),Z2794⟩,⟨⟨Z496,Z3994,Z496,Z496⟩,Z1213,Z2011,Z3093⟩,⟨⟨(R Z669 u69 69),Z4071,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1425,(R u42 Z2330 42),Z3317⟩,⟨⟨Z812,(R Z4163 u62 62),Z812,Z812⟩,Z1584,Z2571,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3660,(R u65 Z19 65),(R u65 Z19 65)⟩,Z817,Z1589,Z2590⟩,⟨⟨Z247,Z3925,Z247,Z247⟩,Z1016,(R Z1815 u107 107),Z2799⟩,⟨⟨(R Z508 u106 106),(R Z4003 u51 51),(R Z508 u106 106),(R Z508 u106 106)⟩,Z1220,Z2028,(R Z3099 u123 123)⟩,⟨⟨Z701,(R Z4076 u60 60),Z701,Z701⟩,Z1430,(R Z2353 u62 62),Z3322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R u65 Z875 65) 85),Z1628,Z2647⟩,⟨⟨Z331,Z3944,Z331,Z331⟩,(R u85 Z1068 85),Z1865,Z2855⟩,⟨⟨Z550,Z4020,Z550,Z550⟩,(R u121 Z1274 121),Z2056,Z3198⟩,⟨⟨Z745,(R Z4098 u60 60),Z745,Z745⟩,(R u85 Z1475 85),Z2411,Z3437⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,Z926,Z1655,Z2684⟩,⟨⟨Z405,Z3963,Z405,Z405⟩,(R u85 Z1110 85),(R u37 Z1910 37),Z2894⟩,⟨⟨Z600,Z4038,Z600,Z600⟩,Z1335,Z2223,(R Z3259 u123 123)⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,Z1527,Z2458,Z3515⟩⟩,⟨⟨⟨Z172,(R Z3902 u27 27),Z172,Z172⟩,Z980,Z1735,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z465,Z3982,Z465,Z465⟩,(R u85 Z1169 85),(R u37 Z1971 37),(R u121 Z2943 121)⟩,⟨⟨Z621,(R (R Z4058 u27 27) u51 51),Z621,Z621⟩,(R Z1392 u123 123),(R (R Z2272 u106 106) u107 107),Z3301⟩,⟨⟨Z795,(R (R Z4151 u51 51) u60 60),Z795,Z795⟩,Z1547,(R u121 Z2516 121),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,Z821,Z1596,Z2623⟩,⟨⟨Z286,Z3931,Z286,Z286⟩,Z1036,Z1840,Z2816⟩,⟨⟨Z513,Z4008,Z513,Z513⟩,Z1224,Z2042,(R Z3103 u123 123)⟩,⟨⟨Z712,Z4080,Z712,Z712⟩,Z1434,Z2369,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1632,Z2666⟩,⟨⟨Z344,Z3949,Z344,Z344⟩,Z1076,Z1869,Z2878⟩,⟨⟨(R Z564 u107 107),Z4026,(R Z564 u107 107),(R Z564 u107 107)⟩,Z1300,(R u121 Z2109 121),Z3206⟩,⟨⟨Z756,(R Z4102 u63 63),Z756,Z756⟩,(R u85 Z1484 85),Z2418,Z3454⟩⟩,⟨⟨⟨Z148,Z3830,Z148,Z148⟩,Z931,(R u37 (R u1 Z1666 1) 37),Z2688⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3967,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1129,(R u101 Z1933 101),Z2906⟩,⟨⟨Z606,Z4044,Z606,Z606⟩,Z1339,(R u43 Z2228 43),Z3264⟩,⟨⟨Z782,(R Z4139 u62 62),Z782,Z782⟩,Z1533,Z2464,Z3525⟩⟩,⟨⟨⟨Z177,(R Z3911 u51 51),Z177,Z177⟩,Z985,(R Z1759 u106 106),Z2765⟩,⟨⟨(R u42 Z474 42),(R Z3986 u27 27),(R u42 Z474 42),(R u42 Z474 42)⟩,Z1182,(R u101 Z1987 101),(R u121 Z2974 121)⟩,⟨⟨Z647,(R (R Z4062 u27 27) u60 60),Z647,Z647⟩,Z1406,(R u101 Z2307 101),Z3305⟩,⟨⟨Z805,(R Z4156 u60 60),Z805,Z805⟩,Z1553,Z2557,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,Z826,Z1600,Z2630⟩,⟨⟨Z291,Z3935,Z291,Z291⟩,Z1041,Z1846,Z2839⟩,⟨⟨(R u43 Z521 43),(R Z4012 u60 60),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1230,Z2046,(R u121 Z3138 121)⟩,⟨⟨Z718,Z4088,Z718,Z718⟩,Z1438,(R Z2377 u106 106),Z3341⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,Z903,Z1641,Z2676⟩,⟨⟨(R Z352 u69 69),Z3955,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1102,(R u101 Z1890 101),Z2883⟩,⟨⟨Z589,Z4030,Z589,Z589⟩,(R (R Z1310 u25 25) u58 58),(R u42 (R Z2139 u41 41) 42),Z3210⟩,⟨⟨Z766,Z4108,Z766,Z766⟩,(R u85 Z1493 85),(R Z2430 u107 107),Z3495⟩⟩,⟨⟨⟨Z155,Z3861,Z155,Z155⟩,Z936,(R u101 (R u65 Z1703 65) 101),Z2692⟩,⟨⟨(R u65 Z443 65),(R Z3974 u51 51),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1154,(R u101 Z1937 101),(R u121 Z2931 121)⟩,⟨⟨Z611,(R Z4048 u62 62),Z611,Z611⟩,Z1372,(R u42 Z2238 42),Z3292⟩,⟨⟨Z786,Z4143,Z786,Z786⟩,Z1539,Z2473,Z3564⟩⟩,⟨⟨⟨Z181,(R Z3917 u63 63),Z181,Z181⟩,Z1003,Z1765,Z2791⟩,⟨⟨Z486,Z3991,Z486,Z486⟩,Z1200,(R u101 Z1998 101),(R u121 Z2981 121)⟩,⟨⟨Z654,Z4066,Z654,Z654⟩,Z1422,(R u101 Z2320 101),Z3309⟩,⟨⟨Z809,(R Z4160 u63 63),Z809,Z809⟩,Z1580,(R (R Z2565 u49 49) u58 58),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R u1 Z842 1) 21),Z1606,(R Z2642 u123 123)⟩,⟨⟨Z300,(R Z3939 u63 63),Z300,Z300⟩,(R u85 Z1061 85),Z1855,Z2849⟩,⟨⟨Z541,(R Z4016 u63 63),Z541,Z541⟩,Z1234,Z2051,Z3155⟩,⟨⟨Z722,Z4094,Z722,Z722⟩,Z1444,(R u43 Z2387 43),Z3432⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R u65 Z126 65),(R u65 Z126 65)⟩,Z922,Z1650,Z2680⟩,⟨⟨Z401,(R Z3959 u62 62),Z401,Z401⟩,(R u85 Z1106 85),(R u101 Z1895 101),Z2887⟩,⟨⟨Z593,(R Z4034 u27 27),Z593,Z593⟩,(R Z1314 u58 58),(R (R u42 Z2143 42) u58 58),Z3247⟩,⟨⟨Z772,(R Z4112 u62 62),Z772,Z772⟩,Z1511,Z2439,Z3509⟩⟩,⟨⟨⟨Z159,Z3892,Z159,Z159⟩,Z970,(R u42 Z1726 42),Z2699⟩,⟨⟨Z455,(R Z3978 u60 60),Z455,Z455⟩,(R u85 Z1159 85),Z1957,(R u121 Z2939 121)⟩,⟨⟨Z615,(R Z4052 u27 27),Z615,Z615⟩,Z1384,Z2268,Z3296⟩,⟨⟨Z791,(R Z4147 u63 63),Z791,Z791⟩,Z1543,Z2484,Z3570⟩⟩,⟨⟨⟨Z185,Z3921,Z185,Z185⟩,Z1012,(R Z1788 u51 51),Z2795⟩,⟨⟨Z497,Z3999,Z497,Z497⟩,Z1215,Z2016,Z3095⟩,⟨⟨(R Z670 u69 69),(R Z4072 u51 51),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1426,(R u42 Z2336 42),Z3318⟩,⟨⟨Z813,(R Z4164 u63 63),Z813,Z813⟩,Z1585,Z2573,Z3653⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
