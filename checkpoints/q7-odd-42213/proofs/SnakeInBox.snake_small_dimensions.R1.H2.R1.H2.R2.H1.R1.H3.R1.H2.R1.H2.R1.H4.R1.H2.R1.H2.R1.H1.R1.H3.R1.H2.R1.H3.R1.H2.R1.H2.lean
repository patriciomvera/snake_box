import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s1562890 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105563585773596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 57729259986953) (lf 131957302051020)) (node (node (lf 86321394720901) (lf 11274977320) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 62128917192721) (lf 8523751489)) (node (node (lf 118209782145171) (lf 17046683715) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168998) (lf 14564384921) (lf 3522869)) (node (lf 52231030448159) (lf 105015911309471) (lf 106389051217826615441096736) (lf 3359091))) (node (node (node (lf 9463472261) (lf 100066161770526) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 8560262142083443769480) (lf 7583965233)) (node (node (lf 7674638256168252850312) (lf 15033172020) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622121) (lf 6107603027) (lf 3416479)) (node (node (lf 84626873552489231146975240) (lf 16107044948) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115288719513) (lf 53332555817045) (lf 3375433)) (node (lf 8191210140627843072142) (lf 106115691389105) (lf 59930430972003) (lf 3408255))) (node (node (node (lf 13355786375) (lf 1335348) (lf 13355786375) (lf 13355786375)) (lf 89464347790445215167578120) (lf 7315529805) (lf 13651140118577370775602)) (node (node (lf 46731190542357) (lf 15772074038) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 52232641372183) (lf 3244315)) (node (node (lf 7969822190145161576584) (lf 876644) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466222637210) (lf 53332690034775) (lf 3539285)) (node (lf 53328528777233) (lf 1614019) (lf 15973810342) (lf 9664364560))) (node (node (node (lf 110510650499207) (lf 1335396) (lf 110510650499207) (lf 110510650499207)) (lf 1532079) (lf 5436465167) (lf 8389369917)) (node (node (lf 47832447000599) (lf 13422362691) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608782372) (lf 1777753) (lf 3424553)) (node (lf 981886983952629915) (lf 35738356211743) (lf 123710025162911) (lf 3342691)) (node (lf 106113677893785) (lf 47834058006599) (lf 16175145129) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 10469670940) (lf 1597573) (lf 1597573)) (lf 55528894308389) (lf 99135164195684672269221896) (lf 13503521126143666798638)) (node (node (lf 1171471) (lf 11275165736) (lf 1171471) (lf 1171471)) (lf 4228243495) (lf 123709085573265) (lf 8389402689)) (node (node (lf 118209782145159) (lf 123158724870216) (lf 118209782145159) (lf 118209782145159)) (lf 1515577) (lf 14564270233) (lf 3506487)) (node (lf 86441664369572614550798358) (lf 140200551833775) (lf 123710025179297) (lf 3539315))) (node (node (node (lf 10000375941) (lf 109961766567966) (lf 10000375941) (lf 10000375941)) (lf 12282355879) (lf 1679555) (lf 1085498367650955440)) (node (node (lf 82814444134824463330082835) (lf 16107044916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416572945) (lf 51133264076869) (lf 3383707)) (node (node (lf 84628054252200188107210760) (lf 14362116182) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288604825) (lf 68725987057749) (lf 3490121)) (node (lf 35736342749213) (lf 106115288670369) (lf 55531981545509) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (lf 101716705222823) (lf 7315496973) (lf 1908953)) (node (node (lf 46732801187861) (lf 12885450816) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607889) (lf 103367511405016791359471638) (lf 3490077)) (node (node (lf 32437673631771) (lf 17046683748) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977645) (lf 69825498701855) (lf 3473751)) (node (lf 53330676293657) (lf 55530505183301) (lf 1908841) (lf 9664692240))) (node (node (node (lf 84122371432581) (lf 16107044899) (lf 84122371432581) (lf 84122371432581)) (lf 1417261) (lf 16040730831) (lf 8523604031)) (node (node (lf 47832446984199) (lf 14362001475) (lf 47832446984199) (lf 47832446984199)) (lf 11363464596172608667668) (lf 53332287348809) (lf 3162411)) (node (lf 51129237069845) (lf 69823216672815) (lf 140202699612375) (lf 3457381)) (node (lf 123708011454621) (lf 13893181639) (lf 909419) (lf 10201366552)))) (node (node (node (node (lf 1335443) (lf 15771861020) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 99135754527527676485861384) (lf 140203907735759)) (node (node (lf 87420906365063) (lf 139649252048936) (lf 87420906365063) (lf 87420906365063)) (lf 16040468655) (lf 123709085556881) (lf 3195139)) (node (node (lf 7896026202252887867526) (lf 131954818023496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35737953558569) (lf 6376087635) (lf 3408193)) (node (lf 122606352326807) (lf 9371806279240076607646) (lf 123709622460577) (lf 3219847))) (node (node (node (lf 2617319431) (lf 10604019742) (lf 2617319431) (lf 2617319431)) (lf 26940786663461) (lf 1794255) (lf 974931)) (node (node (lf 84672462880915) (lf 12214362166) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783081) (lf 102762089264516544363790356) (lf 3244301)) (node (node (lf 101715094462601) (lf 14362312790) (lf 101715094462601) (lf 101715094462601)) (lf 864792845495894168) (lf 68725718556749) (lf 3260747)) (node (lf 53328528793625) (lf 869299194305052832) (lf 13134550210374361710628) (lf 10939924496))) (node (node (node (lf 40134925950983) (lf 13423108168) (lf 40134925950983) (lf 40134925950983)) (lf 8560118005452542083208) (lf 14027432077) (lf 8523849851)) (node (node (lf 85771907383428) (lf 117660629778496) (lf 85771907383428) (lf 85771907383428)) (lf 3691421747) (lf 122610110881943) (lf 3211553)) (node (node (lf 87421711769747) (lf 1925244) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810925) (lf 52232641437727) (lf 3342685)) (node (lf 106113677910173) (lf 55531042086981) (lf 62129453998121) (lf 10200834072))) (node (node (node (lf 110511187370117) (lf 17046683683) (lf 110511187370117) (lf 110511187370117)) (lf 11879686309) (lf 16040845519) (lf 17114710206)) (node (node (lf 87421443301511) (lf 819267) (lf 87421443301511) (lf 87421443301511)) (lf 93696104730989123407855638) (lf 53332287332377) (lf 3309867)) (node (lf 103914654638235) (lf 106115691405471) (lf 140202699579551) (lf 3211631)) (node (lf 123708011454609) (lf 14430101703) (lf 1958123) (lf 10201563160)))) (node (node (node (node (lf 872488965) (lf 10603487262) (lf 872488965) (lf 872488965)) (lf 30239724216359) (lf 128107132035209) (lf 1974385)) (node (node (lf 114908697059465) (lf 1597492) (lf 114908697059465) (lf 114908697059465)) (lf 12819226767) (lf 132506252353681) (lf 3293443)) (node (node (lf 18143619768341) (lf 15033172052) (lf 18143619768341) (lf 18143619768341)) (lf 35737953542169) (lf 14832853147) (lf 3227973)) (node (lf 7010483411371519295630) (lf 4362575905) (lf 1013431976714698912) (lf 3506557))) (node (node (node (lf 79187223900077411688054791) (lf 139648580960286) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 31339370061833) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 46731190509587) (lf 117659958689846) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766697) (lf 12544200349672429617172) (lf 3424537)) (node (node (lf 101715631349897) (lf 15772418144) (lf 101715631349897) (lf 101715631349897)) (lf 8254873627) (lf 123709890863261) (lf 3391829)) (node (lf 18143888220177) (lf 565315) (lf 16040927399) (lf 105562780467216))) (node (node (node (lf 40134926016521) (lf 14362632278) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609442) (lf 15906480269) (lf 8389615709)) (node (node (lf 30238650343447) (lf 15772155968) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 122060287959190) (lf 3227943)) (node (node (lf 120407194820755) (lf 139654083887216) (lf 120407194820755) (lf 120407194820755)) (lf 103916332482716) (lf 140202833862875) (lf 3408225)) (node (lf 106113677910161) (lf 112713432342661) (lf 1908937) (lf 100065759117336))) (node (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 62127843434569) (lf 8523849841)) (node (node (lf 118207768879239) (lf 16107044931) (lf 118207768879239) (lf 118207768879239)) (lf 105015777091751) (lf 15101272279) (lf 3391797)) (node (lf 8117414157133615939732) (lf 140200686117047) (lf 9371950412022486253726) (lf 3441009)) (node (lf 417827) (lf 48933166964805) (lf 68726792429645) (lf 10940022812))))) (node (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 57729796874309) (lf 131957302050988)) (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 123709085573321) (lf 8523620417)) (node (node (lf 100615985488007) (lf 17047249022) (lf 100615985488007) (lf 100615985488007)) (lf 104465954168982) (lf 15101272265) (lf 3359031)) (node (lf 52231030431771) (lf 140200551866551) (lf 123710025212113) (lf 3391859))) (node (node (node (lf 10000343173) (lf 105563719991326) (lf 10000343173) (lf 10000343173)) (lf 11745435815) (lf 8560262142083443753096) (lf 111225344864161882050265136)) (node (node (lf 7674638256168252833928) (lf 819252) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 5704933395) (lf 3482023)) (node (node (lf 84628054144109948558278664) (lf 1015892) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12953526455) (lf 68725718605909) (lf 3408201)) (node (lf 1318945) (lf 106115691389089) (lf 57731139264549) (lf 3441023))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (lf 89464347826474012186542088) (lf 6241755205) (lf 8523800663)) (node (node (lf 29138736029701) (lf 131953610063926) (lf 29138736029701) (lf 29138736029701)) (lf 106114751733905) (lf 103367511432038939215151174) (lf 3277083)) (node (node (lf 7969822190145161560200) (lf 1925220) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 53332690001999) (lf 3359063)) (node (lf 53330676293661) (lf 1630403) (lf 15570878630) (lf 117657408552976))) (node (node (node (lf 92919001325703) (lf 1925155) (lf 92919001325703) (lf 92919001325703)) (lf 1925295) (lf 6375989319) (lf 14020088513050138345532)) (node (node (lf 30238650327059) (lf 13423370312) (lf 30238650327059) (lf 30238650327059)) (lf 11363464596172608782356) (lf 53332287348821) (lf 3457321)) (node (lf 981886983818403986) (lf 69823350956087) (lf 140202833862863) (lf 3375461)) (node (lf 123705863938201) (lf 47833655336967) (lf 132506789159081) (lf 10201235480)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 55528088969221) (lf 99135754491495030974873608) (lf 17114734831)) (node (node (lf 17043571204103) (lf 15771959336) (lf 17043571204103) (lf 17043571204103)) (lf 91277957943850287122137102) (lf 123709085556937) (lf 7584096321)) (node (node (lf 6715326495144419672198) (lf 13422592072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558581) (lf 1008925627905540248) (lf 3522871)) (node (lf 86441664369572614550765582) (lf 140200551833759) (lf 123710025113761) (lf 3252619))) (node (node (node (lf 11074183301) (lf 10603888670) (lf 11074183301) (lf 11074183301)) (lf 12282290311) (lf 1794253) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 1015860) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 48933972254741) (lf 3457287)) (node (node (lf 84628054252200188107194376) (lf 14362173526) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12953526441) (lf 53332555767837) (lf 3539273)) (node (lf 53328528793629) (lf 7121298999747529801888) (lf 57731139018789) (lf 85771570872336))) (node (node (node (lf 1122313) (lf 1335363) (lf 1122313) (lf 1122313)) (lf 101716168335497) (lf 14027432133) (lf 1908921)) (node (node (lf 46732801122309) (lf 13087801408) (lf 46732801122309) (lf 46732801122309)) (lf 7084346957107568115856) (lf 103367511432038939215052822) (lf 3522845)) (node (node (lf 50029859676187) (lf 16107044971) (lf 50029859676187) (lf 50029859676187)) (lf 35738221977629) (lf 69825364451415) (lf 3490135)) (node (lf 87046201075363972919820304) (lf 55531042054213) (lf 62129454227529) (lf 139647641436176))) (node (node (node (lf 92918464454789) (lf 16107462768) (lf 92918464454789) (lf 92918464454789)) (lf 3288702989) (lf 14027448463) (lf 115457101795695841518534718)) (node (node (lf 87421443301523) (lf 14362894422) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 53332287348761) (lf 3195179)) (node (lf 85837127663781805736280084) (lf 69823216672799) (lf 122610245099679) (lf 3506533)) (node (lf 106113677861009) (lf 14430052551) (lf 876643) (lf 10201423896)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (lf 92370051022980) (lf 119311039013063) (lf 17114718415)) (node (node (lf 927837190414786694) (lf 12214255668) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 132506252353737) (lf 3227907)) (node (node (lf 7896026205551489900678) (lf 13422788680) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953558553) (lf 6376087579) (lf 3440961)) (node (lf 87421577519247) (lf 1581121) (lf 1013431976714764496) (lf 3416479))) (node (node (node (lf 4764803079) (lf 15771877406) (lf 4764803079) (lf 4764803079)) (lf 22542605918217) (lf 1925327) (lf 974899)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 12544200349672429731860) (lf 3358995)) (node (node (lf 119307280507017) (lf 139652339056726) (lf 119307280507017) (lf 119307280507017)) (lf 1531963) (lf 68725718556701) (lf 3293515)) (node (lf 35736342749201) (lf 869299194036617376) (lf 13134568224772871192612) (lf 92368640737296))) (node (node (node (lf 22541666164741) (lf 688163) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 14832738501) (lf 8389615675)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 119311441649815) (lf 3178789)) (node (node (lf 102815008792731) (lf 17046683755) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 69825364418591) (lf 3211615)) (node (lf 123705863954589) (lf 55531042021381) (lf 1974505) (lf 10939990040))) (node (node (node (lf 92919001391241) (lf 17046986878) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 16040714383) (lf 17114579134)) (node (node (lf 100615985504407) (lf 1597540) (lf 100615985504407) (lf 100615985504407)) (lf 93696104703966975552176150) (lf 48933972287513) (lf 3326251)) (node (lf 121506840682651) (lf 140200686117051) (lf 9371954918371161194702) (lf 3244399)) (node (lf 1335331) (lf 14430036103) (lf 1941613) (lf 139648178307096)))) (node (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (lf 30239321546759) (lf 8560262142083443769540) (lf 7584211053)) (node (node (lf 114909770817673) (lf 13422362676) (lf 114909770817673) (lf 114909770817673)) (lf 16040583343) (lf 8265082710607389065360) (lf 3318163)) (node (node (lf 18143619768329) (lf 819284) (lf 18143619768329) (lf 18143619768329)) (lf 31339638497305) (lf 14967070875) (lf 3227975)) (node (lf 8191075032088930599054) (lf 96716463925156082222497824) (lf 1013431976446263456) (lf 3539325))) (node (node (node (lf 9597689991) (lf 11274616867) (lf 9597689991) (lf 9597689991)) (lf 57728186064937) (lf 1679437) (lf 811091)) (node (node (lf 46732801122323) (lf 123157516910646) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 1761367) (lf 3473689)) (node (node (lf 6789122479188201341064) (lf 131956428636256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819341499) (lf 123160135155916) (lf 3424597)) (node (lf 35736342732825) (lf 581699) (lf 15637995687) (lf 9664225296))) (node (node (node (lf 40134926082057) (lf 15033172003) (lf 40134926082057) (lf 40134926082057)) (lf 1433773) (lf 8707854109071898083468) (lf 68727732019261)) (node (node (lf 47830836387863) (lf 131954281152576) (lf 47830836387863) (lf 47830836387863)) (lf 33538930286629) (lf 118761685827734) (lf 3309863)) (node (node (lf 120409073901723) (lf 17046683772) (lf 120409073901723) (lf 120409073901723)) (lf 1564735) (lf 123710025195679) (lf 3514795)) (node (lf 123705863954577) (lf 109964384813188) (lf 1908905) (lf 105563317338136))) (node (node (node (lf 6198790635083801870468) (lf 11274838056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 62128917192777) (lf 8523849825)) (node (node (lf 118209782161559) (lf 16107724912) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091735) (lf 123709622509721) (lf 3424565)) (node (lf 8117414157133615939724) (lf 106115691307167) (lf 1843297) (lf 3457393)) (node (lf 811043) (lf 57729259987013) (lf 68726792429613) (lf 92369446043676))))) (node (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 55528357437477) (lf 57729796874249) (lf 130307833036972)) (node (node (lf 112710479126669) (lf 123156577386536) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 132505178595529) (lf 8389533793)) (node (node (lf 118208171532423) (lf 13422461000) (lf 118208171532423) (lf 118208171532423)) (lf 101167352037526) (lf 123709622395033) (lf 3408183)) (node (lf 52231030431767) (lf 140200551866527) (lf 123710025212065) (lf 3424627))) (node (node (node (lf 11074084997) (lf 10603749406) (lf 11074084997) (lf 11074084997)) (lf 12282306727) (lf 12175328519692063703106) (lf 1085498367919587536)) (node (node (lf 1204243) (lf 876596) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 6107619411) (lf 3514795)) (node (node (lf 84628054252200188107210772) (lf 17046683732) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639145) (lf 51133398294557) (lf 3424585)) (node (lf 18144022470681) (lf 106115691323553) (lf 59930162520133) (lf 3506559))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (lf 89464347826477860678582280) (lf 5167947789) (lf 8523800631)) (node (node (lf 46730922074117) (lf 12214829110) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607913) (lf 103366625961301253300994070) (lf 3293467)) (node (node (lf 1269787) (lf 16107044964) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 69825498701911) (lf 3408215)) (node (lf 35736342700049) (lf 1613893) (lf 130857454583974) (lf 123154966773776))) (node (node (node (lf 110511187370119) (lf 1335403) (lf 110511187370119) (lf 110511187370119)) (lf 1925307) (lf 14027448519) (lf 2089087)) (node (node (lf 47832446984211) (lf 688195) (lf 47832446984211) (lf 47832446984211)) (lf 11363446580124630417428) (lf 48934106603593) (lf 3506473)) (node (lf 981886983952621714) (lf 34638576148511) (lf 123710025097375) (lf 3391845)) (node (lf 106113677893777) (lf 12027628456416746422278) (lf 15638012073) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 99135754527523827993837576) (lf 16175194319)) (node (node (lf 25840603766799) (lf 131952670539816) (lf 25840603766799) (lf 25840603766799)) (lf 11879702695) (lf 132505178579145) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 13422649416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772813353) (lf 1794139) (lf 3277119)) (node (lf 88521357615255) (lf 140200551768223) (lf 123709890961617) (lf 3449251))) (node (node (node (lf 13221666949) (lf 117658348077086) (lf 13221666949) (lf 13221666949)) (lf 6715398561535624495238) (lf 1925325) (lf 1007735)) (node (node (lf 10403094675) (lf 17046683700) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 51132995510293) (lf 3227913)) (node (node (lf 101715631349911) (lf 15772336214) (lf 101715631349911) (lf 101715631349911)) (lf 12953526425) (lf 68725987057741) (lf 3195211)) (node (lf 18144022437905) (lf 869299194305118384) (lf 13134568226422340206660) (lf 86871082516496))) (node (node (node (lf 22541666164743) (lf 1597603) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123428) (lf 14832771277) (lf 1777849)) (node (node (lf 86321931657363) (lf 109964048269376) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320616) (lf 103367511432038389123694614) (lf 3440927)) (node (node (lf 10404369013426501156891) (lf 16108052592) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723839311925) (lf 52232909938719) (lf 3539287)) (node (lf 88521357631641) (lf 46734143692805) (lf 62129454227497) (lf 85772107743256))) (node (node (node (lf 110510650499205) (lf 1015843) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 14966972615) (lf 140203773386943)) (node (node (lf 100615582834835) (lf 15033172035) (lf 100615582834835) (lf 100615582834835)) (lf 93694038668630720082395158) (lf 48934106505241) (lf 3244331)) (node (lf 85837127663780156267462668) (lf 96114251527134608856825886) (lf 140202699612319) (lf 3539301)) (node (lf 123705863905425) (lf 118210990497927) (lf 1007723) (lf 15771828248)))) (node (node (node (node (lf 873787397950718084) (lf 10469998620) (lf 873787397950718084) (lf 873787397950718084)) (lf 94569074278532) (lf 119310502125705) (lf 17114718383)) (node (node (lf 1187857) (lf 12885426228) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 123709085524113) (lf 3252619)) (node (node (lf 7896026205551422750854) (lf 139651399532616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772715033) (lf 8255135771) (lf 3547567)) (node (lf 105014032031895) (lf 35738356260897) (lf 8302034753247350751392) (lf 3441021))) (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (lf 57727112241161) (lf 1794243) (lf 1007715)) (node (node (lf 29138736029715) (lf 109963377180726) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783057) (lf 12544182333624451366932) (lf 3375385)) (node (node (lf 101715094446217) (lf 15033204832) (lf 101715094446217) (lf 101715094446217)) (lf 4228358203) (lf 105181121531399715726917660) (lf 3342667)) (node (lf 53328528793617) (lf 869298094524989600) (lf 13134568226422339960868) (lf 9664102416))) (node (node (node (lf 22541666230281) (lf 1335380) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 15906480325) (lf 8523833435)) (node (node (lf 30238247673875) (lf 12885721152) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 122609976533143) (lf 3227941)) (node (node (lf 120407194837147) (lf 17047576702) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187741) (lf 105785658228184424664121374) (lf 3318163)) (node (lf 106113677910169) (lf 97926090784102505085681668) (lf 16175145161) (lf 92369177608216))) (node (node (node (lf 110511187435657) (lf 11274715176) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 1712209) (lf 140203706269886)) (node (node (lf 118208171548823) (lf 1925187) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730989123407757334) (lf 53332287234073) (lf 3408175)) (node (lf 6936696433977169445004) (lf 106115691372719) (lf 8265145767599913156766) (lf 3285391)) (node (lf 303139) (lf 7896134315035445444742) (lf 68727060930661) (lf 86871887822876)))) (node (node (node (node (lf 4630585349) (lf 92369580261406) (lf 4630585349) (lf 4630585349)) (lf 10846892702916925472774) (lf 8560226109437932765320) (lf 7584194609)) (node (node (lf 114910844559497) (lf 688180) (lf 114910844559497) (lf 114910844559497)) (lf 16040452239) (lf 8855378520966094717072) (lf 3326211)) (node (node (lf 48929945346057) (lf 876628) (lf 48929945346057) (lf 48929945346057)) (lf 35737953443865) (lf 122060556427418) (lf 3293511)) (node (lf 8191210140627843104918) (lf 106115691421881) (lf 1013430876934635680) (lf 3359103))) (node (node (node (lf 10134560903) (lf 11275624488) (lf 10134560903) (lf 10134560903)) (lf 89462576903014139050622984) (lf 5436448837) (lf 811059)) (node (node (lf 15944596496389) (lf 12214632502) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 52232775720983) (lf 3490073)) (node (node (lf 7969714099905612644488) (lf 15033401440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107355) (lf 121510666272924) (lf 3473749)) (node (lf 53328528777241) (lf 680003) (lf 16040648871) (lf 13087408144))) (node (node (node (lf 79791760605864921497911300) (lf 15033720928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532077) (lf 1695823) (lf 68727731888189)) (node (node (lf 30238247673863) (lf 12885917760) (lf 30238247673863) (lf 30238247673863)) (lf 33538930286613) (lf 999917878962077846) (lf 3375401)) (node (lf 837756402579759250) (lf 35738356244535) (lf 123710025162959) (lf 3539297)) (node (lf 123708011454623) (lf 112163408068740) (lf 15638012073) (lf 10201096216))) (node (node (node (lf 7379454313395251101828) (lf 13087604776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 53331750363153) (lf 8523849793)) (node (node (lf 100615985488019) (lf 1015875) (lf 100615985488019) (lf 100615985488019)) (lf 101717107859607) (lf 14564384969) (lf 3473717)) (node (lf 8117414157133615890572) (lf 140200686117039) (lf 53332690051153) (lf 3482023)) (node (lf 1351843) (lf 40136939708425) (lf 110016824881924623630434348) (lf 10469408796))))) (node (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 99135754527527676485877828) (lf 1957999)) (node (node (lf 112710479093893) (lf 11275108392) (lf 112710479093893) (lf 112710479093893)) (lf 7449485359) (lf 132506252353743) (lf 8389533761)) (node (node (lf 118209782210711) (lf 117661166649416) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 15101272217) (lf 3473719)) (node (lf 86441664234464075638292494) (lf 105015642808479) (lf 123710025179345) (lf 3506547))) (node (node (node (lf 13221568645) (lf 13087522846) (lf 13221568645) (lf 13221568645)) (lf 11342766215) (lf 1695949) (lf 1085498367919587504)) (node (node (lf 5570224147) (lf 1925172) (lf 5570224147) (lf 5570224147)) (lf 62125695672361) (lf 5839151123) (lf 3547567)) (node (node (lf 84628054252196339615170568) (lf 123159664394326) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12416639129) (lf 53332555767885) (lf 3457353)) (node (lf 18144022470673) (lf 106115557171377) (lf 59930162520101) (lf 3539327))) (node (node (node (lf 13355901063) (lf 12885426211) (lf 13355901063) (lf 13355901063)) (lf 89464347826477860678565896) (lf 7315628109) (lf 7986667575)) (node (node (lf 46732801155093) (lf 139650191573046) (lf 46732801155093) (lf 46732801155093)) (lf 132503030800529) (lf 103367511432038939215151126) (lf 3440925)) (node (node (lf 17044376608787) (lf 1015908) (lf 17044376608787) (lf 17044376608787)) (lf 68723570860085) (lf 53332690001951) (lf 3424599)) (node (lf 53328528744465) (lf 46734412161093) (lf 15973531814) (lf 131951059927056))) (node (node (node (lf 110512261111943) (lf 1925283) (lf 110512261111943) (lf 110512261111943)) (lf 1053944579064430754) (lf 14966989007) (lf 8523735135)) (node (node (lf 47832447049751) (lf 1597524) (lf 47832447049751) (lf 47832447049751)) (lf 11363464594523139899412) (lf 48934106603545) (lf 3522857)) (node (lf 1286173) (lf 69823216705591) (lf 140202833862815) (lf 3424613)) (node (lf 123705863938193) (lf 118211393167559) (lf 893035) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 10469802012) (lf 1597575) (lf 1597575)) (lf 88255274378863047984037892) (lf 99135754527527676485877768) (lf 16175194287)) (node (node (lf 43432789811215) (lf 11275305000) (lf 43432789811215) (lf 43432789811215)) (lf 12819243183) (lf 132506252353741) (lf 3187075)) (node (node (lf 7896026205551489900690) (lf 15772221512) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 31339772813337) (lf 6376104027) (lf 3375425)) (node (lf 105014166282395) (lf 7084410014100092207262) (lf 123709890896033) (lf 3187075))) (node (node (node (lf 1543577607) (lf 123155906297886) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 1695939) (lf 974947)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 12544200349672429731908) (lf 3178765)) (node (node (lf 119307817394327) (lf 131955757547606) (lf 119307817394327) (lf 119307817394327)) (lf 12416524441) (lf 68725987057693) (lf 3244363)) (node (lf 35736342749209) (lf 869299194305118368) (lf 13134568226422340206628) (lf 9663963152))) (node (node (node (lf 40133852209159) (lf 13422362659) (lf 40133852209159) (lf 40133852209159)) (lf 8560081976655523119240) (lf 15906513101) (lf 15571026104)) (node (node (lf 86321931657349) (lf 12885590080) (lf 86321931657349) (lf 86321931657349)) (lf 8855234388183685070992) (lf 122610110881991) (lf 3522847)) (node (node (lf 10404369013426501148690) (lf 1015915) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311901) (lf 69825364418639) (lf 3277149)) (node (lf 88521357631633) (lf 55530236715013) (lf 57731139051561) (lf 86871619387416))) (node (node (node (lf 92919001325701) (lf 1335420) (lf 92919001325701) (lf 92919001325701)) (lf 7315234829) (lf 16040714439) (lf 17114710238)) (node (node (lf 118207768879251) (lf 15033983072) (lf 118207768879251) (lf 118207768879251)) (lf 93696104730989123407855654) (lf 53332287332425) (lf 3260715)) (node (lf 85837127663781805736230924) (lf 106115691405495) (lf 140202699579599) (lf 3342701)) (node (lf 123708011454617) (lf 13490512007) (lf 1941739) (lf 131951596797976)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 119311039013001) (lf 9372026984762365821102)) (node (node (lf 44531361898505) (lf 548916) (lf 44531361898505) (lf 44531361898505)) (lf 16040452263) (lf 132505178546321) (lf 3260675)) (node (node (lf 1253401) (lf 14362001492) (lf 1253401) (lf 1253401)) (lf 35737953542185) (lf 14967087323) (lf 3178821)) (node (lf 122606218076311) (lf 4362592289) (lf 1013431976714764448) (lf 3473789))) (node (node (node (lf 4765048839) (lf 10604216350) (lf 4765048839) (lf 4765048839)) (lf 31339370061861) (lf 1925339) (lf 1007699)) (node (node (lf 46730922074131) (lf 12214501430) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607919) (lf 12544200348022960848916) (lf 3408153)) (node (node (lf 119307280490633) (lf 15033262176) (lf 119307280490633) (lf 119307280490633)) (lf 4228341787) (lf 123709890977949) (lf 3375445)) (node (lf 53330676293663) (lf 1597507) (lf 16040927431) (lf 100065222246416))) (node (node (node (lf 40133852274697) (lf 14362001443) (lf 40133852274697) (lf 40133852274697)) (lf 483375) (lf 15906611405) (lf 8389615725)) (node (node (lf 47830433718291) (lf 12885778496) (lf 47830433718291) (lf 47830433718291)) (lf 3959873587) (lf 122060287959238) (lf 3211559)) (node (node (lf 120407060603027) (lf 16107143280) (lf 120407060603027) (lf 120407060603027)) (lf 106115557073053) (lf 123710025195735) (lf 3375457)) (node (lf 123705863954585) (lf 97926681079912863791333380) (lf 16175145129) (lf 10200973336))) (node (node (node (lf 110512261177481) (lf 100066832859176) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 53331750412361) (lf 140203706269886)) (node (node (lf 100615582834823) (lf 1925315) (lf 100615582834823) (lf 100615582834823)) (lf 93696104730988573316399126) (lf 123709622509769) (lf 3375413)) (node (lf 8117288054694580748428) (lf 106115691372703) (lf 9371954918371161129118) (lf 3408241)) (node (lf 319523) (lf 1646665) (lf 62129722662989) (lf 10469269532)))) (node (node (node (node (lf 4630814725) (lf 10603626526) (lf 4630814725) (lf 4630814725)) (lf 10846928735012479320070) (lf 8560262138234951729288) (lf 62129722499121)) (node (node (lf 7674566190327676371080) (lf 14362001460) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 5839167571) (lf 3350935)) (node (node (lf 31337759285257) (lf 1925204) (lf 31337759285257) (lf 31337759285257)) (lf 106115288719529) (lf 1810525) (lf 3342663)) (node (lf 8191210140627843104910) (lf 106115691421873) (lf 13060772240729089523746) (lf 3383707))) (node (node (node (lf 11208302727) (lf 426019) (lf 11208302727) (lf 11208302727)) (lf 89464347826477860678582308) (lf 6241787981) (lf 679987)) (node (node (lf 29139004497941) (lf 12214689846) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 65427317907527) (lf 3522841)) (node (node (lf 7969822190145161576596) (lf 139653010145376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819325083) (lf 1826911) (lf 3490133)) (node (lf 35736342732817) (lf 811075) (lf 15973810374) (lf 109960827043856))) (node (node (node (lf 84122371432583) (lf 819235) (lf 84122371432583) (lf 84122371432583)) (lf 1925293) (lf 6376005711) (lf 8389500989)) (node (node (lf 47830433718279) (lf 139650862661696) (lf 47830433718279) (lf 47830433718279)) (lf 31339638464533) (lf 122060220711062) (lf 3408169)) (node (lf 981871590655615122) (lf 35738356211759) (lf 140202833862871) (lf 3228003)) (node (lf 88521223381137) (lf 1630279) (lf 16175145161) (lf 13087473688))) (node (node (node (lf 9887797121270329483268) (lf 109962437656616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218125) (lf 62127843385361) (lf 8523751521)) (node (node (lf 118208171532435) (lf 1597564) (lf 118208171532435) (lf 118208171532435)) (lf 105015642742935) (lf 119311441666201) (lf 3506485)) (node (lf 1302559) (lf 140200686117023) (lf 6510338129) (lf 3539313)) (node (lf 1368227) (lf 57729796874311) (lf 132507057627309) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257607280e90001 0x257e02f80690029 0x99a4b0c49f098d 0x1d924b1c37306fa) (w 0x18c426249658f26 0x1aa43a184c58996 0x1312265c1290d6a 0xb8a4b3c54709d6)) (q (w 0x135a4b4c2d1018e 0x1e7c3a1496b8ade 0x1c0a4b7c72112db 0x25ce35a89718f3e) (w 0x31c168812505e2 0x25de14e809292eb 0x25e607084e70249 0x5dc0be833d02c9))) (q (q (w 0x25f64b686b492f7 0x156c21c497f898e 0x18fc26349818aca 0x156421c49838c66) (w 0xb4417849858ac6 0x1394259498781ce 0x3d426c4989893e 0x1e763cf879c9317)) (q (w 0x13944c6c0e70991 0x4824c7c49f0c8e 0xb8a4c8c1bb0182 0x36c4b34993817e) (w 0x2656197887892cf 0x24f446e81dd106d 0x26660eb8140932f 0xdc61b8837b04cd)))) (q (q (q (w 0x24224cdc5091209 0x1f9a4cec5090a0e 0x267e4ce87e10a06 0x26863a1879f0e6d) (w 0x1e3436349a38986 0xcb44ca46c78df6 0x20ba4d2c64f132b 0x5044d3c1ef03aa)) (q (w 0xdfc0cc49a98652 0x26b63cf87569357 0x19024d7c9a10969 0x1bea3c0c6a90f02) (w 0x13fc49346fb8f1a 0x141448344ff9212 0x234a27fc4ff09f6 0x208a4d4c8851352))) (q (q (w 0x5044d481ef03ae 0x26c61bf86729353 0x193a4d9c9710ded 0x18ec2d849b58bca) (w 0x26e61c58302936f 0x1d644ddc7930e71 0x127c27185810962 0x16044d687428963)) (q (w 0x5bc36382e6935b 0x26fe11285c2937b 0x53a4e0c3eb0b85 0x22ba19cc5150672) (w 0xb9228ac8df1372 0x136a4e1c6a10df2 0xcac3ed49c587d6 0x1cea4cac9950faa))))) (q (q (q (q (w 0x158426c49c78f1a 0x26ae0ea89aa9393 0xba2387c9710e1d 0x272e1cd87130df6) (w 0x99a4e6c5df0c9d 0x258c49249cf8572 0x16724e8c855123e 0x1a9436449d38926)) (q (w 0x1bc43aa87328d93 0xeca4eac259084a 0x1bca4ebc1d506fe 0x16c2379c2590d3e) (w 0x15c44c549d98c7a 0x107c225842093b7 0x27763c986f88897 0x277e39f875b0dfd))) (q (q (w 0x278e25a89e185ca 0x27962848501120d 0x279e3b4877d0e79 0x99a4f4c5b1096a) (w 0x1a243f849eb8706 0x12da4f6c64f132a 0x1cfa4f7c2e70c7e 0x7bc44a49f18eb6)) (q (w 0x7bc46749f39142 0xb1412a49f59232 0x78c0f088d293ef 0x7f40ff825093f3) (w 0x27f62b084dc93f7 0x27fe4fd85e310d5 0x962500c63f0969 0x1a6e34d86f18de2)))) (q (q (q (w 0x1672501c5391309 0x159c2cd4a058a3e 0x14642cb4a0783ae 0x114c1f484389413) (w 0x282e2ee84230842 0x11b428b84530871 0x1472506c59b0b3a 0x209c00a415782ae)) (q (w 0x14bc0b7481b9036 0x7fc1828844904f 0x95413d8626941f 0x3b400a4a118bc6) (w 0xb141294a1381ee 0x284c4634a158bc6 0x1bec3ca4a179206 0x24141f589168df7))) (q (q (w 0x234250cc4f509e2 0x24c41968a1b8d12 0x287e0258422943b 0xfac3f28a1d0c9d) (w 0x287650c84e10b76 0x288648984ef1245 0x288e3f084ef0fc5 0x52512c36305dd)) (q (w 0x233a513c0cf019a 0x1a244664a298d12 0x288c1968a2909de 0x286450e864f1442) (w 0x248a50cc4e10b76 0x1384327832d1452 0x1e4c36f4a1d8fc6 0x8fc515c6f91447)))))) (q (q (q (q (q (w 0x82415585cd05c2 0x28be0678142945b 0x1b86370878d0e25 0x286427184eb1439) (w 0x146c2b947138b76 0x6660d0819908da 0x1c2c26686a70e99 0x286631f82e28ae7)) (q (w 0x28763d1878d0e8d 0x1a4a518c0590f51 0x43768a338f16 0x4519872e946b) (w 0xb441704a33884a 0x28e63c5872e946f 0x190c51dc5450985 0x1ce43c98722947b))) (q (q (w 0x952520c407147f 0xb44177406b80d6 0x1914522c30b1487 0x292610485b0948f) (w 0x16b234ec69f0d39 0x1d94257869f8c76 0x1d2a525c6a10e72 0x293e3848a4d8eb6)) (q (w 0x82411f4a518986 0x291a52ac5cd14a7 0x3242594a4786c6 0x19ec3f84a578a56) (w 0x8242e785b094b3 0x29761b783ae94b7 0xfd252fca590fe5 0x18a44f684cf0826)))) (q (q (q (w 0x258c11682bf045e 0x1a143ed87ef06f2 0x1240ff83c30d12 0x27b6149846d0fda) (w 0x1f6c073837f0f9d 0x1a943848a4505ee 0xd6c32384c30e96 0x27b43384a6185a2)) (q (w 0x297c2de85bb0cde 0xae450849ed8fe2 0x105434289631152 0xc24189864f112a) (w 0x1d2c352870905ea 0x127c32380e10986 0xf7c1e183f5113e 0x229c1ad846d0a7e))) (q (q (w 0xcac344889494bf 0x224c52f84cf0c9e 0x1c4c2de85bb042e 0x1240ff8293045a) (w 0x23541e588cc94bf 0x25a425c834d14c7 0x1c0c35486f70e6e 0x18fc31880c705de)) (q (w 0x299e34488ae94cb 0x25a406c834d1045 0x1a9438186ff05da 0x12cc39b873f0d52) (w 0xcac53382d114ca 0x133c2b8864f0612 0x1c4c2dd821707d6 0xa4c116835b0a52))))) (q (q (q (q (w 0x297c063804903fe 0x23441bf882c94cb 0xbb4323834d01b2 0xc3c16882ef12d2) (w 0x1cdc354870306b6 0x29a639f86a50dfe 0x259c410837f14cd 0x1aa43a18a691172)) (q (w 0x105412a4a678e6e 0x258c19582b90c9e 0xb941a6820111a2 0x1c0c35486f712d2) (w 0x24b445c830f05de 0x12cc318863f093e 0xf7c1e183f514ce 0x31c1ad846d0a52))) (q (q (w 0xa4c1168a5f14ca 0x16ec024821703fe 0x191c2614a5f8e26 0x22f42fa88c294cb) (w 0x299624f8a6494cf 0x27b42de8a5f0ce1 0x11942ff843894bf 0x29a61e186290c4e)) (q (w 0x297e2de8a5f0cdd 0x1892535c49f0965 0xbe43384a6d8bfe 0x18a413b862494df) (w 0x1a1434488da84ef 0x104c21b826704ee 0xe0c1c5850b0aea 0x19c423684cf06f2)))) (q (q (q (w 0x8a4537864f0cde 0x16ec0ff857b14be 0x133c3374a5f8b7a 0x293c26244cf8c9e) (w 0x261e323898694e3 0x18143134a73861e 0x9241c7825d1242 0x181253ac2930656)) (q (w 0x248453bc62504ee 0x10dc53a864f0826 0x11b42ba83f50856 0xa4c11683c30cde) (w 0x99a53ac04903fe 0x29e648f892114d2 0x24841338a6d0871 0x9243278413123e))) (q (q (w 0x11b42b683f514f2 0x8b453a83850cde 0x7fc2bd83c30526 0x8b21c2c4bb0092) (w 0x19c2536c28d0492 0x104c13b4385870a 0x247c285892104ce 0x19c417c83830c9e)) (q (w 0x15ec25d83850452 0x1a142de85bb03fe 0x133c48b438594be 0x8b41958a2894eb) (w 0x7fc338829305f2 0x297c1c28a750092 0xbca1c2c5bd0b76 0xb442628a29949e))))))) (q (q (q (q (q (q (w 0x1d6c3944a4f81c2 0x1afa53ac6e514bf 0x19ec49246bf8d4e 0xdc253dc38514f3) (w 0x7441da83b306ae 0xdc41aa83ae94fb 0x29f453fc2b904ce 0x74453f4a8183a2)) (q (w 0x2a0e33d88ac94ff 0x1ff2542c3cb095d 0x271c3ca4a878182 0x2a2634488de938f) (w 0x1a5634a86930001 0x9ec1da809b04a9 0x113c302849b04fa 0x18a4313841308ca))) (q (q (w 0x25542bd868512b2 0x9ee34289588137 0xcac327809b058a 0x2a242dd867b0b7a) (w 0x8244a4409b8cf6 0x24541e589489517 0x127c49983eb151b 0x1a9439f84b90966)) (q (w 0x2a3e54582e50dfe 0x1022545ca8b05c9 0x2a3a548c4b9147e 0x2a3e448831b018e) (w 0x24c1b781d10341 0x99c41c80d30a7e 0x259c26484c30592 0x104c499862904ee)))) (q (q (q (w 0xf2c48a83eb07d2 0x197c1a985b3102e 0x1bfc4a4820905d2 0x1a9432787430ed2) (w 0x8a419186a90d46 0x231c39b873d0e7e 0x18f431f82d10966 0x1a144ac8a8f0c66)) (q (w 0x255418d868911be 0x1240ff83df1122 0x14a438985bd0b76 0x27b406383850136) (w 0x824494409b94f6 0x1a9651187388d47 0x288e149828d0759 0x1ce4172863f0965))) (q (q (w 0xa341d84a7b8df2 0x19ec04d4a8f8526 0x18a422786048137 0x173c2064a938c4e) (w 0x26c1c28a82952b 0x242c2fa89108137 0x2a0e02a8128870b 0x228a54ac05b1529)) (q (w 0x22d254bc89b0796 0x1b9a54cc8bd0796 0x1a9c38546e78d4e 0x2a6e11182668e17) (w 0x2a764888a5b1119 0xb9254fc15302f5 0x2a86063830f05a2 0x242a353c6a70e01))))) (q (q (q (q (w 0x962551c3d3079a 0x290425c4a35946a 0x25242e5847b0796 0x101a520c91512b2) (w 0x1bb412c4aa588f6 0x2a9e2e789448ddb 0x1092554c1a30255 0x1df43bd4aab8e5e)) (q (w 0xf2c2e58406955b 0x22aa558c47b155f 0x15b43374ab3818e 0x2a4c12e8a69071e) (w 0x92446e868b12ae 0xa4c17c822d0656 0x25444ad84cf0ce2 0x16f42dd804903fe))) (q (q (w 0x15b63c986b68493 0x25943914a698df2 0x2ade1558a54956b 0x1be439c8a0105c9) (w 0x2aee06088069573 0x224a55ec9650dbd 0x225255fc3190626 0x2afe55f88af061e)) (q (w 0x25d2560c0c705c9 0x2b0e32280d906d6 0x1aec562c77d0e4d 0x2a1e0638a86958f) (w 0x2b2602d80570f65 0x2b2e32280d905e9 0x2566c9bb0d6d 0x251a567c68f0d1a)))) (q (q (q (w 0x922568c9130796 0x15b455c4ad38d06 0x31c1e582090256 0x15b602d88ab128e) (w 0xc0c0d88377106d 0x223c327856d09a6 0x1c4c2dd82250646 0x2b4c46e83eb1226)) (q (w 0x96c195822c95ab 0x1f241648a9314fa 0x6c40e38815106e 0x2b5e4a881ff037a) (w 0x17fc1da81d90935 0x189c3148a9304fa 0x223c41b832b058a 0x22ac56b856d1586))) (q (q (w 0x23144a889130af6 0x16f42dd804915aa 0x9241f883eb0e26 0x126e4ab8ad311ba) (w 0xc6c4628225111d 0x126c455856d861e 0x2b2e1b58aca8937 0x92624d867f0491)) (q (w 0x22ac24dc209128d 0x27b404d824895a7 0x1a8439c84b28493 0x2b5e4b686f695ab) (w 0x3845508ad98992 0x1b8a56dc49f0c8e 0x2b7e35d8add8efa 0x28ec29f867712b5)))))) (q (q (q (q (q (w 0x1c4c2de83df0986 0x190c338895a9477 0x181422c8a9e95c3 0x125c13b862504ce) (w 0x1c5c1eb8ab712ae 0x20dc0e7868d0d1e 0x205400089130f92 0x15406b80db0686)) (q (w 0x149c00e805b009a 0x4941748a570a3e 0x1cdc53d8ab90256 0x1a8435a86dd0dee) (w 0x28ec3a187450d52 0x223c46e81c915c2 0x894114832305f2 0x7fc1ef8adb118a))) (q (q (w 0x1c4c2de85bb042e 0x127c47e886d12a2 0x25f426442f9818e 0x127c32380e112f2) (w 0xe2c5708a3a8d1b 0x259c41b8a3d12b6 0x1a34462849f0b7a 0xf7c38980c70392)) (q (w 0x1a8651484c88d1f 0x259e32380e105a2 0x237441b8377075d 0x28ee0d181c90362) (w 0x256c53dc68311b9 0xc0c41b838b06ee 0x28ec09280d301b6 0x1ad437b82e90686)))) (q (q (q (w 0x1aa606387430d52 0x237451dc3790ce1 0x1aa451e868f12b6 0x8944478ad305f2) (w 0x22ac2b68967118a 0x85c1ef8931093e 0x9244f687130b7a 0xbe63538ac08493)) (q (w 0x15b62598acd0249 0x2b02347cacd0965 0x22b2354c1f503f2 0xc6c45649ed861e) (w 0x2ae618d8894953f 0x1ae2124c09b0491 0xd8417a46b98f1a 0x7fc5364ae18c8e))) (q (q (w 0x2b8e24f8a3c94db 0xbb617a863305d9 0xbd646883231171 0xb92319c0db1041) (w 0x191c5274ae594d2 0x8242e78242949f 0x92404d892295cf 0x92602d8ae68137)) (q (w 0x2ba644185451121 0x16c54a8a7515cd 0x2bb60a880b095d7 0x11ec2f9862512ad) (w 0x1c843b184070b6a 0x173c57187430f3e 0x251c4ad8ad30796 0x248c4988913111e))))) (q (q (q (q (w 0xc5c4684aef8cde 0xc5c4404af19106 0x1dac2da4af3919e 0x11945774af58eb6) (w 0x193c28083f508da 0x16ec02483c307be 0xc9c11287130b7a 0x14243274aef8136)) (q (w 0x16ec04d832715ef 0x2ac445a4aef95de 0x1d6c3838729148e 0x2adc37186e50efa) (w 0x1c0c3cf86dc8e53 0x2ac603980a08e07 0x20da350c6470d41 0x1a8406980e70332))) (q (q (w 0xa54149830d0ce2 0x7fc10b822d111e 0x2314168804907be 0x29fc41b41999262) (w 0xbdc1ad836b0766 0x1cbc3c5869312ba 0x149c06588dd084a 0x12d452388150a42)) (q (w 0x1cdc3848a57095e 0x1d0c3a5879f0eb6 0x11b4337895b15c6 0x244c1fa83cb08ba) (w 0xcbc111864f0a12 0xf7c0ff82170332 0x16f42dd80490786 0x21b404d87130af6)))) (q (q (q (w 0x251c4a8894f11fa 0x231432388ab05a2 0x248c498849f15de 0x20540f088dc8333) (w 0x1cdc3848a57148e 0x1d0c3a5879f0eb6 0x193a17bc49f15c6 0x8b4284845d865e)) (q (w 0x19c4236829307ea 0x66417b895b0cde 0xf7c0ff82171262 0x16f42dd80490786) (w 0x2314455809b0e26 0x256a0ccc92315de 0x2a4c33889570e52 0x223c46e825b0526))) (q (q (w 0xcbc1968a6d045a 0xfac280864f0612 0xf7c0ff82170332 0x1c4c2de85bb0092) (w 0x254457788ab0136 0x4fa0ccc923128e 0xd8452242f78166 0x1ca614a80928d27)) (q (w 0x142419780790285 0x1d2e1638ab08e5f 0x2576344867b11bd 0x22b440b80c91481) (w 0x29e4520c5290cf6 0x2902558c3df06aa 0xd5c520ca7907be 0x2ac62198ab104ce)))))))) (q (q (q (q (q (q (q (w 0xebc19f8a7f0721 0x289c0f08179076a 0x29dc4ae8ab11482 0x11b4232853b0cde) (w 0xfd421984270862 0xcbc32785010a12 0x1241e181ff045a 0x1c4c2bd85bd0b76)) (q (w 0x220a1c8c1990136 0x19ec13d453b8d46 0x11943378a7704f7 0xfd4219842708da) (w 0xc9c32785010a12 0x16f42dd80490786 0x662351c1990136 0xcb454447138cf6))) (q (q (w 0x18a413d4a418c9e 0x140428483f508ca 0xa4c33887131482 0x6643518391051a) (w 0x16ec02483c30136 0x2a4c4ac409b8b7a 0xd34168825b145a 0x224446f895b1292)) (q (w 0x29b445688c7045a 0xc24193832f065a 0x24fc4aa85070c9e 0xfd20ccc1ff042e) (w 0x133c284866f08da 0x8b21c8c3c30c9e 0xa4c1c88327065e 0x1240ff81990ce2)))) (q (q (q (w 0x8b414986708333 0x259a1c8c04903fe 0x225445786a3893e 0x1c4e3ed88d1119e) (w 0x22ac4628a4f1261 0x1a1c4614a418fe2 0x1f8c24f8a6094ff 0x24ba530ca7f149e)) (q (w 0x227a530ca610d0e 0x1f5c44e88930d1a 0x1c4e3898a4114c2 0x1f5c44e84e7113d) (w 0x29864d982e29483 0x3841a68a7f95c2 0x22dc467882b05a2 0x39c53f4ab189ce))) (q (q (w 0x26543e782d1069a 0x29fe1848ab10fb2 0x29fc497868711a1 0x24c4273892294ff) (w 0x1c4c5208a7f0fe2 0x68c00a80b10166 0x282c211859d07b2 0xcfc54989850916)) (q (w 0x44c1c7825d04ca 0x85c28185590ace 0x19c411783df03fe 0x19bc23683f50a7e) (w 0xe44111832b0496 0x16f42dd830914da 0x293a132c0490786 0x249c450891909ce))))) (q (q (q (q (w 0x14fc13287e71176 0xc241ef82170cde 0x2422132c5bd0136 0x157c3f3891909e6) (w 0x25cc09243d98cde 0x3640d780c705da 0x22ec45088d31232 0x19bc2b8855f105e)) (q (w 0x1c4e338835b042e 0x1f9c505c55f0cdd 0x9941f583d90e26 0x26c2de83910656) (w 0x9962de8a6f0612 0x9dc4e582ab1275 0xc6c104834d035e 0x2214469882f04ce))) (q (q (w 0x8941bc838b0706 0x24e4149835b03fe 0x22ec1878a4e84ef 0x24f449a80c704ee) (w 0x267c49388a11232 0xfd41fb84130a06 0x19c4337853f08da 0x99432784cf09c2)) (q (w 0x1241e183df042e 0x99604d85bd0b76 0x127c27389671159 0x24cc32789250612) (w 0x9de1ef83eb0a06 0x24cc06989c91071 0x18c424f82f30d26 0x1d6c382873f096a)))) (q (q (q (w 0x25a437c86ff0f26 0x224419588df069a 0xf2c27980c715d6 0x193c4ad8949124a) (w 0xb4413b891507be 0x24cc351892484ef 0xf7c13b84e109f2 0x1fcc49f88c7115a)) (q (w 0x26c0cc8265042e 0x231c4f685bb0b7a 0x26c0cc82650fe6 0x2baa13bc5bb0b7a) (w 0x252449289150796 0x2a7c32784e10a06 0x115450f823c8707 0x18a43128a77053e))) (q (q (w 0x92448a43918926 0x1b7c55b89590722 0x31c17486f90f26 0x2524492834d0412) (w 0x237c4aa864d12b6 0x2a7c45683830646 0x24fc13b82251122 0x85c0cc82650fe6)) (q (w 0x26c2de85bb07be 0xc9c07983028333 0x99631e85ae8493 0x1c043b3827785ca) (w 0x1e6c3ca87150f1a 0x18a422786268707 0xf66273868c8723 0x9162e8805b0489)))))) (q (q (q (q (q (w 0x432209c4d7113d 0x2622227c011001a 0x258a22ac0c10a66 0x133e1d783b5057a) (w 0x48a2dec5330965 0x2874335468d959a 0xc08646a392c2 0x181c35146f9800a)) (q (w 0x171c520889d0ca2 0x12ec069831b1156 0x1a8e2a98643022e 0xd6c380c3011125) (w 0xc5418d83090d46 0x224c1bc88ac8d47 0xc243518701112a 0xb3a351c3150636))) (q (q (w 0xecc1d7829104e6 0x1d9e51f84108e27 0x1c0444a83771125 0xc6c18486a3103e) (w 0xc1444946a3862a 0x30434684b492cf 0x1a8c4b3468d834a 0x1a8e18a831b0612)) (q (w 0x185c4b3c55d09ad 0xde41ba85d30c92 0x171c4538895113e 0x1a8c44987010b86) (w 0x1a8e18a831b0612 0x174c4f6c6791151 0x22b450fc8ab143b 0x13e432784d70abe)))) (q (q (q (w 0x28fe18d8309113e 0x136a527c55709ad 0x157c3394a6f8202 0x26842594a7f86f2) (w 0x1543df4a9f92c2 0x1cdc2594ab180b6 0x2a1c3a185330f3e 0x2274520849f12c2)) (q (w 0x2b863fe84bb022e 0x154c1ab8aeb9156 0x22b413380db0c86 0xddc1bc836f103e) (w 0xd5c1334aef914e 0x19cc4564af986aa 0x22a257dc53f0aa6 0x198c33885f50c16))) (q (q (w 0x18b43218795115a 0x2bec39d8ae10f1a 0x127c54385330966 0x22ac451889d1482) (w 0x1ff41a184bb022e 0x34c0ff88a715f2 0x2bf62b3867295f7 0x224399828b0d35)) (q (w 0x17e42fd819f084a 0x152c2a786670cd2 0x1e5457086630a7e 0x1cec3c9878d0dea) (w 0x2a1c29984b30e72 0x228c44e8a41093e 0x225c41f84bb022e 0x194432187fd114a))))) (q (q (q (q (w 0xcf44558afd115a 0xecc13982670666 0x34c57d881f03ba 0x2bbc1a182170606) (w 0xc240ff88a715f2 0x592145c2290636 0x9d40ba817d0a6e 0x27b213ac1e9076a)) (q (w 0x2b840f483b5057e 0x36c2a986431156 0xdbc40f88ad04ce 0x199e453837706f2) (w 0x2a1c347c68f0245 0x22745208533093e 0x1ed406d80551156 0x7740f887fd103e))) (q (q (w 0x199c1d781a303d2 0x45c184828b1446 0xa2e25d81ff0636 0x208a34dca630969) (w 0x145606980db0a2a 0xc6c51f828b1129 0x7a41da46a38d46 0xc6c35188928deb)) (q (w 0xc6c44946a3862a 0x29fc44f4733862a 0x1cec14583008e77 0xc2439988ad06f2) (w 0x12418247958636 0x2ad420649ed808e 0x210457786669447 0x2874327466786ea)))) (q (q (q (w 0x199c44f84f9143b 0x193a380c8ab0e02 0x16ec44f8a3f89f2 0x1a8c39983090516) (w 0x1e5439987010636 0xa2e18a831b0612 0x2ae2351c96f0819 0x1e343bc428b8516)) (q (w 0xd4c29989ee8e03 0xdd457c47338192 0x29723bcc3b3076a 0xafc15b826715f2) (w 0x271c33147958ef2 0x17e452ec4b713df 0x279c2d64ab987a2 0x229c4c0881e95c3))) (q (q (w 0xafc1b849819132 0x166a577c3af076a 0x15742cd4afb8ac2 0x14e42ce4aff890e) (w 0x155c29b85969603 0x24142ef89209607 0x2c1e0388a2e960b 0x2c26463830d1159)) (q (w 0x2c2e455830d1189 0x2c3645e830d1145 0x51c045808d1469 0x69c0c4818b0292) (w 0x5264d084ae811b 0x2c3e2998a3592c2 0x85c30383df0b8d 0x11fc12086230816))))))) (q (q (q (q (q (q (w 0x280c2ce4b1180b2 0x181c3374a038b36 0x11d42488623130a 0x1edc33c8b091406) (w 0x1bf439987ff1622 0x1b7c39187770e7a 0x1d943b487930efa 0x230454c8a670b6a)) (q (w 0x22dc46188b51166 0x280e586830d0412 0x191c208896f098d 0x207c24f84e501ce) (w 0x14fc2af8567113e 0x11343da859700b2 0x1cf4257496f8922 0x227c3be849f09ca))) (q (q (w 0x16dc31184d70ef6 0x165c337851f0c0e 0x147c0a4477b8b92 0x39c323859d098e) (w 0x25bc40f849f09ca 0x157c4c28567113e 0x22642e4877b0a7e 0x19e45844149914e)) (q (w 0x28d20a4c8930292 0x127c27280e70c8e 0x281c2af881f113e 0x14fc28f86791612) (w 0x52423a859b0b3a 0x224c44d8a970bea 0x2c34501889d1152 0x174c2e481ef1616)))) (q (q (q (w 0xc24283864f0bb2 0x19c42dc83008293 0x19e445645b986f2 0x25be45588a90ef7) (w 0x14cc3be873d1311 0x50c40b87690166 0x17d44af8af90b6a 0x255449982090796)) (q (w 0x261633c89491206 0x13943218b0f1025 0x256457c83cb093e 0x26144a68945125e) (w 0x280e33c8914930b 0x24924c2c9851222 0x2c3e4908a358cf2 0x3244d74985930a))) (q (q (w 0x13943218815098e 0x256c57c83cb093e 0x248c4a389131262 0x20da4c2c98512a2) (w 0x2c4e498895b0aa6 0x2c562a986791069 0x2c5458bc679125d 0x2bd657a873e962b)) (q (w 0x262410483cb0bea 0x249448a89491266 0x2cc5898b1512b2 0x165c04e851f0286) (w 0x25bc4c2853f0b36 0x34c07680fb059e 0xc0c13981ff0452 0xecc1d782490602))))) (q (q (q (q (w 0x174c2e481ef045e 0x193c0a485b90bb2 0x1de2124c3090a0e 0x1f2c40b8985857a) (w 0x1cf437e8b110e66 0x1df436f87230eee 0x16d43b287690f26 0x8241e585f504ce)) (q (w 0x24544a4887312aa 0x99a58ac959124a 0x19e44a64985930a 0x1cf437e87329633) (w 0x2c6e4ef84b68e67 0x2a7431e863b05ce 0x324399877d0ed2 0xf2c33c88130a66))) (q (q (w 0xc1254ec22f0412 0x3ec2ddc4db0b76 0x2c7e33c8944963b 0x2a7640983531539) (w 0xc2458c8679130a 0x2c8633c8910930b 0x24824c2cb1f130a 0x26164c28b238cf2)) (q (w 0xc12592c67910d5 0x1f2593c21701a6 0x4fc182803f0046 0x2a744884b298282) (w 0x171a54ecb230cf2 0x23dc21783c30c2e 0x99c57c82749657 0x2a7654e8b1e965b)))) (q (q (q (w 0x2c6454e8a271659 0x3b407b82ff1656 0x2c5459289851652 0xddc0f78309045e) (w 0x2324c2c37506de 0x1f2440a878d0d9a 0x257c59680170e8e 0x34c0768a1312c2)) (q (w 0x21b40f78143027e 0x20dc47f894f11fa 0x21bc4a8826704d2 0x18d430d866a811b) (w 0x1e843b585b514b6 0x1ce439f87930eb6 0x127c04680b3096a 0x2c4c1e584e50c86))) (q (q (w 0x251c489893112b6 0x26144918ad312ae 0x16e42ec85d30b92 0xdd41b7837706b6) (w 0x193c0a48b1d0492 0x16e44b783090a0e 0xc2432785d30292 0x3b44af408d8a0e)) (q (w 0x2cc0f18143027e 0x2c4425a88010f72 0x1c8c3bb873d0e66 0x1da43c9877d0dbe) (w 0x16d424f84e50eca 0x8241e588d10bea 0x2c7446e88cf112a 0x17242ec88d5119a)))))) (q (q (q (q (q (w 0x212446585070c9e 0x1da20a4c08d0612 0x186e39982498efa 0x8e0a08023027d) (w 0x236a3d0c5d30c9d 0xc2428387a10292 0xc3444a4149811a 0x2360468149115e)) (q (w 0xeca0a4c7010e49 0xaf41b84701851a 0x99a392c3af076a 0x19e43f9495f867e) (w 0x174c2dc87ef12df 0x1f5c3f8830d0fb2 0xa3c4af49858612 0x1de40bc82bd075e))) (q (q (w 0x1ea428f80b303d2 0x2c4425784b50f9a 0x1c8c3bb873d0e66 0x1da43c9877d0dbe) (w 0x1f4c2fa85b50eca 0xf2c2e782090fda 0xdd415f82668ecb 0x1dde1d783b506de)) (q (w 0x85c4afc3df0b85 0x1c9c120840d153b 0x1ccc02c877d0dc6 0x7a40f887cd0f52) (w 0x127c3b287ef0eee 0x267c3f285cf0796 0x261432784e109f2 0x1fc43f487e30412)))) (q (q (q (w 0x1f643f687d30af6 0x1b8e18487d7061a 0x1d6c31e86ff05cd 0x12bc3b4873f14b6) (w 0x1ccc29980c90efa 0xc02393c2090796 0x2be41cf87658452 0x1c9c3e681e90ef2)) (q (w 0x13e44cf87e5093e 0x1fa43f1864f09c2 0x1f4c2bd89850fe2 0x1f5c18687d90fda) (w 0x1f6c37183430612 0x99a371c28b011a 0x54c1a0498586de 0x2c561bc83009623))) (q (q (w 0x104258cc0410b85 0x1a740004b2988fe 0x2cae02c84108d3b 0x2cb61a1835b075d) (w 0x20d2597c22b0609 0x282598c8c301ce 0x182c33840918122 0xe261c489ea8143)) (q (w 0x12d425781690311 0x1e7c3c687370d9a 0xf2c26387430e8e 0x13620b4c49f09ca) (w 0xc08a47438abe 0xaa43e34747800a 0xa540d049eb8556 0x1fba14ac387060e))))) (q (q (q (q (w 0x255a183c7a9055a 0x10823d4c7c9055a 0x43a599c4930baa 0xeca087c1130016) (w 0x2582089c1dd06e2 0xff425a4b3589ca 0x2ce629f8596966f 0x16f259dc553103d)) (q (w 0x127c54f4b3d8192 0x1a1c3d088a8953f 0xc2459fc8951156 0xab43d088da9683) (w 0x2d0418b808d0f72 0xc2428381ef03da 0x2d0e15688da9683 0x2cfa5a2c3090f41))) (q (q (w 0x1c9a59fc3090a0e 0xd4c24a88cd09ca 0x33c01488010146 0xa624f80690286) (w 0x13945a3c3530e4d 0x1d451388cd1002 0x4fc0a08305007e 0xab43dc80291426)) (q (w 0x127c14f8b4511b6 0x23446588dd11aa 0x8bc59f831715e6 0xa618485071682) (w 0x284e4558a1d1159 0xa7c1d983790a0e 0xa41848393011a 0x141c5a24a1d9682)))) (q (q (q (w 0x2bce2ec864e944f 0x2d261848b3f8a0e 0x1dac208861f0b69 0x1cfc3c9875b0e46) (w 0x205406484b50e72 0x244c3bc84e50796 0xa7c4a8894712ae 0x1c9c409461f893e)) (q (w 0x24444a2877909ca 0x127c1da8343129a 0xecc1bc8a028e7f 0x2d2e33c89489407) (w 0x19e440b4b4d8e4e 0x2d4633c8954969f 0x13945a68b4f0ef2 0x2d2430f873f1406))) (q (q (w 0x193c2e4849f144e 0xde411b82390a0e 0xa7c1da83430766 0xa41848393011a) (w 0x1b3a30fca1d1682 0x141c3d046cf8e2a 0x248c4928b230e7f 0xa7c1d983790c3e)) (q (w 0xc240148393011a 0x2c7432740299682 0xc2444f861f8a0e 0x187c5784a038052) (w 0xa4184822f1406 0x289c58b89329407 0xa7c49883b306f2 0xe4c0f7808d0c3e))))))))) (q (q (q (q (q (q (q (q (w 0xa618480291406 0x14cc2fa8af5095d 0xd5c3fe8b0d152e 0x22ac33c8b0912c6) (w 0x127c59f889b09ca 0xed41d98237114e 0x22a444a8309053e 0x15ec4f9823b168a)) (q (w 0x224c188808d0a0e 0x19ba188c89d0052 0x157c30fc4d70b6e 0x289c45486791612) (w 0x193c188889f1616 0xc4601485070612 0x1ffa501c51f1671 0x1df44b1873306ae))) (q (q (w 0x16d433c87691612 0x299c45b8b3f1532 0x289c4618b0b161a 0x8ec0f783b3076a) (w 0x22bc460829f046e 0xc4418b830d011a 0x2732014c3090052 0x1154455408d8a06)) (q (w 0x1e4c39c808d1136 0xab409188a90d6e 0x1ed43fe8a8701b6 0x7740f881e9103e) (w 0xa2c11c83090346 0x8de273831d112a 0x224c18486670765 0x2254145829f062a)))) (q (q (q (w 0x8dc01487d7063a 0x8de01487d7113a 0x227c39d84f91425 0xc5444a8893046e) (w 0xa418487d7063a 0x1fc45a387e8846f 0x1f3404687e109ca 0x1b8c0f881e9060e)) (q (w 0xc5c3ed87e3093e 0xa411b831b0612 0x138439387e88473 0x1fbc0468b450fc2) (w 0x1f343f987f10cf2 0xed43bc83790686 0x1fb424f82390766 0x1f643f186e3053e))) (q (q (w 0xc2418b87db061a 0x8e611b80290636 0x1e8411dc6790fdd 0x13e453f87f10fe6) (w 0x1f6c3ec82390fca 0x8dc18b831b061a 0x2c92014c3090052 0x2c54439886f144e)) (q (w 0xc3442487d3108a 0x7fc42083170636 0x2cca014c3090052 0xd6c339423787de) (w 0xa2e31c82f10473 0xf5c2128a390e31 0x20dc07388c48623 0x204c2de89568ccf))))) (q (q (q (q (w 0x11ce23989768dc7 0xfd2021c0430e51 0xf041ee43f58786 0xf6e1e083da87bb) (w 0x185a116c1ff0459 0x17bc30046178be2 0x180e2f786028c03 0x84a302c5ef0c09)) (q (w 0x7f410a421383fa 0x179e2f385fc842b 0x87210fc1f7043d 0xee41eb421d83ee) (w 0xf961dd83e487af 0x18221eac3b907a9 0x17ac2cf45e98bd2 0x83e0fa820e8b3f))) (q (q (w 0x285a2fec30f12d1 0x138c571460990e6 0x1c9e3228a248e33 0x2842394c317156d) (w 0xf0450647398576 0x1cee1878ac28783 0x1c9228ac0e10a29 0x14c455c472583b2)) (q (w 0x25a618789748ed3 0xa2a4bac3171459 0x97413a428b8c5a 0x18b634c800084eb) (w 0x2348c6910001 0x1aac01c40018d2e 0x2a635980a88073 0x96234bc6e904b1)))) (q (q (q (w 0x1bbc12c46998dd6 0x1aae396842484b3 0x1092359c7310849 0x1d7c2cf44258e6a) (w 0x167e3b0859e8dd3 0x1902375c7830c81 0x1e2432046ef8f0a 0x19063c386408e5b)) (q (w 0x1baa054c79f0151 0x1df401c46eb8f26 0x1bbe3c686ee8073 0x1b2a35ec75b0d79) (w 0x1e3c34b46cb8e2a 0x1a463c886908d2f 0x1aaa34cc7910d31 0x1e2c35646ab8f22))) (q (q (w 0x1b563c586d48d5b 0x1c6a36cc78b0db1 0x1e2c37447158f16 0x63ba80008dd3) (w 0x1aca12cc77504b1 0x1d5436246b38eea 0x1c6e3aa871c8d8b 0x52316c7550c59)) (q (w 0x10bc00a471d91ee 0xede1db8014885f 0x521e1c3c30029 0x10d400a44298852) (w 0x1cc643e8014886b 0x5239ac8f30029 0x239c00a475591c6 0x1d7e46580148eb7)))))) (q (q (q (q (q (w 0x523b0c8ff0029 0x23ec00a47759206 0x1e0e47580148efb 0x523c2c8b30029) (w 0x23bc00a47878fbe 0x1e2e44c80148f13 0x523c6c7bd0029 0x4c21c4015900a)) (q (w 0x1e3e42684388027 0x10e2004c0090871 0x219c3c7400f801e 0x1c76433871c8873) (w 0x167a1dbc84b076d 0x7ec374459f83f6 0x1cc641e87308dd3 0x1d5239ac8610e69))) (q (q (w 0x21543ad475590a2 0x1d7e424875e8eb7 0x1dd23b0c86f0ec1 0x21ac3be477590e6) (w 0x1e0e42c87828efb 0x1e1a3c2c8450f09 0x21743c447878fa6 0x1e2e420878a8f13)) (q (w 0x523c6c7b10f19 0xd5c13a40158ff2 0x9de104827684eb 0xd844c3870f0735) (w 0x1e3e10485b48e1f 0x1e4610489d905c1 0x205211bc065046d 0x1e423c9c34b069a)))) (q (q (q (w 0x16ba3c8c9dd12ca 0x164123479f92ca 0xbc23d8cad31226 0xbc23dec36101ce) (w 0x158c00747df8e16 0xf8c34a48058ab2 0x212626384c5094e 0x213641483611169)) (q (w 0x1c3e1a5830b0e1d 0xc2c1688a61130d 0x8942e0486786c2 0x22662b889b090fb) (w 0x18d437e82490b5d 0x232e1be83b29167 0xebc15a82bd1309 0x128451948e3876a))) (q (q (w 0x30425c48e78946 0x23be23d841091d7 0x4ac479cacd0971 0x23ee29580c111ef) (w 0x27744dd8a0105c5 0x240e10b823e91ff 0x25de15e82b504cd 0x4aa4c2c0d50d29)) (q (w 0x7d411f40bd817a 0x1afc3bf49d983ee 0x280616c82f08eff 0x1baa506c3770605) (w 0xdfc4104a118b52 0xde441c4a13918e 0xbc2509ca1306ee 0x25c4259863f0c62))))) (q (q (q (q (w 0x49435b86b51376 0x73c4004a1781b2 0xf9c4b541cf8f72 0x1dfe3bf8622943b) (w 0x2400780130ebd 0x16c1e58410944b 0x28ce10d82f2945b 0x2554004800f0ee9)) (q (w 0x20403680a29473 0x246030809094ff 0x7d40fd85af10bd 0x261606e8984956f) (w 0x135a55cc05b0251 0x7443d64ac387d6 0x4243ba4ae383ca 0x2bd606c82f095e3))) (q (q (w 0x16b2585c6cf0311 0xefc47888fd0bea 0x9643864b0d8772 0x12ba12cc33506da) (w 0xbba19ac3bd0772 0x7d41214285850a 0xf44525436d83ee 0xf44473470d8bf2)) (q (w 0x239e19a84b30972 0x2c5e4ad8571106d 0x256448a85d51381 0x2c8e30586289383) (w 0x16d2592c3790759 0x20da223c443088e 0x29c2594b338716 0x3c39a40a7816e)))) (q (q (q (w 0x91a59cc0090026 0x91a59fc20b00a6 0x2d160958b4195be 0x28925a6c60b0b89) (w 0x11045254a2591b2 0x2c5c4d8443d887a 0x1eda220c95b106e 0x256258bc8c30592)) (q (w 0x1bc25a7c7cb0592 0x1e0a150c2a1054a 0x24b40098009001e 0xfb408484da96a7) (w 0xfb625084ae8213 0x10425aac9630ce5 0x198a5abc6bb158a 0x19c25acc5af0c6a))) (q (q (w 0x19ba5adc2bf12c6 0x11c0854b5d8c16 0xbb25afc4d909ae 0xe6a4b9c12912e6) (w 0x2af42d846e18dc2 0xdb60fa81fb06da 0x28e64aa80131471 0x2d8648085711049)) (q (w 0x2a9a5b1c6bd0241 0x2b7c0944aa78ba2 0xafc15b826695bf 0x2d9e0f283b496cb) (w 0xed25b4c7590b01 0x3c3be4b6b8592 0x10825b6c94d0026 0xf7420f406180c2))))))) (q (q (q (q (q (q (w 0xa5c1164b6f8896 0x106a5b8c5c30b7e 0x106a013c421004e 0xaa45a14b7387ba) (w 0x2dd634489569687 0x1a1446d4b778d16 0x2ddc5bdc8dd16f3 0x2dfe29f8b5c96fb)) (q (w 0x16b25c0c0d91059 0x23925c1c3c90bf2 0xf7c2034b85866a 0xee420388e0970f) (w 0x1adc0924b898776 0x2e362b484d69717 0x2e3e06c836105d9 0x19942df81990b81))) (q (q (w 0x11b426a83f48333 0x2bc0b244d5808e 0x2e4e3058a3a9723 0x1a14344888d10f2) (w 0x193c20c859c972b 0x2e66241859a972f 0xa640494b9b8aca 0x156c0cec19d0336)) (q (w 0x1a1c44642998862 0x2e7e29f84c2973b 0x141c32785d31739 0x21e45cec88f0612) (w 0x280c3314ba183de 0x18bc31a82db12c2 0x9243cc85ad0b6a 0x1cdc39e89f112da)))) (q (q (q (w 0xf2c24f84e5096a 0x18d431d8a5c85b7 0x12dc31b86629407 0x1dac12489f10f2e) (w 0x14cc50187978b5a 0x1cc406787fb06a6 0x21d416d888301f2 0x50405980ab01a6)) (q (w 0x2e8418485070286 0xf2c447888d0bea 0x29765a4887f110e 0x1dac5d1c9f1096d) (w 0x280c33185ad0c6e 0x2e9e28389a4974b 0x2e9a52eca5d1101 0x2e7452e8ba98b92))) (q (q (w 0x2ea65ce8ba894bb 0x29725adc60b16b5 0x17e43314a27944e 0x2eae33c888c94bb) (w 0x141c44783090f42 0x13ec07a89c8975b 0x1e84034849c975f 0x113423280ef0e62)) (q (w 0x135c2cd84d9008e 0x1f25d8c4fb0b2e 0x1264247800f0012 0xfe01f8b189767) (w 0x1c8c16f89650b69 0x11fc073841105b6 0x133c1bf87b3103a 0xc2441e888b075e))))) (q (q (q (q (w 0xb7e2fa83cb09ca 0x2be416d80c90ff5 0x19c440e861501ce 0x2c6641e888b15fa) (w 0x1fec07380c905b5 0xdf41bf8af9103a 0x16e443b82df1632 0x20f4445888d0bea)) (q (w 0x1e84443887f0612 0xc242838ba710ea 0x12c5d0888f1692 0x2ea45ce8879144e) (w 0x2ec216dcbad1122 0x224416d88830abe 0x2e845a48309175a 0x224216dc881144e))) (q (q (w 0x1a1433d888d0142 0x16e432742df911e 0xb6c16f8884944f 0x2c6633d888e85bf) (w 0xde444882db110a 0x1a2444742df85be 0x2e7604d83049693 0x136a5d0c0fb09b5)) (q (w 0x2d2443c4ba78136 0x2ea6342888c9693 0x2ea258ccb191121 0xebc1da837316ca) (w 0x15fc5c384d6975b 0x174c5d4457f8a7e 0x2214184888f0c9e 0xf40a14b8785b6)))) (q (q (q (w 0x1c5c1eb4ba9827e 0x14fc33943d7959e 0x2ed6342888e9763 0x220c2a389b11039) (w 0x140429f82db110a 0x14045744bb7970e 0x2e1c16d8885176e 0x2ede0738a9e95d3)) (q (w 0x275c3fd881d0192 0xafe32382bf06ae 0xafc4b18b5b0765 0x222c2948685111a) (w 0x220458c888f107a 0xc2443a85011106 0x2e1c27082db110a 0xafe57482df10ee))) (q (q (w 0x39c29580c9153d 0x221428088831102 0x21dc5c384e105b6 0x7843fd8ae905be) (w 0x220a574c1d5103a 0x21d25dcc6470a02 0x21dc5dc82bf15d2 0xeba15fcb8705be)) (q (w 0x25b459a4bbb86fe 0x19ec5d68890977b 0x2214184883d1116 0x2ee457482bf05b6) (w 0x2e1c16f887710ea 0x26c2e042bf911e 0x185433842df8b7e 0x221415f8b4895d3)))))) (q (q (q (q (q (w 0x40c39842bf85b6 0xc6443a4b4981fa 0x2e565ca888e975b 0x21d2475c3cb11d5) (w 0x1f545ca8877061e 0x8a458a4b95857e 0x19cc26883028453 0x16e443b4bb986f2)) (q (w 0x1f541848875061e 0x174c4464bbf857e 0xd544bb8a7c9783 0x2f16285864e9787) (w 0x2f1e0f289770769 0x2a7a58ccb951631 0x2f0c3924b958c86 0x19d41488af89787))) (q (q (w 0x29f40e8837f075e 0x2eb65d688789793 0xeae0ec89770755 0x2ca24bbc14502d5) (w 0x3040914bcb80ae 0x7a43d987fb00ae 0xafc3ea81a303e2 0x2ef25e6cb19110a)) (q (w 0x2f3440e86b50aa6 0x190c58c888503ba 0x2f3e249862a979b 0x181c2f985d30c4d) (w 0x1e645b2866b0cc6 0x1cdc4f8888d0f3a 0x14cc1a988eb0cf2 0x13cc328883d1116)))) (q (q (q (w 0x7a43ca8baa97a3 0x22144408bd10ff6 0x22441ad83091632 0x21dc445836f06f2) (w 0xafc3ea8875061e 0x140c5794bd1907a 0x22145e8887f17a7 0x223c44383091632)) (q (w 0x224433c888e97a3 0x21d4187887706f2 0x193c5e082bf0faa 0x2f442a9888309f2) (w 0x22441848b19110a 0x21dc1bb881d06f2 0xafc3ea8875061e 0xf2c57084b497a3))) (q (q (w 0x223c2fa887f09e6 0x223444385c90bb2 0x220c27c87a10c9e 0x2f4431786310c86) (w 0x220406383791122 0x2c64442830f10ee 0x21d415f87d50612 0x2efc33c889097a3)) (q (w 0x193c5e083090c9e 0x11cc0cf4bbf8612 0x154c19e85bf103a 0x2d9416483df0a7e) (w 0xebc1d984c912c2 0x1cdc3218bcd12da 0xf2c05084b51122 0xc0444380d3008a))))) (q (q (q (q (w 0x20f444585d30606 0x21fc2708bd1018e 0x13e4441849f0a06 0x221418788771102) (w 0xafc3ea88751632 0x14fc4b040a18612 0x22442d686730c5e 0x1cf433c896d0492)) (q (w 0x17d42e584b50e6e 0xc0c44380d30796 0x21fc2708bd1018e 0x13e4441849f0a06) (w 0x221418788771102 0xafc3ea88751632 0x2efc050888d0612 0x271c5d240a1911e))) (q (q (w 0x23aa239c5330b7a 0x2845d645bd89e6 0x12e2050c2bf0faa 0x5da15fc4ef0796) (w 0x166a475c191032e 0x144425949c78926 0x7e417745118a1e 0x3842644b1983ee)) (q (w 0x4a402b87ba975b 0x6225dfc1a303ce 0x1dac3678a5f0afe 0x23c452d85cf0eda) (w 0xefc1dc832f10f6 0x15fe4708361036e 0x23842bf84ef11c9 0x2f0628d8ac28aff)))) (q (q (q (w 0x1af409284f311c9 0x2f0447082e30dfe 0x200c1a580bf0376 0xc243ee810b02aa) (w 0x136406988b105a2 0x165c4764bc18a36 0x4b4069857f179b 0xfac26c80f5104a)) (q (w 0x146c0a284d71782 0x136405788b10a32 0x23ea2bfc51b0c9a 0x238447688e500b6) (w 0x69427084fd09f2 0x2bc401882509b2 0x146c1dc815702b2 0x6f45e64bc18a32))) (q (q (w 0x12d43a086bf024a 0x13c405f83b9077a 0x200c472859711da 0x34c085818d02aa) (w 0x21ec5e0864d09b2 0x2324196832b0fba 0xc2428c851b0afe 0x2a54478457f912e)) (q (w 0x6c409486bb158a 0xeec0aa882501b2 0x23b427088b10772 0x13f4470805b09f2) (w 0x23ea54ac5010fba 0x2a5440188fb837a 0x23b43ee88e500b6 0x13f427c850111c2)))))))) (q (q (q (q (q (q (q (w 0x49254ac3b909c2 0x14ac27888f391e6 0x200c5e680c1037a 0x45c085818d02aa) (w 0x2bc47280d30772 0x2f0628c851b09b2 0x19cc5e6c67d1201 0x2f560f7859697a3)) (q (w 0x59c0ae833f17a1 0x78c2cb4bd18a36 0x23245e8880317af 0x146428d88fd17aa) (w 0x2f6e30f864e97b3 0x24025eec2d1112d 0x23f45ed8bdf8cf6 0x1f7407a8bd911da))) (q (q (w 0x2a5426c80af1782 0x225a54ac57f0a36 0x2a564588a95061a 0x225a517c06f145d) (w 0x42a5f0c7dd061e 0x23b45ea8597031a 0x136405788fd0cf6 0x1eea0c6c5190a36)) (q (w 0x5ac02b83430756 0x1d0435f86cb0246 0x3040de852b0972 0x5540ad81951006) (w 0x212c06980af0216 0x1f740a283b911ea 0x6342808be082b7 0xb0c3dd418d9162)))) (q (q (q (w 0xeae025805704a6 0x62409486b90d99 0x3641b585490362 0x23ec4018155104a) (w 0x137c2ed809b0756 0x23b43ee88e502b6 0x13f427c850111c2 0x51445883b909c2)) (q (w 0x2a5443d857f0a36 0x19ec476415b831a 0x2f043ee88fd17aa 0x146428d818d02b6) (w 0x56c34188c882b7 0x22c41898bc0831b 0x23b427c815b1192 0x2ebc5ec415b831a))) (q (q (w 0x1364057815b0fba 0x146c0c688ed09f2 0x6362ed864e82b7 0x2a5443d857f0a02) (w 0x15fc28d8bda8757 0x2aba2bfc15b1202 0x12d4478873d158a 0xef41dd8897018e)) (q (w 0x2d7447c847b0772 0x1f740ad89010a36 0x13f447084e10756 0x15fc47284f911da) (w 0xeae294833482b7 0x15fe1a185fd112d 0x209235cc3ab11f9 0x492366c80302aa))))) (q (q (q (q (w 0x6f43664a95817e 0x31c4724aaf8362 0x2f0425a88e49783 0x2eb43a289bb112e) (w 0xef41dd88e109da 0x2f0647486470772 0x2f6628181a30b2d 0x146c28c85030b2d)) (q (w 0xd844b4889697c3 0x3044018155104a 0xeec47284e707b2 0x14645ec80e10c8e) (w 0x21ea5f1c3130a36 0xf641848315136a 0x7a440188e50182 0x2f645f08be31192))) (q (q (w 0x146428d83bb0a06 0x26ec35c88e497b3 0x23b42758bad0e8a 0xef41dd8bc117b2) (w 0x23e235cc8e90c8e 0x101c23d8bc18ba6 0x2b141dc83bb0b92 0xd3c064816a97b3)) (q (w 0xdfc40188c90386 0x2404412867302aa 0x25b42648a3d01ce 0x14a43a087370d96) (w 0x225c47284e30756 0x5141de83bb11fa 0x56c47486470a36 0x141c476834f9162)))) (q (q (q (w 0x22c40ad86b90fba 0x20940648866947b 0x146c0ab81591006 0x75c2cb41578a32) (w 0x2f54464880317a2 0x55c5eb851b0a32 0x232444b88fd069a 0x28f41a788ed17aa)) (q (w 0x22c435c87dd11ca 0x56c47485190a36 0xeec2738bac82af 0xcd20acc647077a) (w 0x141c5ea415b8a66 0x1ae64ef82e2869f 0x68633a829d0341 0x1b3214ecbad11d1))) (q (q (w 0x1662366c1b70386 0xeec4c64a3d8932 0x2c2c3a6498d877a 0x25ee043897a9617) (w 0x23d41db815f0012 0xeec58584cc97a3 0x158c33a4b0b877a 0x4c00483b697c3)) (q (w 0xb8a5f2c48717c7 0x7540af4be78192 0x5444014be983c2 0x2f962478be497d7) (w 0x1d325b9c02716e5 0x2fac41247df8fbe 0x39c2a38b0a97d7 0x1cdc4b6871897db)))))) (q (q (q (q (q (w 0x138428084af11d2 0x2fbe1dc83bd0776 0x29261df83b91491 0x33c0be80210279) (w 0x2fce244859a97e3 0xb945fac6a70ed9 0x141c0f7813e97ef 0x70c5f54bf9865a)) (q (w 0x1b1c0b54beb836e 0x191c5f646c785c6 0x1e0437b82e297db 0x272627c89c897f7) (w 0x3645fec30f05e1 0x2c6c1714bff85a2 0x2c6e1dc83bd0192 0xb441a980bf0d8d))) (q (q (w 0x1bc5f481428d8f 0xc2c1868b871192 0x2fd41704b878612 0x3006168878097d3) (w 0x2f7c2b783f109bd 0x13f450e8bde89bf 0x25ac5ef4a1d91fa 0x19445ee878097bf)) (q (w 0x2f761df83bd0c8a 0x2f7448086130ce9 0x1404268810b032a 0x13bc1d58737015e) (w 0x22c426f8a1d11c2 0x134647288fd11da 0x2bc5af81950ce9 0x59419f867696bf)))) (q (q (q (w 0x2bc0ab8b5f13b6 0x19dc5ee89008cef 0x13445ef84d508de 0x238427783ab0e6e) (w 0x23b445884df143a 0x2e22268c8fd11ca 0x23a226fc73d158a 0x2f7447e44d189a2)) (q (w 0x1a1447c46778e6e 0x1a1447e49db96ba 0x2d7e19f8672943b 0x23b433d89db1201) (w 0xcb409f4bdd91fa 0x6c446487dd0a02 0x2f7e05681a317d6 0x2fae19681e1027d))) (q (q (w 0x4a22bfc57f0761 0xeb43dd8309012e 0xd6c2bf817103ca 0x51406c8189030e) (w 0x1f742808bea812f 0x232447c8b65012e 0x2f7c2c086890d0a 0x5940b08b91015a)) (q (w 0x1afc29488f51096 0x1d643a086a70d9e 0x25e41283ab1376 0x23e20b8cb0d11f1) (w 0xcfc33886850c16 0x23f44768577012e 0x19dc5b040978a7e 0xeac5ee809702fe))))) (q (q (q (q (w 0x23a447e88e511da 0xfac2ec844a812f 0xedc0048071030f 0x238447a89c5015e) (w 0x138427884ef0fba 0x22c447484d1012e 0x25e47288ed02ae 0x2404532853f13b5)) (q (w 0xeac39b896d0e32 0x23b41dd88fd09c6 0x25e458809711ca 0x582225c8f517c9) (w 0x166c50381e316be 0x1a1c46444d18896 0x5845c880ad17d6 0x12ba0b0c50702ca))) (q (q (w 0x23940048b9b09be 0xef447a8151076e 0x113429e851f0772 0x75c503859708ea) (w 0x134447c8b5f02c2 0x23920b0c50711fa 0x2e2226fc80302b6 0x2f4423a80130916)) (q (w 0x12bc059851f0b3a 0x137c0f188e5096a 0x1d143a489bb158a 0x20944748647131a) (w 0x5842b385630abe 0x23f41dc83bd11ea 0x19f446441618a0e 0x137e05680af17f2)))) (q (q (q (w 0xbc428f80d317e1 0x1bac39b8705095e 0x225c1688b870f02 0xedc0b280cf067a) (w 0xefc1dc83bd09be 0xdac32886450a0e 0x15de47281e3104a 0x137e2bb84df02bd)) (q (w 0xcb40568023076d 0x65c33e88c917f2 0x65e28384df03ae 0x2e1444b8c010e6d) (w 0x19f4464834f0a3e 0x24043228651032e 0x23f41df83bd02c2 0x137e33e88fc82c3))) (q (q (w 0x141c2bbc32d0c9d 0x134434388f88aff 0x23f426f890109a3 0x17242bf88c90a0e) (w 0x261c3238a5089bf 0x23a444b830906c2 0x159c2af864f104a 0x137c29f81971202)) (q (w 0x5842e4857f1192 0x141c47e83bd0776 0x261c323857282c3 0x2094474836101ce) (w 0xef41dd85670abe 0x13420cbcbcd0a7e 0x55c04b88fd0a0e 0x23e2268c8fd179a))))))) (q (q (q (w 0xc2c0cb44df8f42 0x23f445884d1112e 0x25940b844d1812e 0x13344708745011a) (w 0x23a4073864709ca 0x14fc2b3855f104a 0x2fe233bc3bd0776 0xdfc5c88165015a)) (q (w 0x239433b867316be 0x2b62bf85c9065a 0x2c3444b8c010ec5 0x137c33bc3bf077a) (w 0x2b448086450ca2 0x2324196857f0b92 0x22c4283816109a2 0x2b604b88fd02ae))) (q (q (w 0x29941688a4d0c81 0x13e447288e9112e 0xef41dd87a109c2 0x292443d4161877e) (w 0x1e0446487630656 0x225c47882d1032e 0xef429f81610612 0x5863288645077e)) (q (w 0x147c08f8bbf0b31 0x12d45c2840d1006 0x1afc4dd8ac508aa 0x2eb43a687450e92) (w 0x13e447488e501c2 0xee41de83bb09c2 0x23447087a1023f 0x9a3)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,7969822190145161576581),(19,8560262142083443769477),(20,15099961385),(28,128450951049373550557331463),(31,15570378887),(33,113260906021007),(48,70125667467947571359654023),(53,70124486732194071404748933),(70,132506252288184),(72,62871559003799854343397511),(75,1008906382492090435),(77,13356032097),(80,11274756136),(83,102762089264516540538216467),(84,124824616366432827151122451),(86,819740354601336899),(94,693273020434023943173495128069),(132,972895730502393991),(135,963870386419859607),(137,579423947584183263095757750431),(143,306291020707525553364551190498480816054297),(164,3023177),(171,986388384355237955),(172,12617964806318655463449),(173,12544348968460132835357),(176,596755109240726498146047778871),(180,160630060596891669320068071977207424327702),(184,195729176723523),(195,972895730770976904),(198,14497022121),(203,557140419904852434621403947061),(204,17114710248),(206,549707643026093256057979797638),(208,77077212210581484134981782),(231,7084274891259944075280),(263,10773348923201055662084),(265,11275640964),(266,11544076420),(270,1324083581899038726),(271,1324087980348203014),(276,1148524020201087151),(278,819750800968704134),(283,8892344072204908175495),(284,17114579007),(285,1080947481976479768),(290,732894658104826098746225115161),(292,3481957),(300,2555846072693576652367855465283614),(306,13134568226422339821604),(314,557131355138398558294891462802),(315,7221300422609028972431230869250068),(317,139654083879009),(322,767558489734897463724165423142),(325,93701159859478093910958102),(330,67102172214685994126139542),(332,557139212270719285252192338054),(334,6937113958452244102669807147999257),(336,122105418783587037975224354),(351,102762421346446116274118676),(365,1013402285403217960),(367,15973810273),(374,11437260579666835849238),(378,963872030854742070),(379,7969822190145161576469),(380,130869356172006858332340249),(387,8855121781692070961176),(392,2150183033198643116711202311913476),(410,1531274456747122755),(412,1270082716897075218),(423,1013431976714576025),(438,31435797858558811610308616),(440,8633945526239057166495),(449,943342954769967026144683524116),(450,1080973870121197640),(452,9408893424920318804130),(456,1085498367650930864),(469,12544348973408136634435),(475,80273342496835),(480,70730462455180858096132256),(481,896305396087570564),(490,11953868503918762827780),(491,2028429149014349121198275170451460),(492,215427259092119380839597547540),(493,13423386756),(494,13691822212),(498,1468216364308684806),(502,12544200351321898524740),(506,963883583378350214),(521,999917877820309556),(530,15053020595190753755202),(532,923326993851793540),(535,932334193106534532),(538,986377388634980484),(540,119860593524899),(542,1032473428561973812063676014669),(544,968380031213469726),(547,13134550210374026240036),(549,8892344073304956518467),(551,963859941059395735),(554,102763306745121808962527257),(558,127557845721241),(569,170159130148033017363185223364170981023764),(589,68173278027813),(600,1967626492090101650069814245589012),(610,12617996333166656798742),(613,1906764406486890619787100750528520),(615,631420149317281386353048944785),(616,328069590752376100219832013221747317202969),(618,122608969900183),(639,977365238222078024),(648,12544213862120780636180),(650,58035228310822711600554007),(669,963862685005815845),(694,1866199586675567090989660689842196),(697,93998336330025013019721750),(699,127557845917849),(703,127558449897625),(719,224307083763778),(732,1148546011037630647),(733,8597155634078012596374),(734,102762421323924269040902169),(755,13429788193594314162220),(756,1648379043718479918),(766,11363577188362450542617),(768,16108069068),(769,16108069036),(770,15906472108),(772,9371635123209427206198),(779,1144046262788145326),(781,107901241469467436509331485),(783,1148546012984049879),(790,14942159955973048942596),(793,6715326459403781218327),(800,15790962431127678763058),(819,819742001922236439),(827,4501537040870547152951),(838,1785062519713513710875546589773832),(839,1866199586675566982899421140910088),(840,14499438098204019703812),(841,93696104744499372399837215),(842,14647012050793696116740),(843,14352044302795457003554),(844,14499618255385133416482),(845,841859680088985406196563836948),(846,15089733908562725355524),(847,13134568226422340083780),(848,1785067471473744751977227037753366),(849,103669226351078687398985736),(850,2793769),(851,3547445),(852,11363577186163292921881),(853,14499618272979467206722),(854,3252489),(857,14794766178158820032578),(860,12580949705037439189012),(862,3514649),(863,3547417),(866,3318043),(867,2535528998350678168125278729224217),(868,3514653),(869,3547421),(870,8080372015557836808225),(871,3547423),(874,3252517),(876,3252519),(880,89765140462371964467937312),(881,841871768019124067221748989972),(883,3547433),(884,218259769811010),(885,15385134061506068627506),(886,14610298719827390726178),(887,15532708014095745040434),(888,14905446625006743552034),(889,15089914065743839068194),(890,8301904131263823216797),(892,963857191877664901),(893,3121461),(896,7121298997547902492832),(897,2548009),(901,3547447),(902,1032479775533247787904971481165),(903,215421213909605470835264708637),(905,594283459296003503592200994960),(906,3252551),(908,12618144956902162473030),(909,3318087),(910,129202415255684),(914,70729281737446154495582353),(915,93696436785893249061896230),(916,89464680070542517336350758),(918,15938536383717355175986),(919,905316444572688532),(920,756685010740740136),(921,128150748948012475185659933),(922,80273342496868),(924,72846562187285185305059464),(925,314463369482712331315556114457),(927,132506252148889),(929,1148541614534877334),(931,963870386419851397),(933,72845455238512379174199438),(938,900800198816596040),(941,80273342496852),(943,864771401797632064),(944,80273342496892),(946,104465954169007),(947,103064763441275221303656456),(948,309521885785468468857410125844),(954,1143994578694602878),(955,596757828217290738657282769056),(956,579414275845580449135289696413),(957,139646366261300),(958,1080944183911415920),(959,84931208287543697500405808),(960,15237560108916392214578),(961,963850593599782998),(962,819735405523927094),(963,684627416702812184),(964,1008886589873487968),(965,80273342496820),(966,657604719426961424),(967,107598382910851808959569961),(968,1032473428561865710277509947433),(969,85766269542453),(970,596757828217272723707608170653),(971,20771378191898562058808354532296720404),(974,3383679),(975,15385071003414905503780),(976,16175005880),(980,1080943083728019497),(984,732920954123186789629779320849),(990,767558490878640635589368889375),(1007,103669742742809814099181590),(1026,9408893443614701092999),(1037,711649014467035166),(1043,703187724824897537175839735820),(1060,540425225560827177691266369660657860788228),(1062,7379517371482253041727),(1075,26296534923593984560586772),(1086,130857454461097),(1100,140202162528415),(1113,11400641839687277518884),(1125,9408708773486836179104),(1137,579414275993158909172884177041),(1139,462801633332171637981056993653843742998532),(1141,67405731727066671241920652),(1143,812122821762973238486863740936),(1145,1866199586675050582155596822396948),(1147,1866199586675050582155596822380552),(1149,240186967125648063265830543368),(1151,1032468592268291441402105470996),(1153,89466672332408328712167460),(1198,139650862653537),(1199,15570616391),(1200,103367511432038939215175702),(1201,9408893426020367302818),(1202,3416421),(1203,1013428677844263110),(1204,2393542236369772647757286555721750),(1205,1148536666665377990),(1206,3383639),(1207,1143997876625350680),(1208,3383607),(1209,1785005566613209172068741805162504),(1210,279804976653788186214161260582),(1211,85839452097665674579779604),(1212,693272719272588296476533399572),(1213,4462669916623847844076646281920645),(1214,2810137),(1215,84931392682915844300881942),(1216,1013432525395492894),(1217,12617996333166656643094),(1218,119988322814686348131360772),(1219,93694961032856553415680031),(1220,12544200349122673844244),(1221,999917878961758361),(1223,103366367693365725098336287),(1224,693272114071808711919443034120),(1225,93089501971846011145134105),(1226,101709120864280),(1227,725147716170547230),(1228,68010047175512486482985096),(1229,119307279958088),(1230,119307280056392),(1231,119303454654488),(1232,2810197),(1233,103065279977135281921474630),(1234,1044953871073935400),(1235,869283249036984350),(1236,4381456082570165067537778129305630),(1237,77076142159802075190575246),(1238,103668968123693699798007840),(1239,12654862798066708676628),(1240,140202632290463),(1241,2548021),(1242,118760746188969),(1243,13134550210373355077668),(1244,1148519072331456662),(1245,3416405),(1246,1866130252360779871084523250941964),(1247,127556637876393),(1248,9371914354632258617416),(1249,15384836788193312669716),(1250,118761685852310),(1251,8892344075504450085024),(1252,123709487833238),(1253,1318510146938183532983522861252628),(1254,132505648308408),(1255,70729281728435107755532450),(1256,869299742986715220),(1257,8892344074404938457248),(1258,2150158270771006118241827568320546),(1259,9408708773486836048025),(1260,10920940896786848227363),(1262,3416373),(1263,2793781),(1264,12580931688989460824084),(1265,1785062519713513823478733091405844),(1266,119307279974472),(1267,2924885),(1268,2109620692289638961272484285153300),(1269,1080943079768596521),(1270,109413756493959),(1271,12581242475300793319484),(1272,3514709),(1273,725163659089150004),(1274,725163659089313856),(1275,72846340790327503502999688),(1276,725165861937872960),(1277,1044936279962443912),(1278,8302007728899599098006),(1279,7416419872882348327024),(1280,93696104730989123407626259),(1281,309517654471344368206515503124),(1282,1013428677374115933),(1283,9408852906269245431961),(1284,8302034752697594544283),(1285,140203706294487),(1286,869295895434485910),(1287,101166009729078),(1288,1032478869355391905498124402725),(1289,869299739899117598),(1290,72845197092194933510815880),(1291,15287907014040200980392813865637978132),(1292,11363568181163262910484),(1293,963875881762955350),(1294,7584096323),(1295,15637405748),(1296,109959485071449),(1297,107900466719729889510457352),(1298,981897982156210240),(1299,1148536665188794551),(1300,103669742715787666243502102),(1301,2531625),(1302,6652887872054543213228190672953369),(1303,65288783422205409042309253),(1304,5608458756888971116553),(1305,767558489734897463723628347399),(1306,139646366261332),(1307,11363464596172743024676),(1308,1144034165945630846),(1309,140203706032311),(1310,8892344075504718184593),(1311,127558450077880),(1312,117657945448500),(1313,93696104730989123407880230),(1314,93696104744503220824875046),(1315,11437553318590417379366),(1316,13134550210372281212969),(1317,1032474637598514425730978979908),(1318,3514711),(1319,1013430327178879174),(1321,732891939054749636707565772838),(1322,732894659137843769623208861734),(1323,102762273731957281459183645),(1324,83571407331352),(1325,107598124629397786098835497),(1326,114852565098902885036040252),(1327,3514697),(1328,11474145060614866092052),(1329,900825484295184448),(1330,103366625961301253502320695),(1331,1080963974516547638),(1332,2531609),(1333,12544200349672563974164),(1334,833265998501306502),(1335,972895730301067411),(1336,11474298200596664598550),(1337,93694961032856003525468185),(1338,2695465),(1339,8892402628897749467340),(1340,139646366130260),(1341,105561640108129),(1342,70729281719427357939589277),(1343,62871559003799854209179781),(1344,579414275845539912890352656541),(1345,693273020434064477219409018897),(1346,102762421323925919114084425),(1347,85767611424789),(1348,1144019866925113441),(1349,762647835638171515584808034324),(1350,1144024264971296837),(1351,869298093920936096),(1352,1866199586675493380595453123526664),(1353,8892402628897749205164),(1354,693273020434118520415205924886),(1355,109956867596340),(1356,900819986737045558),(1357,8633913990596103823522),(1358,15569838119),(1359,292182262422707962826025254932),(1360,11363577185613537116185),(1361,109956867596293),(1362,812122821762973238486863757380),(1363,131948442361897),(1364,84630747620963331917119496),(1365,14610298737421724516418),(1366,3481969),(1367,8080372015557836546073),(1368,900799093062967305),(1369,68175425380373),(1370,2924873),(1371,195720318353443),(1372,693273021061321334668216442902),(1373,7379400237759766667285),(1374,2924841),(1375,105565330546713),(1376,93090424309049696622772249),(1377,122060287959241),(1378,3481929),(1379,2695449),(1380,756683907134595081),(1381,93696436745360301518741529),(1382,2793753),(1383,14351864145614343290884),(1384,109959484973125),(1385,8321835045),(1386,15384998937023700680724),(1387,2810165),(1388,93393873393196100668145686),(1389,217903744187065321311462260761),(1390,3481897),(1391,89765988985562362099712008),(1392,12581165904211053658180),(1393,869283249304879120),(1394,10367322400144314630164),(1395,732891031327367257607480066056),(1396,17114316975),(1397,47152460819958130486222870),(1398,716158662482231443),(1399,596757828217290738655873466527),(1400,76774722469722402436710526),(1401,14497161400),(1402,767558489956262898957153460249),(1403,127556839211161),(1404,8633945525139679756445),(1405,8302007728900270194847),(1406,140202833592479),(1407,8892344072205848141984),(1408,8302007725051778171037),(1409,8302021240249377882269),(1410,128100621516872),(1411,65289410679057909577621637),(1412,1144014369366417449),(1413,2393557092254891481082289480482838),(1414,195720653897795),(1415,139654083878996),(1416,855787295844065437),(1417,1144031963700494431),(1418,1148524020201087142),(1419,7121262964898364047376),(1420,11437512784544570728483),(1421,227806659374310734096006266909),(1422,8597155634078012596377),(1423,131949919182948),(1424,1080973870255546440),(1425,1148550411701584048),(1426,9408708775686396371120),(1427,101167350997015),(1428,812122821762932697843544236040),(1429,812120101089506725772176728081),(1430,869295893890195517),(1431,101167351906439),(1432,8855256897381701705751),(1433,1148522920621867038),(1434,103367511432038389325045782),(1435,841825826218405936610255470601),(1436,1053962173398220900),(1437,711638566488956980),(1438,102763306749625409194074141),(1439,732891939054749633958316810245),(1440,84930876002923001273417736),(1441,1080969466973855761),(1442,17281748935912820717339926705188536328),(1443,2535551290943898797158613677056029),(1444,6752265023136403062824),(1445,139646366261348),(1446,1148550411701502118),(1447,9371815281487770419216),(1448,139653748334705),(1449,981902380337037398),(1450,9408893441963420123298),(1451,84930876147055783683063816),(1452,7708197100478522779962659396091940),(1453,9408924973757881524386),(1454,17114734814),(1455,140202632241307),(1456,1004420922859872286),(1457,129659360333134167904780296),(1458,8892384591956164354210),(1459,7121289990348714778769),(1460,125731864331660682236395552),(1461,8892199941622528737425),(1462,8855419053362740494448),(1463,8560262138234951237764),(1464,1044943977416294534),(1465,8560262142083645120710),(1466,131948912320577),(1467,16106922049),(1468,1080969472074588224),(1469,131954281029696),(1470,16107700321),(1471,17114734687),(1472,7895918079571503816727),(1473,107599010100150317097787465),(1474,186923151458371),(1477,125731532119097580047220756),(1478,1148538315999994054),(1479,93694149349095161534341145),(1481,140203907358903),(1482,314465183129844807774209490964),(1483,68010194893603356059893897),(1484,8302034751047723458720),(1485,8302007724501753921695),(1486,896317493198635105),(1487,103371385356380809277882438),(1488,972895730301067417),(1489,15827720793143261036564),(1490,63140865368410444705342629295335899156),(1491,972895728220422241),(1492,7969822190145161560199),(1493,1080956278069501992),(1494,846786653429897554816791928857),(1495,123709487833241),(1496,17114316895),(1497,4888640138428559205244554033037449),(1498,92366560829480),(1499,2393557093766823631470801103085588),(1500,9408816876921464225975),(1501,9408708775686396182687),(1502,124825944730198057176080406),(1504,15637282883),(1505,70729281719419661156851857),(1506,8560298174178930393240),(1507,579414275993167916921894707345),(1508,631420150387215060626339782813),(1509,812122821762932697843544301585),(1511,8892393620598513279152),(1513,15101141176),(1514,8302034753247350628505),(1515,8302034753247350333593),(1516,15680781854698516324419),(1517,1148539965267435704),(1520,1148548761964372158),(1521,8634058124478225891395),(1523,93090424327065744601137181),(1524,13171245515396144840740),(1525,7969862720892540469396),(1526,240186664230083350807674347546),(1527,65589870989790673015316547),(1529,8302034751047723122833),(1530,2924853),(1531,13171227499348166475796),(1532,1013416029299327124),(1533,2474746155116483258299711521964052),(1534,767558489956258394258014412822),(1535,93696104730988573517668377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562890,get4 s1562890 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562890 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147c40186c7112d 0x166c2c981a302e6 0x23820b9c309028a 0x13440b98503023e) (w 0x47e322844b02c2 0x134647e86510ced 0xa7226fc0e10999 0x2c3214ec4e109f2)) (q (w 0x19dc47c46c792ca 0x25c0ab811f0cef 0x22c432280ad0fba 0x23c208fc8fd0ca2) (w 0x276e43d898d8b9a 0xa761de83bb0539 0x137e1de83bb09bd 0x2094528c36b17fd))) (q (q (w 0x1c2c26f88e90ac2 0xb44320872d149a 0x194432283bf077a 0x2e2644b8b878a7e) (w 0x19025c8c1e90b31 0x19141df83bd05a2 0x112c0b94bbf8ca2 0x29345df889682e7)) (q (w 0x21ec4c688f8979b 0x2324327832b02e6 0x2e245e6829d0cfa 0x22c4322811f0b92) (w 0x1f7404b88fd02ae 0x654085411f815a 0x1d0c2af80af0ce6 0x56427389ae82af)))) (q (q (q (w 0x2394063815711d2 0x1f7445883b9077a 0x25c08f8901015a 0x56406389ae823f) (w 0x138427c88e911ca 0x2fda0abc3b9077a 0x21ea0b9ca490412 0x55c08f429d8bb6)) (q (w 0x2b43ee88b1112e 0x13cc5114097812e 0x23e44708b0d00b6 0xee41dd85d30bb2) (w 0x76c2cd40ad8b92 0x26361f984d6823f 0x288e2af89af89f2 0x58433b4b89812e))) (q (q (w 0x23f432885c9135e 0x22c404b8b891202 0x19de5ec873c82c3 0x1c8c4b285d302e1) (w 0x238427a805b081a 0xeec0b088ed0bb2 0x58614e85c90772 0x14a427786770669)) (q (w 0xcd6280898c853b 0x157c33bc6791201 0x23e4470829d11da 0xcd447285d30bb2) (w 0x25c0b087dd11fa 0xb44063817282c3 0x14043ee8897062a 0x13bc552429d91e2))))) (q (q (q (q (w 0x1f7219ac3b90776 0xfcc2e149af89e6 0x2a9411389da954b 0x13f426d49db91f2) (w 0x173c4784aa5808a 0x89c43d8aa511c2 0x2e261f985c307e6 0x136c14ec29d11c9)) (q (w 0x170c022822710f6 0x22c40b083f31712 0x11426d4161812e 0xa725c4c3f30b86) (w 0xfcc2df860b13b6 0x170c113887b1712 0x1b1c391429d87e6 0x238447283350d8f))) (q (q (w 0x17242e985d911f2 0x23b214ec901053a 0x1914480829d1446 0x58604b88b102c2) (w 0x3c14ec6130cdd 0x58c0e985970a72 0x58e5af800b11ea 0x1464339818f0b2d)) (q (w 0x7a41c7416382c6 0x19bc33985970c2a 0x58c0b2815d0a32 0x58e04b800b16be) (w 0x7a458583611191 0x63e07386470346 0x6ce1b081b30311 0xebc1d8832b059d)))) (q (q (q (w 0x12443dd81b31192 0x182c367818f0b3a 0xcfc26686710e9a 0x39c12e8261067a) (w 0x20940b2815f0a72 0x14fc28d8567100a 0x5141de88f50776 0x22c40b186470016)) (q (w 0x57e0b088e9012e 0x19cc1bf868b1191 0x133a0b1cb5d11f2 0x1eec30a8af9065a) (w 0x6d433787dd1192 0x2fb40d18aaf0d9a 0xd6c412816502ba 0x212c5af867302c6))) (q (q (w 0x2c0a288b111ea 0x23b40b088e9012e 0x26841d5415d82be 0x239447e84e314ca) (w 0x57429f81638776 0x23a4458815f11da 0x1724268415d82c2 0xfc5b7415f8c9e)) (q (w 0x63e00185d907de 0x20940d9c1d30b2d 0x263c401851f0a7e 0x29340ad84af14ca) (w 0x13945df88ed13e2 0x225c47288fd0cf6 0x574480818f11c2 0x22c41dc83bd0776)))))) (q (q (q (q (q (w 0x25e0b088e9012e 0x23b428381570fb9 0x55e44b88fd0cf6 0xee41de80c70969) (w 0xcd455a8a5a82b7 0x176c47c887b11e2 0xefc1dc85c90ba6 0x172c1248b0c82bb)) (q (w 0x182c1d588f90e7a 0x9760cc88fd11e2 0x2994203857d095d 0x1dac4b68a5f13e2) (w 0xeec52d85cf0ec6 0xcd61df83b9077a 0x2384476815d04b9 0x1384284850711ca))) (q (q (w 0x26ec0ad88e482bb 0x5743ee8bad0e8a 0xeec0ab8901112e 0x13844748647077a) (w 0x172c363840682af 0x5761dc83bb11e2 0x25a19fcbbf11f9 0x25e458816102ae)) (q (w 0x2eb20abcb7f02c5 0xef41dd84eb179a 0x13ac5d641618c8e 0x134632383bd0776) (w 0x1baa28ccb9f0b2d 0x146c504457d85a2 0x1b3624585948d17 0x225a4c7c51f1709)))) (q (q (q (w 0x276e47289a182b6 0x2f8a225c00f0895 0xa4c1d94a09801e 0x23d42254a23849a) (w 0x23d4504444b890e 0x2abe35c84b49413 0x2ad62ab855d1411 0x19d2585c5590a39)) (q (w 0x6725afc46708d2 0x4f401d846b0132 0xd4c58d403b8336 0x23f458dc80308d7) (w 0x10825bfc51f0a72 0x7bc2cd4b8580f2 0xb44235830b1192 0x239447e8803112e))) (q (q (w 0x2e262c9851f0a72 0x9242e485e102e1 0xa416d873d0c9e 0x32423584b70612) (w 0x23f41dc83bd05a2 0x14e44728803112e 0x65c47e41718a3e 0x16740f788c90616)) (q (w 0x5c65c48171112e 0x26ec47284e713b5 0x23a432384df0e8a 0x14fc5c389010abe) (w 0x23920cbc8fd1162 0x65c2c942db96fe 0x1f74168830f05b6 0x5c644b88b102e2))))) (q (q (q (q (w 0x2ad44c784e511d1 0x200c0f1859b0b3a 0x5cc05680c90fba 0x176c470887b0052) (w 0xb443b589f10bb2 0x225c4728b0d11e2 0x2b62e481711162 0x2c6a0b9c36305e1)) (q (w 0x2c2c0cbc51f0a6e 0xb6e0cc86131412 0x240432286510f01 0x239447e82d105b6) (w 0x2b43278309112e 0x25c45883bf077a 0xb6c33b40ad82e2 0x225c47288fd05a2))) (q (q (w 0x193c18480971162 0x159c08f42db82e2 0x21ec52d8896823f 0x17642ed88e111e2) (w 0xee4056876305b6 0xdac41240ad877e 0x164c29f855b0cd6 0x194437787a3032e)) (q (w 0x182c50489010c8a 0x29dc16886070c1a 0xc2444b88e511fa 0xef447a87a10ba6) (w 0x15cc4c342db877e 0x2404412836b01ce 0xef41dd85590ab6 0xb6c47c446b8a7e)))) (q (q (q (w 0x2b60b888b1015a 0x5c602c86c70815 0x23e447087bb0ba2 0x282422584830912) (w 0xb6e23a83b90776 0x225c47282d1032d 0x25c45882db0a3a 0xb6e47e8029015a)) (q (w 0x191c235c46b112d 0x2ad423388e91412 0x2b4458802905b6 0x191c184846a85b7) (w 0x137e2f088f888d7 0x191c235864f02be 0x2ad42ac88e91202 0x23940cb88fc82bf))) (q (q (w 0xc2444b82d10a3a 0x21ec458815f012e 0xb6c43d818d05b6 0x23944d7815c812f) (w 0x57e2ed864f065e 0x112c24188f911c2 0x2b423a80971412 0x5c204bc2db10f6)) (q (w 0x23e20b8c3b90776 0x17440b8415f82be 0x238423a815f10f6 0x1eec24788f90916) (w 0x25e05680970922 0x2eb43a289bb1341 0x23a447287dd0c8e 0x25c27084f90a0e))))))) (q (q (q (q (q (q (w 0x25e45883bd0776 0x23b2056c5d90aed 0xb820afc097143a 0x2a942e14171869a) (w 0x65e2ec83eb16e2 0x23f404b868911d9 0x2324195819685b7 0x23e42ef864f05b6)) (q (w 0x240216dc4fd02be 0x23b4458867d02ae 0x23a40af88f9012e 0x22c2225c8fd05b6) (w 0x23e404b88ed02ae 0x55e16d88e902be 0x25c47681611161 0x55c48082db11d2))) (q (q (w 0x14242bb415791fa 0x112c46481570fba 0x55e0af88f90bbe 0x2f020b0c32d0f41) (w 0xcd447842db82be 0xeac4f38a5a866b 0x239427788fd11e2 0x193c197889710f6)) (q (w 0x23b41df83b905b6 0xb6e0ab88e1012e 0x23b44588335112d 0x13840ab88e1012e) (w 0xb6c472850111d2 0x97612e8900866b 0x21ec2f081630a8a 0x23940ab88e1066a)))) (q (q (q (w 0x57c47c850111d2 0xb6c270809711da 0x13d44d041639162 0x239447688e10fba) (w 0x55c26887451376 0x1f74458809711da 0x2b3409342db82c6 0x112e063815b066b)) (q (w 0x225c0ad89f1067d 0x23b427a88b111ca 0x23840b187dd012e 0x2d845ae415b82ae) (w 0x225c22580d9067f 0x23e4472815b1202 0x25c47684f502be 0x238402d82db11d2))) (q (q (w 0x58c3ee831502ae 0xcac1da415b9162 0x4ac0d181c91192 0xc3c2fe80c70686) (w 0x1d0435386bf1162 0x102423e87bb058e 0x23944d0873d158a 0xee40b187dd09ea)) (q (w 0x23b40ab88e10776 0x21ec0af88f9012e 0x2402225c89702b6 0x23243938b8f067e) (w 0x954127832b042e 0xb441878aa10402 0x15c3dd82c7112e 0x1c2c353844b0096))))) (q (q (q (q (w 0x178447289a10e82 0xb6c474815b10f6 0x23840b187dd09ea 0x22c40af88f902ae) (w 0x18a204bc09711da 0x19409e4157890a 0x57e112830482b7 0x25a0b1c4930845)) (q (w 0x894128424f864e 0x138c23d815c85b7 0x2c344f383aa82bb 0x193a19fc4e311fa) (w 0x2384284833f0b92 0x23920aec8e502ba 0x2fbc12e433f89c6 0x142447088fd0a52))) (q (q (w 0xcfc2e988e50f42 0x25c193815d11f2 0x140407d8ba682bb 0xc140ae88e9012e) (w 0x23a4127809701f6 0x141c327415d82ba 0xc9c0ae88ed049f 0x141c19385bb012e)) (q (w 0x25c07d815d11da 0x78c5cb814084bb 0x14cc272880311c2 0xef425b84b50a3e) (w 0xc9c47e85070772 0x137c43d433f812e 0x17244788a49161a 0x4fc0f188028757)))) (q (q (q (w 0xc9c19f80b30192 0x103219fc507012e 0x2c1c02588e109ca 0xee41dd81e30286) (w 0x32429984b68897 0x112a235c3b9077a 0xedc2358803019e 0x27c419f80f701da)) (q (w 0x17241d5876b14be 0x57447688fd0a0e 0x9744748097064e 0x141c32788e5112e) (w 0x5744768097064e 0x9760208ba082bb 0x248a19fc0790281 0xeae489893109ca))) (q (q (w 0x233c1dbc6871245 0x11ae06389788897 0x1d6a268c98305e5 0x247c00780090026) (w 0x14e4042817689bf 0xa46148861682ef 0x94a2b9c2b1139d 0x2752159c2230566)) (q (w 0x26d22ddc36706d2 0x32c34e4677864a 0x4c3c346c78176 0x1bbe3f68009001e) (w 0x1c9e241848b001d 0x1d8e4a6800916d9 0x83a3d1c1a51529 0x18b436a80e91466)))))) (q (q (q (q (q (w 0x5c236ac6f10dda 0x21a20b8c1f503f2 0x2cd23ddc8710cfe 0x261c0738709149a) (w 0xde43dd48038c8e 0x151c40188430f2a 0xebc1ad886303e6 0x2c64381823c8f77)) (q (w 0x210c41d864300b2 0xddc54087af10e2 0x1eec40c8bc306fe 0xebc14f828f06b6) (w 0x7dc1a182dd076a 0x1fdc0fa886303e6 0x176c41d423d8192 0x1eee0b8886c85bb))) (q (q (w 0x2ada412c2250601 0xa42fa89d9157a 0x176c41d885f0556 0x16c243dc8690b92) (w 0x7ec0fa88b18796 0x23a615689d891cb 0x50247ac0550255 0x266440c48f984ba)) (q (w 0xbca4c7c0d301ce 0x7541d749a181c2 0x21ee2e9887a935f 0x7ec0fc849f0dd5) (w 0x27663cf86de939f 0x2ada4edc52914d5 0x4aa504c85f0bea 0x1543d74a1d8372)))) (q (q (q (w 0x29ae23783f49493 0x17d44344a818b82 0x1784552c85f156e 0x18440ab4ab58b92) (w 0x20fc18b817082af 0x7dc18789a09617 0x216a4d0c83f03f2 0x211c2bf8b0d8d0a)) (q (w 0x182c0cc4b198d0e 0x1e0432888711637 0x217c4278a850e6e 0x7ec0fc864f0a12) (w 0x214c2718529093e 0xcb4344884696c3 0x2c644348b6d96c2 0x21c41ad8afc9633))) (q (q (w 0x1a4c5238a451032 0x2c6442d857f108e 0x2822349c83f03ee 0x174c43485c912ca) (w 0xbcc025898e9033 0x211c1868243065a 0x1b7c2ed887b1076 0x7d40fc81f71032)) (q (w 0x141c34985c9107e 0x1a4c2e98869161a 0xb8432d8ab68d27 0x277441f81f503f2) (w 0x2a9240cc70512ca 0x2ad42bf885b16c2 0xc34185883b108e 0x259441f88190612))))) (q (q (q (q (w 0x214c3498705139e 0x21ee34288689033 0x211c2bf885b16c2 0x172441f83090616) (w 0x8f4427498f9032 0x784327885b0a12 0x211c3fb832d0afe 0xb9417081710192)) (q (w 0x20fc0fa81f9131e 0x1a4c38289dd10a6 0x216a0b8c8190b92 0x216a11ec57f16da) (w 0x8f62bf823d10f6 0x21a433c85b910e1 0x210c193823d0ba6 0x25d442f423d82e2))) (q (q (w 0x174c2ed88691076 0xd340fc81f70c9e 0x174c5b04693907e 0x141c42d868510d2) (w 0x5c442183270d26 0x26820b8c23d108e 0x20fc0fa8aa11366 0x8f60b887d110a6)) (q (w 0x1e044f886590965 0xc6c35486f70dfe 0x20fc06381fb03f2 0xb9c32d85b28cb3) (w 0x1cf435387810492 0x7e425a87410e6e 0x196e41f81fb03ea 0x21c4349c2251629)))) (q (q (q (w 0x7ec0fc87810ca2 0x139c32c883b064a 0x214c24f81710fa2 0xd34423823d1086) (w 0x140c3274819907e 0x1a9c40c82e690f7 0x14a425987410e6e 0xf2c427887b10b6)) (q (w 0x20ec2ed83250cb6 0x7d40fc885f0cb2 0x139c41f80c7093e 0x210c42981710fa2) (w 0x7841d74171847a 0x196628289d2847b 0x217a32dc34305cd 0x21b240cc84f11ca))) (q (q (w 0xca44d7417182e2 0x119e233859c90f7 0x7941208a490fa1 0xeb41d7829f025e) (w 0x27c459e87f715f2 0x28243b6876b0dce 0x193c41d84e10b9a 0x16e4429885f044a)) (q (w 0x7cc0fb83030602 0x18c441f81f510c6 0x210c19183790452 0x5c432188710c8e) (w 0x2e4c434412f90da 0x21c43238843025e 0x2c6a097c1710c86 0x1a1c43641f38ba6)))))))) (q (q (q (q (q (q (q (w 0x21a409788470453 0x5c4321887103e6 0x182c3438868825f 0x1f420b8c19910da) (w 0xc2418c864f0a02 0x9060978857107e 0x20ec4728bf51615 0x17242ef85e1109e)) (q (w 0x5c4436885f10a6 0x1fde2e788e482e3 0x21b40b8867d10e1 0xb9c32f85b282e3) (w 0x1d0439e86a70492 0x14a41e580c7057e 0x217c42d87d1109e 0x13e428084fd10da))) (q (q (w 0x1784195864f10a6 0x20fc0fd81f503f2 0x5c4423812f10ae 0xc6c02d836c83f7) (w 0x1f4442783cb0b9e 0x193c28084fd10be 0x7ec41d812f10ae 0x65c427436d907e)) (q (w 0x1bf4124885f0fee 0xcb442187d11542 0x215c0fa836d0646 0x20ec0b88847025e) (w 0x1aa20b8c83f03f6 0x5c20fdc83f0636 0x21a20b8c8530ba6 0x2062114c1710452)))) (q (q (q (w 0xdb642985c90bca 0x5c443485cb11c9 0x13f442f884f10a6 0xdb409788570c9e) (w 0x211c37e82490656 0x173450442298452 0x5c4434885f10da 0x8a441d86fd0492)) (q (w 0x21b458582dc8453 0x7ac1da436d8452 0x23a41a1829f0f5e 0x210c18682e1047e) (w 0x1b9c2ed883b163a 0xcb44368a090eda 0x7d40fc81f70a02 0x5c4434812f10ae))) (q (q (w 0x211c2e48229107e 0x7ec16e41f586da 0x8a442981f50fa2 0x193c27c8b0c83eb) (w 0x20fc354830910da 0x5c4434812f10ae 0x5c60fa822910a6 0x5c43e885010aed)) (q (w 0x4be0fa812f10ae 0x4bc42382410f75 0x4be41f822903ea 0x2aa20b8c49915f5) (w 0xc843ca41f58096 0x7e61a183b483ef 0x1ba20aec15d0fb9 0xefc2cf41fb877e))))) (q (q (q (q (w 0x5660ac815c8453 0x61a0aec505046d 0x175c159418789fa 0x5de0f38176846f) (w 0x1ef2120c4f111f5 0x6a438742b38c8e 0xdb63238bac85bb 0x28b21dfc30f08d5)) (q (w 0x121c5d9446b8b9e 0x175e1588a228b3f 0x11aa268c64709a1 0x14c4386446b89e6) (w 0x10f621f843c8cbf 0x10922cfc4930b3d 0x1f82354c5210a4e 0x19ba374cab11462))) (q (q (w 0x12ba386c6130ac6 0x13941e5870f8ece 0x4bc1eb4767893e 0x1ebe4ef82e887af) (w 0x13464b8896d09a1 0x13223ddc4950b39 0x16c23dec4a701ae 0x25823e8c2e517ea)) (q (w 0x49a3eec12512fa 0x250c59c47f781c2 0x2c00180d09033 0x1aac3a985549077) (w 0x1aae48089530aab 0x18ec1e485f70b59 0x39416c82f28bef 0x15242a3893285b3)))) (q (q (q (w 0x20b42a288388a93 0x7043fa45498a92 0x6d43d547538f5a 0x165a3a9c7530356) (w 0x14e42cc446788ce 0xdfc57e483f891e 0x1a4e18f86929087 0x1362423c96504ed)) (q (w 0x293a427c56101fe 0x1c7c1f2485387d6 0x152c2a789d48e3f 0x12240044857825e) (w 0x4bc567485b8922 0x6097800090bf 0x1a72348c12f0d21 0x4bc34a469d825e))) (q (q (w 0x18b6097862c8d2b 0x1bca378c12f0de1 0x4bc37646f3825e 0x1a5e09786968ddb) (w 0x212234cc12f0d31 0x4bc4734849825e 0x21a609789d490c7 0x962150c12f0541)) (q (w 0x4bc4c24259825e 0x16ee09785ba90db 0x1b52363c12f0d8d 0x11d4315412f825e) (w 0x21c656884b48dab 0x872472c5db05bd 0x1bc2473c62d0db6 0x11f43e448e98c5a)))))) (q (q (q (q (q (w 0x1b1c21248fb9226 0x3843ee4901896a 0x3c3c449758c8e 0x25f649c80130012) (w 0xa824c2c69d0849 0xf84203498f86ba 0x1bd657c86f49343 0x26be17385a71405)) (q (w 0x1d0439b86a70f02 0x18f44d749cf896e 0x1f644c387ce935f 0x274e1ad837906fe) (w 0x9324eac20905c9 0x21fa012c253004a 0x2022504c88109e6 0x13ec2ce4a23817e))) (q (q (w 0x7fc54d4a2d83de 0x139c4b04a318b8a 0x6bc06d87dc948b 0xa1e14385e89493) (w 0x261254dc34b17cd 0x3841784aa5878e 0x2aa61688647061e 0x190c2a980db098d)) (q (w 0xde41bb89551066 0x1c2c4b68aa91182 0x2ac61ad87410e6e 0x2ac425a83cb1285) (w 0x141c48786ef018e 0x10dc219842d0a06 0xb7a558c49f09c2 0x24b255ac5f10c92)))) (q (q (q (w 0x2ad449c84f91562 0x1c72558c8a7123e 0x50406780cd008e 0x16c2e387ed0286) (w 0x91c40882170096 0xa4373873314aa 0x1e3c49c876d0492 0x17d41e582090d0a)) (q (w 0x247c4a6890f1116 0x174c2ec85db12a2 0x2ac432788190b92 0x10b42f8829f114e) (w 0xe941d084370866 0x10602083f4874b 0x16fa38ec209048d 0x29562f885c10092))) (q (q (w 0x2ac6555871507c9 0x2ae0a080ab0285 0x2ad617889b305c9 0xd4c29985f50f2d) (w 0x2ade0d681288f2f 0x1e8a567c0c7024d 0x143c4344b0b8d7a 0x193c1918a6c961b)) (q (w 0x63c2ec85c11633 0x19c45a84b1b8be2 0x174c4a685f1074a 0x28ac17043a592a2) (w 0x2ce610482d1048e 0xfd449c84f91631 0x17042df8a5505be 0xe9621985f1074a))))) (q (q (q (q (w 0xb7c49c85031635 0xe962f883a50bb2 0x1c7a268c0e109a1 0xb7c4be471f8d3a) (w 0x10cc21685f10afe 0x33c09d442d886e 0x10de07284c68867 0x189258cc0290141)) (q (w 0x17c416f89390932 0x97c16682cb0bde 0xb342e98263074a 0x97e1d2826304be) (w 0x2542165c5f110f9 0x17c40cc89550cfa 0x13e428183f4859b 0x23642ed82cc8c4b))) (q (q (w 0x282a12fc25f074a 0xe2c57e42cd8be2 0xe9634389508717 0x2534191887d91b2) (w 0x17bc2f8825f0c4e 0x170452a822c9417 0x98e2f882630656 0x29562f885670cdd)) (q (w 0x2544131868711b1 0x97c313894d1416 0x247a131c5ef0be2 0x20cc453890f1006) (w 0x140c29f835b125a 0x19bc33882cd14aa 0x19e434289551272 0x97c313894d12a2)))) (q (q (q (w 0x98c32785ef0be2 0xb2e165888a84c7 0x19e446c8a3b12a9 0x98c46089510d0e) (w 0x17c412f8627129a 0xc3c45342638bde 0xc6c16542cd84c6 0x1fb416688c1114e)) (q (w 0x253443e8263085a 0x97c2f785f10c4e 0xb2e100825484c7 0xb362e986851299) (w 0x2302216c95104c6 0xb844aa82d11476 0x7a41da83430cf2 0x92435387331022))) (q (q (w 0xf2c2fa85b50eda 0x222c487894d0412 0x17c42ed85d90ba6 0x254413185c904be) (w 0x229c2168939123e 0xb3449c425f9286 0x97c13185db1632 0x31c47f425f92a2)) (q (w 0x2532166c4f30632 0x23641d282630ba6 0x824170425f84be 0x98c325825e874b) (w 0x98e1ad8aa884bf 0x10442d8804b0595 0x10b616982e08597 0x17be06383cb11fd))))))) (q (q (q (q (q (q (w 0xfb61e5852307d9 0xa9610282a5048d 0x1a522f8c54f1555 0xeca313c6ed0436) (w 0x1a6436b47ed863e 0xddc3f64699843a 0x10ce03784328fdb 0x18b2408c0e90d29)) (q (w 0xf2c4db48338436 0x222e065869490fb 0x37e02680df024d 0x1ace359874f0a69) (w 0x1aa421283d1095d 0x91c141821e8e9f 0x14e4512421f8486 0x15412342838a6e))) (q (q (w 0x230601b8242914f 0x20ba46cc2170b85 0xc42487c1d103d2 0x49c231801d07fa) (w 0x110c52285110992 0xc4624f84b3096a 0x247e104834b05d1 0x24b62ea84930835)) (q (w 0x24e61e683e11309 0x250e19083790605 0x25362f685eb0f01 0xa8e15382a30dd9) (w 0xa9e29885231555 0x7da216c3470859 0x205c463895903c2 0x7de12f87f310e6)))) (q (q (q (w 0x24e61e383e31271 0x90a460c0331181 0x23042648035005e 0xd62a38836805f) (w 0x1322460c1ff0601 0x143c29a495181ca 0x25561bc86728a6b 0x26de1f180510819)) (q (w 0x258a500c0e51401 0x97c133496384be 0xf0612f83c084cf 0x29f21b8c25f06e1) (w 0x97c5494a0b84be 0x29f612f8af894ab 0x1de253bc25f14ed 0x97c577477984be))) (q (q (w 0xe2612f83889527 0x1c923bbc25f0eed 0x97c089472584be 0x2612f80088227) (w 0x133a471c25f11c5 0x97c00744cf84be 0x4e12f8012801f 0x2d52402c25f1009)) (q (w 0x97c2cf4aef84be 0x2be612f8b648b3f 0x1e5258dc25f16b5 0x97c5e1479584be) (w 0x2d5612f8bc896a3 0x15ca5adc25f178d 0x97c393457384be 0x216e12f885a8e4f))))) (q (q (q (q (w 0x28c237ac25f0de9 0x3ac3b0425f84be 0x2d8614f823e9463 0x269c3f381dd0f9d) (w 0x7840f7880c934f 0x2db6004878a96cb 0xeca5bfc35f0de1 0xd942aa4b87853e)) (q (w 0x215a1b2c5bb10d2 0x4c3c245bb86d2 0x4c3b048578012 0x120c393800910d3) (w 0x120c51c4b898916 0x7443d54b8f8916 0x101a0e7c1cf03b2 0x1fd2203c46308be))) (q (q (w 0x117e487880d03ba 0x4c3d5c00f16d9 0xed415c8962921f 0x3245b24b97875e) (w 0x4c3984b9f93e6 0x15cc1d94ba78012 0x31c3ec4bad92c6 0x3c4344bb39126)) (q (w 0xd2437848698012 0x31c4504bbf868a 0xf8c2644bc18fce 0x6861c681a09787) (w 0xe363f780c71151 0x2a1c3e680c90fad 0x2f0e0748bc2978f 0x2f263ff836d0f99)))) (q (q (q (w 0x178e16385e304a5 0xc125e6c5f50b69 0x2eb2227c1ff089e 0x2eb65cb835506ae) (w 0xf2c1e9803300b9 0xc442648127035a 0x155435680db024a 0x14c4294850f054e)) (q (w 0x1e2202ec49f096a 0x1e8a2aac0cd019e 0x7a441146ad81b6 0x7744104bd183a6) (w 0x1ffc5d688ae97b3 0x20025eec84510ee 0x99a5efc1ef03c6 0x521c0c3870702))) (q (q (w 0xe1e0048013001e 0x22ec45781e917b9 0x11d42084bdd82ce 0xd2410682e097c7) (w 0x2f765ee87fe97cb 0x34c28a8a130605 0x3c5d3451581b6 0x215e0078856974f)) (q (w 0x8725f3c36f04cd 0x2f6445d4bed8512 0xae615c837097b3 0x2f9a43dc87b076a) (w 0x14140ad4be786ea 0x2a961e68aa482b7 0x2fbe05b80c50d39 0x2fc625a83cb0621)))))) (q (q (q (q (q (w 0x23a25fbc2c51415 0x932474c0bb0196 0x29f25ffc025042a 0xd4c4f74c018562) (w 0x4fa4f7cb3d0a66 0x75c09f4c038a0e 0x2a042e14c0581e6 0x170a603c5db1503)) (q (w 0x26d2604cc0713da 0x78c6014c0b8a06 0x3dc07687609807 0x303e0f988a8981b) (w 0x178a19fc509067d 0x183c2e045e380ee 0x12d456689789823 0x12642ce4c13893e))) (q (q (w 0x292e5258744982b 0x26ec35e8a4d0621 0x193a60bc7050e12 0x18540cc4c198bc2) (w 0xf1421141998bb6 0x18e0318c069837 0x1c7a60ecbef0849 0x1c141784c1f806e)) (q (w 0xc4c0dd8c129843 0x25b41b64c238182 0x309e294856c984b 0x77408982790769) (w 0x301c00182149853 0x946128825304e2 0x30ae29b85390025 0x207a570cae1095d)))) (q (q (q (w 0x6c19a4c2d9362 0x1a8c1b6401b896a 0x1a8e5ab8128866b 0x24ea5abcac5081d) (w 0x1a1c3f74c2f8d0e 0x30ce2838c189863 0x244a61ac1b90ad9 0x19e449d4c379642)) (q (w 0xf2c5704c39927a 0x30ee28489b495c3 0x302261ec0570d19 0x178425d8c09844a) (w 0x304261fc32b1816 0x7a453e83b30526 0x12c23a87669823 0x30a413e82550c56))) (q (q (w 0x14cc2a9881f0226 0x210460887fd15d6 0xcac605889b058a 0x190c61f889301c2) (w 0x44e2f0857f0fae 0x7a40ee8b3b15d5 0x228c08983b50c86 0x224c070832b058a)) (q (w 0x17842bf87d7187e 0x19e445088951152 0x22b2089c67b0cfa 0x15fa59dc11303e6) (w 0x2a1c2394c298bb6 0x21041a18a7d0ffa 0x1ff461e87b488e7 0x11cc5cb81e903e2))))) (q (q (q (q (w 0x3844218199103e 0x30a43eb86931126 0x22a434385f5112a 0x2a5c44d84e51676) (w 0x210424f8c0b1146 0x30b2239c113115a 0x303a59dc53f0a8e 0x22b423988a10d0a)) (q (w 0x2db2239c8ab0226 0x14e429b8c2b100a 0x14dc61587aa900b 0x303a5b6c5390f57) (w 0x30f64558c2d8d0e 0x22b4239832b112a 0x2aa2089c8ab0226 0xd8c239c5fd1366))) (q (q (w 0x30fe4ac87ef1186 0x28c2031c06304a1 0x2c4c524425181e2 0x256c32184bb106e) (w 0x26161f189849463 0x25b435e89f10621 0x17f4188c6f70dfe 0x31061128c069493)) (q (w 0x1d82524c0e11491 0xc940af4a2f945e 0x3c407587749887 0xbcc2318c1e81d7) (w 0x3c624f84c912c2 0x49260fc67d127d 0x118c02e4c4594d2 0x311e4ef8a9a80bb)))) (q (q (q (w 0x1d82624c3890601 0x2aa2625c0fd0206 0x7c00d4c4d8e16 0x6e34b86d3041e) (w 0x2cf200fc28904b1 0x83e168830b188e 0x15b21cfc39f0ce5 0x15c3474697834a)) (q (w 0x27c459e468f8a66 0x18aa623c6ff0da7 0x1c2c539448d891a 0x2a7c2b687410302) (w 0x36c063849f0966 0x8940818c0694e7 0xc9460584bb02be 0x314633e87da989f))) (q (q (w 0x1bba619c32f1865 0x16ec5224c538a72 0x25b41a383511552 0x1d0439b8aaf0e16) (w 0x190c24f869b14c6 0xfdc07082d1018e 0x19a455445bb8226 0x12cc3a08a9f0e16)) (q (w 0x22bc07085bb0a62 0x190c04b849f0cfa 0x31440898abf018e 0x2e522ddcc4f1866) (w 0x166c2ce853f0a3e 0x22bc281849301c2 0x31c2dd867d119a 0x313c619811318a2))))))))) (q (q (q (q (q (q (q (q (w 0x118c28886aa8b77 0x25b44f8836d148a 0x1bdc37f831107a2 0xb4407085fd155e) (w 0x31c55f834d0c8e 0x16ec3f988df118e 0x127c0bf8c4f012e 0x16ee619857b0226)) (q (w 0x36c2a98bbd0e6d 0x127c33e88230d36 0x2332334c0c70c86 0x314433486ab8cfa) (w 0xb345c546698226 0xd3418c80db035e 0x20e448a8a8d018e 0x302c33487f311be))) (q (q (w 0xb366198113064a 0x154c3848a4d1489 0x208c070836b130e 0x314455f867d115e) (w 0xd3443346698c86 0x231c41c80c71717 0xb3433487f311be 0x16ee61981130b76)) (q (w 0x17f455783cb0621 0x271e28189c698ab 0xdb4522805d0965 0x1bfc4b686bd13e2) (w 0x127c62a405d8dee 0x3841688647018e 0x16ee0f985ba98ab 0x1fca62bc1af0249)))) (q (q (q (w 0x231a62ccc3318a2 0x19f440b4c5b8cfa 0x127c6278c5b041e 0x83e2dd81d30226) (w 0x1afc1df8c4f115d 0x83c4008b3d0e82 0x68c089849f03a6 0x20e2107cc590b76)) (q (w 0x19a446f88c71716 0x3164063820f059a 0x83e0f98c330226 0x1072166c53f1305) (w 0xf14568804b07be 0x12d4093836d0932 0x26ec35e8a4d0f92 0x25a43828709038a))) (q (q (w 0x231407083631552 0x256c5188643189e 0x31c18c85e1093e 0x10760898c330fe2) (w 0x28f4382851f15a9 0x7141ca87c91552 0x2c322ddc0c7093e 0x15b41af83c707c2)) (q (w 0x25a460983d912ea 0x31541a483450b76 0x23f424f89c71226 0x38432380c70632) (w 0x16ee4ee8a9a878f 0x74c09288150d6e 0xb4407083c70346 0xc642b3838b118a))))) (q (q (q (q (w 0xf1e61987f1018e 0x19a61928c0b15a1 0x19a446282d10565 0x1ad44dd8971096a) (w 0x36c0d781250d6e 0x31c20e83c7106e 0x83c46e87f10632 0x83e089849f1866)) (q (w 0x19f4159c68712b1 0x1076283818c878f 0xcbc20e46698fb6 0x19a2518cc31083b) (w 0x83c1178a31132a 0x28c620e87f08cd3 0xc9460446698cd2 0x2b5625d8a3d8bb6))) (q (q (w 0x2e2e1928b0d9816 0x98e4b8826315f9 0x17f443386f7106a 0x31c08b8c3f1186) (w 0x6ce2b381b29813 0x44c1a686871811 0x29260638a489813 0x25b41798a9d06d9)) (q (w 0x1cdc2ed870b187f 0x127c1fb869b0e82 0x3841688647018e 0x191c24f805c8d37) (w 0x122c512405d81c2 0x165c2ce8559189f 0x304c50886b698b3 0x197462c81a3077e)))) (q (q (q (w 0xa0c0d9882314e6 0x2a841a988010e1a 0x2334281805d0bfa 0x127c33c88df0d36) (w 0x236c04b80c7045e 0x302445782d10c8e 0x2e2c1078669157e 0xa2400d469b8226)) (q (w 0xd445508aa905e6 0x29241888c17068e 0x191c16880e10d36 0x25c55f8c09115e) (w 0x83c117849f1716 0x6e0898669018e 0x304c3a083951899 0x127c1e58c55096a))) (q (q (w 0x20da188c319018e 0x17f443386f704c6 0xd844b44263818e 0x14dc5c4469b835e) (w 0x159c0e981b30b36 0x1a044ad82630f26 0x38434d88370a06 0x110c29a42638c8e)) (q (w 0x15b460989750ea2 0x2aa41af83950de6 0xd2c1a48345182e 0x98c4898c550622) (w 0x2e2c462864701c2 0x23f446e89570632 0x83c33480c70036 0x6e089849f0af6)))))) (q (q (q (q (q (w 0x83e25d83f71479 0x19f4131c1f30fe5 0x14d61978c3a8623 0x1a2460f81f3185d) (w 0x7cc5bd46698036 0x6c469867b11be 0xd4400f46698cd2 0x284629a8ad48ea3)) (q (w 0x2ddc524c1f312b5 0x237400d893d0d06 0xfdc4cf401b8cd2 0x12ec2ed8a3d0c9e) (w 0x300450546698656 0x7a460883b494e7 0x14cc1a989ce957f 0x2e2e5e387cd16f7))) (q (q (w 0x2e2c11d82c5157d 0x1f4c1e5849f0ca2 0x7a45d6423b85a2 0x2e2c31a8796975b) (w 0x1fbc5d68bc70f9a 0xb4411d87f303e6 0x127c2bf87d30fb2 0x8ee19585db0796)) (q (w 0xd5c53e829b14a9 0x20345c5c3b3076a 0x21741c980c9173e 0xe4c4fc8b8a973f) (w 0x2e2c5bd880c9717 0x30e442e82c5173e 0xf2c195849f0ca2 0x29f45cb4b7b85a2)))) (q (q (q (w 0x2e7e1c989f91717 0xd4c3cbca030f2d 0x2e7c40680c90a66 0x7cc0cc893b0bea) (w 0x1f9c45d8b7b127e 0xf2c334823b10ba 0x1f6211dc32b0bb6 0x8ec32388bb0afe)) (q (w 0x63211dc6690bb6 0x8ee195823b133e 0x44a334c5330f99 0x231a11dc01b0476) (w 0x29f41da4a0383e6 0x17cc36a4b7b83c2 0x26bc5d28b9f8596 0x2dec40b80c906a6))) (q (q (w 0xb7c0f9860f10e6 0xf2c19582c50cf6 0x92456287410d4e 0x2a144f887990e7a) (w 0x300624f85db0a52 0x273a5c5c1e11715 0x3241a98ba50cae 0x25640cc8b8b1026)) (q (w 0x21ac32382d10cf6 0x44c56a8c011186 0x1e641fb801b0656 0xf2c2948a8513e2) (w 0x2f1424f823b0d0a 0xcac25d83f70bb6 0x195e11d857b0036 0x24540f986851221))))) (q (q (q (q (w 0x1fba4e7c5350cf6 0x19ec3f981f30d0a 0xac41d949cf939e 0x1ce25c5cb8b06fa) (w 0x1ce63148a55082e 0x8ee11d8657139d 0x2e7a165c6d50595 0x14cc1a989ef135e)) (q (w 0x92456287410d4e 0x195e1e584b50e7a 0xf7c36ac8d905e5 0x2f2416880e1061e) (w 0x1d0438581170ffe 0x93246cc73712da 0x23624d7c1fd03fe 0x190c3288657147a))) (q (q (w 0x31c24f83cb096a 0x12ec19585e1058a 0xd4c46c465787ee 0x83c50186470bfa) (w 0x12d43a086a70cae 0x1784063849f0796 0x193c28589af157e 0xcac25d85e1058a)) (q (w 0x230a32bc3f7022e 0xebc1ad8aa90cf2 0x9410a435586aa 0x96c14985d7004b) (w 0xd542b986f50766 0x17f4461435583d2 0xd5446c83530cf2 0x1c2c195849f0c86)))) (q (q (q (w 0x9621aac7410d4e 0xbcc144818106a2 0x2aa41df85fd148a 0x191c16880e1061e) (w 0x1d0435386bf0e16 0x27ba46cc73712da 0x299c5ee85ad0c6a 0x92411788d9118e)) (q (w 0x31c24f84b50e7a 0x7fc60345ad8226 0x2b542d68355001a 0x195c2ed864f0a16) (w 0x12ec1fb83cb096a 0x6c1958393093e 0x44c11d80c7022e 0x17f451e88b486ab))) (q (q (w 0x2cf41a987410d4e 0x12ec4848abf100e 0x178416289af093e 0x105412946578656) (w 0x1cea4e7c225137e 0x282c1da882f0346 0x16945fd4a6794fa 0x20341a989ef155e)) (q (w 0x22ec168830f14ce 0x24fc3218651139e 0x31c24f81f30c1e 0x178416289af0c9e) (w 0x195c39c832b1816 0xcac2f082c50c9e 0xd54089823b0036 0x2eb459e88068caf))))))) (q (q (q (q (q (q (w 0x22d461b891511b2 0x127c484885115aa 0x6c19583930226 0xd5632b83550476) (w 0x1ce661c8693127d 0x1e040d186b5077d 0xd0c2d4865d172e 0x16b42fe8aa10966)) (q (w 0x30e402e893f11b2 0x22ec32382d1061e 0x302c42e88ed0e72 0x8bc24f865706aa) (w 0x31c00d832b0726 0x273a02ec1130476 0x142c5018355858a 0x178433d864f11b2))) (q (q (w 0x6c19583930976 0x14a4259857b022e 0x127c11d80c700ba 0x142c0c645a98226) (w 0x236434288c28b5b 0x16a433d827b0d26 0x31c02e85290966 0xe4c089849f0476)) (q (w 0x30cc3f4405d8036 0x7cc4a4423b926a 0x8ee02e823b0cf6 0x16a649a857f0fd1) (w 0x195e00d805d0bb6 0x8ec32ec6851289 0xeba11dc65700ba 0xd4c1ad836b08be)))) (q (q (q (w 0x305c62a82f10686 0x22f416880e1061e 0x31c19588f115aa 0x17400d83f70c86) (w 0x242a32bc1130476 0x22d239cc9351816 0x1ce2478c8bb1816 0x17400d832b0cae)) (q (w 0x236451e88bc8caf 0x25245d6880f167a 0x127c25d893510c2 0x21861fb832b0726) (w 0xd0c1ad81a3075d 0x195c430873894cf 0x17400d832b0226 0xcac0c646578476))) (q (q (w 0x252434988bc8e73 0x14a4259867b11b2 0x17411d80c70cae 0x6c1c98113093e) (w 0x9f431a82ca80bb 0xecc1ad83710cd6 0x92433381d510f6 0x1cf454f879d158a)) (q (w 0x32452b852b0e6e 0x181c3078b7b102a 0x127c2f082c505be 0x1514321886f0656) (w 0xf2c614893d1422 0x255c4a385351226 0x1fc4614893d0cfe 0x8ee02e801b0226))))) (q (q (q (q (w 0x17f2165c32b1619 0x231455483bf14ce 0x1c2c35f86a70596 0x302c438832b0e82) (w 0x17400d832b093e 0x195e089823b018e 0x16b625d83f70b59 0x17941aa867f12ad)) (q (w 0x20da1aac32b136a 0x6c440a87c916a2 0x2a7c3ee852b038e 0x31c43780e1061e) (w 0x21841aa88c490c3 0x24f42a285ad1226 0x190c11d81170cae 0x17400d832b0226))) (q (q (w 0xd560f08b8a8477 0x1f2429f81c10961 0x80412a82c3073e 0x14ac064834305ce) (w 0x75401a8580873f 0x176c1cf8b970346 0x255c23d88ef0096 0x284446282d103e6)) (q (w 0x14ac29a89130796 0x1cf456287410d4e 0x205452b89bb0eb2 0x24f4195886f06aa) (w 0x96201ac49f1852 0x1e8c179828904da 0xc3c55485fd1542 0x231432382d101c2)))) (q (q (q (w 0x1c2c35f86a70596 0x2b4440a84b50e82 0xe4c24f8c0b175a 0xd43f880c710de) (w 0x8ec4ad832b128e 0x9b6089805d0036 0x20da165c69312b5 0x14fc2a3867306fe)) (q (w 0x23143238861073f 0x1fc4136893d0596 0x8ec4ad8947006a 0x44c00d832b00ba) (w 0x6c270818c8037 0x1fcc0f98c30806b 0x2654273805d8cfa 0xd4273822f065e))) (q (q (w 0x14d43f840358036 0x6c27380350756 0x16ec382401b8976 0x8ee3ef8960806b) (w 0x5ce168830b02e5 0x2dfa136c6c70d51 0xd0c0be42cb86ba 0x16b62a38bb68963)) (q (w 0x6ec54d8a69077d 0x17f22ddc2d10632 0xd7c4ee86f30692 0x15b435b86a906ba) (w 0x166a1aec54312d2 0x36c62b46578a0e 0x1f7e06488168de7 0x282c15cc2b9075d)))))) (q (q (q (q (q (w 0xae41da486183a2 0x28a426342b983ba 0x8244f084b290e3 0x86c1f186a091b3) (w 0x284602c8b2893c3 0x1e3a23ec47d1655 0x29ac5b849e793ce 0x299e0e38a829453)) (q (w 0x282535c1c711e9 0x1b641514a838636 0x49a10fc21f048e 0xee455246d99682) (w 0x154c0d287dc954b 0x8ea557c64301b6 0x9da586c55306d6 0x1d0439e86a70492))) (q (q (w 0x2d06191889284ef 0x12d22e2c60d0b89 0x2dfe4dd8aa10b56 0x2e2e45d85031169) (w 0x19aa5cfca69024d 0x183431446558caa 0xec45888af8974b 0x2c360738b0c9623)) (q (w 0x2ede074821b10e1 0xa025e4c2d11619 0x12045b442138426 0x170a140c5471376) (w 0x15cc1294b69808a 0x1afc53549fb93f6 0x146c1a04bdd8e82 0x2400787548a37)))) (q (q (q (w 0x36c5ec4c018026 0x15f44524bd981c2 0x23061bb88c09813 0x88618f822117fd) (w 0x17125ffca6905d1 0x16ac17445c587d2 0x1d343a286a711fe 0x12162428ba491ff)) (q (w 0x2e9619380f30281 0x304602a81c51689 0x86439487031485 0x1d14017435f86be) (w 0x2bb43ba402f8dbe 0x73409e807100ca 0x141c0f1859c80cb 0x1bfc4f889888e07))) (q (q (w 0x91610b824495db 0x23ba0a6c5130299 0x80c170451394ea 0x278607489e09827) (w 0x1712429c4f710a5 0x172c2fb45c58baa 0xb6632382d88bef 0x5ca500c6471401)) (q (w 0xcbc19f41738c8a 0xee61dc83d6867f 0x1e521ebc3bb0e3d 0x191c5e1471f83d2) (w 0xd5619483549787 0x25d2508c5d11421 0xeec558497589ce 0x17be27985ee9563))))) (q (q (q (q (w 0x21ea49cc3bb1271 0x17744e7487b83aa 0x1a6e06c869a939f 0x2c32557c4e7155d) (w 0x190c5e44b0d8c8e 0x1f7627387dc9793 0x309a28ac2eb0a29 0x191c4384c1f89e2)) (q (w 0x8ee323823a90e3 0x4ba5dbc647176d 0x564078412f8c8e 0x566194887a81e3) (w 0x145243dc0c1155d 0x191c07845158cca 0x1fde02d87f681e3 0x106a557c3cb0969))) (q (q (w 0x143c3594c2787be 0x30a60eb8b9a8d67 0x4aa61dc5cb0035 0x93a626c1c500ae) (w 0xf140b1424f865e 0xc2c5e44c558096 0x39c185823a98af 0x2211dc2d106c2)) (q (w 0x49262cc48b0906 0xa341164c5d8376 0xa362ea85c5090a 0x121627384e30fcd) (w 0x2efa62fc7910dbd 0xc341af87291066 0x144e28982468e53 0x1662419cabb0fc1)))) (q (q (q (w 0x3243ff4abb83a6 0x32444d4c619126 0x1f7c4564c63900e 0x1d3438581728fbf) (w 0x319e081877498cb 0x183c11b804104bd 0x894624404184c2 0x97e2ac8762846f)) (q (w 0xb92130c97f0249 0x35e16a80d7188a 0xa8216ac9dd108d 0x7fc18242a1868a) (w 0x87c16982e4868b 0xf5a169c6a70dce 0x216c04f484788c6 0x26fa04fc1550326))) (q (q (w 0x64e2ed8c41008e 0x1aea147c28f04cd 0x313402b847f16ae 0x25fe1e189be90b7) (w 0xbec1c0821105b5 0x40e08180fd12fe 0x27a108c27904cd 0x2aaa04fc08103a6)) (q (w 0x131c42484a50bee 0x113e460844e8703 0x2612252cbd11001 0xf26208840f0792) (w 0x4ba1ebc03307ad 0x1ed2097c2090406 0x1734485440f8372 0x4ba2fbcaa71222)))))))) (q (q (q (q (q (q (q (w 0x4be175809705a2 0x137a460c35b130d 0x150c1eb497f8922 0x18ca1ebc4c70992) (w 0x129c21b463381c2 0xda410c8a42886f 0x28ce0748a32930b 0x91c515ca2b05d1)) (q (w 0x50409f804b0166 0x2f4616883a496af 0x31063f9832d11bd 0xb8a622c32d1129) (w 0x1ad44ee896d1306 0x1c22624c1250d6e 0x39c554830f1616 0x39c53889869617))) (q (q (w 0x1dfc5334a7186d6 0x282240c481055a 0x29a44ea477f861a 0x260a533c0bf0f46) (w 0x36c35a8a6712da 0x2ffc0954a678d5a 0x1fca634c34b017e 0x982635c8c7061e)) (q (w 0x29c2130c553034a 0x36c6244a718aa6 0x2e162ee8b849893 0x1fda530ca611551) (w 0x8246344ae595ca 0xe6a634c1bb063a 0x2c92636c2a90e22 0xb1c129431f863e)))) (q (q (q (w 0xeec1de84c2964b 0x2f602980bc8777 0x20421c0c3e10701 0x130436a43bd81ca) (w 0x38454a46d587be 0x1b6e38d86da9023 0x5ca38dc0fd18cd 0x123c3774a9581c2)) (q (w 0x97e2b1825e98cf 0x1312453c2ad114d 0x1dfc3eb43818702 0x170a050c0a1062a) (w 0x136a2eec3eb0bba 0xbec3394c6f8a02 0xbee27c855f0c9e 0xf2c3e8863f13d1))) (q (q (w 0x2f6a638c2090b9e 0x119426b4bdb8abe 0x31d60f4859698e7 0x6060c081850249) (w 0x4920c2c3231419 0x16fa506c4f1018e 0xc8c3274c778bb2 0x189e10c862698f3)) (q (w 0x248a03fc44900fd 0x4a224c9190cf6 0x27b41fa4c7b8a3a 0x170c182860d09a6) (w 0x21b417943058b82 0xb4405a80c30c4e 0x12411649ed861e 0x198a116c5c10b7e))))) (q (q (q (q (w 0x32429982e30df6 0x191452846fb86a6 0x27c45268bf094a3 0x2fc6272849f0d7a) (w 0x1ae606486b91679 0x278a63ec56716a9 0x1c021e6c207079a 0x17342da47018526)) (q (w 0x7140d787ac8b6b 0x208c0d687b88f5b 0x15c48247ad8f5a 0x36c1304c7f8f82) (w 0x2fc62442618c86 0x13dc1f384d69903 0x1ba443f43e78aba 0x15455b4c839592))) (q (q (w 0x2fce2ae8bf2956f 0x321624b82c10145 0x135a609c3511825 0x1a1c4904c878786) (w 0x7cc49188cf1913 0x1a1c2dc88ce9917 0x248419389251246 0x19e44914c8d8ba6)) (q (w 0x32260f98c88991f 0x32361938c8d0c9d 0x2464648c6851245 0x7cc4908c8d0a0e) (w 0x29e44914c8d924a 0x323e6478c8c9927 0x233a5cecb9d18dd 0x1cfc2244c6f8d0e)))) (q (q (q (w 0x32341938c8f1242 0x16437082468893 0x7843ca46e18552 0x29f41d74c8d864e) (w 0x233c19181e9191f 0x299c49088090d0e 0x19c429f860b0c2a 0xa43f188550ce6)) (q (w 0x1124491838b1056 0x1264160862894cf 0x24843e085d30c16 0xd3434381af0dc2) (w 0xd6c1bc8389119e 0xa422487e310aa 0xe2c41582090b9e 0x1f8c276892314ce))) (q (q (w 0x28f4440889d0892 0xb0625d891b07ee 0x193c1918c89119d 0x16e21c4c4490a16) (w 0x248434388cf0646 0xfdc49183890ba6 0x324c160c2c10976 0x1b8633e89228713)) (q (w 0x2fc1a98a2b15cd 0x1e841828809042e 0x19e449085d30e3e 0x82437088cf0646) (w 0xfdc42a8923113a 0x1f8c02d82c1124a 0xe2448c80290892 0x176c16d42c19236)))))) (q (q (q (q (q (w 0x83c44042db864a 0x13e460c420f8582 0xe261688a608583 0x1214299849f0ad9) (w 0x17844fb4485822e 0x27de5ae895a8dc3 0x28ae638863b155d 0x21641f581ff0b85)) (q (w 0x15bc2b4890e94c3 0x10e629b84388ad3 0x26ba2b7c5df15ed 0x1a1c43549af858a) (w 0xc9c5074a6790de 0x3400380110f0a 0x1c008878501f6 0x19f44374a0f801a))) (q (q (w 0x343af81f310e6 0x1d7c5338011000e 0x1d7e00680070022 0x2a0221cc5390871) (w 0x1b32533c1ff001a 0x2ec44546cd8a72 0x2a0605981429117 0x28aa57bc32d0add)) (q (w 0x1a144374c93818e 0x1f4c056875e992b 0x302a64bc7d30a12 0x2b5c1b64c998656) (w 0x21542738ada9937 0x1e145308b7107be 0x325c008800d000e 0x1cc43c582090646)))) (q (q (q (w 0x1c64a885d1932 0x2bcc2ec8011001a 0x298664a885d0a06 0x324a56dca3f14cd) (w 0x18842084c9389e6 0x2cc0a1804b048e 0x1db437382091456 0x27c464987d314be)) (q (w 0x172c2fa878f0ed6 0x325442e80290796 0xed43138b608c43 0xd0c1a380cb0176) (w 0xb4451b82e51826 0x18842728783141e 0x1fe40f48c930fa6 0x1b9c35389f10e66))) (q (q (w 0x1e3c3b6876b0492 0x2b6c324878b0412 0x212c01488550796 0x29843aa85cb10ca) (w 0x325442e886f0bea 0x3400380110e6a 0x7fc25d8c068c43 0x13e40c641ff801a)) (q (w 0x325442e81ff0f06 0x44006800714c2 0x4439a8621107a 0x2a820c6c00d000e) (w 0x7fe1048c9313be 0x1cc419187850eb6 0x1e2c19687870656 0x29843aa818d0612))))) (q (q (q (q (w 0x3400880070e6a 0x460ee8afa801b 0x165a006c00d0ebd 0x229c3c6418d889a) (w 0x19260e288f48c43 0x27f23afc4f909ad 0x1d7a3fcc4fb01ea 0x212e1e1883d8abe)) (q (w 0x1e12432c5d91801 0xa5c30b48f59742 0x324a14bc5c30b7e 0x16c5418ae70d4a) (w 0x27f602d8ace93bf 0x1e2a507c6790ec1 0x298618482f105a2 0x1d82567c2d117f9))) (q (q (w 0x10bc425897d0d0a 0x1dd40068429086a 0x304347484b941e 0x7a40f880150f1a) (w 0x2c2c00a468f8346 0x1e2a507cbad0f16 0x1cc458c873503fe 0x1d6c2738785141e)) (q (w 0x2dc2507c8431036 0x300464c8adb8bb2 0xf0c339835b141e 0x1a144be8687144a) (w 0x2d4c3b086790eea 0x10d4214842f1096 0x12543104a0f801a 0x1cd42cd85cd0412)))) (q (q (q (w 0x1d84342897d0a06 0x3421a8429085e 0x1e3404181748c43 0x1ab455b80b3070e) (w 0x18843aa84ed0fee 0x1c1c3848add0d7a 0xe8c53081651036 0xdcc4b1837f073a)) (q (w 0x191c33c877506b6 0x1cc43c5830901c2 0x1d843438a250656 0x10d4217884b16a6) (w 0x283c339800d0852 0x1a1c51289550f0a 0x10bc3b086790eea 0x1e1c00684350852))) (q (q (w 0x2bcc1918ada870f 0x28941e18c990a06 0x1d84342897d0d0e 0x3421a8429085e) (w 0x260c33082e28747 0x27744dd896d0966 0x16c09386b70d6a 0x31c24f84ed0052)) (q (w 0xf2c29987968c43 0xd0c356c5f50b96 0x2eb45cb8735002a 0x14fc06386210e62) (w 0x1d54276849f0d1e 0x206c06d875b0746 0x19e43ba83870ace 0x2894342897d0f0e))))))) (q (q (q (q (q (w 0x212c5a987610d0e 0x3421a8429085e 0x18843ad468f8f16 0x1a3c195878b0e62) (w 0x206c06d83a30eaa 0x1e1c1c3853f0ace 0x19e43ba8687144a 0x2d4c3b0868512fa)) (q (w 0x10d4214842f1096 0x2cc5fc4387801a 0x16e44f88115155e 0x15fc2e4878f0ed6) (w 0xe8e1e5832d1086 0xd0c29980c90f2d 0x1cc41aa8b97002a 0x7bc27283cb0746))) (q (q (w 0x1d6c24f857f0b92 0xcb439a85f50f16 0x1a144be8687144a 0x1d8433c8775070e) (w 0x10a4217884b16a6 0x15fc432800d086a 0x1a14512897d070e 0x10a421787610d0e)) (q (w 0x2aba00ac00d086a 0x139424f87f7159a 0xf842038a64870f 0x101e18d89fc8747) (w 0x10be31b863515c1 0x52347c0b50d21 0x4c3c5c7630012 0x16742ac848b0e4e)))) (q (q (q (w 0x1c9e281859708ce 0x139c24f8c9b0bf9 0x139c0638c488f1b 0x17641f48b728f2f) (w 0x1ae61a986b89037 0x212e24f84e512b6 0x2d4541820901ad 0x2196294895a81af)) (q (w 0x26ec4b2887d095d 0x25f656f824690fb 0x29f24fec2d115c9 0x1b542644a0f856a) (w 0x9e41b84a6192da 0x76439282c30766 0x2b9614f83b495c3 0x2c2e2df847109ad))) (q (q (w 0x2dc2578c10115e1 0x2b7c5734b6196d2 0xfc44b34adf80b6 0x2fc1a982e892cf) (w 0x2e861a3862696d3 0x9625fec4631561 0x23e212cc5470432 0x155c26c43218642)) (q (w 0x2ae627a8ab891f3 0x2c2603c56f1229 0x1a244ad4c49819a 0x18e431f89ee992b) (w 0x16c22283b88c73 0x5bc25c80a7009a 0x27c409280bd0256 0x29e06086bd0d92))))) (q (q (w 0x2f61b0830b130d 0x1116282807502c5 0x187e2af84f90c3d 0x187c17dc2fb0e85) (w 0x17fc2464c9789f2 0x17fe07784da891b 0xa5c21384691035 0x2a742624c9d98ee)) (w 0x1316070896d09a2 0x165c2ce848f1301 0x9a3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(6,1335409),(7,119860593524871),(8,8302007728900270465183),(9,119860593524883),(10,80273342496881),(13,761166618121920597),(15,311992928795602618697113722910),(17,7969822190145161576581),(18,70124486732195721007906981),(19,8560262142083443769477),(20,15099961385),(23,69122249362666984037601406715074740231),(26,93997118714294714619019293),(28,128450951049373550557331463),(29,4503229785279919867520021058207892),(31,15570378887),(32,4888635183343413297380962224930985),(33,113260906021007),(46,83571272851480),(48,70125667467947571359654023),(49,70125593644933131707662489),(50,5152266890178884779361178118946942),(53,70124486732194071404748933),(63,9887945740058032709636),(70,132506252288184),(72,62871559003799854343397511),(75,1491011),(77,13356032097),(79,557121078272726585324201902213),(80,92369177747511),(83,583941158852477301426317558196533496881177),(84,124824616366432827151122451),(85,7969822190145161552008),(86,118760746262681),(94,11437373174605322559519),(107,3407694903900994281742657531355155),(111,693273021577830168731614085127),(117,9371662145907978174590),(120,3813849393706991254638464115955618066288754692),(129,574461911188572574482120761480),(132,972895730502393991),(135,963870386419859607),(137,761165517469425716),(143,9408852906269245431953),(151,3456759799952352037430425803351889702669139972),(164,3023177),(166,10404391531424638009371),(171,9408924972659309617328),(172,7121289982101438062745),(173,68009493665100585403318407),(174,1085491218744549511),(175,101167352062102),(176,132505648242841),(177,72846340934460285912645768),(180,160630060596891669320068071977207424327702),(184,72846082639510304825008273),(185,11437553318590417379350),(187,8301958157414907936913),(192,693275137234939515924220420116),(194,106115154305174),(195,118211258949768),(198,8302034751047857709216),(199,14497161351),(201,963880283702370455),(203,118210990358696),(204,17114194089),(206,549707643026093256057979797638),(208,9408839372927153725590),(217,9408852908468805558429),(231,725166955476254736),(249,2089201),(250,84630747841657307924733972),(251,76773910556256533804711960),(252,869295894964731965),(253,26643038307),(255,250089580302790492980439752729),(263,100611153100873),(264,851282595832701090),(265,71333560125763489547518084),(266,11544076420),(270,1324083581899038726),(271,402913099930024529724079388474828461768710),(272,70124818805116444597387433),(276,27381235811),(278,1071984266878238888),(283,9408668240540165546146),(284,17114579007),(285,232759326963799324054486687775),(286,7121298999747529646233),(288,29319587378422851043532808),(290,732910980079206987729029373977),(292,3481957),(295,127558449701017),(296,716156463525953660),(300,1405091243349820229050622562993838442808680487),(302,7969961814377993674887),(303,9408920465212465315952),(304,2576083923407838465634579584851988),(305,132501352726552),(306,13134568226422339821604),(307,102266259734690),(310,2150175606465360032561456377667590),(314,557131355138398558294891462802),(315,844307751627136604152753627156),(317,139654083879009),(320,6916581478613943833437058046877713),(321,8302030241949530955840),(322,767558489734897463724165423142),(323,1648379043718479921),(325,93701159859478093910958102),(326,8892262999164003352710),(327,860289795288826018),(328,1144046262788145329),(330,67102172214685994126139542),(331,1144046262318383302),(332,557139212270719285252192338054),(334,17114579151),(336,122105418783588687511167017),(337,14610330271413866733609),(338,732891939054790170753278222344),(339,119688268305299409180672066),(345,1144046255204180033),(348,68009198643313239322280095),(351,102762421346446116274118676),(352,1085491219684327593),(357,14905446628856175190060),(358,12618577297518587437078),(361,4828265160726108627742490395117390961171300358),(362,1032474637598514405937420509204),(364,11437373169657520111635),(365,100616656683144),(366,26296534901074886576562205),(367,15973810273),(374,11437260579666835849238),(378,963872030854742070),(379,7969822190145161576469),(380,130869356172006858332340249),(381,9408884436414976680119),(386,72846340898422691659702438),(387,8855121781692070961176),(392,1085451081469141016),(399,9408708775686329204905),(400,534855083855356024229456953479),(410,17281749012675380203244990994883747848),(412,1270082716897075218),(415,905316444572688534),(418,101167352012950),(423,1013431976714576025),(426,9408708765239559299225),(430,947016674391684149339162598110806113016370172009858612692748775637012),(431,2393604138207550880198691016532009),(434,144295676237479092629783422816950273032236),(438,103366404595866019574505497),(440,869299742987010207),(448,32522225018673593348898117115195992547684008509444),(449,943342954769967026144683524116),(450,1080973870121197640),(451,2048738797228021512663954838724628),(452,215420307399721715249061240852),(453,140202833535135),(454,1080947480969519125),(456,1085498367650930864),(463,9408708740496185090135),(465,56831149707673279064043743775665193015),(466,93091014622876103306788905),(469,117661166960729),(475,7583989825),(476,30225949719762040749342724),(477,12618104422856315822147),(478,14647106643980540108804),(479,84628017489329076144701465),(480,8302007725051375820960),(481,896305396087570564),(483,139654083878977),(484,245448422574926069058715598029328151317532899547348996),(486,14623232161494616399212299771600601093),(490,11953868503918762827780),(491,465525886028393280825310219089605591900164),(492,215427259092119380839597547540),(493,13423386756),(494,13691822212),(498,1468216364308684806),(499,123709488226505),(502,102763306808175503287689289),(506,963883583378350214),(515,693273021504119760228584726550),(519,648546935858503705),(521,999917877820309556),(526,15100879001),(530,15053020595190753755202),(532,923326993851793540),(534,11363757331797856657444),(535,304565894498710824090293936201),(537,55616823422432118175875205),(538,986377388634980484),(539,103367511432038939214929939),(540,1013431426018992285),(542,126034354072504369630814285),(544,968380031213469726),(546,72846340934452039239540881),(547,13134550210374026240036),(548,12282175572),(549,12885827668),(551,7896075759443122610328),(554,102763306745121808962527257),(558,127557845721241),(559,869283245211238428),(563,1013430876934627488),(565,99135643833552435346219033),(569,26297272802366881110859801),(574,812120101421584147895967621137),(576,153825908923963986120947519625571409772561),(578,37220919398605359475612037184812662804),(582,8892375591354986004653),(589,68173278027813),(594,8301899612812734611484),(600,8117288054694178029629),(610,1022608593615646006015928229913),(613,1906764406486890619787100750528520),(615,77076142290422957662797969),(616,72846082657525253089427486),(618,122608969900183),(623,119860593524820),(639,977365238222078024),(648,12544213862120780636180),(649,153824911779821020458324547491185597644808),(650,77075810226458299862294551),(652,56829060906724880375799227617009877062),(653,1004423126179086523),(666,13490266265),(669,963862685005815845),(676,1144031963700273247),(682,8264848494286016135264),(692,1148540514956050484),(694,1866199586675567090989660689842196),(695,132504641536153),(697,869296994543542434),(699,127557845917849),(702,126035018231857714196570165),(703,127558449897625),(719,8892344073304956797065),(724,1044941223133708312),(726,2393564521407059343752450497830932),(730,107598567396306944564469796),(732,1148546011037630647),(733,26297272815874931079487513),(734,102762421323924269040902169),(738,132505044328614),(747,70124818809619494066225312),(750,118210990252198),(753,8892235968219517862033),(755,13429788193594314162220),(756,1648379043718479918),(759,1032472521277227706945060118553),(760,980486898419931577271290789954),(763,131954817966121),(766,11363577188362450542617),(767,972895730300821651),(768,16108069068),(769,16108069036),(770,15906472108),(772,9371635123209427206198),(779,1144046262788145326),(781,107901241469467436509331485),(783,140203370750167),(784,37387072915410240042725961285612281878),(786,1013429226996031622),(787,2150098843603716459575852614696964),(790,1823994134176776196),(793,819741999438700567),(796,37782916756040582982688797),(800,15790962431127678763058),(804,693273020766173429488393814033),(810,115457101777677043888775230),(811,1013431975908999321),(812,8892344074403931488409),(813,11364045558875070693396),(814,131949784760417),(815,126035128849273411341033549),(819,819742001922236439),(820,5756068766866458976280),(827,118760746180777),(837,1013430327178428571),(838,1785062519713513710875546589773832),(839,118779396986059571631013892),(840,1769950938648330244),(841,140200686051497),(842,1787965337157812228),(843,15287907014046245609382798970784497684),(844,32038674249289998237229062),(845,292180448775620523464566497305),(846,1842008532686258180),(847,13134568226422340083780),(848,1785067471473744751977227037753366),(849,17281748995341499385625023305551626248),(850,2793769),(851,3547445),(852,123314344747336099095494722),(853,900825487114215496),(854,2535581005433850519493212601819156),(857,2515281263158860604190494181310492),(860,309511609325692409056575504413),(862,3514649),(863,3547417),(866,3318043),(867,15089819494550180372486),(868,3514653),(869,3547421),(870,68010268680581851062206621),(871,3547423),(873,129661906236050908331286557),(874,6288121416977063199728970563510322),(876,17281748935912820717339922856696512520),(877,2679079),(880,8892199939422498881672),(881,841871768019124067221748989972),(883,3547433),(884,900803498021822473),(885,15385134061506068627506),(886,1783483730447679532),(887,981897982155882520),(888,1819512527466643500),(889,693273021577870709375000322068),(890,68009198625294443101831325),(892,963857191877664901),(893,309521886043722871594081992733),(896,869295894897680544),(897,1013430876397346969),(901,3547447),(902,17114603727),(903,2109598406346506581414622848909320),(905,594283459296003503592200994960),(906,3252551),(908,12618144956902162473030),(909,9371770235597569949822),(910,732891939054749636707565772808),(911,72846082535910472508784797),(914,7121289990347775271057),(915,9408920465212263964832),(916,27039096188413661461428653334690322376466584715268),(918,15938536383717355175986),(919,905316444572688532),(920,756685010740740136),(921,128150748948012475185659933),(922,80273342496868),(924,14497095849),(925,314463369482712331315556114457),(927,132506252148889),(929,1148541614534877334),(931,963870386419851397),(933,72845455238512379174199438),(935,555397317154977942491610418834173057417282),(936,2555893127108827505275501581492254),(937,711654512695975969),(938,900800198816596040),(941,80273342496852),(943,123709958054086),(944,80273342496892),(945,1080983771162443888),(946,104465954169007),(947,257522056942897136030431387656),(948,309521885785468468857410125844),(954,1143994578694602878),(955,72844901921771756960628896),(956,58337460022480482499559581),(957,139646366261300),(958,1080944183911415920),(959,92362802389045),(960,15237560108916392214578),(961,963850593599782998),(962,819735405523927094),(963,684627416702812184),(964,1008886589873487968),(965,8855419053362740609158),(966,26297272838395678129823769),(967,107598382910851808959569961),(968,1032473428561865710277509947433),(969,85766269542453),(970,72844901903756807286030493),(971,1906761930001980204349307515822105),(974,3383679),(975,15385071003414905503780),(976,16175005880),(977,693273020434118519865450110998),(980,1080943083728019497),(981,8302030241950336262196),(982,864777999537676313),(983,12580949705037439074324),(984,732920954123186789629779320849),(989,8302025743848065728657),(990,103367511405016790553796627),(1000,2109620692288900960889202582781972),(1006,2393557092255555536847344857432084),(1007,1144000075715485717),(1014,7121267467952061677727),(1019,5679292592766211999118377204523028),(1020,1013428126947205273),(1025,1906761930002459846718472539512863),(1026,77077323039690005949947956),(1032,5679292592765584805315171336822809),(1036,119860593524836),(1037,972891882614522057),(1042,104465954169001),(1043,703187724824897537175839735820),(1049,7379400274594278998037),(1053,10470203527),(1054,140202833797318),(1055,8892344075503711551645),(1057,140202833617055),(1059,3505205672211856277508),(1060,65969876167093161339265914265216925700),(1061,5152044026514697055416154260389917),(1062,7379517371482253041727),(1063,1013428677843869843),(1065,123709756727497),(1067,981897982156128310),(1069,18777455028960228871762195688397635601),(1071,1751936540138848260),(1072,58337607600932823512637597),(1073,56494340006368608151984496294695583748),(1074,1143983581094977621),(1075,26296534923593984560586772),(1076,119860593524860),(1078,14647012062339038109700),(1080,1906764406487333341657515841339414),(1085,38386604889070058491584537),(1086,8458022326779689468425633375223844),(1093,14647097636781151133702),(1100,140202162528415),(1107,732894659248524227467590967313),(1112,107598235323386772274618404),(1113,11400641839687277518884),(1120,93698798068213875686678559),(1125,9408708773486836179104),(1132,16783369646371238462501565343279161364),(1137,58337607600940520094040209),(1138,15973294177),(1139,19948973304261589440970756),(1140,2150145887743171664255145149112326),(1141,67405731727066671241920652),(1143,812122821762973238486863740936),(1144,6789221567172472012854),(1145,1866199586675050582155596822396948),(1146,534855084039688349279874744374),(1147,1866199586675050582155596822380552),(1148,1013430327178879126),(1149,900799098633592913),(1151,6957126491989396840336952983461908),(1152,3791270978429380427069598030200042401133142022),(1153,89466672332408328712167460),(1159,119860593524788),(1167,762601591975068479025706147860),(1174,8892344072204908544196),(1180,262470492369558262365773406226),(1185,1148524020133732502),(1190,1860051524471373874),(1192,846786653429897554816791928851),(1194,140202632290487),(1198,139650862653537),(1199,15570616391),(1200,103367511432038939215175702),(1201,1148524020670759074),(1202,3416421),(1203,123709555400911),(1204,2393542236369772647757286555721750),(1205,1148536666665377990),(1206,3383639),(1207,1143997876625350680),(1208,3383607),(1209,1785005566613209172068741805162504),(1210,232759024658426834214059188244),(1211,85839452097665674579779604),(1212,693272719272588296476533399572),(1213,4462669916623847844076646281920645),(1214,17281748935912820717339926705188552712),(1215,8302016732800855711828),(1216,1013432525395492894),(1217,12617996333166656643094),(1218,767561212105392368128467787817),(1219,93694961032856553415680031),(1220,12544200349122673844244),(1221,999917878961758361),(1222,122060287959175),(1223,122105418783589787157012521),(1224,693272114071808711919443034120),(1225,93089501971846011145134105),(1226,101709120864280),(1227,725147716170547230),(1228,68010047175512486482985096),(1229,119307279958088),(1230,119307280056392),(1231,119303454654488),(1232,812120101089538254818597478468),(1233,103065279977135281921474630),(1234,1044953871073935400),(1235,869283245211238424),(1236,4381456082570165067537778129305630),(1237,77076142159802075190575246),(1238,103668968123693699798007840),(1239,8892375584756775329955),(1240,140202632290463),(1241,2548021),(1242,118760746188969),(1243,812120101089538250969568321543),(1244,1148519072331456662),(1245,3416405),(1246,1866130252360779871084523250941964),(1247,127556637876393),(1248,9371914354632258617416),(1249,15384836788193312669716),(1250,118761685852310),(1251,1085491220154228896),(1252,123709487833238),(1253,1318510146938183532983522861252628),(1254,132505648308408),(1255,8006792252682398990505),(1256,869299742986715220),(1257,6288178384889771512600837054963736),(1258,93091014604860055328464916),(1259,9408708773486836048025),(1260,10957852425724613115940),(1261,102763306790159455443656724),(1262,3416373),(1263,415978381713108326195998801945),(1264,1785067471473855432441669295087623),(1265,1785062519713513823478733091405844),(1266,119307279974472),(1267,103064911087296949554421801),(1268,2109620692289638961272484285153300),(1269,1080943079768596521),(1270,4427119891651573693960647503465179189317148693),(1271,309521886043736398337828888605),(1272,3514709),(1273,725163659089150004),(1274,725163659089313856),(1275,132506050347132),(1276,725165861937872960),(1277,70124818818631641123307656),(1278,14623272704025765023789447448369504276),(1279,7416419872882348327024),(1280,11437373172956122243091),(1281,132503365992502),(1282,1013428677374115933),(1283,9408852906269245431961),(1284,900812290423848985),(1285,7121271971551219277981),(1286,693275741587137331949958537238),(1287,7121294490099111927953),(1288,99136086568917154631327761),(1289,869299739899117598),(1290,72845197092194933510815880),(1291,15287907014040200980392813865637978132),(1292,11363568181163262910484),(1293,963875881762955350),(1294,693273020434010430175254290440),(1295,15637405748),(1296,109959485071449),(1297,702607724915138581),(1298,981897982156210240),(1299,1148536665188794551),(1300,72241877975104578055897222),(1301,6896269355729007897765530208378900),(1302,8302025743298779947161),(1303,4381456087406237375484702779031676),(1304,123706400538648),(1305,767558490878600102642631122951),(1306,139646366261332),(1307,11363464596172743024676),(1308,1144034165945630846),(1309,140203706032311),(1310,117661167444137),(1311,127558450077880),(1312,117657945448500),(1313,93696104730989123407880230),(1314,103367511432038389324652566),(1315,11437553318590417379366),(1316,16174268540),(1317,849259511784278145045908594756),(1318,3514711),(1319,1013430327178879174),(1320,11437553313092724842521),(1321,732891939054749636707565772838),(1322,1085498367650693292),(1323,102762273731957281459183645),(1324,83571407331352),(1325,107598124629397786098835497),(1326,114852565098902885036040252),(1327,3514697),(1328,4605525872181561079752818661492101424949379094),(1329,900825484295184448),(1330,103366625961301253502320695),(1331,127557711757475),(1332,2531609),(1333,693275741697817789794676277265),(1334,833265998501306502),(1335,972895730301067411),(1336,314463369556566863255616004127),(1337,58337644494420970931740829),(1338,2695465),(1339,1085498367650955468),(1340,139646366130260),(1341,105561640108129),(1342,869298643609600157),(1343,62871559003799854209179781),(1344,7969822190145161461781),(1345,92362802372633),(1346,102762421323925919114084425),(1347,85767611424789),(1348,1144019866925113441),(1349,762647835638171515584808034324),(1350,1144024264971296837),(1351,869298093920936096),(1352,1866199586675493380595453123526664),(1353,72844901921771755551326367),(1354,93696436884977388666396697),(1355,109956867596340),(1356,900819986737045558),(1357,93090424349583742737989661),(1359,292182262422707962826025254932),(1360,11363577185613537116185),(1361,109956867596293),(1362,262470492295739760873408970758),(1363,131948442361897),(1364,11437373172956055117849),(1365,14610298737421724516418),(1366,3481969),(1367,102762421305909871135760404),(1368,32039854985043498058178566),(1369,68175425380373),(1370,2393477854722759352351050097147924),(1371,693273020434064476669653205009),(1372,693275741144415467583859531798),(1373,8302034753246813479069),(1374,2924841),(1375,596757224934995070057773809821),(1376,93090424309049696622772249),(1377,122060287959241),(1378,3481929),(1379,2695449),(1380,756683907134595081),(1381,93696436745360301518741529),(1382,2793753),(1383,93696104730988573517619222),(1384,109959484973125),(1385,8321835045),(1386,109963445084247),(1387,2810165),(1388,93393873393196100668145686),(1389,905332388967809158),(1390,3481897),(1391,16783288479585856895087536728673820694),(1392,58337459959424040402411665),(1393,869283249304879120),(1394,869298094524858417),(1395,732891031327367257607480066056),(1396,17114316975),(1397,47152460819958130486222870),(1398,11400502216552681644052),(1399,1148539963723579554),(1400,9371914363979785339006),(1401,14497161400),(1402,767558489956262898957153460249),(1403,132504641609881),(1404,1085473625552068770),(1405,8302007728900270194847),(1406,140202833592479),(1407,8892344072205848141984),(1408,8302007725051778171037),(1409,8302021240249377882269),(1410,128100621516872),(1411,65289410679057909577621637),(1412,1144014369366417449),(1413,1044953875235856582),(1414,314463369556634417250026536991),(1415,139654083878996),(1416,596745436616959212169813287069),(1417,1144031963700494431),(1418,1148524020201087142),(1419,7121262964898364047376),(1420,15100870713),(1421,1148550409084084386),(1422,8597155634078012596377),(1423,131949919182948),(1424,1080973870255546440),(1425,1148550411701584048),(1426,72846340749786860317974664),(1427,101167350997015),(1428,812122821762932697843544236040),(1429,812120101089506725772176728081),(1430,869295893890195517),(1431,101167351906439),(1432,8855256897381701705751),(1433,1148522920621867038),(1434,103367511432038389325045782),(1435,841825826218405936610255470601),(1436,2109620680803662948188856632287240),(1437,9408708725652643831860),(1438,102763306749625409194074141),(1439,732891939054749633958316810245),(1440,106115287662644),(1441,1080969466973855761),(1442,17281748935912820717339926705188536328),(1443,2535551290943898797158613677056029),(1444,6752265023136403062824),(1445,139646366261348),(1446,1148550411701502118),(1447,9371815281487770419216),(1448,7121271963854436540561),(1449,981902380337037398),(1450,77077212224097230953635997),(1451,2408730955851024605776088851593680351941435428),(1452,7708197100478522779962659396091940),(1453,58337607609948269104570513),(1454,17114734814),(1455,140201759989950),(1456,1044943977416294551),(1457,129659360333134167904780296),(1458,869283249036984348),(1459,7121289990348714778769),(1460,93091900048575592447320089),(1461,8892199941622528737425),(1462,1013431426018943028),(1463,8560262138234951237764),(1464,1044943977416294534),(1465,8560262142083645120710),(1466,131948912320577),(1467,16106922049),(1468,1080969472074588224),(1469,58337459990954185596313753),(1470,16107700321),(1471,567642165431866175188881030437783216529428),(1472,7895918079571503816727),(1473,107599010100150317097787465),(1474,7969930299079226892441),(1475,869299194036486193),(1476,1013429776953188476),(1477,977381181140566070),(1478,1148538315999994054),(1479,9371959419221405409406),(1480,8302034753246813757597),(1481,140203907358903),(1482,314465183129844807774209490964),(1483,77076142290422958132576416),(1484,8302034751047723458720),(1485,8302007724501753921695),(1486,7932928714642126192737),(1487,93392766444402401131790344),(1488,170158797070203461017491916287379673071620),(1489,15827720793143261036564),(1490,7969817686545936883848),(1491,981897982156013608),(1492,7969822190145161560199),(1493,1080956278069501992),(1494,77077322904561673680732317),(1495,123709487833241),(1496,17114316895),(1497,819738700769837077),(1498,92366560829480),(1499,1906764406487333341657515841363975),(1500,9408816876921464225975),(1501,9408708775686396182687),(1502,124825944730198057176080406),(1503,14905446628856040955950),(1504,1008889885857849365),(1505,103366404595866019775832071),(1506,8560298174178930393240),(1507,85772108210197),(1508,314463369556634417250026561567),(1509,812122821762932697843544301585),(1510,107599010140684363212816420),(1511,8892393620598513279152),(1512,93091014622876103441031209),(1513,15101141176),(1514,8302034753247350628505),(1515,8302034753247350333593),(1516,58337386136381010359820311),(1517,1148541614534877368),(1518,844304426490634183332369432593),(1519,1013398437112578076),(1520,1148548761964372158),(1521,99139628415845147576139784),(1522,93091014645394101443641389),(1523,869299743725289634),(1524,13171245515396144840740),(1525,7969862720892540469396),(1526,1324092927747874822),(1527,15089819494548301324294),(1528,583944149899419076058556067327289436848148),(1529,8302007728900203085969),(1530,2924853),(1531,72844901903749110704627869),(1532,1013416029299327124),(1533,2474746155116483258299711521964052),(1534,32040039506527430682140678),(1535,10367340416192292880404),(1536,981897982156275784),(1537,8301863581822666064020),(1538,68010047175525681025196180),(1539,9372031458119986954312),(1540,126035018231862663072858167),(1541,123708548513961),(1542,824242854582845564),(1543,17113677876),(1544,17281748958198159534392938140816015377),(1545,93091900048575593386975273),(1546,8892344074404938121361),(1547,3467926509262997984477803574276673743448358932),(1548,132505648169129),(1549,8560262142083443261509),(1550,2150158272886700134584116373004294),(1551,2535541386516779351824868166516756),(1552,125732638950776796537569302),(1553,217903744187056319609899819033),(1554,124824837894025687425540121),(1555,8560262142083443753031),(1556,8302007724501753913497),(1557,1013431426018943123),(1558,140196121681972),(1559,1080987064260624449),(1560,1080947481841770520),(1561,132506252026009),(1562,15287907014046245609373789572305158161),(1563,131954818146376),(1564,131956428759136),(1565,51081285320315832667643977),(1566,17113292852),(1567,4605525872181561062421355695457339041569251350),(1568,1144016018633916440),(1569,12282306710),(1570,101715093749812),(1571,93394131647612033090101277),(1572,707149814161391763),(1573,824246153117728892),(1574,693273021061361875310730182673),(1575,68010121075104613750276160),(1576,864774699862695960),(1577,68010231796101449700802584),(1578,72846340934460285911605257),(1579,314463369556634422197828886559),(1580,1013429776953188485),(1581,1144014369299374134),(1582,693273020766173422891324063764),(1583,735367819133374444301720133673),(1584,819740899793092629),(1585,900805693085909013),(1586,12655038427455247786006),(1587,72846082648514208631816216),(1588,250090486701993780275893706760),(1589,9371765728147973546037),(1590,1029985760017671638346864263185),(1591,105561505800276),(1592,2048766032816022954160487756275732),(1593,999917878962168015),(1594,8302034753247350628509),(1595,15973556422),(1596,127557845917879),(1597,8191345273908451557523),(1598,77077322904561673210945693),(1599,900799095948648457),(1600,15620214017937585642841472216462499865),(1601,7379454317793766481929),(1602,72845197002109745213046920),(1603,67103352950414751847989380),(1604,140196121837633),(1605,17114333268),(1606,8892199938872273248409),(1607,58337681387911867129921693),(1608,7584096340),(1609,841829755227279142411370307609),(1610,139646433239105),(1611,140202833797303),(1612,123708548587689),(1613,93392766584045328883179545),(1614,9372026980912867123398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562890 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22aa54ecb5d1159 0x176444d4c9f8cf2 0x328e34388949943 0x32962488489121d) (w 0x164c096846509b9 0x25ea653c55d08ce 0x328a4bdc42b0a72 0x22b2654c8ab0afe)) (q (w 0x1a1c4554cab8cfa 0x15ec34389f2995b 0x32c63438c44995f 0x22a2659ccad1129) (w 0x30f44564ca99952 0x7b4652859c987b 0x32de089889c996b 0x191c0738bbd0e41))) (q (q (w 0x16427288930822 0x226c54b84750b72 0x3114393859d113a 0x141c2bd889513e6) (w 0x30f42e48cb710ea 0x7cc6548cb50f6a 0x104644f88ad0a0e 0x191c0d381691941)) (q (w 0x1c4c338416981ce 0xde40b48892834f 0x225462281a706b6 0x8bc45188a90d0e) (w 0x2562e987fd012a 0x31140b4c343099d 0x1e643438663112a 0x1394542842f13e2)))) (q (q (q (w 0x1c4e2fa849f1082 0x1ed42e988a91942 0x227c45185c9012a 0x15fc6168894812b) (w 0x17240894095812a 0x227404a8875049e 0x147c2c285391156 0x207c487889f0822)) (q (w 0x159c2ac855f0ac6 0x287c04ac53f115a 0x225433e80948823 0x25645584110afe) (w 0x2272208c67d1129 0x14cc44e47218ece 0x2541a78cb293e7 0x176424e4a1f9152))) (q (q (w 0x141c327866f08d2 0x32bc32b844d0ef6 0x2ef650f80951152 0x19bc38985b70825) (w 0x193c2e4889d1146 0x2ef424a889b0a0e 0x287c28f8caf0cae 0x22ac3bd80951152)) (q (w 0x22a44558cb11152 0x2a72389c73f0827 0x1c4c62288ab0cfa 0x300a04ac0950826) (w 0xa6c13340cd819a 0x41407f8c868827 0x7945b540ff89b2 0x121c247890e820b))))) (q (q (q (q (w 0x82c0628b448e27 0x16742ab8ca4943f 0x14e44874a9d8b2e 0x2a7429b8bf316d7) (w 0x1eac2cb4a9d83ce 0x2d723d5caff107e 0x155c3894bbd8abe 0x22aa616c5970b3a)) (q (w 0x32aa4f9c7fd13e6 0x225465988a9177a 0x13cc44e4bbd9156 0x69406c8c3d8252) (w 0x23e43898011103e 0x1f5a389c0950fae 0x1ed261ec095187a 0x6940dc881f02e2))) (q (q (w 0x1c4c0698c3d0346 0x2daa0b8c0950fae 0x2bfc3d58c2d0aae 0x16f444e471383d2) (w 0x5c435b89bb1146 0x21d402d87130ffa 0x2d0404a87d70656 0x2ef438989f3177a)) (q (w 0x16f62af877a82e3 0x22ac28f89f318ea 0x16f445547139152 0x31cc24e45bd9152) (w 0x16f42cd8c750a72 0x16f61fb81e9153a 0x11fc2cd81f10f69 0x147c39047ab88ea)))) (q (q (q (w 0x27ce0f885970e43 0x156465287210b39 0x1a8a390c1f113e6 0x16724f9c47f035a) (w 0x1c8423a87ab100a 0x1ff40f489f30f6a 0x210c40f80db0d1a 0x7cc45485cb0e1a)) (q (w 0xa445183cb09e6 0x127c04a87d700b6 0x22a44558ca3113a 0x2f1c548468d83e6) (w 0x22542de87130f56 0x157c3af868707be 0x22ac02d868d113e 0x1f5c27981f31152))) (q (q (w 0x228c44e83cb012a 0x227c1958bbc8b7b 0x21d42ed81130c9e 0x22a445185cb0b7a) (w 0x2b0a089c89d03e6 0x13de27b85bd8abe 0x44e27c81131135 0x44c64c8c97032d)) (q (w 0x18a413e84128227 0x2c6213ec33b0c56 0x32dc44f44139932 0x172c451468d89f2) (w 0x103e24c840e8e27 0xecc200827d0246 0x25b40ee82b906da 0x1d0439b881f0d7e)))))) (q (q (q (q (q (w 0x2a1c57584550aa6 0x224c0708abf0ffa 0x7cc4568643147a 0x1c4c24f88a9058a) (w 0x1a3444f889d0b92 0x1f5c39c84e109f2 0x22ac4208b19012a 0x2282091c3f70612)) (q (w 0x1a3645581230cf6 0x1aa389c67b1155 0x1c4c450406b8586 0x1eae34288a08e43) (w 0x48e60788ab0246 0x22b2402c6851151 0x22aa091c68d0246 0x1c4c456468d8d0a))) (q (q (w 0xdde1bb83b28e27 0x2a462a284e31729 0x48c44d84130e41 0x104c34688a08e43) (w 0x15d2091c1231136 0x18440e88af90a36 0x19c433983af075a 0x22c1e88c1c875b)) (q (w 0x62c257858108c2 0x25b436789bb0eae 0x2914286874d0e8a 0x18cc0ab890f153e) (w 0xde457c881f091a 0xd6c1b9837f12c6 0x4143da81c7075a 0x228442088a5112e)))) (q (q (q (w 0x224a082c89f093e 0x303a0abc0e10a2a 0x48e39088ad0246 0x4121bec37d15d1) (w 0x1a141c68a970bbe 0x22842948a9f095e 0x29f424f88a31156 0x26ec520884106fa)) (q (w 0x55c44e8a450e8a 0x41644f83930fae 0x133c40f8ab70f69 0x2eb40f48c7d10ea) (w 0x29143a686bf020a 0xdf453e889d0246 0x1f5c0ab8a411082 0x1ed2082c393113e))) (q (q (w 0x7a40f288a10902 0x21d430385f50b9a 0x1a4c51d88a9075e 0x191c44981f306f2) (w 0x29f445181231156 0xe4c0ab884106fa 0x1094500869c875b 0x287c32f89710436)) (q (w 0x173435b86b512e6 0x22a40d68ab700aa 0x153443a829f0f6a 0x1bd45ad8af90aa2) (w 0xd6c1b9881f175a 0x19cc5aa88a11126 0x41429f8b3b12aa 0x1f5c5208157075a))))) (q (q (q (q (w 0x22ac1c988a5112e 0x29f444e88a30246 0x416420889f06fa 0xebc1b98af91009) (w 0x2540f08b7b1142 0x21041be8a7d020a 0x173445141059156 0x5f401683da86fb)) (q (w 0x14e4042845b0e4e 0x19cc2ac890f194a 0x188a016c2cf0c06 0x2a5c23f8bcb0292) (w 0x2db439340859136 0xb415e87b5010a 0xcb43eb86070c26 0xcac43a837d0c32))) (q (q (w 0xa7c45588a30bea 0x19c444e81e90762 0xb6082868d1142 0xf7c40f81ad0995) (w 0x171c02a853f0ace 0x185454787b50cea 0x48c1d8802d056a 0x1f5c070832b10ea)) (q (w 0x4145a0889f065a 0xb634688a103d2 0x21040168ae914f9 0x21616b8626805b) (w 0x82c4b88af51402 0x2adc4be89730d6a 0x191c1568055035a 0x21457a414981c2)))) (q (q (q (w 0x276459f42ad85da 0x2804156863d0416 0x82e070864715ea 0x16c05184951135) (w 0x1410942ad8096 0x14dc29c81650c02 0x9920b2c17d02ea 0xbb457a820b0462)) (q (w 0x1adc35a896512e2 0xab40b280b3024e 0x9a40a487b50106 0xdcc1bf8963103e) (w 0x225c1ad839d0742 0x191c0918841114a 0x227c19687d701c2 0x21d41be81e91682))) (q (q (w 0x228c2fa81050656 0x22ac30c868d1142 0x4141968a41005a 0xe442b4402d981e) (w 0x182c5ae8b1b0ba6 0x52601681059082 0x5960f088cb16f5 0xb40bac1130f55)) (q (w 0xb645581491152 0x22a20a4c4fd1369 0x5d44554105820a 0x2f1c34b4105820a) (w 0x290440f8533093e 0x48c4558843113a 0x41444f802d0ffa 0x384016c0950fae))))))) (q (q (q (q (q (q (w 0x2543eb8105113e 0x113429e41759682 0x5d60ba88a08417 0x1f5c0ba81570059) (w 0x227c1c988a1012a 0x7cc454868d020a 0x2952082c713005b 0x55e53e83570c1e)) (q (w 0x5d654982b714f9 0x84e3bc8a0f11c5 0x16fc2e0804914d9 0x26044e3889a8093) (w 0x2bac28f8539150a 0x127c3eb84d11146 0x29044b087451376 0x8c644e80950976))) (q (q (w 0xbc417682690109 0x282a042c35b06e2 0x226c22a87fd0c9a 0x1d144dd82310a06) (w 0x190c3eb884112c2 0x227404a84bb1482 0x22b445586791152 0x5fc08288a1005a)) (q (w 0x224c5a083768463 0x2543eb823101c2 0x1c7a118c1051142 0x228442088931682) (w 0x181c2e04265820a 0xdac565866b042e 0x293438587a504ca 0x36c3fe89610e9a)))) (q (q (q (w 0x48c118881f10f6 0x290432187d70ca2 0x174c44e80950976 0x22b445586791152) (w 0x8c608288a1005a 0x14dc134c60d121d 0x5e454980490a72 0x2cc5e3815314fa)) (q (w 0x1afc55b8127103e 0xbac07089610e9a 0x12ec52086430246 0x2be415b85d3113a) (w 0xb243da80551082 0x41445080950fae 0x22a411882c510ea 0xb445688ab0cf2))) (q (q (w 0xc0c0698aea82a7 0x224c5a0826506de 0x21041188af902a6 0x22a432180950fae) (w 0x41445088ab0cf2 0x207a0a9c02d115a 0x7a40ee87fd10f6 0x1f5c091889d02a6)) (q (w 0x22b408288a1012a 0x5c444d4153805a 0x174c3d08c79032e 0x228427c87390246) (w 0x327c4544171820a 0x5c601688ad02e2 0x22a4455802d0ef5 0x14dc1348a7682f3))))) (q (q (q (q (w 0x13040938bc7107e 0x166435f8ac5081a 0x2a1423a87410e7a 0x173c24f853f0ece) (w 0x8c63eb805b1146 0xe1c19a83e317dd 0x14c43fe842504ca 0x173c02d82310a66)) (q (w 0x48c45588a5112e 0x29042a7854b0fae 0x228c24f889b012a 0x207c0ee89c7152e) (w 0x227c0a9853f0aa6 0x5e42e9889d02e2 0x414450802d115a 0x14cc20788f28463))) (q (q (w 0x1ff4543827d01c2 0x1fb45fb83b31126 0x21d419582b9058a 0x22ac4208a970462) (w 0x25452087d70246 0x154c40f81dd138e 0x5c444f81530a7e 0x22b40bc85d3113a)) (q (w 0xb608288a1005a 0x2563fb8acd1311 0x416455802d0821 0x262a091c46512d5) (w 0x9c411b41538a02 0x47e24a811e82e3 0x295a016c02d1129 0x1d7435380c91432)))) (q (q (q (w 0x185a0bcc7591376 0x33c4bd42318536 0x2aba067c1e3000a 0x26ec1e585f50d3e) (w 0xcbc3f8423792ca 0x30c3474265911e 0xcec139828e84d3 0xa3e641812684e3)) (q (w 0x227c3f280bf1015 0x1cc1978b24855b 0x14242808062856b 0x741ea40638bb6) (w 0x12cc22183b8856f 0x18ec3e842bd896a 0xdce25a863f06df 0x1df2118c2310b81))) (q (q (w 0x344354377802a 0x24bc24f86b886fb 0xe4649089571026 0xe764908bc70dc5) (w 0xeb61f286db17d9 0x28721dcc1f117e5 0x2fb417943db817e 0x1ebc25a440f85e2)) (q (w 0x13ec2ab859a8823 0x116e0f9837c88ab 0x1fa006c00d13fd 0x26bc1be407f84de) (w 0x54e2b5815284df 0x10da230c5051851 0xcac37044378c8e 0x123627e89c48903)))))) (q (q (q (q (q (w 0x261215ac5e10569 0x191c51944c1861a 0xc5e18b891e8997 0x324a0ffc31503fd) (w 0x7f457044d18636 0x14161f88b0a83fb 0x329a28dc22f13bd 0x13cc203454b89f6)) (q (w 0x9c6138827c880f 0x192207bc0f70641 0xdc1d6427d863a 0xc862738c22863b) (w 0x1fda110c25b0441 0xc341af43ad862a 0x15361868b3886bf 0xe222a8c30f1021))) (q (q (w 0x109c40d4389861e 0x15d61e5887c8ad3 0x21221c3c315070d 0xaa460845c78776) (w 0x10612d80408c03 0xa3a19ac4ed0669 0x32c1e6428f822e 0x12160608484879b)) (q (w 0x252301c05713e5 0xc34097409589ce 0x12fe25f86d4825f 0xe02308c4e7182d) (w 0x302445f43818776 0x1fc21ddc5ed0bd6 0x18e435c45ed9566 0x14dc2ad8aba8c2f)))) (q (q (q (w 0x197e58d8b228c93 0xb8a346c3c311e9 0x8fa347c2d1061e 0x22c5524285850a) (w 0x62c257814b011e 0x242436789bb0312 0x2bdc05c874d0e8a 0x39c61c8b95098e)) (q (w 0x7ac3e281a306d6 0x24f4299849f126e 0x190c0f081ef101a 0x22e08b89a70aa6) (w 0x2f5a047c3531325 0x1a1c48840b98a6e 0xba4104887f1866 0x1cfa0a5c34d13ba))) (q (q (w 0x141c0b04189864e 0x15b20c5c6ab02c3 0x14cc419849f09ce 0x1e520b3c7e102ce) (w 0xa241b246978646 0x2aa417984c708c6 0xb444b8896d06da 0x2ff21b2c0e10c8e)) (q (w 0xdb426385310a46 0x25c44b684b30996 0x127c35b86b51376 0xb44070864709ce) (w 0xa9c431469f818e 0x1bfc38a890b13e2 0x8cc2318aa107ca 0x25b4179836d098e))))) (q (q (q (q (w 0x191c24f88e112e2 0x49c02980df05a2 0x38448689130d3e 0xb621f2c4e7018e) (w 0x275415e82330c22 0xf9437b87371542 0x1a7c06f812700a6 0x238448682d1018e)) (q (w 0x38432384e7093e 0x2ff426342bd9226 0xf96070864706da 0xc72231c2bd1135) (w 0x191c1b684c70a86 0x31c44d431d81c2 0xc743a289bb0966 0x242429484e7093e))) (q (q (w 0xbc417984631226 0x226a18ec64701c2 0x21445d688070d72 0x2452367c913093e) (w 0xbac1b1884d15fa 0xb1459046d586b6 0x2c3441481dd0766 0x233419586cf122a)) (q (w 0x118c43f831d0daa 0x244c32382f106b6 0x226a18ec0e109ce 0x49a18ec31d05a2) (w 0x20a236ac053018a 0xc5423146db83ba 0x7cc48a431590fe 0x36c0d2816688c7)))) (q (q (q (w 0x30820b3c1171226 0x22d40a5864705a2 0xe2c48588cd06b6 0x52e44d884315fa) (w 0x24420c5c18b186d 0x20ec343819d0932 0x1a2c421803b119a 0x34c226853d0862)) (q (w 0x159c0a586570b2e 0x226c064818b122a 0x75c58c857b133e 0x165a0a5c8070fc2) (w 0x23e40eb8a070416 0x245207ac56101ea 0x241c27f80f50316 0x3d63f0857b0296))) (q (q (w 0x52e2b0818d15f5 0xc241968a9b11b9 0xbc459682e28317 0x2bf44ad419d85a2) (w 0x12ca105c35b06c6 0x1bfc24a89f10756 0x20ec171849f0126 0x66c3c989230166)) (q (w 0x21a434580b90076 0x147c226866f08d2 0x159c50381a10b2e 0x75c283830b05a2) (w 0x1a2c14c403b8976 0x14620d0cb89092a 0x12d428f85251272 0x253c48983ab1312)))))))) (q (q (q (q (q (q (q (w 0xa66491849f0976 0xa640d0883b02b5 0x25c44b689f11402 0x32454d86f70dfe) (w 0xc2c16881d71246 0x158441b415b902a 0x13fe54a8a511262 0x19140708a451245)) (q (w 0x13fc3848a4d0a7e 0x244a28cc7f11156 0x484279804b030e 0x1af449180c70d36) (w 0x21a438481af01b2 0x155c2ae84ff106e 0x13fe18986450ac2 0x149627f84f91585))) (q (q (w 0x13e429285bd12b5 0x27c43188aae8a4b 0x17f438286ff159e 0x34c06385ef09e6) (w 0x1d0c4a3892306b6 0x244c27c855f0ce6 0x16f629c88688a7b 0x1f240f385971606)) (q (w 0x255c4a385cb10b6 0x31c27983f103e6 0x13e4185853d0f26 0x157c489875f07be) (w 0x9ac313453d9246 0x26f44e582ed028e 0xccc4b886c902d6 0x1bdc37f87930352)))) (q (q (q (w 0x62c10488dd071e 0x253c1848265065a 0x1fc416882eb11fa 0xd6c40a80c9106e) (w 0x51c2db864e828f 0x10d414d8947002e 0x34c077866f0ce6 0x2e426c8a4f131a)) (q (w 0x1134091886902a6 0x21bc2cb86570a3e 0x1fc449184f90abe 0x223c6198956802f) (w 0x1c441cd82a9055e 0x1e4c1b08a9b13ba 0x237441b87c90616 0x7bc0eb81ed102a))) (q (q (w 0x248c00b81a303c6 0x14f200bc2d10fe2 0x2d8c37f41478a4a 0x223c4ea80550317) (w 0x2f2a135cc99128e 0x193c56889570b92 0x126c447832b1832 0x1aec4ee8ac51542)) (q (w 0x244c27987a30d6e 0x36427c87c904d6 0x51c46e830f05a2 0x285a14dc1a5018e) (w 0x244c279867306b6 0x165c2cd851f092a 0x20540d2829b03e2 0x2374187855f09f2))))) (q (q (q (q (w 0x166a14dc0c7028e 0x14e40f488690246 0x157c27c8c750a6e 0xabc14d8922855f) (w 0x2f6a14dc14711ba 0x22ac00b88c5064e 0x22aa00bc4f90fe2 0x13e417d4147828e)) (q (w 0x110414d8112855f 0x2372089c0170cca 0x325c4628113028e 0x76c3e44017802e) (w 0x1cec35e8837189a 0x244c54d84f30dfe 0xc4c455852505a2 0x68c00b895b0182))) (q (q (w 0x44e46284f90b36 0xe6c61982a9111d 0x2774340871112ae 0x1e4c18587c91536) (w 0x1fc445581ed05a2 0x5c4ad83630226 0x13e42cd81a3102a 0x13cc4894113918a)) (q (w 0x1cec168830f04d6 0x22ac2f687c901b2 0x265c0f781f10fe2 0x15ec462811311ba) (w 0x166c0d1801712b6 0x2b1c093411389f2 0x20da0a3c0571796 0x1a0446e426b830a)))) (q (q (q (w 0x93c2f6429b83de 0xbee44785db1246 0x44408183251049 0x19da081c0050df2) (w 0x1c2c56743138a06 0xf643c6874d072a 0xc4c462864706da 0x140c2ed8b6f07be)) (q (w 0x22ac64c88dd0632 0xcce49184e7093e 0x21bc19980030205 0xcce49881170bb6) (w 0x16ac55086771189 0x1adc4ee89bb096a 0x6c199804b024e 0x253c498849f09ce))) (q (q (w 0xc642818923128e 0xcce4558c9911ba 0xccc29283131189 0xc4e4558c9911ba) (w 0x12c040809f02f5 0x1e4c09387c90a3e 0x71407f84b90686 0x26ec2f786bd0346)) (q (w 0x1c143848969106e 0x5cc1b184ff0d36 0x248c279894710de 0x1914455830f09f2) (w 0x2372040c01712b6 0x3064118409f8e72 0x23141928225104a 0x5c4b3809f0102)))))) (q (q (q (q (q (w 0x2b4448985db09f2 0xdb2040c9230626 0x1c2c4b684c5097e 0xb4418787410e6e) (w 0x64c24f88c5155e 0x244c27980811262 0x248c4a388ab0626 0x139455740818bb6)) (q (w 0x93c3f840ff893e 0x223c2ed82fb0102 0x5ee518888e8103 0x13fc118cc431189) (w 0x22ac447809f02f6 0x256c27c808109b2 0x30fc39b417b802e 0xc3c5f880ff0e12))) (q (q (w 0xeac12787f10bda 0x251c47e894f1226 0xb44491849f0bb6 0xbee49886471156) (w 0x6842ce86490b79 0x1a6c41b81d31736 0x16ec0c784e7102a 0x140c605809f04ca)) (q (w 0x310c462864705f6 0x223c040817b1262 0x20da040c9231156 0x38406c89311392) (w 0x223c1328325118a 0x8c204fc08101a6 0x24c420e87f101c2 0x204069809f147e)))) (q (q (q (w 0x248a040c88f0bb6 0x20dc1b088ab1006 0x14fc04080290ace 0xeac11d88aa813f) (w 0xfdc25d88371246 0x173c2a6417b8a7e 0x25c42608bbf128e 0xaa402c8647129e)) (q (w 0x8c62e7871c8343 0xaa40d086dd128e 0x256c040802900b2 0x255a0d0c8ab013e) (w 0x205429c8681182a 0x20401486f71536 0x17a432a423b8f92 0x130c1f086811556))) (q (q (w 0x25c44b6879d0982 0x191c4a781a10476 0x141c04f895b06c6 0x1594434843b03ae) (w 0x394316817b0ab6 0xef43b9853f176e 0x22ac16883cd11fa 0x20401484e5093e)) (q (w 0x5ec6328b3482f7 0x256c29f86471156 0x256c28c8923013e 0xc84359409f813e) (w 0x253c4a38ad1150a 0x127c27683f711fa 0x2aa4063861082f7 0x253c07088ab03fe))))) (q (q (q (q (w 0x191c040802911fa 0x111c2f341a186c6 0x2b745f2878f0e52 0x27744b287910aea) (w 0x23f44a787050e0e 0xf2c10485cf05a2 0x170c1ef840c8477 0x4f432587230096)) (q (w 0x34c10b8791027e 0x13040b98a47177e 0x1b1c316876f0476 0xf2c4f180b30176) (w 0x75c4a385cf0412 0x315c4f08837079a 0x6843f888ab05a2 0x23f44a7849f09ca))) (q (q (w 0x248c32380810052 0x1b7c4b288b0827b 0xb5c31382a5040a 0x173c17882ed0c7a) (w 0x258421f817a8343 0x2b145268a8508d6 0x1c1438387091376 0x31405b83e10342)) (q (w 0x2b442e78387066a 0x38402d849f128e 0x138428387f11246 0x23f44a78363027a) (w 0x191c04080290af6 0x10f40bd413d87ee 0xcd4235896107c2 0x127c32380e100b6)))) (q (q (q (w 0x26ec1e585cf09ca 0x29343838ac50e0a 0x78c3c9417b8e12 0x141c45585970f22) (w 0x2a1428f817b0fe2 0xa42bd87051376 0x173c272849f013e 0x2d7a0bdc3cb0102)) (q (w 0x14e4178886906b6 0x20542cb80d30172 0x32450381d70076 0x82405e89e3106e) (w 0xa428388ab05a2 0x256c04f86470102 0xf2c272849f027a 0x8e40d0403b82f6))) (q (q (w 0x16c1c380c5016e 0x5ec01d87f101c2 0x20401488fd129e 0x4f44ad809f0c8e) (w 0x2e24489403b928e 0x248c0ad803b0172 0x159c45586470416 0x205204fc507140e)) (q (w 0x2e2454d859d0a72 0xec382891313ba 0x231446e82d1017a 0xa4193832d025a) (w 0x24c428388ab0102 0x158c2ac8869002e 0x3fc5e98912816f 0x20418b86ff13e2))))))) (q (q (q (q (q (q (w 0x2dc4a380171262 0x167429c88150192 0x22ac2b1855910d2 0x2f4c1d540c58a0e) (w 0x16e44628647153e 0x205406480c511ba 0x24c42ce851f0a72 0x14fc45580d3002e)) (q (w 0x193c2b1855910d2 0x31649180b70a0e 0xd6c56e89030601 0xb744e586fd118a) (w 0x3241548793062e 0x7bc40a87c911ba 0xa40d181e303da 0x2cac53a87b082b7))) (q (q (w 0xeac56887a90f92 0x2e2424784911226 0x17240ad80c508ea 0x2dc3278ad3128e) (w 0xa42b1855910d2 0x24c428388ab0102 0x278a05bc923002e 0x324062cc710c7a)) (q (w 0x244c1d58ad1102a 0x113443485d90172 0xa432b859708d2 0x5c498849f1156) (w 0x251c0408ad30c9e 0x20da0bdc5070cde 0x17240bd81d702b6 0x2043278ad3128e)))) (q (q (q (w 0x5c49885071156 0x6860df89ca82f7 0x20543c9835b0192 0x1f243d482090ce6) (w 0x2e2424a89470172 0x195c01d8913138e 0xcb409688c511ba 0x204014817b064e)) (q (w 0x5c49885071156 0x159c05b88368077 0x56a01dc9230076 0x193c56989470b92) (w 0xd2c43388c5064e 0x205441b88dd0192 0x2040f181d703de 0x22ac49180171262))) (q (q (w 0x6244ab40b78a0e 0x219c5ab88c50556 0x2cc04080290f26 0x69a102c507027e) (w 0xa641ad808d00ea 0x25c44b689f1130e 0xb4417286f70dfe 0x23744a188c50c8e)) (q (w 0x205406880a5040a 0x5c4988029045e 0x2b4c01181411156 0x2cc32785c90102) (w 0xec28380b7027e 0x3fc3528230840b 0x167c24889130f52 0x81429c87030832))))) (q (q (q (q (w 0x12c2b1855910d2 0x5040bd89470166 0xa4117864f027e 0x24c428388ab0102) (w 0x2dc491803b002e 0x8160f98956816f 0xe9405d80cb0e52 0x277456e894713aa)) (q (w 0xb4405e87050e0e 0xcb446288dd0c8e 0x23f44a780b7064e 0x24c445580810052) (w 0x237205bc923002e 0xc9c19688c5013e 0x2dc41b856702f6 0x5c498803b1246))) (q (q (w 0x1f2415481a08077 0x1764569842300ea 0x114c40a87930192 0x2e24434859d0a72) (w 0x22ac28380810052 0x237419388c506c6 0x27e01d895b065a 0x271c05bc68112ad)) (q (w 0xec4ad809f0ab6 0x141c5cd832d11ba 0x21a204fc92303ae 0x54c0a58afb08ca) (w 0x54e0eb85070ff2 0xcb4462813d11b9 0xb444f1417b864e 0x6864558ad315a2)))) (q (q (q (w 0x2b443d88a751651 0x1ea43e485d100b2 0xa4247849112ae 0x244c49183ab0102) (w 0x1d9c4a3420b82a6 0x1f2428f823980b2 0x1724434848908ce 0x5ec32789230416)) (q (w 0x141c0408b891226 0x24c40eb803b12b6 0x1f22105c47502a6 0x244c23a80810472) (w 0x32457682e28473 0x1c94455834305a2 0x193c46e85c90472 0x21bc489817b027a))) (q (q (w 0xec4ad80810052 0x2e440a81531262 0x156c2cb851f1246 0x4f60eb85070416) (w 0x4f609e809f17a5 0x66c41d80990125 0xc9c6028ba5052a 0x1a2c09e88c501e6)) (q (w 0x82c218855b0172 0x244a04cc1d70a0e 0xec4ad809f02f6 0xb4a04fc1531262) (w 0x174c4ab8ad30342 0x2664261804b07c6 0x1d0439b80d312da 0x253c0648989153e)))))) (q (q (q (q (q (w 0x256c32180810052 0x205428f853f0076 0x24c4491849f0a72 0x244c04f864f0b92) (w 0x159443481530756 0x2642ce86570ab6 0x2f4c455850703ae 0x2b440624099813e)) (q (w 0xeac24f8ad3128e 0x248c04080291262 0x2e8a04fcbd31226 0x147c37f80c58c76) (w 0xb442ce89d50fa2 0x23144a38ad10922 0x23e458e8ad310d2 0x2cc455809f17e6))) (q (q (w 0x2c03e81ed027e 0x204014822f000a 0x141c32785c91246 0xa6c011400b97a6) (w 0xfcc2e9876112ae 0x193c01d895b09b6 0x22aa005c00b0a0e 0x3ce41b88c51792)) (q (w 0x27c4a3815b05ed 0x2c49888ab15a6 0x248c04c88370102 0x2e283864f0b92) (w 0x2b4c123873f0f51 0x1d3460686e700d2 0xeac3218b3501e6 0x20401489311626)))) (q (q (q (w 0x248c04c803b12b6 0x244c283864f0b92 0x2c069804b17a6 0x4f63d4824681e7) (w 0xbc438385d315ba 0x1a4322836b05a2 0x22ac5698761118a 0xf407980ef01f6)) (q (w 0xa4025800b01a6 0x20dc01d895b0102 0x141c32785c90132 0x34c0598ab48017) (w 0x255c14d81410286 0x19141b582d10ba6 0x22ac5698b1d118a 0xec4ad80810052))) (q (q (w 0x141c3278099106e 0x56c540403d8016 0x22ac569809f128e 0x1724005803d1262) (w 0x141c040864f1246 0x2b6a005c099106e 0x13341ef822f031e 0x2c4c3228507093e)) (q (w 0x29340bd89130cce 0x22ac49889870e12 0x256c1b580810052 0x231404c88370076) (w 0xf6491800b064e 0xc9c0f185850225 0x27e491803d0016 0xe6c14f85d30c55))))) (q (q (q (q (w 0x1a044ee89570e22 0x20543c98a9b0352 0x1574434853908ae 0xa404f865708aa) (w 0xdac19688dd0102 0x26441b803b12b6 0xf419388c505a2 0x27e00588ab1246)) (q (w 0x2a6c3e489dd18d9 0x20543c981a303da 0xa404f87030b3a 0xcb446e85070102) (w 0x20dc01d895b06d6 0xc9c46282d10132 0x27e491800b1156 0x23e44ab848f10d1))) (q (q (w 0x2da079c12d0536 0x165c2ab8869091e 0x2374283854b01e6 0xec4ad800b065a) (w 0xbc2079c09f007a 0x2c0c0698815006a 0x2da01ac2d109b2 0x163c01a8869090e)) (q (w 0x27c0798583089a 0x19141b5803d1246 0xcb446288dd1156 0x26441b800b064e) (w 0x204014803b12b6 0x11c453b400b8a0e 0x106c2298b72806b 0x127c2738c248077)))) (q (q (q (w 0x2a841ef89310dee 0x2b4c4918adb032e 0x8bc281818f1156 0xbac00587f10102) (w 0x26627689fc807b 0x22ac4a381ff1245 0x1fc4040803d1226 0x18f417c403d8016)) (q (w 0x8242688c710e82 0x22ac04fc4f3018e 0x1fc404089130052 0x2de49189470016) (w 0x26ec0938c550969 0x13243a687450d7e 0x127c273864307be 0x41c6258931004e))) (q (q (w 0x1fc4040802901a6 0x248c00585ed0926 0x255c2ef838b12b6 0xf446280b70a06) (w 0x41e1e0816281e7 0x124c01381db00da 0x74c50284b280db 0x31a435b88151376)) (q (w 0x124c040805504fa 0x17b44558c7911ba 0x24c4273849f128e 0x140c2ef80f31392) (w 0xf446289571246 0x44e00587f1016e 0x14fc25983df1345 0x30544e3851f0076))))))))) (q (q (q (q (q (q (q (q (w 0x190c08987c903b6 0x2724498849f09ce 0x1fc41c5895b01e6 0x248c00585ed0926) (w 0xf446289570bbe 0x1bca079c0b70a06 0x9c3b0411389ce 0x124c08483eb14de)) (q (w 0x177c01e88c50a06 0x2752084c0b712ae 0x27744b68593059a 0x15b435b86b50a3e) (w 0x127c27380db0226 0x20dc0d781091262 0x22ac2f6894701e6 0x124c63c892311ba))) (q (q (w 0x20401489570bbe 0xf4462800b0fe2 0x27a2079c0b70a06 0xba2084c9e30c7a) (w 0x2d1436f89dd0732 0xf14211804b048e 0x82424f84e70212 0x12542ec82ab0b9a)) (q (w 0x8242e686010f92 0x1fc428180f309ce 0x2dc04080290016 0x34c06d826a827f) (w 0x56e1918bd282a7 0xf4462813f11ba 0x47a01ec931016e 0xf4491411f8a06)))) (q (q (q (w 0xa5a01ec8ab128e 0x2dc2ec83eb07ce 0xf400b80f30c32 0x2c2f68922802f) (w 0x14dc28e400b802e 0x273c182401782aa 0x31e4162803d844a 0x151c5998672816f)) (q (w 0x20c64240f38a7e 0xb1419483b28107 0x55630582de827f 0x223c4a385cd0409) (w 0x2c341893c82f7 0x255a0cdc17b12b6 0x68657b89470b9a 0x251a0d4c5cf128d))) (q (q (w 0x7fe44781af8b9a 0x23fc0d183430eed 0x251c0a989610fba 0x17b418d81ff12ae) (w 0x244c0d087f11156 0x66c46e83230352 0x223c271886f118a 0x5ec4ad85450c86)) (q (w 0x27520cdc00b127a 0x384168896115ae 0x1fc445585ed0142 0x151432184e315ee) (w 0x2c49e817b12b6 0x223c2e789130336 0x24f40bd895b14f6 0x6bc4ab89470016))))) (q (q (q (q (w 0x19fc49e40a1911e 0x8cc550417b8016 0x1d3435f86a7024e 0x384063896110e2) (w 0x66e1688647093e 0x20da0d0cad3111d 0xebc1ad837f130e 0x1ca446e832d03c2)) (q (w 0x32c05d8815128e 0xb841728a570686 0x1c2c37386a71376 0x23f44a7874d0e8a) (w 0x1fc4168849f0c8e 0x138c447877f0336 0x256c0d0800b127a 0x23741968bba835f))) (q (q (w 0x253c1a1872903ff 0x1532105c95b11fa 0x59409d829f0096 0x21bc1058b7d065a) (w 0x734069895b0c32 0x7fc1af8bbe8467 0x1b7c4ee82e10686 0x205431681cd0466)) (q (w 0x253c05980c90196 0x7fe4ad82d111fa 0x2b7402580750279 0x1bf42ec8509083e) (w 0x278c17283c515a2 0x251c30c82d103fe 0x258421b83df0cce 0x1fc40d081af14ca)))) (q (q (q (w 0x138c24f8bb70336 0x284447800b127a 0xb443bf864705d6 0x4f61fa8b7080eb) (w 0x7fc3548a8501e1 0x25c44b684cb0d8e 0x82c36f86dd1376 0x32c05d8815039a)) (q (w 0xe944ea87f10192 0x127c47e894f1542 0x1dfc32380a109c6 0x151c41b854305a2) (w 0x251c104800b127a 0x28aa078c88f00ea 0x25420d0ca8504da 0xf4c1e8869d1562))) (q (q (w 0x191c24f86c713c6 0xbc0d0874f05a2 0x1bfc4ee896d13e2 0x251c10480f10dee) (w 0x5ec03a85430a82 0x138c24f88fd129e 0x284447800b127a 0xbe455877f0c8e)) (q (w 0x2a4a03ac2a111b9 0xd2416540f1865a 0x253c1a180f111ba 0x263c46e41a190de) (w 0x8fc025813b065a 0x28dc37e8add0486 0x205431681cd0342 0x253c05980c90196)))))) (q (q (q (q (q (w 0x2d344ad413b91fa 0x132410b854507be 0x25c44b682d9086e 0x39405d82e50dee) (w 0x2c49e84e3093e 0x3962e982d10c8e 0x24f429f854513ed 0x257c53241a18016)) (q (w 0xb9437b81af92da 0xb44005893d09c6 0x6ba0ffc1a10ba6 0x174c005893d09c6) (w 0x3c446e41af8342 0x1bdc1708343177e 0x253c33381cd035e 0x85c16882eb10de))) (q (q (w 0x2374196823c835f 0xb841ad8343177e 0x1d3438586a705e2 0x205431681af12c2) (w 0x7fc2f680c90196 0x253c10b821b0432 0x2c49e84e311fa 0x3940d082d10c8e)) (q (w 0x3c403a41af9156 0x2b74170823f0686 0x734382870713ba 0x4ec40a862d05de) (w 0x23f44a780c90196 0x107a03ac2d110de 0x12c1fe89130a12 0x25b456e8a650486)))) (q (q (q (w 0xf1437b86fd0136 0x1d44f182e503fe 0x6bc43880d30cce 0x191c17580a101ca) (w 0xb4424f8bb70ba6 0x255c0d0819b0fe2 0x223c455877f005e 0x2b4c005893d09c6)) (q (w 0xa0452b402f911e 0x205441b87c90a56 0x68c0f081d503d6 0x2c49e84e3093e) (w 0x3961bc81a680eb 0x2b4c17380f31305 0x1cdc06986a712da 0x295c06489430e82))) (q (q (w 0xd0c0728213102a 0x21bc4558075075e 0x2c49e84e3093e 0xde44ab8323111e) (w 0x15b203ac02f118a 0x6f40a980f18636 0x20545e388ab0a56 0x127c43780e50426)) (q (w 0x223c005893d09c6 0x1fc401788c50646 0x3c445540f380ea 0x205406d852b0182) (w 0x127c0ec81e5106e 0x223c005893d09c6 0x2d12060c1a30fe2 0x22ac18d80c715a6))))) (q (q (q (q (w 0x3043e487a900aa 0x1d43f880f30346 0x223c005893d09c6 0x256a03ac8dd0142) (w 0x24f4060c9570cfe 0x238a03ac0750016 0x1f2431e81eb0cb6 0x2b4c23e8a5b0192)) (q (w 0x1a9c56282491156 0x14ac54287410e7a 0x32344898ad1102a 0x138c24f886f15ee) (w 0x284447800b127a 0x23141918075128e 0x1eba050c8dd005e 0x14ac259831b0412))) (q (q (w 0x20545e388ab0686 0x251c43786970eee 0x260a079c7f10646 0x7444ea88370a8e) (w 0x1ad440a89dd12da 0x3c4092852b0d6e 0x251c18d80c702a6 0x28407981a30fe2)) (q (w 0xbc46288dd00ea 0x2c49e84e3111e 0x552017c8ab093e 0x1a0c52440758bbe) (w 0xbc050c00b127a 0x31c06d87dc81e7 0xe4c0798b7c8277 0xbe005893d005e)))) (q (q (q (w 0x3ce017894f0035 0x244c0a9c5cb128d 0x28ba0d0c7f10a6a 0x68407941af8156) (w 0x2b5401741a1805e 0x1c641ff8580839b 0x1cdc4dd896d0eb2 0x1c620eac54509c6)) (q (w 0x12bc1fd8403135a 0x1514271849f03aa 0x12c256840883ab 0x1c0410089fb05ce) (w 0x2dec1a1833b0bae 0x2374162813f076a 0x14ac40a886f0d06 0x1d24562874d0d4e))) (q (q (w 0x85c074803883d7 0x12d415a80890d8e 0x100c47d874b084a 0x7ac23a8477080a) (w 0x138c24f88fd129e 0x75429385210bc2 0x73446282d101e6 0x8bc132856f1226)) (q (w 0x1fc40d08957005e 0x26ec3a4800b127a 0xfec48040398e8a 0x26ec01c83e307c2) (w 0x127c47e894f0e8a 0x754293852109c6 0x9942b7891301e6 0x6844ab802f045e))))))) (q (q (q (q (q (q (w 0xe6005893d0fe2 0x89c3b081511891 0x34c333843300c6 0x14ac40a803912c2) (w 0x15140e680f303aa 0x2c49e84e30c86 0x15bc48985e10c9e 0x255c017822f04ca)) (q (w 0x255c52487f10342 0x68410240398342 0x20540f08a7a8113 0x24f448981d50a56) (w 0x256c07985350016 0x1fc401780390112 0x237416187c88073 0x20dc12981b7036a))) (q (q (w 0x2c1c0d78251008a 0x1f22022c0790346 0x70401588dd00d6 0x11440a80d10386) (w 0x1424397833f0156 0xae0d180790bca 0x952022c5db005d 0x1cc161804503fa)) (q (w 0x70446e88370f92 0x99401c81c30356 0x24f401787f1045e 0x54c00d406b8016) (w 0x226539815880f3 0x244c4a7807912ad 0x1fc411782650056 0xae005893d005e)))) (q (q (q (w 0x1f2203cc0390142 0x20dc38081b5056a 0x2374162808916f6 0x24f4437802b00f2) (w 0x8bc13287f10016 0x205401c81a3005e 0x5ec4ab402b80d6 0x1bdc385819c8073)) (q (w 0x291426281a30e9a 0x38432380c712ea 0xe7c49e406b861e 0x231403580798016) (w 0xcac01c895b0d26 0xbc005893d09c6 0x24f45be802b008a 0xd744ba40398016))) (q (q (w 0x127c32380e112f2 0x72418c80c709c6 0x1f740698c4280d7 0x7cc4ad86430a8a) (w 0xc640e4806b118a 0x2c49e88fd129e 0xe401580c7005e 0x142c16289ce80d7)) (q (w 0xcac02280390c9e 0x2c017806b11ba 0x22601581170976 0x24f42a2807912b5) (w 0x1e603588dd0016 0x71c10b85e30f91 0xc3c03c897510e2 0x22446282d101c2))))) (q (q (q (q (w 0x2374195864f0a16 0x31c022803900d6 0x127c25d802b022e 0xbc005893d09c6) (w 0x17c3b0402b9156 0x2c49e402f80d2 0x12842518aa48073 0x1d0a022c4b90966)) (q (w 0x27a02fc4fb01de 0x2a12035c22f1506 0x2e0c29880798c76 0x286035889e8113) (w 0x1812055c6890055 0x182068c27f08b2 0x32b4016406187de 0x41445681f31152))) (q (q (w 0x3a60e98b00805b 0x24616484970121 0x3965d6821301c9 0x86438586e70509) (w 0xdfc57a882c81e7 0x197a082c3b106b6 0x245a0a8c4930baa 0xdd43b241538142)) (q (w 0x11ec2fa862282f7 0x6864468887111e 0x25620d5c685125d 0x250c13d41af8cf6) (w 0x25620d5c1ab01f6 0x20a20dac32d180e 0x6de19688350ade 0x266a0e1c32d144d)))) (q (q (q (w 0x14244288c8d18c6 0x25840698942839b 0x19ec0da83791762 0x734259873712da) (w 0x1424488849f09c2 0x26744f2802b0a52 0x5d450541cd9336 0x6d4586882902eb)) (q (w 0x1ae440381e103e6 0x2144270832d0efe 0x266c4f2849f0056 0x75616885091222) (w 0x6da0f5c67b0055 0x5944eb8c630b5a 0x75416281eb036a 0x2144270832d005a))) (q (q (w 0xac29485091222 0x2794323899b133a 0x190c0f981b4836f 0x24440db88b5039a) (w 0x24420dac50913ca 0x6de0da832d0f42 0x2b60db81b50159 0x34c06d81851069)) (q (w 0x6de0158922836b 0x139c1c841cd9262 0x12ec3f782d11242 0x7540ad88c283ab) (w 0x104c056802d03ab 0x139c36c41eb9222 0x6d402a8209018e 0x25142e48b05053e)))))) (q (q (q (q (q (w 0x84c32787790f8e 0x1fbc1be802d0646 0x22342818413015a 0x1d8a0fec9111932) (w 0x2e6c2cb86cd0a6e 0x2c340cd88350a7e 0x230c49082d109ce 0x1fbc01681eb03fa)) (q (w 0x22342818413015a 0x1d8a0f5c9111932 0x14e429b825f1732 0x7ac4ac872703aa) (w 0x140c209802d015a 0xc8c5b841d59222 0x63c5e983eb03d7 0x7f62818c990bb2))) (q (q (w 0x75648881d5125e 0x193a0a4c32b0291 0x17640c783eb03d6 0xc8c57941eb8292) (w 0x127c29488d883ff 0x24844a28957018e 0x2a0c0ff88c305a2 0x7ac49784eb111a)) (q (w 0xcac4da41eb8fde 0x3840ce41eb83d6 0x6ba0ffc30f0c8e 0xcac0ff88c30d26) (w 0x6f40da8484835f 0x7fc46182131026 0x1d04353870b06fa 0x24ec01585290966)))) (q (q (q (w 0x2484063892f093e 0x2a4412c82f2836b 0x66c55485fd1826 0x230c168864701c2) (w 0x29ac3e381b50646 0x1a9c0d7888d1506 0x12cc3a0870b0d7e 0x31c015849f0a52)) (q (w 0x138427e892f1242 0x1fbc4a5839303d6 0x14a425941af9276 0x7ae2788920836b) (w 0x6ba102c2c304a9 0xb4056891103aa 0x12041498210835f 0xcec1388417142a))) (q (q (w 0x9bc4da83b3076a 0x7562ef832b058a 0x22e449981c70e75 0x71e3e1882d122e) (w 0x20e44e881b10f2d 0x84633d81cc8417 0xdc42a481c70416 0x71e1a18be712c6)) (q (w 0x284c49984731249 0x5fe1ad817f06fe 0x1602105c1f30a91 0x245c405852902f2) (w 0x1e5c1c48a1282f3 0x2022119c35b018e 0x5e4119882b1902 0x8440bf87530416))))) (q (q (q (q (w 0x125c0e38357039a 0xed41a1827108ea 0x75454185df0766 0x24920bcc9cd09fa) (w 0x2f744ed417f83e6 0x7cc4998b4f1122 0x73433d817f018e 0x13f40ea8a8302f2)) (q (w 0x113c4224179939a 0x1d0438586a703fe 0x2164063802b13b6 0x273427e817910aa) (w 0x25340c0801e82f3 0xd4454882f3098e 0x1a3c07086471552 0x1c2c24f852905a2))) (q (q (w 0x25b43a086a70d7e 0x7e06389db0e6e 0x125c33d8b23118d 0x21dc53587b7162e) (w 0x276c3a086bf003e 0x5fe0638a830726 0x71e0ea853b1541 0x19ec1a181051265)) (q (w 0x125c31585f30cc6 0x1f0c31886370592 0x27c43cd8a6b0966 0x1bfc35389710d7a) (w 0xbd416881c70dee 0xe4c294817f1106 0xc8c0ea8a830bbe 0x2492082c1cd018e)))) (q (q (q (w 0x5e4082821100ea 0x1d6056802d035e 0x1d2082c63f0369 0x7540bc8323032e) (w 0x1d60d7802d015a 0x118a0bcc67b1229 0x71e489817f8cf6 0xf6a105c3a702ad)) (q (w 0x71a119c08f14d2 0x245a03ac1af00ea 0x177c2708c79032e 0x7540e3c4f109d6) (w 0x6bc03a84f1120a 0x8e652c826280eb 0x8e211dc67b04c5 0x1d60d780ad00ea))) (q (q (w 0xa7c5fd85a10a99 0x2f1c31583530df6 0x14e422b804b0f9a 0x11b41e086ef02c6) (w 0x124c2ce85170076 0x19443f487e305a2 0x177c3f1849f0016 0x1f9432289c70faa)) (q (w 0x31e43ec841303fa 0x1fca11ecc990bbe 0x124c2ef823d0cbe 0x1f4c3f387e1133e) (w 0x24cc273819a847b 0xc3c0f989251122 0xec1f589c70a7e 0x8fe2ef84930b3a)))))))) (q (q (q (q (w 0x8fc128c1f3127d 0x20c3e2423f83aa 0x49c41781ad0096 0x20344d88aef077e) (w 0x24f435c853f0d3e 0x31c070849f0336 0x24fc48c8885124e 0x140c27e885d126e)) (q (w 0xc3c0ea823f09c2 0xcac60c408385a2 0x8f40418462847f 0x2b401681af00ea) (w 0x22ec42281508107 0xc8c04642539726 0x118c129893f118e 0x20e03a81af0106))) (q (q (w 0x127c4068c4716d1 0x221410489270d2e 0x138427e885d1232 0x31e4046893d126a) (w 0x75454185df0646 0x130c2298c2684a7 0x1cdc5cd896d10ae 0x139c54f84b30c66)) (q (w 0x167428f8643093e 0x167429c88b7178e 0x6b409d88b684b3 0x11c44108629162e) (w 0x190c12c88571736 0x14fc28b81fd05ea 0x124c4e3808d0b3a 0x20c1c988bb1716)))) (w 0x94c0ea8a830bbe 0x6bc03a80ad047a 0x259805a 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,1843324),(6,905324691513958536),(7,119860593524871),(8,8302007728900270465183),(9,119860593524883),(10,80273342496881),(11,1013431976647188637),(13,761166618121920597),(15,20771155045774608913191408463843336217),(17,7969822190145161576581),(18,70124486732195721007906981),(19,8560262142083443769477),(20,15099961385),(21,8322211925),(22,52),(23,689131017068421244),(26,8892375601251060670668),(28,1015904),(29,8560284664480096919750),(30,72846340898413895499514025),(31,15570378887),(32,596757224529225256027949490345),(33,113260906021007),(34,6896281736338437305702642129993734),(36,1071984267079631025),(46,83571272851480),(47,1148541614467260563),(48,8560262142083443335303),(49,977382285551911065),(50,5152266890178884779361178118946942),(53,3726625148993387438105),(54,596757224935098662193911177349),(58,869282696529715272),(60,102762421355453315730284617),(63,1207024624592855044),(64,15100510248),(65,869282697469362248),(66,231987171370602911047978969759679984707756057690259460),(68,7221379655909477970148592739524681),(69,3914903716443520789918573753180215),(70,132506252288184),(71,93091900048575593386844185),(72,72845197092181738700021895),(74,1866197110795156478848429577150484),(75,1491011),(76,1764750391690421847569785285713940),(77,13356032097),(79,30528513220555479965835289),(80,64681257979041852273532953),(83,583941158852477301426317558196533496881177),(84,124824616366432827151122451),(85,53332153114689),(86,106113140654152),(91,8892375584756775444649),(92,8302034752697594519705),(94,11437373174605322559519),(96,139654083870817),(98,15827752322189144653844),(102,8301863581822666064019),(103,8301958157964865118341),(104,1941645),(107,3407694903900994281742657531355155),(111,693273021577830168731614085127),(114,5172608728159231565936791244767389),(116,8302007725051778162845),(117,9371662145907978174590),(120,15287907014046245498747372174068334612),(121,8782575543664582236356120462827556),(122,4564037387618091188558223215493144),(123,65289927228437014676447367),(127,12544240881519320178708),(129,4706048917467094989541549265698949),(130,102763306790159455309160468),(131,4888635186668328272240811124719752),(132,17282012686477014779928353361143037972),(135,963870386419859607),(137,693272719272628829422868439060),(143,1148541613527785617),(145,1148536666665394383),(151,421967749017621098016838501415330152333316),(157,2393557092255555536858890199359513),(158,70125593671963526437339270),(159,8892199942721033732249),(163,18777455028960228797934669954281537553),(164,118210990448809),(165,8302007728900068868255),(166,10404391531424638009371),(168,9408924968810616201378),(169,7895661374393951789081),(170,140203907678305),(171,72846340790330252751814813),(172,7121289982101438062745),(173,123708548587703),(174,1085491218744549511),(175,101167352062102),(176,132506252222617),(177,72846340934460285912645768),(178,77076142272404161106780313),(179,495202312986999510636400189465),(180,77076142272396464391069757),(184,77075810226507784933122210),(185,11437553318590417379350),(186,72844901903745262279712925),(187,8301958157414907936913),(188,1144024264904286280),(189,106115221610671),(191,1085477469748469832),(192,693275137234939515924220420116),(194,106115154305174),(195,118211258949768),(196,132506252140697),(197,93391585744695292663595016),(198,8302034751047857709216),(199,14497161351),(201,963880283702370455),(203,118210990358696),(204,17114194089),(205,1906764406487444022121958300000281),(206,422001314174762077756307189968577453277204),(208,7464520996141614874482873951715368),(211,631421962706019815496468398224),(212,68176767950889),(213,72542670444333055207022678),(215,1080970024179335240),(217,9408852908468805558429),(218,102763306790159455309414420),(219,1015895),(225,1148536665188786329),(227,72845197092186132585324569),(230,1753212),(231,725166955476254736),(234,1085478024068276384),(245,1080925489730363417),(249,2089201),(250,84630747841657307924733972),(251,76773910556256533804711960),(252,869295894964731965),(253,26643038307),(254,123709488177345),(255,51513832296723886444722105387122368532),(258,70124818809616195195641992),(261,72846340790330253355794589),(263,100611153100873),(264,14362337377),(265,58337460022472785783922833),(266,11544076420),(270,1324083581899038726),(271,402913099930024529724079388474828461768710),(272,8560158545546440990889),(276,27381235811),(278,1071984266878238888),(280,732891031327367257607949852680),(281,2535519094830290084594336279961608),(283,8458074323888559693647280920403988),(284,132501352488984),(285,1085451081469403160),(286,596745435509992401870864687128),(287,132505648242857),(288,29319587378422851043532808),(290,732910980079206987729029373977),(292,3481957),(295,127558449701017),(296,132506184564832),(297,596747854579256386768475693081),(300,7416460400327769260086),(302,7969961814377993674887),(303,9408920465212465315952),(304,2576083923407838465634579584851988),(305,132501352726552),(307,102266259734690),(308,14499438108649850052614),(311,1044941228771451043),(312,8892375593003582464162),(314,557131355138398558294891462802),(315,844307751627136604152753627156),(318,84628054292737532555853841),(321,8302030241949530955840),(323,1648379043718479921),(325,93701159859478093910958102),(326,8892262999164003352710),(327,5679569915818379353270398910382100),(328,1144046262788145329),(331,1144046262318383302),(334,17114579151),(337,14610330271413866733609),(339,119688268305299409180672066),(342,963856092365504533),(343,1148545463429554359),(345,1144046255204180033),(347,11953868503918762827785),(348,68009198643313239322280095),(350,4056697347989499991146586102374425),(351,102762421346446116274118676),(352,1085491219684327593),(357,14905446628856175190060),(362,1032474637598514405937420509204),(365,100616656683144),(367,15973810273),(378,963872030854742070),(386,72846340898422691659702438),(387,8855121781692070961176),(392,1085451081469141016),(394,60452489478600126802354201),(398,767583273858032816276157947929),(399,9408708775686329204905),(412,1270082716897075218),(418,101167352012950),(423,1013431976714576025),(426,9408708765239559299225),(434,309052973742349010508345654354163145391420541845733401),(439,2109620687755429137334343177633812),(441,56494299441548191812066996042682630164),(443,131951194325124),(446,1966243),(448,3969998171224803875597914686913573309043097604),(449,943342954769967026144683524116),(450,1080973870121197640),(452,26296424243129542303227924),(454,1080947480969519125),(456,594275902144220517150342160434),(462,102767549807043972705222738),(465,56831149707673279064043743775665193015),(466,93091014622876103306788905),(470,693273021577906737622934560788),(475,7583989825),(476,8302007728900203356305),(477,1878101108091347026),(479,84628017489329076144701465),(480,8302007725051375820960),(481,896305396087570564),(483,139654083878977),(484,245448422574926069058715598029328151317532899547348996),(490,11953868503918762827780),(491,465525886028393280825310219089605591900164),(494,13691822212),(498,465523892044422736225939188453273195716614),(502,102763306808175503287689289),(506,963883583378350214),(515,84627943648308485461057558),(519,6288274921540495596718574687928326),(520,1785062519713513841494781069656084),(530,15053020595190753755202),(532,923326993851793540),(534,11363757331797856657444),(535,304565894498710824090293936201),(540,1013431426018992285),(544,968380031213469726),(546,72846340934452039239540881),(548,12282175572),(549,12885827668),(557,2089123),(558,127557845721241),(559,869283245211238428),(560,1013423729102020761),(561,132504573952072),(563,1013430876934627488),(574,812120101421584147895967621137),(576,1085473624411111560),(578,4543569262525068295362797507911702),(582,14430052502),(594,8301899612812734611484),(600,8117288054694178029629),(607,767592945559746645138407350322),(608,93696437024583479422476329),(610,1022608593615646006015928229913),(613,93694961005834405560000519),(615,77076142290422957662797969),(618,122608969900183),(623,119860593524820),(635,140202833797321),(642,127557846098127),(648,12544213862120780636180),(649,153824911779821020458324547491185597644808),(650,77075810226458299862294551),(653,30528513220553829893062681),(666,13490266265),(669,963862685005815845),(678,257522055762161382530610438152),(680,693273021577825671729526317081),(682,8264848494286016135264),(692,118761216139465),(697,869296994543542434),(698,1032473428561973812063675949092),(699,127557845917849),(702,126035018231857714196570165),(703,127558449897625),(724,1044941223133708312),(730,107598567396306944564469796),(732,1148546011037630647),(738,132505044328614),(739,8052963399303364421297108674592772),(750,118210990252198),(759,1032472521277227706945060118553),(760,980486898419931577271290789954),(763,131954817966121),(766,11363577188362450542617),(767,972895730300821651),(769,18777455028960228797934673253017763857),(772,9371635123209427206198),(779,309517654065484471737440968733),(781,107901241469467436509331485),(783,140203370750167),(784,37387072915410240042725961285612281878),(786,1013429226996031622),(787,2150098843603716459575852614696964),(790,1823994134176776196),(793,819741999438700567),(796,37782916756040582982688797),(800,15790962431127678763058),(811,1013431975908999321),(812,8892344074403931488409),(814,131949784760417),(820,5756068766866458976280),(838,534855082711522775972787028022),(839,11363464595622852763668),(840,1769950938648330244),(841,140200686051497),(842,1787965337157812228),(843,8892199938872273272989),(844,32038674249289998237229062),(847,382498151756719817489590152034168831549465),(848,1785067471473744751977227037753366),(849,17281748995341499385625023305551626248),(851,3547445),(853,900825487114215496),(854,2535581005433850519493212601819156),(860,309511609325692409056575504413),(862,3514649),(863,3547417),(866,3318043),(867,15089819494550180372486),(868,3514653),(869,3547421),(871,2843651300177498150452337531813829129957474354),(873,129661906236050908331286557),(874,693273021504043192436775895045),(877,8301935659208449523742),(883,3547433),(884,900803498021822473),(885,15385134061506068627506),(886,1783483730447679532),(887,981897982155882520),(888,1819512527466643500),(889,693273021577870709375000322068),(890,68009198625294443101831325),(893,309521886043722871594081992733),(897,1013430876397346969),(901,3547447),(902,17114603727),(903,2109598406346506581414622848909320),(909,9371770235597569949822),(911,72846082535910472508784797),(914,7121289990347775271057),(915,9408920465212263964832),(918,15938536383717355175986),(920,756685010740740136),(921,128150748948012475185659933),(922,80273342496868),(924,14497095849),(925,314463369482712331315556114457),(927,132506252148889),(931,963870386419851397),(936,2555893127108827505275501581492254),(938,900800198816596040),(941,80273342496852),(945,1080983771162443888),(946,104465954169007),(947,257522056942897136030431387656),(948,309521885785468468857410125844),(954,1143994578694602878),(956,58337460022480482499559581),(959,92362802389045),(960,15237560108916392214578),(961,963850593599782998),(962,819735405523927094),(963,684627416702812184),(964,1008886589873487968),(965,8855419053362740609158),(966,26297272838395678129823769),(967,107598382910851808959569961),(974,3383679),(975,15385071003414905503780),(976,16175005880),(980,1080943083728019497),(982,864777999537676313),(989,8302025743848065728657),(990,103367511405016790553796627),(1006,2393557092255555536847344857432084),(1007,1144000075715485717),(1025,1906761930002459846718472539512863),(1036,119860593524836),(1043,703187724824897537175839735820),(1054,140202833797318),(1055,8892344075503711551645),(1057,140202833617055),(1059,3505205672211856277508),(1061,5152044026514697055416154260389917),(1063,1013428677843869843),(1065,123709756727497),(1067,981897982156128310),(1071,1751936540138848260),(1072,58337607600932823512637597),(1074,1143983581094977621),(1075,26296534923593984560586772),(1078,14647012062339038109700),(1080,1906764406487333341657515841339414),(1085,38386604889070058491584537),(1093,14647097636781151133702),(1100,140202162528415),(1107,732894659248524227467590967313),(1112,107598235323386772274618404),(1113,11400641839687277518884),(1120,93698798068213875686678559),(1138,15973294177),(1139,19948973304261589440970756),(1140,2150145887743171664255145149112326),(1141,67405731727066671241920652),(1143,812122821762973238486863740936),(1144,6789221567172472012854),(1145,1866199586675050582155596822396948),(1147,1866199586675050582155596822380552),(1148,1013430327178879126),(1174,8892344072204908544196),(1190,1860051524471373874),(1194,140202632290487),(1198,139650862653537),(1199,15570616391),(1200,103367511432038939215175702),(1201,1148524020670759074),(1202,3416421),(1203,123709555400911),(1205,1148536666665377990),(1206,3383639),(1207,1143997876625350680),(1208,3383607),(1211,85839452097665674579779604),(1215,8302016732800855711828),(1217,12617996333166656643094),(1219,93694961032856553415680031),(1224,693272114071808711919443034120),(1226,101709120864280),(1230,119307280056392),(1231,119303454654488),(1232,812120101089538254818597478468),(1234,1044953871073935400),(1236,4381456082570165067537778129305630),(1237,77076142159802075190575246),(1240,140202632290463),(1241,2548021),(1242,118760746188969),(1243,812120101089538250969568321543),(1244,1148519072331456662),(1245,3416405),(1247,127556637876393),(1248,9371914354632258617416),(1249,15384836788193312669716),(1250,118761685852310),(1251,1085491220154228896),(1252,123709487833238),(1254,132505648308408),(1255,8006792252682398990505),(1257,6288178384889771512600837054963736),(1258,93091014604860055328464916),(1259,9408708773486836048025),(1261,102763306790159455443656724),(1262,3416373),(1264,1785067471473855432441669295087623),(1265,1785062519713513823478733091405844),(1267,103064911087296949554421801),(1269,1080943079768596521),(1270,4427119891651573693960647503465179189317148693),(1271,309521886043736398337828888605),(1272,3514709),(1274,725163659089313856),(1276,725165861937872960),(1281,132503365992502),(1282,1013428677374115933),(1283,9408852906269245431961),(1284,900812290423848985),(1285,7121271971551219277981),(1286,693275741587137331949958537238),(1288,99136086568917154631327761),(1293,963875881762955350),(1296,109959485071449),(1297,702607724915138581),(1298,981897982156210240),(1300,72241877975104578055897222),(1302,8302025743298779947161),(1306,139646366261332),(1308,1144034165945630846),(1310,117661167444137),(1313,93696104730989123407880230),(1314,103367511432038389324652566),(1317,849259511784278145045908594756),(1318,3514711),(1320,11437553313092724842521),(1321,732891939054749636707565772838),(1322,1085498367650693292),(1325,107598124629397786098835497),(1326,114852565098902885036040252),(1327,3514697),(1328,4605525872181561079752818661492101424949379094),(1329,900825484295184448),(1331,127557711757475),(1332,2531609),(1333,693275741697817789794676277265),(1335,972895730301067411),(1336,314463369556566863255616004127),(1339,1085498367650955468),(1340,139646366130260),(1342,869298643609600157),(1343,62871559003799854209179781),(1345,92362802372633),(1346,102762421323925919114084425),(1347,85767611424789),(1348,1144019866925113441),(1349,762647835638171515584808034324),(1350,1144024264971296837),(1354,93696436884977388666396697),(1356,900819986737045558),(1357,93090424349583742737989661),(1359,292182262422707962826025254932),(1360,11363577185613537116185),(1361,109956867596293),(1363,131948442361897),(1364,11437373172956055117849),(1365,14610298737421724516418),(1366,3481969),(1367,102762421305909871135760404),(1372,693275741144415467583859531798),(1374,2924841),(1375,596757224934995070057773809821),(1376,93090424309049696622772249),(1378,3481929),(1380,756683907134595081),(1383,93696104730988573517619222),(1384,109959484973125),(1388,93393873393196100668145686),(1390,3481897),(1391,16783288479585856895087536728673820694),(1393,869283249304879120),(1394,869298094524858417),(1395,732891031327367257607480066056),(1400,9371914363979785339006),(1401,14497161400),(1404,1085473625552068770),(1405,8302007728900270194847),(1406,140202833592479),(1407,8892344072205848141984),(1409,8302021240249377882269),(1412,1144014369366417449),(1414,314463369556634417250026536991),(1415,139654083878996),(1416,596745436616959212169813287069),(1418,1148524020201087142),(1420,15100870713),(1422,8597155634078012596377),(1423,131949919182948),(1425,1148550411701584048),(1427,101167350997015),(1428,812122821762932697843544236040),(1431,101167351906439),(1432,8855256897381701705751),(1434,103367511432038389325045782),(1435,841825826218405936610255470601),(1438,102763306749625409194074141),(1441,1080969466973855761),(1443,2535551290943898797158613677056029),(1444,6752265023136403062824),(1445,139646366261348),(1448,7121271963854436540561),(1449,981902380337037398),(1452,7708197100478522779962659396091940),(1454,17114734814),(1455,140201759989950),(1456,1044943977416294551),(1458,869283249036984348),(1459,7121289990348714778769),(1460,93091900048575592447320089),(1463,8560262138234951237764),(1464,1044943977416294534),(1465,8560262142083645120710),(1466,131948912320577),(1467,16106922049),(1468,1080969472074588224),(1469,58337459990954185596313753),(1470,16107700321),(1471,567642165431866175188881030437783216529428),(1472,7895918079571503816727),(1474,7969930299079226892441),(1475,869299194036486193),(1477,977381181140566070),(1478,1148538315999994054),(1479,9371959419221405409406),(1480,8302034753246813757597),(1481,140203907358903),(1482,314465183129844807774209490964),(1483,77076142290422958132576416),(1485,8302007724501753921695),(1486,7932928714642126192737),(1487,93392766444402401131790344),(1488,170158797070203461017491916287379673071620),(1489,15827720793143261036564),(1491,981897982156013608),(1492,7969822190145161560199),(1493,1080956278069501992),(1494,77077322904561673680732317),(1495,123709487833241),(1497,819738700769837077),(1498,92366560829480),(1500,9408816876921464225975),(1504,1008889885857849365),(1505,103366404595866019775832071),(1506,8560298174178930393240),(1507,85772108210197),(1508,314463369556634417250026561567),(1510,107599010140684363212816420),(1511,8892393620598513279152),(1512,93091014622876103441031209),(1513,15101141176),(1514,8302034753247350628505),(1516,58337386136381010359820311),(1519,1013398437112578076),(1520,1148548761964372158),(1521,99139628415845147576139784),(1523,869299743725289634),(1524,13171245515396144840740),(1525,7969862720892540469396),(1528,583944149899419076058556067327289436848148),(1529,8302007728900203085969),(1530,2924853),(1531,72844901903749110704627869),(1532,1013416029299327124),(1533,2474746155116483258299711521964052),(1535,10367340416192292880404),(1536,981897982156275784),(1537,8301863581822666064020),(1538,68010047175525681025196180),(1545,93091900048575593386975273),(1546,8892344074404938121361),(1549,8560262142083443261509),(1551,2535541386516779351824868166516756),(1557,1013431426018943123),(1559,1080987064260624449),(1560,1080947481841770520),(1561,132506252026009),(1562,15287907014046245609373789572305158161),(1565,51081285320315832667643977),(1568,1144016018633916440),(1569,12282306710),(1570,101715093749812),(1574,693273021061361875310730182673),(1575,68010121075104613750276160),(1576,864774699862695960),(1577,68010231796101449700802584),(1580,1013429776953188485),(1581,1144014369299374134),(1582,693273020766173422891324063764),(1583,735367819133374444301720133673),(1584,819740899793092629),(1585,900805693085909013),(1587,72846082648514208631816216),(1589,9371765728147973546037),(1591,105561505800276),(1592,2048766032816022954160487756275732),(1594,8302034753247350628509),(1595,15973556422),(1596,127557845917879),(1597,8191345273908451557523),(1598,77077322904561673210945693),(1599,900799095948648457),(1604,140196121837633),(1605,17114333268),(1606,8892199938872273248409),(1607,58337681387911867129921693),(1608,7584096340),(1610,139646433239105),(1612,123708548587689),(1613,93392766584045328883179545),(1614,9372026980912867123398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562890 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99606384e71729 0x177c132803509bd 0x167428b851f0a7e 0x3844e385030926) (w 0x6e40c5808e806b 0x9943e08809017e 0x58c315804b0592 0x14e422984570016)) (q (w 0x2a0c2ef80e1006a 0x271c29f82d103aa 0x140c249859d0a3e 0x6e44bb8340806b) (w 0x2be437f87c30d92 0x23c1d082c9074e 0x202c156862b06a6 0x177c29c84570016))) (q (q (w 0x147c04681d51506 0x216428184930b3a 0x1af40d6812082c7 0xb2402587090f86) (w 0x108406380d914a2 0x11b448b882d0c52 0x58c5a98b9b08e2 0x75454185df006a)) (q (w 0x124c2ce851705a2 0xd60fe89c70a06 0x139c1ef8c9b13a9 0x24d45b880c7093e) (w 0x65c493818f1232 0x22141688a830bbe 0x1e24052869082c7 0x125c0488a7f0da2)))) (q (q (q (w 0x1543e281cb0592 0x1b541df80df024e 0x24f435c869f101a 0x2f24063849f105e) (w 0x13f4493891901c2 0x24dc442816309c2 0x25c12c82d1006a 0xe4c0ea8a8304a6)) (q (w 0xb40d78075047a 0x201a01ac083015a 0x1ae4195882902ea 0x127c18a8bc91226) (w 0x138427c8905120e 0x246168830f10a2 0x24411f83151209 0x8f401a80831212))) (q (q (w 0xb40d780ad00ea 0x4840dc8806814b 0x34c3df86e91606 0x52c4e484991802) (w 0x1af452888290022 0x275437b86ff12e2 0x241c0638aff1216 0x8fc43f80a5120a)) (q (w 0x8f418782d10122 0x20c056802d035e 0x20e03a80351212 0x2da2048c3230f41) (w 0x29643f8a830412 0x2cf43a086a7147a 0x138427c8907093e 0x242c40389050122))))) (q (q (q (q (w 0x20c45a86971226 0x8f401a88511212 0x2b401681af00ea 0x154c06d8264806b) (w 0x25544148907122a 0x193c2c481dd0582 0x1d6482832b0bc2 0x2f1433d8bb91229)) (q (w 0x241429980751212 0x193c1a9868f116a 0x244c05f832b0bc2 0x19ec44c891480eb) (w 0x36416088291212 0xc3c2a88125120e 0x1bfc35e8913017e 0xcac2f0864f09c2))) (q (q (w 0x20c01e88b48107 0x193c16281a300ea 0x118a03ac32b0bc2 0xc7c0bc40838e76) (w 0x20c45a822114fa 0x13841628851120a 0x178448989090c9e 0x7a40e888290656)) (q (w 0x1d60d18075100e 0x241c28581670db5 0x5fc4844083920a 0x1d4541808309f2) (w 0x26ec08289d48107 0x29ac35b890b13ba 0x7a40f289090f7e 0x24140638083100e)))) (q (q (q (w 0x1d4541887f09c2 0x90c59381208107 0x1bf437f8add0d7a 0xd404187a08123) (w 0x26cc5284083815a 0x7744038829014a 0x245433d890903d2 0x22d403a890b03e6)) (q (w 0x2b401a80830646 0x7c44040759226 0x2a0c442888310ee 0x29ac0ec87b68107) (w 0x1d0407886bf0c66 0x7c29489db093e 0x2960d18393018e 0x231a082c5f30df5))) (q (q (w 0xeec22f869f0aa6 0x49407886b70a66 0x31c24f84e70fba 0xe220b1cbd90346) (w 0x20ac05f835306d6 0x24940f481dd1012 0x58e0b18919116e 0x58c05282111249)) (q (w 0x19ec4934167806a 0x5e6528882d03ba 0x25c40bc81f31265 0x245c1688ac10dee) (w 0x5e654188b90a76 0x127c1df894d0d3d 0x24620bfc64705a2 0x2154492815102aa)))))) (q (q (q (q (q (w 0x5fc35a41518bbe 0x71c0b34155877e 0x5540a8866502c6 0x5e454181a30c8e) (w 0x54601a8075039a 0x3c40f485330ffd 0x139c0528bd91176 0x54445b80c7093e)) (q (w 0x2a0c0d181cd02f2 0x29603a8197006a 0x20c35c81e90ff5 0xe4c441849f09ce) (w 0x21dc16888811506 0x1d4052888f032e 0x61440e4083806a 0x127c60f80d301b6))) (q (q (w 0x22044428883018e 0x19ec41c40a59506 0x34c06d8515030a 0x127c1918393183e) (w 0x614069848482a3 0x58e0d1882f08be 0x14fc2a98955127d 0x27744b689d51306)) (q (w 0x36c09286b70d6a 0x68c0a8893502c6 0x18fc4e14151818e 0x31c5068c1f0d6e) (w 0xde433d893282c7 0x249c0b180d30606 0x2a0c0d181510a76 0x2e4c53c41518646)))) (q (q (q (w 0x73405281511232 0x31e404684e109fa 0x177c0d180830646 0x1212041c03500ea) (w 0x249c5ec8919061e 0x19ec19581a311e2 0x1cec0e8882c814b 0x68c45c89171016)) (q (w 0x7c39d845e82a3 0x59e18781a30726 0x59e0b3867b1231 0x5440b3867b11e1) (w 0x32644e7832b014a 0x26d42708149058a 0x52401a81cd0656 0x231a052c0750106))) (q (q (w 0x1d0435f83bf007a 0x249449f80c713b6 0x13841628c991266 0xcac2ef81cd136a) (w 0x20c05281f30292 0x1d601a81a300ea 0x267c3f2823b0055 0x1f844e687e309fa)) (q (w 0x29633d87e68107 0x7a45e781050f99 0x194416885df014a 0xea419187d904c6) (w 0x1d43f080830612 0x1d43f180ad006a 0x2b403a87f1015a 0x76441a4075805a))))) (q (q (q (q (w 0x3c453580db0f8e 0x1afc349888d1506 0x19ec4ed89590e82 0x31c24f89570a52) (w 0xd449084eb0346 0xb405680750fde 0x127c27380f08107 0x248405f80db0a66)) (q (w 0x2234409883512ae 0x24ec64c81e903ba 0x244401a81a30106 0xb405680750fde) (w 0x2da402a80908107 0x204c3e385c9017e 0x68c0f481f10c9e 0x2482048c9570646))) (q (q (w 0x24ec24680d302c6 0x223454182090122 0x251427e89570346 0xd4041892f0292) (w 0x2b403a87ef1222 0x7c4ab4083805a 0x7ac0a4892f1242 0xc3c1c98c991276)) (q (w 0x255c0aa89208123 0x244446830f0346 0x1fbc01680831186 0x1d401a8911015a) (w 0xd40cb892e806b 0xb404188c30122 0x2b403a89110fde 0x5e2ad8016806b)))) (q (q (q (w 0x20e2ea83eb004d 0x2460168a871445 0x2962cd85170b39 0x2b64ac8685127d) (w 0x17d41e585cb13cd 0x249c49a888501fe 0x27745bf40db9212 0x139c187831d0e0a)) (q (w 0x93c51e87e1116a 0x17242e58907093e 0x41622487e281e3 0x276a0a8c2fd09b5) (w 0x185a0b1c4eb018e 0x59e44087fb09ce 0x19ca0bcc46f0c49 0x21ec400417f8ab2))) (q (q (w 0x1f6c467882311a2 0xa440b882da8317 0x17044e7846f082a 0xc942ed837d137e) (w 0x5c619289b5044a 0x57c0c984d30c9d 0x6be19285db137e 0x6ba0e3c20f1209)) (q (w 0x1a14462417182e2 0x5c445d88c3035f 0x27bc37a87fe8397 0x22dc61d88b883ab) (w 0x72c2bd84f91716 0x5c446188bd117e 0x1a1c46241cb8e72 0x72c45788c303b3))))))) (q (q (q (q (q (q (w 0x259c42b417182e2 0x7ae1f8896a8397 0x22ba107c4910b39 0x766461832d03b2) (w 0x21dc45a809f0059 0x22dc18488bd02e2 0x22e40cb81d90fb2 0x1a1401541d982e2)) (q (w 0xcb434388ae8423 0x147c3dd87b68443 0x1b7c25981e9114e 0x22d45c582770ffe) (w 0x31c30b82d50662 0xc242e6820900d6 0x21dc11087d90bea 0x844273802d1176))) (q (q (w 0xac24f82210fb2 0x230c45e88b703b2 0x7c40b441d982e2 0x231c3cc87b70cc6) (w 0x1c3c33c89f108fe 0xf2c2fa8a85085e 0xb20b4c6851176 0x88645e887700d6)) (q (w 0x2ecc0b18a8304ed 0x22e408b8877005a 0x22d45e988bb032e 0x173446285f50442) (w 0x22f4461817110ee 0x297c5f1416383b2 0x1e3c28f876b0e06 0x22d454c84e502d2)))) (q (q (q (w 0x22bc0a18bd30096 0xb4630868713f2 0xac2fa849f0b9a 0x84445d8507117a) (w 0x21dc0ec837d0166 0x58c3ec88c302e2 0x3fc5e988b482d3 0x2c640b4802d04ee)) (q (w 0xac2fa82111176 0x230c0b888770b9a 0x12da0b4c1d9117a 0x2754174863f0cc2) (w 0x9dc3c7876d0d4e 0xb42fa85cd0412 0x22f44628b1910ee 0x2c0c06781ca8423))) (q (q (w 0x300c5d480ef0d1a 0x2cc630868713f2 0x15ec5d788c50422 0x1f6428088c306fa) (w 0x22e40cb8a9902c6 0x58e0b881d902d2 0x230c0b181af1175 0xc8c3ed4163916e)) (q (w 0x9dc07f4169864e 0x6be43c88cd0b9a 0xdf43bc8275059d 0x72c5f387648397) (w 0x87a0e5c37d04ea 0x50c21689b70096 0x2f7c37386a714be 0x1e3c064876d0ed6))))) (q (q (q (q (w 0x298c0d7820909ca 0x2c6443c88d7119a 0x72c3ef41d98bea 0x82427280690212) (w 0x24540a180ed0c12 0x7bc5fc8891151a 0x58c60281d90386 0xb424f81711632)) (q (w 0x824272810883b3 0x70c4488a8d122a 0x17240ec80b3035e 0x2c6433c864f005a) (w 0x127c34385f502e2 0x6be5e98163020a 0x1f6c32785b912dd 0x6be0b18687035e))) (q (q (w 0x504066825d0d19 0x3ec5ef88010046 0x82430d878e8047 0x298c011802d019b) (w 0x23442e680fb091a 0x5c41be88790fb6 0x5a40d781050bea 0x24ca011c1630d0e)) (q (w 0x91a0a0cb1d0cf2 0x7a410986e9060e 0x3343b687cd0dce 0x1f8410483cb179a) (w 0x17242dc81410faa 0x8c5e9864f005a 0x4143438169035e 0x2c640b1837d0bea)))) (q (q (q (w 0x70c5a5402382e2 0x1a1c46a41418fd2 0x8e0b180230282 0x138458c86170059) (w 0x127c3f485f502e2 0x41428384f90fca 0x8c20a0c1630046 0x84c37386e9060e)) (q (w 0x1e3c3ed876d03d2 0x2c641be802d0d0e 0xf2c2fa87d50b9a 0x6bc3438168835f) (w 0x4143f481410f9a 0x8c281899f0a0e 0x8e2bd816302e2 0x4161f584f71939))) (q (q (w 0x1840138a6f0029 0x562ec849507d6 0xc8c0f480e51695 0x186343837d11aa) (w 0x1efc19181e90425 0x37c10f4141919a 0xdcc1e284230096 0x139c10485cd018e)) (q (w 0x1ee424a801511a2 0x1764281815b11ae 0x1adc36f88a70282 0x824035827705aa) (w 0x2c640b1837d0b9a 0x39200ac0c702e2 0x22440a0c32303d2 0x24520d7c37d10f2)))))) (q (q (q (q (q (w 0x5061be88cd0282 0x1ee446f81e70e4d 0x504453851f02b6 0x194c1a386df0cc6) (w 0x1ac00a82d50706 0x19e40d785cd0412 0x17d43438b19018e 0x5c40b1802300c2)) (q (w 0x28d2030cc6f002b 0x18419181e901ca 0xb400a816306fa 0x1863438800802b) (w 0xe0c072c8b30cc5 0x1734104853316d2 0x21e446a88cf0bea 0x7c45c3414186a6))) (q (q (w 0x1f041bc805b0462 0x18d437d8925120a 0x229c12485af0c7a 0x2da433c86df0dfa) (w 0x6be2fa820905aa 0x69406989b91061 0x13cc35e80a7080e 0x2c5430e8244814f)) (q (w 0x1b9437f82e30c72 0x14cc33c8949014e 0x6bc485891b09e6 0x29e19183530bee) (w 0x221c44086ad10fd 0xd4c58c815b014e 0x29c3438140814f 0x56c40340a79632)))) (q (q (q (w 0x1fec404806100d6 0xb404880a7101e 0x58c0b88023002a 0x233c03588cc802b) (w 0x54005402391aa 0x141c1938b1c802b 0xabc1e388da80c3 0x8c2030c0610afe)) (q (w 0x236c5a1834d18be 0xddc03481cb0f8e 0x2ea40a180ed0096 0x2cc0f18c051806) (w 0x13945a381091026 0x141c030892f093e 0x1ac1e587ef064e 0x82458c89110bee))) (q (q (w 0x22340058945005a 0x1a61938bd280c3 0x14fc1ef86430985 0x47c2ca841b12b2) (w 0x20d428f81e7092a 0x44c1ce84b30f8e 0x25b435e89f104fa 0x104437b86ff078a)) (q (w 0x1fbc1c684e705d2 0x2514104849f00d2 0xd3428185d91242 0x2c016815b11b6) (w 0x1a4082892e80d3 0x248403085d90a06 0x5c400a888d1632 0x1ac490401582c6))))) (q (q (q (q (w 0x24ec5ba88db006a 0x22344a28015005a 0x784647406182e2 0x2d1c056881306f2) (w 0xdf4490849f0cf6 0xd4274888d128a 0x255c016817b1276 0x24ec0308b7d0fde)) (q (w 0x1860b88163002a 0x151c4ac89b11069 0x22c2034c53f0a8a 0x92429484ef00f2) (w 0x1e637f89f10dfa 0x29e00a8b7d1275 0x1ac3f781ab12ad 0x18405380351242))) (q (q (w 0x58c00a802d1276 0x1860b8888d128a 0x1841918b7511b5 0x18600a81631276) (w 0x29e403806b101d 0x2b60b1832316f9 0x3b62ec84fd0c9d 0x41603081711769)) (q (w 0x44e0568b9d02c5 0x44c0a0c6850fe1 0x3ec0a0411380c2 0x44e03081630226) (w 0x248a0adc68512b5 0x1a144a3891300d6 0x184082811301da 0x732056c0ad005a)))) (q (q (q (w 0x77c3e441058d0a 0x44e02580590286 0x2b603080ad0209 0x426638863b0211) (w 0x3ec07b855517d5 0x3de5b2880d0a02 0x14c421284791341 0x26dc25783ed0d8e)) (q (w 0x249c06d849f09ca 0x1dac52f89f101ee 0xfdc1e580cd179a 0x8242e6893711da) (w 0x221434388d30bea 0x267457940db926a 0x36e01680db1212 0xd4c5b4853301c9))) (q (q (w 0x20340f2821281cb 0x1b7c45387c501ca 0x2f0454182d50706 0x17d446980db0fce) (w 0x8242e6837d0d0e 0x24f44428935005a 0x3de1fc84cc81b7 0x1840b180db1231)) (q (w 0x36e0b88015015a 0xc8c46986871279 0x5403080ad01b6 0x127c5a3401582c6) (w 0x1404406892700c3 0x246403587e7191a 0x1e8403a84e10072 0x2b642e86190646)))))))) (q (q (q (q (q (q (q (w 0x36e01c867d04a1 0x22ec00a80ad11a6 0x36c00a40ad926a 0x36c05b88d281b7) (w 0x174c0568885064a 0x2b601688bb002a 0x1894213848714ed 0x1e842e985bf016f)) (q (w 0x8c3ed40db802a 0x14e404388ea8047 0x5c0e98009107e 0x3ee0e38916810f) (w 0x58e31086691729 0x58c49480a10fc9 0xcf4021819f0a7e 0xecc13983590592))) (q (q (w 0x8c03a81dd075e 0xb430c8bc70cfa 0x19f40114043811a 0x3ec021871f0143) (w 0xc1417f80db0c1a 0x23427084f9021a 0x14069873f0f42 0x174c0168003000e)) (q (w 0x1ac3f24007802a 0x2da021c929120e 0x28401640b782f2 0x1c19183270143) (w 0x5c074800882c7 0x140c2e28083021a 0x5c600180050926 0x5e629c85370011)))) (q (q (q (w 0xc9c00a817102c5 0x30d20b1c00705fa 0x1ee4299849f09ce 0x19f4400816905ea) (w 0x5ee1918327178e 0x5ec0cfc67d119d 0x140c041810d00da 0xc8c0b180a10926)) (q (w 0x542e98007064e 0xa4001800501a6 0x1bfc0628a5a800f 0x32439982e90492) (w 0x1b6299820906a6 0x1f64198806b00e9 0x20e016822f0c32 0x5e2050c493020d))) (q (q (w 0x195c2cb87ff090e 0x22d454c84d500da 0x20c098812d0142 0xb45b880b70c9e) (w 0x174c00388bd116e 0xa41178003002a 0x19f443c40078016 0x1c0058323064a)) (q (w 0x18ac1648878818b 0x59c3fd85f30376 0x126429f859902f2 0x4941478b350346) (w 0x1d0439b86bf12da 0x31c07f8643093e 0x221c3ea887f1106 0x183451e80fb1632))))) (q (q (q (q (w 0x23406d84e109f2 0xb4062873f0f42 0x2c00180d30ba6 0x22ba062c015000e) (w 0x13e411f81078cfa 0x31443b8c330222 0x1400a80070016 0x280c00a40078006)) (q (w 0x23418240c5800e 0x224419282250f42 0x54088c5d303e6 0x1fca0b1c0c5000e) (w 0x25240b3c91500d6 0x127c27386d282f3 0x5c449986ff102e 0xd3448a89c105d2))) (q (q (w 0x1fcc46f80c700d6 0x1864193832305fa 0x8240f989250052 0x2340b34171805a) (w 0x252449281710e7e 0xb40b181f30016 0x1e00a8007018a 0x237c1a68bff0de5)) (q (w 0x139c063806b006a 0x82449987f31072 0x249457886090e36 0x7cc00580291292) (w 0xb400386190222 0x5e444840c5802a 0x540628a0282c7 0x59e2c68c7a818b)))) (q (q (q (w 0x59a05bc047016d 0x20c43b4167891e 0x41c06240838656 0x6540b341718016) (w 0xecc3c2853f0c56 0x89c30682650be6 0x170c29989ef058a 0x2dc3ff88770b7e)) (q (w 0xb43d0817500d6 0x5c403a81dd0106 0x127c273800b0ca2 0x34c30c88b9021e) (w 0x22dc42280c5000e 0x22f405680150ba6 0x20c083410f8fb2 0x13e432780838016))) (q (q (w 0x174c45b80c5021e 0x43e45e80ad002a 0x4f426a84870cad 0x11c1e180a101de) (w 0x1cfc098812d16c2 0x21140878c330a0e 0x2b400380150ba6 0x4b633e818a821f)) (q (w 0x5ea09ec0fd1856 0x4343ad843903b6 0x271c2c9813d0786 0xc8c193830901a6) (w 0x4f602383f50926 0x1e1c0c88a0504c9 0x34c3c1810d0eb6 0x79c096410d8a7e)))))) (q (q (q (q (q (w 0x2941ee842300f6 0x43407e85790856 0x19941fa8493027a 0xc8c1938309005a) (w 0x1d5203dc047064a 0x1cc43ad878700d6 0x1ec08083eb0e6a 0x170400580470c1a)) (q (w 0x314003864d0b86 0xc9c00a85d3005a 0x314203dc2fd064a 0x267c5a387cd0e3e) (w 0x13843ea81018fd2 0x8c43c410d893e 0x29c13088308047 0x4b6063849f0a36))) (q (q (w 0x4b440e887b0ff5 0x19f401180750e3e 0x2c6404680fb0c32 0x1d5428d8734825b) (w 0x43409680fd1692 0x13e404680fb09c2 0x3f4021888281fb 0x3ec2e182170456)) (q (w 0x2dc27c819314ce 0x1cfc3d0808d0016 0x314087802d00f6 0x2b400a85d3000e) (w 0x61433e8022800f 0x2de035882880f7 0x1384005807b0259 0x58c0218305042e)))) (q (q (q (w 0x3ec0f983451886 0x1c0c487a109f2 0x174c056802d011a 0x10c24f8101002a) (w 0xd14621816309c2 0x1e8427c80fb03e6 0x2c016808d0312 0x1ee0568015000e)) (q (w 0x19f440e81850045 0x1cdc3ce866b0aa6 0x21fc32180c701fe 0x1ec44187d5110e) (w 0x36c1ad86510c0e 0x310c597830302c6 0x23400584f901f6 0x1c0c487a103e6))) (q (q (w 0x1ee00a80ad005a 0x5401681f302c5 0x3ec011800b0cfa 0x54056802d0312) (w 0x23603d83250646 0x1ef434a85230be1 0xf7c06f84b30986 0x24b44b686bd13e2)) (q (w 0xf141e986f70dfe 0x19443b4841105d2 0x190c273849f018e 0x14fc09d40c58412) (w 0x16742c981a3094a 0x3141a988010506 0x21e446488d70c86 0xb433e88cf05ea))))) (q (q (q (q (w 0x2c24985690612 0x2352062c0150a06 0x31600580c50cfa 0x1f2c28f81a31829) (w 0x12c13e84b30256 0x1bfc21186bd13e2 0xd3420882e9078a 0x824063849f09ce)) (q (w 0x2524492893311be 0x2c0f980c50222 0xb404684930a06 0xc2400a85d3015a) (w 0x23603d83250646 0x20c405bc0b71039 0x36e33e8162818b 0x8c06d867d1249))) (q (q (w 0x13e4157800b138a 0xb40038189011a 0xc8c00a85d3015a 0x1672003c07b064a) (w 0x2a046c0a518a6 0x62400381690622 0x1e03d8015015a 0x2c0f98c5b115d)) (q (w 0x18641fb803500f7 0x36e0568015000e 0x22f445b81170105 0x1c05680151406) (w 0x12640dc87b68107 0xed40ab82710ffe 0x37e42281a30766 0x1ffc0a2853302d5)))) (q (q (q (w 0x10442b86f50a3a 0x121c247858d0b0e 0x752020c2c5108a 0x18a4315860f0be6) (w 0x7e402040fb908a 0xb1406f80fb0b22 0x3fc3a086cb020e 0x2c45c8651093e)) (q (w 0x20c3d08a030582 0xb45d9806b10ee 0x22d42798117117a 0x174c00388b701b6) (w 0x1c0a020c0ad002a 0x1ea041c48f0a72 0x1c02087d90afe 0x1e00a85d3015a))) (q (q (w 0x231400a8a030cf6 0xb6c08182148083 0xfac20a82bb001a 0xf4182815f008e) (w 0x89432780630b86 0x542e98041064a 0xfdc01a895c801b 0x7cc2bd8619178a)) (q (w 0x542e981cd000e 0x24cc0308890807b 0x1d433d894903ee 0xf408b844912ba) (w 0xb430c864f09c2 0x1c0f9800d0082 0xf60e680150ba6 0x73401e832312b9))))))) (q (q (q (q (q (q (w 0x5400381f30082 0x29e433d8162807b 0x1c32784fd0a02 0x7cc00685d3005a) (w 0x542023c03d002a 0x18602080070136 0x170c1f586890045 0xc9c191864d00c2)) (q (w 0x34020802d008e 0xf400a85d3000e 0x193c03085c2800f 0x542e984fd07d6) (w 0x14043274047807a 0x1ac3f8832700c3 0x223c49180471226 0xb401e8007128e))) (q (q (w 0x3400a85d30082 0x173c1048108800f 0x31ac00f400d8796 0x1fcc01582eb0d12) (w 0x142449f802d002b 0xf627080070a06 0x237c19581e903fd 0x1c2437f85fd069a)) (q (w 0x31c4258bf1102e 0x141c3f98c6b01c2 0x191c4a982eb012e 0x25da020c2d10056) (w 0x1dd43e580b10382 0x4cc037813700e6 0xd4c17382010902 0xb145bd88170fbe)))) (q (q (q (w 0x2a24197802d10e6 0x25643a086a70d96 0x88c1138685150a 0xac24f80631292) (w 0x24fc43282d109c2 0xf448a802d0082 0x104285832f000e 0x1c01e8915005a)) (q (w 0x117400a403d9266 0x245427285db000e 0x1adc20081268083 0x17bc07080c70f1a) (w 0x176c12789490fe6 0x139400d80070616 0x237c1a68953122a 0xac020893f0e72))) (q (q (w 0xe5c35e83be8037 0x31c1c485fd0dfe 0x237c1a6824f0fe6 0x176c01580070e72) (w 0x138c29a80148083 0xb400d8041127e 0x6e01e8933000e 0x80c298852306c9)) (q (w 0x101c04c80950d6a 0xac24f82eb012e 0xf606380e109ce 0x1543e584950b35) (w 0x55428181270346 0x14fc01e89150d3e 0x31c00a819b127e 0x254c3f984e701c2))))) (q (q (q (q (w 0x2c2401689330056 0x1c175801b1122 0x1c1688a8a802b 0x127c27181b48083) (w 0x6fc4bb40478056 0x10a43e580b1102e 0x1c409a813101d2 0x28428f8a39088a)) (q (w 0x2dc432c80a50782 0x57439f8493051a 0x1424439800705d6 0x75c2ec857f11be) (w 0xd3405e88390566 0x11c49f857f11be 0x1bfc4b886c913e2 0xac2ec80410dee))) (q (q (w 0x2244584802d1266 0x5400382eb0036 0x139400689488083 0x2c244998041122a) (w 0xb4175801b1122 0x3cc3764041800e 0x1e421687411826 0xb442e78209150a)) (q (w 0x27844458949008f 0x191c4a98097122a 0x2244584849f0056 0xb416882eb0036) (w 0x21942718041000e 0x1a1401a406b9266 0xac05588df00df 0x1ae499806b07ee)))) (q (q (q (w 0xb4444883a51291 0x21c4ac4071800e 0x2e3c07586870ad2 0x237c283801700ca) (w 0x2f441c85d90afe 0xd3403886f712e2 0x24cc2ec857f11be 0xbac4488b09005a)) (q (w 0x2f344ac4065800e 0x310407987a10eda 0x304c216834d0dda 0x1c1688953074a) (w 0xe8c55540718412 0x9244f8808907da 0x1bf437f896d158a 0x222c2e780710dee))) (q (q (w 0x13944f08949151a 0x24fc2838065122a 0x10405987df00d6 0x2c241688015022e) (w 0x127c00d8891005a 0x25c49986470056 0x564a9800705d6 0x259c58180831471)) (q (w 0x24fc5e681e312b2 0xf2c37e80790492 0x2b9a00dc0150a02 0x25640258bcd157a) (w 0x31043d081e10286 0x32c1a6862711be 0x304c21680b30176 0x205c00d89d5074a)))))) (q (q (q (q (q (w 0x27c0b1806d0a02 0x25c2e783cb0412 0x245400a895305d6 0x1c186822f05a2) (w 0x2a00dc95b1292 0x13e439c88df0d0e 0x10600d8891002a 0x106020815b127d)) (q (w 0xed2032c4f90e71 0x8041a1825503ea 0x1afc3538aa105c6 0x31ac06382bf0e82) (w 0x14a44a485010fe6 0xcac162895b0f42 0x1c168801505d6 0x237a035c4ef0bb6))) (q (q (w 0x25640358071992a 0x245400d88910082 0x186197806080d7 0x14cc60a81e7102d) (w 0x313425c87cb0a3e 0x17bc37f86b713e2 0x31c279834d0bfa 0x1fcc635808111be)) (q (w 0x13e40328949151a 0x2564035893f1866 0xbac00d88910082 0x6e48a8015000e) (w 0xb2020c0d90c05 0x524038401b8036 0x482035c0150036 0x71435e883901b2)))) (q (q (q (w 0x1dd43e586ff109e 0x19c03b85fd018e 0xc2c1a687f30096 0x256c5c280270842) (w 0x214c0328b8f11be 0x1c016806b127e 0x6c1f584fd0bb2 0x1c1758197002a)) (q (w 0x5649280150036 0x6e11182b10499 0x8244ea8bf51799 0x1ae27683ac80cf) (w 0x1c62fa835316b1 0xb2019c03307c9 0xb2039c007061e 0x1c467802b003e))) (q (q (w 0xb8a015c07309d6 0x1bfc55482f30ea2 0xb4407086470e12 0x12ec34481cc80eb) (w 0x7c648402b8056 0xfdc01a84eb0726 0xcac0168bc5039a 0x176c08b80730056)) (q (w 0x1ce00384bb0af6 0x15cc049833d1355 0x2cc40ac89d70586 0x204c0648a9f01a6) (w 0x18c1aa8529044e 0x1a143f780691242 0xb7c0cc84e10c26 0xcac39c802d03e6))))) (q (q (q (q (w 0x191c2ed845b05d6 0x7cc5be4069800e 0x1a0c48c407780d2 0x1ee2ed87e3049e) (w 0xe4c03d8c8b0029 0x20633d801480f7 0x2464491891700d2 0x176c03d88cf0afe)) (q (w 0x14044d240838fc6 0x8bc3f18083010f 0x24ba03dc07b0bb6 0x4140e6806903e6) (w 0x249a034c1cd0102 0xb9a041c7e50afe 0x1a9c3c087670b46 0x9543a087370096))) (q (q (w 0x9e429980c9167a 0x55c23a8267101a 0x88c138833b0686 0x4fc1da85a905a2) (w 0x1e84162802d00c6 0x9bc2bf808b1276 0x191424f85db0656 0xd42728651000e)) (q (w 0x169c173406380f6 0x1d0439b86a70f02 0x1f3407f835313de 0xb4272849f178e) (w 0xb42d482d1157e 0x18c3f387ef058a 0xcac137807b006a 0x194400386450bb6)))) (q (q (q (w 0x20c0e680150cf2 0x27ba031c5db00d2 0x172c2fa8533085e 0x1f9c1aa880c8113) (w 0x15fc5d687cc8127 0x24e195826f0126 0x2243f7857f1275 0x16a4270899f0126)) (q (w 0x18c0f98739005a 0x7340348083093e 0x52031c07b0bb6 0x1ee0f980698cfa) (w 0x176c12787db0fde 0x1ec49d408380c6 0x20e031808311a6 0x20c031868711a5))) (q (q (w 0x20e34380828113 0x1f6a049c5070fd1 0x176c0448083049e 0x52041c03900c6) (w 0x286c041867b00ee 0x18e0e6808300c6 0x176c030805d0fe1 0x5043f3405d80c6)) (q (w 0x18c02e87db00ca 0x7cc04040618fde 0x1fc43f3806100ef 0x17403187db00ca) (w 0x176c031805d010e 0x189c573405d845e 0x50c609842d0096 0x2ec06586e70d4e))))))))) (q (q (q (q (q (q (q (w 0x19c3b68b650166 0x1dfc104878f019a 0xf2c2fa802d05a2 0x24dc44289091276) (w 0xbac0cb8097126a 0x18619687a1000e 0x12c1a18ae50461 0x1b9c3538143074a)) (q (w 0x2f34033876d0166 0x32c31340638412 0x2754609842d01c6 0x1c2c3538a4305e2) (w 0x82416882eb012e 0x21e07c83768107 0x102c1ef85ff09b6 0xdac02c80830e56))) (q (q (w 0x124400a87c70c8a 0xd3c516855f08ea 0x2c0c3b18539019e 0x18c4a58813106a) (w 0x1e845d783cb00da 0x1c01682d103de 0xd202cc32d12ce 0x1e8458f80590cf2)) (q (w 0x187c00a8bab065a 0x15dc2e480611632 0x16619687a100ba 0x294c028888b0545) (w 0x304c216862715ce 0x32c3b686e70d4e 0x17d403385b50176 0xf2c16882eb012e)))) (q (q (q (w 0x232028c5cf0412 0x1443f78aff18ce 0x1b43e681e91606 0xb43f087e90796) (w 0x1f543f3802903fa 0x17400380590fd6 0x140427c87e680b3 0x5d4417405980b2)) (q (w 0x2d1c0458bc9101a 0x7cc01680150efe 0xcb4442885d000e 0x1dfc0284061893e) (w 0x24dc442802d0107 0x1f9c030893b000e 0x138402c892700ba 0x2422030c935133e))) (q (q (w 0x193c2ec802d0106 0x1843d089351276 0x1f9c49b8885065a 0x18a030c05d000e) (w 0x10b447440898796 0x1a9c07984cb1826 0x1e3c033876d0e16 0xb442fa82eb012e)) (q (w 0x1672033c6470412 0x45403e8c2b013a 0x31f438681650e8e 0x2ea40a18679002a) (w 0x2cc631808b97f2 0x22430c837d05d6 0x172401682d103de 0x2f4c0038b190c9e))))) (q (q (q (q (w 0x19e442180148137 0x14fc4b080e71052 0x191c259851f069e 0x20a204ec49f000e) (w 0xd0c63e83af1182 0x12a433c8663002a 0x18d437d8807013a 0x1c143a282490b5e)) (q (w 0x27541c182d50dfa 0x2434033809b04ee 0x2c641048089120e 0x2f4c30c837d0bea) (w 0xb4168864f0b92 0x1eca044c1ef000e 0x2074392804b1652 0x34c07383431352))) (q (q (w 0x1c8c353819d05c6 0x3fc11b87410e0a 0xb4430c837d0726 0x26e27286470796) (w 0x22a04ec6790029 0x1ae43fd809b0166 0x21fc441849f09ca 0x2c6417581ef0112)) (q (w 0x17245e9861906fa 0x1c01682d10c9e 0x1f5402887e08113 0x2f4c01680890fd6) (w 0x18458c8059000e 0x1c9c04e408980ba 0x23424586ef0a6e 0x2c6435c87cd03d2)))) (q (q (q (w 0xfa4168849f0c32 0x1c175818f16e2 0x1c9a045c05d0bb2 0x19cc0f4808d0b06) (w 0x5403889d30f9a 0x1bf438286790492 0x12a44ea82d50706 0x2dc41f4808b0956)) (q (w 0xb443f085d9031e 0x1734104805100ce 0x26543f587e5005a 0x18642fa8089065a) (w 0x1641c9800705d6 0x19e02e80611632 0x1834007848f0119 0x2c441bd822d1452))) (q (q (w 0x82c5e487cf002e 0x7cc3e6801503d2 0x1fbc03684e50ba6 0xcb44ca87d30fca) (w 0x2c641c9800705d6 0xd41e583f700ba 0x5f428f8574802f 0x153401086df0686)) (q (w 0x2d4414f807d0462 0x2cc10483f71416 0x1d8a010c04b001a 0x5412f870d0172) (w 0x1f40578bc902ee 0x843a38115106a 0x2cc5fc8ba90286 0x13940f7800d0722)))))) (q (q (q (q (q (w 0x24bc3f7888d154e 0xb4400b87a106fa 0x17458c800705d6 0x19c016803507ee) (w 0x5d200bc06100b2 0x545e487cf0c9a 0x345e381e903e6 0x1f542708b19005a)) (q (w 0x1f9400387d300ba 0x14401640218a0e 0x1fac3ea80210fde 0x1c00b8507133e) (w 0x1740308b1900b2 0x18544b18670802f 0xdf41ab8a7d013a 0xb4435c880f0c32))) (q (q (w 0x8624f84e5000e 0x7ec36382a70089 0x25c4dd857d0452 0x14e424e404585d6) (w 0x14fc033cbd50cae 0x1c3426788311006 0xd6c33c801518fa 0x1ae44078021075e)) (q (w 0x242c272802d05a2 0xcb40f7849f0bb2 0x24c3f489290b52 0x164003861906fa) (w 0x5c02e80611632 0x1fa40b089448043 0x5e03080170042 0x8648c857f0fc5)))) (q (q (q (w 0xebc267866d00cd 0x141c196837d14fa 0x25fc2ce405983de 0xd6c28f817f034e) (w 0x9243cd82f100e2 0x1bdc37e86a712e2 0x20ac1a980e7074a 0x185402c88431012)) (q (w 0x2c6433c80150e1a 0xb410482d103de 0x191c19688810a0e 0x18ec07b4059800e) (w 0x259452685af0702 0x39c4c387050e12 0x19bc415835b0a7e 0xf3c48e88430ce2))) (q (q (w 0x16404e80070c8e 0x7bc03182090bea 0xb41688b191102 0xcb448280070a0e) (w 0x245c30f809c80b3 0x174c2e4891b00b2 0x246402e87e30bb2 0x5c01085d31242)) (q (w 0xcc432740178072 0x862e9800705d6 0x1fc400b807b0fb5 0x5c3ed87f11862) (w 0x18633c88da80b3 0x119c2ad8a25091e 0x23a2031c5970b3a 0xb4410489e31826))))) (q (q (q (q (w 0x19e446d873f188a 0x1cdc353896d1786 0x18c28f8a850e82 0x25c4668a6309ca) (w 0xa446b800705d6 0x127c28388d503ae 0x1bfc2d28ba280c7 0x32437d83a517f6)) (q (w 0x147c141880106a6 0x156c62740298052 0xb4401485970b3a 0x18c5e98461188a) (w 0x75c0038645093e 0x233c28388d50ca2 0x2ebc00a88d110f2 0xdac46988230072))) (q (q (w 0x541b1836706d2 0x11345124029800e 0x159c503859716be 0x63432b406383ae) (w 0x2b1450840678a0e 0x2cd453184e50e92 0x1ee403ec8cf119a 0x14fc43c848b0922)) (q (w 0x2262af88d10c8e 0x298c59a84e51495 0x1d12045c8d5119a 0xf7c06484cd05aa) (w 0x17645e9803b188a 0x233c2fa849f0116 0x147c14180391002 0x191c07380890b3a)))) (q (q (q (w 0x19c29f855f11a2 0x173458c8007144a 0x141c0f988db11aa 0x184c5f0403b90f2) (w 0x191c03e88788113 0x17d460d80cc80fb 0x27d401c8c450272 0x39c03e85d917a6)) (q (w 0x14fc2af858b11a2 0x7b45ef87b90ce6 0x173403188230076 0x1c43c88db11aa) (w 0x22428381f302fe 0x1f6343803880c7 0xd843398567106a 0xd6c00381f300c6))) (q (q (w 0x7cc03e893a80c7 0x18c044c8d300fb 0x17400b80590052 0x18e00b80888053) (w 0x5c044c67d11a5 0x23a2031c063002a 0x18c01c408b8436 0x7b44f5839a80c7)) (q (w 0x22c4490408d8346 0x24bc27b85f71222 0x24e4a2862f0c8e 0x2cc43e3811f01e9) (w 0x248449781bf09ca 0x2e447c88130722 0xbac033829d0ec6 0xb4402e80391632))))))) (q (q (q (q (q (q (w 0x18c28381f3000e 0x24ba04dc0d300b2 0x2862af85671662 0x248449784e51221) (w 0x2e447c84950722 0xa741cd876313d6 0x28432b80670136 0x23404982f101a6)) (q (w 0x27744b882490e22 0x8245e886f70dfa 0xb4458c82eb128a 0x19f400a81f3069a) (w 0x1c014805d0072 0x23602c80630a0e 0xe4046807b1119 0x21c26c408d80ba))) (q (q (w 0x1a1c046802c810f 0x48c004408d8072 0x2f7c05c865700ce 0x1a9c1d283531002) (w 0x173410485af0eda 0x236c04388d50bea 0x23440f9855f00be 0x18bc3228647002a)) (q (w 0x17e00382d10a0e 0x120c46780831199 0x141c2cb86570506 0x2f7c40088d710f2) (w 0x159c01d882280cf 0x2f7c03385630ab2 0x1bec467403b800e 0x2c6400382d10076)))) (q (q (q (w 0x2342fa805900c6 0x19e04e805d002e 0x124116825b14a9 0x304c216808a8093) (w 0x1a9c2608a4313aa 0xb4417580970e16 0xa0c2cb40838412 0x1ae2043c80117be)) (q (w 0x1364468849f097a 0x1bdc4b882f101a6 0x14fc0438353074a 0x183404187a70cd6) (w 0x5446780490c0e 0x236c2e9873f03e6 0x141c01482eb00ce 0x17c00382d111ae))) (q (q (w 0x17458c808d10f2 0x235400b805900c6 0x2fa2014c017011a 0xec10485af06a6) (w 0x236c46a85f50b9a 0x18d4328801503e6 0x2c6400382d10052 0x23443c805900c6)) (q (w 0x2374016805d002e 0x2e8200bc017011a 0xa6175809706a2 0x2de400b403b85c2) (w 0xbac0cb404991ba 0x20446e4059800e 0x222c023405f83e6 0xbac04b800d13c2))))) (q (q (q (q (w 0x138c24f864705a2 0x17c00b40478a52 0x19ec00b40498092 0x78426787c680bf) (w 0xd0c391881308fa 0x1e4170857500da 0x82429484ef0796 0xd444689451242)) (q (w 0x1dfc342837d065a 0x193c01685c905a2 0x1c00b805f002a 0xcb428087a100ba) (w 0x50c01787a880bf 0x44c0f080ef0a26 0x14ac059881517d6 0x2884491800d15a2))) (q (q (w 0x1e844ab89130352 0xcb428089470412 0x44c40a402f805a 0x1c8c05980c911de) (w 0x13bc5688575001a 0x248c4a382091226 0x255c016877f005e 0x17c489888f0352)) (q (w 0xbac28081970f42 0xcb400b805d000e 0xbe02481cd001b 0x14402fc077125d) (w 0x245c016877f1252 0x17400388831256 0x5a006c00d002e 0x1dfc023405180ee)))) (q (q (q (w 0x252c4468945005a 0x5c02e80071242 0x5a006c051001a 0x1a1400640478d0a) (w 0x1bc024802f002e 0x360178049002e 0x1fc400680470fdd 0x5c0068239001a)) (q (w 0x7cc3418014801b 0x5c5bb8017001a 0x65c0e6400d801a 0x9e62c8026802f) (w 0x107a017c0e11701 0x18201fc3ef007e 0x3c3c540478cfa 0x14e46158537001f))) (q (q (w 0x1460a989288093 0x83a007c013001d 0x2fcc007401383ce 0x1760f380131606) (w 0x17dc44685cb110d 0x13c427a890480c3 0x19e61788d280c7 0x1b60e684fd1225)) (q (w 0x1de48284fd122d 0x221203cc1b10e75 0xdbc4f14083813e 0x251404f888c810f) (w 0x275408c82f28117 0x1b7c36e89dd12e2 0x16c18782d115ce 0x24e5cf89d4811b)))))) (q (q (q (q (q (w 0x20e49a80831211 0x286a04dc95d0399 0xae00681cd0056 0xbac39c818f16e1) (w 0xfa050c5d9000e 0x193a001c00307ba 0x2dc42e1803f8496 0x176400382eb0006)) (q (w 0x2df403381cc814b 0x2842ec8297171a 0x73401580888157 0x135c2b5810a8057) (w 0x7cc00a802b138a 0x2dbc00280090156 0x2dcc23480a1014a 0x45c00382eb18ee))) (q (q (w 0xe2ec8003001a 0x1633e867b11a5 0x540f98b7d00cd 0xae0e68009800a) (w 0x275414480310d31 0x1afc3538acf024e 0xd441a3874d0e16 0x139c3c684c90d42)) (q (w 0x191c07080c7093e 0x249c49b89351232 0x7a033c30f05a2 0xedc490401f8d12) (w 0x2261c9809b03e6 0x22404dc06f119d 0xfdc18784eb003e 0xf7c1f581cd00ce)))) (q (q (q (w 0x226003800d005a 0x296344806f11a1 0xfac0e680670112 0x1c016800307be) (w 0x90a001c3f7001a 0xfc0c340ab8b9a 0xc2ec802b0bba 0x5e00382eb002e)) (q (w 0x5c39c80590399 0x1ce4076802a802f 0x17741258186807f 0xfc39c80030056) (w 0xae00480168007 0x65c49380890141 0xc00382eb0056 0xc1fb806e8007))) (q (q (w 0xe00b8009002e 0xd6c1b18afd0029 0x219c1c48835000e 0x7cc490892f018e) (w 0xd34343867d002a 0xb4005800d000e 0x25c425f84c4802f 0xb443c685fd0dee)) (q (w 0x2982015c4e7061e 0x2a7c3a087370e16 0x38401586610966 0x31c24f84e70c8e) (w 0xb4400b88cf11a2 0x17640068007061e 0x5e01680030016 0x20f412582c1052d))))) (q (q (q (q (w 0x2dbc0cb85c30a0a 0x5c1f58853004e 0xc2ec800705d6 0xd404e800a802f) (w 0x9e001801707ee 0x18640f480490e4d 0x1c9a01fc3f7006a 0x3943e0851f03e2)) (q (w 0x8242e688a700e2 0x92456e80270c32 0x23c353879b0dfa 0x1c016830f05a2) (w 0xc00585f5001a 0x1661fb8017006a 0x226440878d1105 0x16448d878d1251))) (q (q (w 0xb400683530112 0x2dc41ef81fd0016 0x1ce400382eb031e 0x2e2ec8003002e) (w 0x139c3238ad913a9 0x202c3fd880f093e 0xfc048800b1012 0xfa40138843005e)) (q (w 0x7f40c78b7107be 0xbac00180170e72 0x1c016830f05a2 0xf92001c5d9001a) (w 0x24dc4f184b30886 0x7c24f84cb0a22 0x31c18782d10336 0x27c437b896d12e2)))) (q (q (q (w 0x249a005caa10dfe 0x1c0058017814a 0x13f428184e1001a 0x8241fb800300da) (w 0x17e415b400b805a 0x1c5c11a85b10b5e 0x25c4124885f05e6 0x1bdc37e804d00a6)) (q (w 0xbac04b89d50126 0x9e104830f05a2 0x233a01fc52d14b9 0x17ec2fa82cb006a) (w 0x1c5c01f83d50b66 0xbcc316885f0052 0x9243cd8aa90996 0x1bdc37e86a712e2))) (q (w 0xc3c16882eb012e 0x247428189190412 0x129c01380c30c6e 0x1dc32380e10c76) (w 0xc270806d0016 0x34016800707ee 0x7f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805979735667294212),(1,1769673),(2,123158188253309),(3,54),(4,15033958525),(5,110507697283113),(6,24),(7,131956026753228),(8,8302007728900270465183),(9,8302025743848334139537),(10,2080894),(11,1008923972664475720),(13,8560158546096129646756),(15,2535541387423658314594162489860121),(16,1085486270338367640),(17,7379562412981453586485),(18,70124486732195721007906981),(19,93546884490074140010898912315486496371588266568351762),(20,2535563662182935433296210846433284),(21,70120907653956274961686553),(22,52),(23,963857185367072791),(25,3813571723627911055162893831809222817416945673),(26,12952928328),(28,1015904),(29,3434484919370583328305596544171548624851976196),(30,17614218270899345079135987768102297625),(31,1391722792554749993),(32,18777455028960228797934686447559974929),(33,64684910731606572732424233),(34,312047864918744832329062090414086509764895651307888646),(35,131954281275517),(36,1080987620459790493),(40,963817604156563481),(46,72543851202621599487598737),(47,963839047251009622),(48,1080973873006846025),(49,109957673066521),(50,123709488111785),(51,554661819743318148293868298265),(52,17046675521),(53,84628017435285879810891796),(54,14563639368),(55,106111261483080),(56,63145550647121569770728624058783793181),(57,92915242819609),(58,4772530995569819090252438557388883972264763412),(59,119302783664200),(60,314466089676622037763198541849),(61,16174260289),(62,140202765713473),(63,1207024624592855044),(64,17046675553),(65,554657590089369495677182582809),(66,231987171370602911047978969759679984707756057690259460),(67,17282012686477014263365474452278378516),(69,594261997873859864992116285465),(70,2393574419183758345369718553321497),(71,93091900048575593386844185),(72,10469187605),(73,16783288437494988754339424820468547592),(74,1866197110795156478848429577150484),(75,1491011),(76,1764750391690421847569785285713940),(77,563003285372993600),(79,30528513220555479965835289),(83,60452046747717564251734041),(84,124824616366432827151122451),(85,732894659137843763025467965448),(91,495226796428201961972371275801),(96,139654083870817),(98,60452489798355699070386201),(104,1941645),(107,3407694903900994281742657531355155),(120,37388878312333037382358220474715381780),(151,421967749017621098016838501415330152333316),(163,18777455028960228797934669954281537553),(165,8302007728900068868255),(166,10404391531424638009371),(185,11437553318590417379350),(186,72844901903745262279712925),(192,693275137234939515924220420116),(207,105561640116308),(208,7464520996141614874482873951715368),(217,9408852908468805558429),(219,1015895),(230,1753212),(231,725166955476254736),(245,140202229817551),(249,2089201),(255,51513832296723886444722105387122368532),(258,70124818809616195195641992),(261,72846340790330253355794589),(270,1324083581899038726),(280,732891031327367257607949852680),(281,2535519094830290084594336279961608),(283,8458074323888559693647280920403988),(288,29319587378422851043532808),(292,3481957),(308,14499438108649850052614),(311,1044941228771451043),(321,8302030241949530955840),(323,1648379043718479921),(325,93701159859478093910958102),(348,68009198643313239322280095),(350,4056697347989499991146586102374425),(351,102762421346446116274118676),(362,1032474637598514405937420509204),(412,1270082716897075218),(446,1966243),(448,3969998171224803875597914686913573309043097604),(450,1080973870121197640),(456,594275902144220517150342160434),(476,8302007728900203356305),(477,1878101108091347026),(484,245448422574926069058715598029328151317532899547348996),(491,465525886028393280825310219089605591900164),(515,84627943648308485461057558),(519,6288274921540495596718574687928326),(544,968380031213469726),(549,12885827668),(557,2089123),(559,869283245211238428),(594,8301899612812734611484),(600,8117288054694178029629),(623,119860593524820),(648,12544213862120780636180),(678,257522055762161382530610438152),(739,8052963399303364421297108674592772),(759,1032472521277227706945060118553),(763,131954817966121),(766,11363577188362450542617),(800,15790962431127678763058),(814,131949784760417),(839,11363464595622852763668),(840,1769950938648330244),(844,32038674249289998237229062),(849,17281748995341499385625023305551626248),(851,3547445),(853,900825487114215496),(860,309511609325692409056575504413),(862,3514649),(863,3547417),(866,3318043),(868,3514653),(871,2843651300177498150452337531813829129957474354),(885,15385134061506068627506),(886,1783483730447679532),(888,1819512527466643500),(890,68009198625294443101831325),(893,309521886043722871594081992733),(901,3547447),(902,17114603727),(918,15938536383717355175986),(924,14497095849),(925,314463369482712331315556114457),(975,15385071003414905503780),(982,864777999537676313),(1036,119860593524836),(1043,703187724824897537175839735820),(1057,140202833617055),(1059,3505205672211856277508),(1071,1751936540138848260),(1072,58337607600932823512637597),(1078,14647012062339038109700),(1080,1906764406487333341657515841339414),(1100,140202162528415),(1107,732894659248524227467590967313),(1138,15973294177),(1139,19948973304261589440970756),(1145,1866199586675050582155596822396948),(1147,1866199586675050582155596822380552),(1148,1013430327178879126),(1199,15570616391),(1203,123709555400911),(1206,3383639),(1208,3383607),(1224,693272114071808711919443034120),(1245,3416405),(1252,123709487833238),(1262,3416373),(1270,4427119891651573693960647503465179189317148693),(1272,3514709),(1284,900812290423848985),(1298,981897982156210240),(1313,93696104730989123407880230),(1314,103367511432038389324652566),(1318,3514711),(1320,11437553313092724842521),(1329,900825484295184448),(1331,127557711757475),(1332,2531609),(1336,314463369556566863255616004127),(1342,869298643609600157),(1354,93696436884977388666396697),(1357,93090424349583742737989661),(1360,11363577185613537116185),(1361,109956867596293),(1363,131948442361897),(1364,11437373172956055117849),(1366,3481969),(1367,102762421305909871135760404),(1372,693275741144415467583859531798),(1380,756683907134595081),(1383,93696104730988573517619222),(1384,109959484973125),(1390,3481897),(1391,16783288479585856895087536728673820694),(1393,869283249304879120),(1405,8302007728900270194847),(1409,8302021240249377882269),(1414,314463369556634417250026536991),(1415,139654083878996),(1425,1148550411701584048),(1435,841825826218405936610255470601),(1454,17114734814),(1459,7121289990348714778769),(1470,16107700321),(1480,8302034753246813757597),(1483,77076142290422958132576416),(1491,981897982156013608),(1494,77077322904561673680732317),(1505,103366404595866019775832071),(1506,8560298174178930393240),(1512,93091014622876103441031209),(1528,583944149899419076058556067327289436848148),(1531,72844901903749110704627869),(1545,93091900048575593386975273),(1574,693273021061361875310730182673),(1582,693273020766173422891324063764),(1594,8302034753247350628509),(1599,900799095948648457),(1604,140196121837633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1562890 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c142fa85cd0f3d 0xa446782f3006a 0x30c01f82e1069a 0xb4431d84a7004e) (w 0x82403684e1061e 0x384323891d005a 0xfdc001800b00ee 0x2aa013c007001a)) (q (w 0x2d4061892107ae 0x293400a82e516ba 0x14fc2a289dd15ba 0x21c438287070e12) (w 0x138418782d105e6 0x140c48c802d0412 0x2c03b80e10c8e 0x1c00683f70006))) (q (q (w 0x211c263403f804e 0x2f4437b896d0992 0x13610d86470052 0x14e06180530125) (w 0x13406b81c90135 0x384013803f00a6 0x2c03b8919123a 0x1c18782d1045e)) (q (w 0x1b428184e1001a 0x2e01683f70006 0x13842ec895f0991 0x38432382170006) (w 0x1a62013c007001a 0xb94347820d068e 0x103c14486d704d2 0x1d3438586a71552)))) (q (q (q (w 0xb441758097004e 0xfdc001806d061e 0x384323800b005a 0x220201fc007001a) (w 0x19c00f804d80e6 0x140c270800d061e 0xfdc001806d09fa 0x166003800b005a)) (q (w 0x9c01f83bb0e89 0xbac3238059006e 0x140c00b4027800e 0xfdc001806d09fa) (w 0x49c2988032802f 0x31c25985110776 0x384323830f05d6 0x13448c40339376))) (q (q (w 0x1af45268033006f 0xbcc43887050e12 0x191c0708059004e 0xb418782d1002e) (w 0x140c270800d000e 0x2c1fb800300da 0x5c24f8036804f 0x140c006800b004e)) (q (w 0x5e48d800b8006 0xc3c00b801f1269 0x140c270800d000e 0xb41fb800300da) (w 0xc27e89290016 0xec17940038016 0x2e168870b0d4e 0x1fc02b80351199))))) (q (q (q (q (w 0xce433186850d12 0x442f86c30d5e 0x36406a80dd0032 0x4ac092882702d6) (w 0x1a9c35e86c90f36 0x23c1a9852f0dfe 0xc3c16882eb012e 0xb405f8003000e)) (q (w 0x251a000c00d037a 0xc48989f1057e 0x176c1958204802f 0x16c02b888f0f92) (w 0xc489800d0096 0x6456882408033 0x2a6c55088dd0402 0x248c29580170dfe))) (q (q (w 0xc3c16880630002 0x3405f8003000e 0xee426f4001805a 0x1f0427c88f90296) (w 0x233c48c89171056 0x20c4e480c4802f 0x290c10e822f0086 0x5b40a78257066e)) (q (w 0x1ac436086d700fe 0x1bec551886d0d22 0x12e431886370942 0x6ec00b85330d72) (w 0x36406a80dd0346 0x8cc093812b01a6 0xc08b82eb012e 0x1bdc4b88353017e)))) (q (q (q (w 0x1bfc4f886c90d7a 0xb440008039011e 0x34003802d061e 0x1544738a42802f) (w 0x53c03f8257066e 0x5ac0b786b10d82 0x36406e811b10da 0xd4c05f82eb012e)) (q (w 0x1bfc36486f712e2 0x9e18782d1011e 0x16c48585f50069 0x298c018828911ce) (w 0x9c62e82f3159e 0x1284251801d0df6 0x1ae425c86310c6e 0xc17580970a66))) (q (q (w 0x1af437b8971017e 0xb4404786ff13e2 0x34003802d061e 0x3644e4882a803b) (w 0x233c62e802781a6 0x241402d888100ca 0x5c00e8919122e 0x1bfc35e80bf0006)) (q (w 0xb440008039011e 0x34003802d061e 0x5cc6448014802f 0x16c5048065119e) (w 0xb448c8917120a 0x47401c8003000e 0xe1437d401d801a 0x542af81f30516)))))) (q (q (q (q (q (w 0xc03288cd02e6 0xb4404786f712e2 0x34003802d061e 0x1a1c01089108063) (w 0xc00681170726 0x17dc10480708043 0xce01a86191216 0xc443f8021119a)) (q (w 0x14cc27989071212 0x25c4001811d003a 0x1e6c37e82490dee 0x401c808f0d4e) (w 0x1c016830f05a2 0x7600b84e1001a 0xc4466803310fd 0x1bf412480031322))) (q (q (w 0x1a9c3cd86ff0d7a 0xb418782d1011e 0x86299800d000e 0x34c06c89c91051) (w 0x13cc48389090042 0x1c00080390006 0x8600e8017001a 0x9e00380270019)) (q (w 0x824490851f00e1 0x12642cb891b154e 0x1ce400885611102 0x6e4467882b0f82) (w 0x4840d181bb034a 0x246448b8905004e 0x5c270801d0042 0x1a9c12486bd0f36)))) (q (q (q (w 0xe404786fd0dfe 0x1c18782d10002 0xb400680bf0006 0x27c472888e8003) (w 0xc4898947061e 0x46003800d005a 0x54008860b16f9 0x62008c8dd0d06)) (q (w 0x6c404386a30402 0x110423d85cb01b2 0xb4433281f312ae 0xc48980c709ea) (w 0x34003802d061e 0x660e88174802f 0x5403c88370182 0x223c008832b002e))) (q (q (w 0xc3c4a38ad1013e 0x244c27a886f000e 0xb400689230006 0x15ec0044011902a) (w 0x24a004c0010022 0x2d4014401780b6 0x3640d8801715be 0x2f4200ec30f05a2)) (q (w 0x7635b801d13ba 0x88c15880250035 0x314415401b84b6 0x9604080108043) (w 0x9400881f30cb9 0x2b8c0e787f4804f 0x49409580d900ae 0x2e5a018c3930346))))) (q (q (q (q (w 0x181c0d040338656 0xec433a8061053e 0xc1bf857103e6 0x23ca01bc45b0066) (w 0xdc05b80d90362 0x1a3c1a180310066 0x1cf435f86a7155a 0x14a41e582bf0e82)) (q (w 0x1c016830f018e 0x3400180630022 0xde013802508b6 0xdc0f986851241) (w 0x4403780250022 0x14c00e8ab8806f 0xc3c16880d90362 0x7444c8020803b))) (q (q (w 0x8bc037809f123a 0xc3c0128027006e 0x18c0088007005a 0x4004800d0006) (w 0xee4024805c8013 0xb5436f88a70f7e 0x17dc1c2890b0412 0x13e439c861910fe)) (q (w 0xc3c4848807006a 0xc0068007005a 0x119440c40118072 0x15840a58afb09ba) (w 0x7606980d91062 0x20c42af8a510029 0x206429c814b18ea 0x101c35a897112ce)))) (q (q (q (w 0x1c187809f003a 0x13e4581800d005a 0x184351401d83d2 0x11d424780d9035a) (w 0x167405b8ac90f66 0xc3c29c814b0026 0x8644383cb09e6 0x740108967174d)) (q (w 0xc00381e91606 0x7627c800d005a 0x20c00e80a70ff5 0x440018007061e) (w 0x76016800d018e 0x17ba010c2c316cd 0x49c47b86b70cc2 0x843e28057035a))) (q (q (w 0xf2c430882f01b2 0x6c406893514fa 0x176c032832b04de 0xe4003830f003a) (w 0xb4063801109e6 0x7648c8011801a 0x16742af848f161d 0x259c26f853918ea)) (q (w 0x202427c81e91606 0x4601c8011003a 0x2004343807b1025 0x68c39d84a4803b) (w 0x4c3d640218b2e 0x155c4118a250e76 0x13cc01082830ac2 0x19f446688cf0506))))))) (q (q (q (q (q (q (w 0xb4006800712ce 0xe400e84f90006 0x172c02040138022 0x208c3dc84f30796) (w 0x233446a88cf11b6 0x31c35b8c4c8043 0x24843e384f30bde 0xd343438911128a)) (q (w 0x1240d9805d0042 0x4c00a81eb03e6 0x34003802d061e 0x4400e84f90006) (w 0x1400a40138072 0x4c469807d0072 0x2600080090022 0x24bc01785cb028d))) (q (q (w 0xb0c16288610f86 0xcac00d86f514fa 0x1441e588830bb6 0x2164003830f1252) (w 0xb406380011016 0x241c006891709e6 0x1a2000c0030012 0x176c16384991646)) (q (w 0x1443438883125e 0x1bfc35e8c4d0f86 0x245c06384f30bfa 0x241c0068007061e) (w 0x4468834d0006 0x60048931005a 0x249c498868500bd 0x2412000c0090002)))) (q (q (q (w 0x1a3a004c87f057a 0x46187812514d2 0x129c05481830299 0x264103812f0b8e) (w 0x1bb437889ed0d8a 0x25b427682eb012e 0x25c417982191552 0xc3c16880e10c8e)) (q (w 0x6c53e82b88027 0x241200dc5db0656 0x1ce419584e10d9e 0xc016830f05a2) (w 0x24003800d0002 0xb41878909119a 0x4001800d000e 0x19e400a86870d0a))) (q (q (w 0x19e438680148013 0x246c00b8880803b 0x25435c87fa802f 0x1240488017093e) (w 0xc3c168851f003a 0xb430c800701c2 0x34000800909da 0x27c4a0803c803b)) (q (w 0x6045224021861e 0x1adc3a280751552 0x9611b8bf10e0a 0x5c01088871112) (w 0xc3c16882eb012e 0x5e27680e10c8e 0x3c33184510961 0xf841e4850d0a1e))))) (q (q (q (q (w 0x2e4426484750e1a 0x16bc29f86350c76 0x1d343b6879b0702 0x16c104800b0e56) (w 0x220448e81e90bea 0x2d406180911236 0x8c00b80b3018e 0x45c175809700c2)) (q (w 0x18640708647061e 0x13b433c86870d0a 0xc0068007003a 0x19e400a802d0002) (w 0x3c4012400b8012 0x112c46a88d7018e 0x12ec18782eb012e 0x19e434380e10c8e))) (q (q (w 0xc4019400f89da 0x8dc35c83430d6e 0xc3c168849f0056 0x2eb404885db09da) (w 0x18641be80150656 0x40058679001e 0xb400680070006 0x4200bc0090b96)) (q (w 0x20244158353034a 0x1ae440740118122 0x210c008849f002e 0x2c007832b175a) (w 0xc016830f05a2 0x18641be800701c2 0x242768679002a 0x2f12005c00d0002)))) (q (q (q (w 0x3408b85db0656 0x3e00084bb0006 0x3c442803d1231 0x24005893711a6) (w 0xb418786850d0e 0x734000800d000e 0x2004c0010976 0x4633d800b836e)) (q (w 0x27c40938b370991 0x1bac32086bf0e8a 0x2474063849f0e5a 0x191c18782d10bd6) (w 0x13b4016800701c2 0x28a00bc00d0002 0xb1c24c862b01a2 0xc006888118fe))) (q (q (w 0xd4434c401d8096 0xbcc2fe836706d2 0x2fc438486ff1552 0x49402781a3003a) (w 0xbac04b806b024e 0x384323830f05a2 0x4276802d000e 0x2c3288017001a)) (q (w 0x31c02d801c8043 0xb4006809103a6 0x8e1958bf6803b 0xa7c4b880850761) (w 0x173c5e8854d0dee 0xbac04b891b0416 0x94014808c804b 0x6401188811236)))))) (q (q (q (q (q (w 0x74094867d119e 0x2d4061809103a6 0xb41878021018e 0x13b400380e10c8e) (w 0x543288017001a 0x12ec0018a670016 0x304c00940198002 0x4e18782d1011e)) (q (w 0x202446780231101 0x2f0c2a78044803b 0x31c24f8aaf148a 0x2a541b38013003a) (w 0x25c44b6808f1552 0x1adc35a89dd1376 0xb418782d10032 0x13b400380e10c8e))) (q (q (w 0x543288017001a 0x12ec0018a670016 0x2a5446940138002 0x2fc44428709001e) (w 0xbac04b80c7007a 0x40708647061e 0x5c0168007001a 0x4c48c800b0ca2)) (q (w 0x2482009c0150022 0x1c016830f007a 0x194400b8001001a 0xe4200cc0090016) (w 0xb418782d10036 0x299c004800d000e 0x11c00084bb0006 0x4c49d8019111a)))) (q (q (q (w 0x54008800b0012 0x46006800109da 0x176c009c08b1241 0xb418780110ba6) (w 0x460048007001a 0x4400cc0350d55 0x5400580090006 0x24142738b0c8023)) (q (w 0x2a54411401b9052 0x31c5f88b0d0e12 0xc3c16882eb012e 0x67c27680e10c8e) (w 0x19ac30385be803b 0x29c438583df0f4e 0x20ac528836b0aa6 0x6c32884ed0c8e))) (q (q (w 0x44168830f0006 0xb4000800b002a 0x7fa010c007001a 0x1bfc40e845f0656) (w 0x2fc458686b90e12 0x84063849f007a 0x6c2768017003a 0xb4417580970af6)) (q (w 0x3843238003061e 0xb4003800d0002 0x4400580150ca2 0xa1c1188934802f) (w 0x1ac33582690ee2 0x2b7435e87a700b6 0x1c2c1f183e1110a 0x29c400787070e12))))) (q (q (q (w 0x14528836b0aa6 0x25c276867b105e 0x34016830f05d6 0x2400380010c8e) (w 0x4400580150ca2 0x240018019002e 0x2442002c0150016 0x142e985db0026)) (q (w 0x34001802d061e 0x2482002c009000e 0xb4187801f0012 0x3400584ed000e) (w 0x3e00281f30002 0x2eb2008c1f30009 0x17f41a688db0656 0xf45f8888d0dfe))) (q (q (w 0x24ec4908391018e 0x13b400780111296 0xc3c16882eb012e 0x407086470976) (w 0x2c0048007001a 0x6002845b005a 0x1400081f31221 0x30012)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h115 h122 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562890 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z883,Z1828,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z284,(R Z4023 u106 106),Z284,Z284⟩,Z1128,Z2031,(R u64 Z3273 64)⟩,⟨⟨Z554,Z4101,Z554,Z554⟩,(R (R Z1389 u89 89) u123 123),(R u124 Z2259 124),Z3570⟩,⟨Z734,Z1591,Z2457,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3965,(R u65 Z62 65),(R u65 Z62 65)⟩,Z967,Z1869,(R u64 Z2879 64)⟩,⟨⟨Z404,(R Z4041 u90 90),Z404,Z404⟩,Z1187,(R u57 Z2070 57),Z3331⟩,⟨⟨Z586,(R Z4120 u106 106),Z586,Z586⟩,Z1426,Z2330,Z3652⟩,⟨Z775,Z1637,Z2542,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3984 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1012,(R u37 Z1908 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,Z1224,Z2188,Z3445⟩,⟨⟨Z616,(R Z4142 u114 114),Z616,Z616⟩,(R (R Z1496 u89 89) u125 125),Z2383,Z3715⟩,⟨Z792,(R u101 (R u65 Z1692 65) 101),(R (R u115 (R Z2642 u113 113) 115) u123 123),(R Z3907 u106 106)⟩⟩,⟨⟨⟨Z174,(R Z4002 u114 114),Z174,Z174⟩,(R u85 Z1066 85),(R u37 Z1962 37),(R u64 Z3174 64)⟩,⟨⟨Z522,Z4079,Z522,Z522⟩,(R Z1310 u58 58),Z2223,Z3510⟩,⟨(R Z668 u69 69),Z1559,Z2415,Z3774⟩,⟨Z815,Z1770,(R u124 Z2691 124),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3950 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,Z898,Z1840,(R Z2829 u51 51)⟩,⟨⟨Z300,Z4028,Z300,Z300⟩,(R u21 Z1140 21),Z2046,(R u64 Z3280 64)⟩,⟨⟨Z558,Z4105,Z558,Z558⟩,Z1394,(R u124 Z2269 124),Z3578⟩,⟨Z747,Z1597,Z2468,Z3841⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3969,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u115 Z980 115),(R u101 Z1890 101),(R Z2910 u128 128)⟩,⟨⟨Z429,(R Z4046 u90 90),Z429,Z429⟩,Z1199,Z2128,Z3341⟩,⟨⟨Z590,(R Z4125 u114 114),Z590,Z590⟩,Z1437,Z2341,Z3658⟩,⟨Z780,Z1649,Z2551,Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3988,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1020,(R u37 Z1915 37),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨Z478,Z4065,Z478,Z478⟩,Z1228,Z2194,Z3456⟩,⟨⟨Z621,(R Z4147 u114 114),Z621,Z621⟩,Z1511,Z2392,Z3721⟩,⟨Z796,Z1724,Z2647,(R Z3916 u126 126)⟩⟩,⟨⟨⟨Z178,Z4009,Z178,Z178⟩,Z1076,(R u101 Z1987 101),(R u64 Z3221 64)⟩,⟨⟨Z532,Z4083,Z532,Z532⟩,(R Z1314 u58 58),Z2228,Z3517⟩,⟨Z678,Z1571,Z2420,Z3780⟩,⟨Z819,(R u115 Z1797 115),(R u37 (R u21 Z2716 21) 37),(R Z3932 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,Z1844,Z2840⟩,⟨⟨Z331,Z4033,Z331,Z331⟩,(R u85 Z1159 85),Z2052,Z3319⟩,⟨⟨Z562,Z4110,Z562,Z562⟩,Z1399,(R u37 Z2287 37),Z3615⟩,⟨Z757,Z1605,Z2479,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3973 u114 114),(R u1 Z91 1),(R u1 Z91 1)⟩,Z990,(R u101 Z1895 101),(R u57 Z2921 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4051,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1213,Z2139,Z3375⟩,⟨⟨Z599,(R Z4131 u126 126),Z599,Z599⟩,(R Z1441 u90 90),Z2346,Z3666⟩,⟨Z784,(R Z1656 u128 128),(R Z2565 u58 58),Z3899⟩⟩,⟨⟨⟨Z151,Z3994,Z151,Z151⟩,Z1039,(R u101 Z1935 101),(R u57 Z3106 57)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4069,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,(R u57 Z1239 57),Z2203,Z3470⟩,⟨⟨Z645,(R Z4159 u126 126),Z645,Z645⟩,Z1518,Z2400,Z3749⟩,⟨Z806,Z1729,Z2666,Z3920⟩⟩,⟨⟨⟨Z182,Z4015,Z182,Z182⟩,(R u85 Z1103 85),(R u101 Z1998 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z543,(R Z4087 u114 114),Z543,Z543⟩,Z1364,Z2236,Z3524⟩,⟨Z700,Z1582,Z2427,Z3820⟩,⟨Z823,(R u115 Z1808 115),(R u101 (R u85 Z2742 85) 101),(R Z3938 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3961,(R u1 Z36 1),(R u1 Z36 1)⟩,Z941,Z1863,Z2859⟩,⟨⟨Z386,(R Z4037 u90 90),Z386,Z386⟩,(R u85 Z1169 85),Z2057,Z3325⟩,⟨⟨Z566,(R Z4115 u106 106),Z566,Z566⟩,Z1406,(R u101 Z2311 101),Z3635⟩,⟨Z771,(R u64 Z1622 64),(R Z2485 u128 128),Z3878⟩⟩,⟨⟨⟨Z113,Z3980,Z113,Z113⟩,Z1006,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨Z466,Z4055,Z466,Z466⟩,Z1219,(R Z2143 u58 58),Z3434⟩,⟨⟨Z608,Z4136,Z608,Z608⟩,(R u21 Z1467 21),Z2370,Z3708⟩,⟨Z788,(R u37 (R u1 Z1666 1) 37),(R u115 Z2627 115),Z3903⟩⟩,⟨⟨⟨Z160,Z3998,Z160,Z160⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R u64 Z3161 64)⟩,⟨⟨Z518,Z4074,Z518,Z518⟩,(R u57 Z1251 57),(R (R Z2219 u105 105) u123 123),Z3501⟩,⟨⟨Z657,Z4164,Z657,Z657⟩,(R (R Z1551 u90 90) u126 126),Z2411,Z3759⟩,⟨Z811,Z1751,(R u124 (R u115 Z2681 115) 124),Z3924⟩⟩,⟨⟨⟨Z187,Z4019,Z187,Z187⟩,(R u85 Z1107 85),Z2017,(R u64 Z3266 64)⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,Z1372,(R u124 Z2255 124),Z3564⟩,⟨Z720,Z1586,Z2434,Z3828⟩,⟨(R u21 (R u1 Z847 1) 21),Z1820,Z2770,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,Z1830,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z287,Z4024,Z287,Z287⟩,(R u21 Z1130 21),Z2042,(R u64 Z3274 64)⟩,⟨⟨Z555,Z4102,Z555,Z555⟩,(R (R Z1390 u89 89) u123 123),(R u124 Z2266 124),Z3572⟩,⟨Z740,Z1592,Z2463,Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u115 Z969 115),Z1870,Z2882⟩,⟨⟨Z405,(R (R Z4042 u90 90) u114 114),Z405,Z405⟩,Z1189,(R u57 Z2074 57),Z3335⟩,⟨⟨Z587,(R (R Z4122 u106 106) u126 126),Z587,Z587⟩,(R u124 Z1427 124),Z2335,Z3653⟩,⟨Z777,Z1638,Z2545,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3985,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1013,(R u37 Z1910 37),(R u57 Z3011 57)⟩,⟨⟨Z473,Z4061,Z473,Z473⟩,Z1225,Z2191,Z3446⟩,⟨⟨Z617,(R Z4143 u114 114),Z617,Z617⟩,Z1500,Z2387,Z3716⟩,⟨Z793,(R u101 (R u65 Z1698 65) 101),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3908⟩⟩,⟨⟨⟨Z175,Z4006,Z175,Z175⟩,(R u85 Z1068 85),(R u37 Z1969 37),(R Z3183 u58 58)⟩,⟨⟨Z524,Z4080,Z524,Z524⟩,(R Z1311 u58 58),Z2224,Z3512⟩,⟨(R Z669 u69 69),Z1560,Z2416,Z3775⟩,⟨Z816,Z1774,Z2692,(R Z3929 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,Z1841,(R u115 Z2837 115)⟩,⟨⟨Z305,Z4029,Z305,Z305⟩,Z1154,Z2048,(R u64 Z3284 64)⟩,⟨⟨Z559,(R Z4106 u114 114),Z559,Z559⟩,Z1395,(R Z2271 u106 106),Z3579⟩,⟨Z749,Z1598,Z2470,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3970 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u115 Z982 115),(R u101 Z1891 101),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z4048 u90 90) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1200,Z2132,Z3345⟩,⟨⟨Z591,Z4127,Z591,Z591⟩,(R u124 Z1438 124),Z2342,Z3660⟩,⟨Z781,Z1653,Z2557,Z3896⟩⟩,⟨⟨⟨Z141,Z3991,Z141,Z141⟩,Z1023,(R u101 Z1932 101),(R u124 (R u122 Z3093 122) 124)⟩,⟨⟨Z479,Z4066,Z479,Z479⟩,Z1229,Z2195,Z3458⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,Z1512,Z2394,Z3722⟩,⟨Z801,Z1726,Z2659,Z3917⟩⟩,⟨⟨⟨Z179,Z4010,Z179,Z179⟩,(R u21 Z1079 21),(R u101 Z1988 101),Z3237⟩,⟨⟨Z539,Z4084,Z539,Z539⟩,Z1341,Z2230,Z3519⟩,⟨Z694,Z1572,Z2421,Z3782⟩,⟨Z820,(R u115 Z1799 115),(R u37 (R u21 Z2719 21) 37),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3957,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z933 u90 90) u114 114),Z1849,(R u115 Z2849 115)⟩,⟨⟨(R Z349 u69 69),(R Z4034 u90 90),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),Z2054,Z3321⟩,⟨⟨Z563,(R Z4112 u126 126),Z563,Z563⟩,Z1400,(R u37 Z2291 37),Z3616⟩,⟨Z761,Z1606,(R Z2482 u128 128),Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3976,(R u1 Z92 1),(R u1 Z92 1)⟩,Z992,(R u101 Z1896 101),(R u57 Z2922 57)⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,Z1215,(R Z2140 u58 58),Z3401⟩,⟨⟨Z600,Z4132,Z600,Z600⟩,Z1447,Z2348,Z3668⟩,⟨Z785,(R Z1657 u128 128),(R Z2566 u58 58),Z3900⟩⟩,⟨⟨⟨Z155,(R Z3995 u106 106),Z155,Z155⟩,Z1040,(R u101 Z1936 101),(R u57 Z3112 57)⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,(R u57 Z1242 57),Z2205,Z3488⟩,⟨⟨Z647,Z4160,Z647,Z647⟩,Z1519,Z2401,Z3752⟩,⟨Z807,Z1732,(R u124 (R u115 Z2678 115) 124),Z3921⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,(R u85 Z1104 85),(R u101 Z2000 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z544,(R Z4088 u114 114),Z544,Z544⟩,Z1365,Z2238,Z3525⟩,⟨Z701,Z1583,Z2429,Z3821⟩,⟨Z830,(R u115 Z1811 115),Z2753,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3962,(R u1 Z38 1),(R u1 Z38 1)⟩,Z944,Z1865,(R u64 Z2861 64)⟩,⟨⟨Z397,(R Z4038 u90 90),Z397,Z397⟩,(R u85 Z1170 85),Z2059,Z3326⟩,⟨⟨Z570,(R (R Z4116 u106 106) u114 114),Z570,Z570⟩,Z1408,(R u101 Z2317 101),Z3645⟩,⟨Z772,Z1627,(R Z2486 u128 128),Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3981,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1007,Z1905,(R u57 Z2926 57)⟩,⟨⟨Z469,Z4056,Z469,Z469⟩,Z1221,Z2170,Z3436⟩,⟨⟨Z612,Z4137,Z612,Z612⟩,(R u85 Z1475 85),(R (R Z2376 u106 106) u126 126),Z3710⟩,⟨Z789,(R u37 (R u1 Z1672 1) 37),(R u115 Z2630 115),Z3904⟩⟩,⟨⟨⟨Z161,Z3999,Z161,Z161⟩,(R u85 Z1060 85),Z1957,Z3167⟩,⟨⟨Z519,Z4075,Z519,Z519⟩,Z1299,(R (R Z2220 u105 105) u123 123),Z3505⟩,⟨⟨Z660,(R Z4167 u126 126),Z660,Z660⟩,Z1553,Z2412,Z3763⟩,⟨Z812,(R (R Z1762 u106 106) u114 114),(R u124 (R u115 Z2682 115) 124),Z3925⟩⟩,⟨⟨⟨Z188,Z4020,Z188,Z188⟩,(R u85 Z1109 85),Z2028,(R u64 Z3267 64)⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,Z1373,Z2256,Z3566⟩,⟨Z721,Z1587,Z2435,Z3829⟩,⟨(R u21 (R u1 Z849 1) 21),Z1821,Z2771,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,Z896,Z1837,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z288,Z4025,Z288,Z288⟩,(R u21 Z1131 21),Z2043,(R u64 Z3278 64)⟩,⟨⟨Z556,(R Z4103 u106 106),Z556,Z556⟩,(R (R Z1391 u89 89) u123 123),Z2267,Z3574⟩,⟨Z743,Z1595,Z2465,Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3967,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u115 Z971 115),(R u37 (R Z1888 u5 5) 37),(R Z2906 u128 128)⟩,⟨⟨Z406,(R Z4044 u90 90),Z406,Z406⟩,Z1193,(R u57 Z2076 57),Z3337⟩,⟨⟨Z588,(R Z4123 u106 106),Z588,Z588⟩,(R u124 Z1429 124),Z2336,Z3654⟩,⟨Z778,Z1640,Z2547,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1014,(R u37 Z1912 37),(R u57 Z3012 57)⟩,⟨⟨Z474,(R Z4063 u126 126),Z474,Z474⟩,Z1226,Z2192,Z3447⟩,⟨⟨Z618,(R Z4144 u114 114),Z618,Z618⟩,Z1501,Z2388,Z3718⟩,⟨Z794,Z1712,(R (R u115 Z2645 115) u123 123),Z3909⟩⟩,⟨⟨⟨Z176,Z4007,Z176,Z176⟩,(R u85 Z1073 85),(R u101 Z1985 101),Z3211⟩,⟨⟨Z528,(R Z4081 u106 106),Z528,Z528⟩,(R Z1312 u58 58),Z2225,Z3514⟩,⟨(R Z670 u69 69),Z1565,Z2417,Z3776⟩,⟨Z817,(R Z1788 u51 51),(R u124 Z2693 124),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3952,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,Z1842,(R u115 Z2838 115)⟩,⟨⟨Z308,Z4030,Z308,Z308⟩,(R u85 Z1156 85),Z2049,Z3317⟩,⟨⟨Z560,Z4108,Z560,Z560⟩,Z1396,Z2276,Z3610⟩,⟨Z751,Z1599,Z2472,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3971,(R u65 Z70 65),(R u65 Z70 65)⟩,Z983,(R u101 Z1892 101),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z437 65),(R Z4049 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1201,Z2135,Z3353⟩,⟨⟨Z597,Z4128,Z597,Z597⟩,(R u124 Z1439 124),Z2343,Z3663⟩,⟨Z782,(R Z1654 u128 128),(R Z2562 u58 58),Z3897⟩⟩,⟨⟨⟨Z149,Z3992,Z149,Z149⟩,Z1037,(R u101 Z1933 101),(R u124 (R u122 Z3094 122) 124)⟩,⟨⟨Z486,Z4067,Z486,Z486⟩,Z1230,Z2196,Z3463⟩,⟨⟨(R Z642 u5 5),Z4155,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1513,Z2395,Z3724⟩,⟨Z804,Z1727,Z2660,Z3918⟩⟩,⟨⟨⟨Z180,(R Z4013 u126 126),Z180,Z180⟩,(R u21 Z1081 21),(R u101 Z1995 101),Z3257⟩,⟨⟨Z541,Z4085,Z541,Z541⟩,Z1362,Z2232,Z3521⟩,⟨Z696,Z1577,Z2424,Z3783⟩,⟨Z821,Z1800,(R u37 (R u21 Z2720 21) 37),Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3959 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z934 u90 90) u114 114),Z1853,(R u115 Z2850 115)⟩,⟨⟨Z353,(R Z4035 u90 90),Z353,Z353⟩,(R u85 Z1167 85),Z2055,Z3322⟩,⟨⟨Z564,Z4113,Z564,Z564⟩,Z1402,(R u37 Z2296 37),Z3620⟩,⟨Z762,Z1609,Z2483,Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3977,(R u1 Z102 1),(R u1 Z102 1)⟩,Z999,(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨Z462,Z4053,Z462,Z462⟩,Z1216,(R Z2141 u58 58),Z3432⟩,⟨⟨Z605,(R Z4133 u114 114),Z605,Z605⟩,(R u21 Z1449 21),Z2353,Z3670⟩,⟨Z786,(R Z1658 u128 128),(R Z2567 u58 58),(R Z3901 u90 90)⟩⟩,⟨⟨⟨Z158,(R Z3996 u106 106),Z158,Z158⟩,Z1041,(R u101 Z1937 101),(R u57 Z3117 57)⟩,⟨⟨Z515,(R Z4071 u114 114),Z515,Z515⟩,(R u57 Z1245 57),Z2214,Z3491⟩,⟨⟨Z648,Z4161,Z648,Z648⟩,Z1529,Z2406,Z3756⟩,⟨Z809,Z1734,(R u115 Z2679 115),Z3922⟩⟩,⟨⟨⟨Z185,(R Z4017 u90 90),Z185,Z185⟩,(R u85 Z1105 85),Z2011,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z545,Z4092,Z545,Z545⟩,Z1366,Z2241,Z3538⟩,⟨Z718,Z1584,Z2430,Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),Z1813,Z2764,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3963,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z959 u51 51),Z1867,(R u64 Z2874 64)⟩,⟨⟨Z398,(R (R Z4039 u90 90) u106 106),Z398,Z398⟩,(R u85 Z1171 85),Z2060,Z3327⟩,⟨⟨Z574,(R Z4118 u106 106),Z574,Z574⟩,Z1411,(R (R Z2325 u105 105) u125 125),Z3649⟩,⟨Z773,Z1633,(R Z2487 u128 128),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3982,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1010,(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨⟨Z470,(R Z4057 u114 114),Z470,Z470⟩,Z1222,Z2177,Z3437⟩,⟨⟨Z613,(R Z4139 u126 126),Z613,Z613⟩,(R u85 Z1481 85),(R (R Z2380 u106 106) u126 126),Z3712⟩,⟨Z790,(R u37 (R u1 Z1677 1) 37),(R u115 Z2639 115),Z3905⟩⟩,⟨⟨⟨Z164,Z4000,Z164,Z164⟩,(R u85 Z1062 85),Z1958,Z3168⟩,⟨⟨Z520,(R Z4077 u126 126),Z520,Z520⟩,Z1300,(R Z2221 u123 123),Z3508⟩,⟨(R Z665 u69 69),Z1554,Z2413,Z3764⟩,⟨Z813,(R (R Z1763 u106 106) u114 114),(R u115 Z2683 115),Z3926⟩⟩,⟨⟨⟨Z190,Z4021,Z190,Z190⟩,(R u85 Z1111 85),Z2029,(R u64 Z3268 64)⟩,⟨⟨Z550,(R Z4099 u126 126),Z550,Z550⟩,Z1375,(R u124 Z2257 124),Z3568⟩,⟨Z723,Z1588,Z2437,Z3830⟩,⟨(R u85 (R u65 Z862 65) 85),Z1822,Z2777,(R Z3944 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3949,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,Z1839,Z2806⟩,⟨⟨Z291,(R Z4026 u114 114),Z291,Z291⟩,(R u21 Z1133 21),Z2045,(R u64 Z3279 64)⟩,⟨⟨Z557,Z4104,Z557,Z557⟩,(R Z1392 u123 123),(R u124 Z2268 124),Z3577⟩,⟨Z746,Z1596,Z2466,Z3840⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3968,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u115 Z972 115),(R u101 Z1889 101),(R Z2907 u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4045 u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1195,(R u57 Z2080 57),Z3339⟩,⟨⟨Z589,Z4124,Z589,Z589⟩,(R u124 Z1430 124),Z2340,Z3656⟩,⟨Z779,Z1643,Z2548,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3987,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1015,(R u37 Z1913 37),(R u57 Z3015 57)⟩,⟨⟨Z475,Z4064,Z475,Z475⟩,Z1227,Z2193,Z3454⟩,⟨⟨Z619,(R (R Z4146 u114 114) u126 126),Z619,Z619⟩,Z1507,Z2389,Z3719⟩,⟨Z795,Z1723,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3914⟩⟩,⟨⟨⟨Z177,Z4008,Z177,Z177⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R u64 Z3219 64)⟩,⟨⟨Z531,(R Z4082 u106 106),Z531,Z531⟩,(R Z1313 u58 58),Z2227,Z3515⟩,⟨Z671,Z1566,Z2418,Z3778⟩,⟨Z818,Z1796,(R u37 (R u21 Z2710 21) 37),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3953 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,Z906,Z1843,(R u115 Z2839 115)⟩,⟨⟨Z309,(R Z4032 u126 126),Z309,Z309⟩,(R u85 Z1157 85),Z2051,Z3318⟩,⟨⟨Z561,Z4109,Z561,Z561⟩,Z1397,(R u37 Z2278 37),Z3614⟩,⟨Z753,Z1600,Z2476,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3972,(R u1 Z90 1),(R u1 Z90 1)⟩,Z989,(R u101 Z1894 101),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,(R Z2138 u58 58),Z3372⟩,⟨⟨Z598,Z4129,Z598,Z598⟩,(R u124 Z1440 124),Z2345,Z3665⟩,⟨Z783,(R Z1655 u128 128),(R Z2563 u58 58),Z3898⟩⟩,⟨⟨⟨Z150,Z3993,Z150,Z150⟩,Z1038,(R u101 Z1934 101),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z496,(R Z4068 u106 106),Z496,Z496⟩,Z1231,Z2201,Z3467⟩,⟨⟨(R Z644 u5 5),(R Z4158 u126 126),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1516,Z2399,Z3746⟩,⟨Z805,Z1728,Z2663,Z3919⟩⟩,⟨⟨⟨Z181,(R Z4014 u126 126),Z181,Z181⟩,(R u21 Z1086 21),(R u101 Z1996 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z542,Z4086,Z542,Z542⟩,Z1363,Z2234,Z3522⟩,⟨Z697,Z1580,Z2425,Z3817⟩,⟨Z822,(R u115 Z1801 115),(R u101 (R u85 Z2736 85) 101),Z3936⟩⟩⟩,⟨⟨⟨⟨Z35,Z3960,Z35,Z35⟩,Z936,Z1862,Z2856⟩,⟨⟨Z360,(R Z4036 u90 90),Z360,Z360⟩,(R u85 Z1168 85),Z2056,Z3323⟩,⟨⟨Z565,(R Z4114 u106 106),Z565,Z565⟩,Z1405,(R u101 Z2304 101),Z3632⟩,⟨Z763,(R u64 Z1616 64),(R Z2484 u128 128),Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3979 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1000,(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨⟨Z463,(R Z4054 u106 106),Z463,Z463⟩,Z1217,(R Z2142 u58 58),Z3433⟩,⟨⟨Z606,Z4135,Z606,Z606⟩,(R u21 Z1461 21),Z2359,Z3707⟩,⟨Z787,Z1659,(R u115 Z2626 115),Z3902⟩⟩,⟨⟨⟨Z159,Z3997,Z159,Z159⟩,(R u21 Z1050 21),(R u101 Z1939 101),(R u64 Z3160 64)⟩,⟨⟨Z516,Z4073,Z516,Z516⟩,(R u57 Z1248 57),(R (R Z2217 u105 105) u123 123),Z3500⟩,⟨⟨Z651,(R Z4163 u126 126),Z651,Z651⟩,Z1540,Z2409,Z3758⟩,⟨Z810,Z1735,(R u115 Z2680 115),(R Z3923 u90 90)⟩⟩,⟨⟨⟨Z186,Z4018,Z186,Z186⟩,(R u85 Z1106 85),Z2016,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z546,Z4094,Z546,Z546⟩,Z1367,Z2254,Z3563⟩,⟨Z719,Z1585,Z2432,Z3827⟩,⟨(R u21 (R u1 Z842 1) 21),Z1818,Z2765,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3964 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z962 u51 51),Z1868,Z2875⟩,⟨⟨Z401,(R Z4040 u90 90),Z401,Z401⟩,Z1182,(R u57 Z2067 57),Z3328⟩,⟨⟨Z579,(R Z4119 u106 106),Z579,Z579⟩,Z1425,Z2329,Z3651⟩,⟨Z774,Z1634,(R Z2511 u51 51),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3983 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1011,(R u37 Z1907 37),(R u57 Z2928 57)⟩,⟨⟨Z471,Z4059,Z471,Z471⟩,Z1223,Z2187,Z3439⟩,⟨⟨Z614,Z4140,Z614,Z614⟩,(R u85 Z1487 85),Z2382,Z3713⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3906⟩⟩,⟨⟨⟨Z172,(R Z4001 u114 114),Z172,Z172⟩,(R u85 Z1064 85),(R u37 Z1960 37),(R u64 Z3173 64)⟩,⟨⟨Z521,Z4078,Z521,Z521⟩,Z1302,(R (R Z2222 u105 105) u123 123),Z3509⟩,⟨(R Z666 u69 69),Z1558,Z2414,Z3769⟩,⟨Z814,Z1765,(R u124 Z2690 124),Z3927⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4022,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1112 85),Z2030,(R u64 Z3272 64)⟩,⟨⟨Z551,(R Z4100 u126 126),Z551,Z551⟩,Z1384,Z2258,Z3569⟩,⟨Z724,Z1589,(R u64 Z2443 64),Z3832⟩,⟨(R u85 (R u65 Z868 65) 85),Z1824,Z2795,Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
