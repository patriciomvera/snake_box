import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2751149 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 100065759117336) (lf 548869) (lf 548869)) (lf 6778363941) (lf 128107132035271) (lf 140203773255855)) (node (node (lf 112710479126669) (lf 819235) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 132506252353741) (lf 139105067180221)) (node (node (lf 100615582834835) (lf 1597547) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552530070) (lf 68725987057749) (lf 3490079)) (node (lf 103914654638229) (lf 34638307647519) (lf 108203214782563847118798918) (lf 3408225))) (node (node (node (lf 1409359877) (lf 10940022812) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 1695939) (lf 1085498367650955440)) (node (node (lf 6493974569610265067656) (lf 13087703092) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4362477585) (lf 51133264076869) (lf 140203706269886)) (node (node (lf 1253401) (lf 15033172052) (lf 1253401) (lf 1253401)) (lf 12416639157) (lf 1008927827197264028) (lf 3244337)) (node (lf 105014166282391) (lf 4362592305) (lf 1908841) (lf 3506535))) (node (node (node (lf 2617434119) (lf 10603487262) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 15906611405) (lf 2056371)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 122060287918230) (lf 3227907)) (node (node (lf 101715631349897) (lf 876644) (lf 101715631349897) (lf 101715631349897)) (lf 35738222026805) (lf 17114587355) (lf 3350935)) (node (lf 53330676293663) (lf 55530236715013) (lf 876643) (lf 3391869))) (node (node (node (lf 40133852209157) (lf 12080021539) (lf 40133852209157) (lf 40133852209157)) (lf 7315365933) (lf 8781650092566125265038) (lf 15571026104)) (node (node (lf 99516339626131) (lf 1925184) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 15101272217) (lf 3211535)) (node (node (lf 120409073885339) (lf 138554572243056) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971885) (lf 123710025179297) (lf 3457353)) (node (lf 88521223381137) (lf 15503843527) (lf 139104127393965) (lf 9664225296)))) (node (node (node (node (lf 1106053) (lf 109961363914776) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 8560262138234951729288) (lf 1974385)) (node (node (lf 774704907479523460) (lf 1925155) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040468655) (lf 123709085524113) (lf 139104999932092)) (node (node (lf 10671562903) (lf 16913031292) (lf 10671562903) (lf 10671562903)) (lf 1515577) (lf 51132995575837) (lf 3424553)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 108203214782563847118569510) (lf 3514795))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (lf 127005875298439) (lf 1679437) (lf 958515)) (node (node (lf 7674638256168252850312) (lf 12080414772) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 102762974708232082422267924) (lf 8523849793)) (node (node (lf 48929945329673) (lf 1925204) (lf 48929945329673) (lf 48929945329673)) (lf 1531963) (lf 69825498701903) (lf 3473717)) (node (lf 122608365592731) (lf 581699) (lf 7584161895) (lf 3309933))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 1695823) (lf 8389566565)) (node (node (lf 46732801122323) (lf 15772074038) (lf 46732801122323) (lf 46732801122323)) (lf 6863008549520194945170) (lf 1777753) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 17046683748) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738221977629) (lf 14966972575) (lf 3506497)) (node (lf 35736342732817) (lf 97926681079912863791333380) (lf 1925347) (lf 3359103))) (node (node (node (lf 4899086345) (lf 524323) (lf 4899086345) (lf 4899086345)) (lf 15906250925) (lf 53331750395977) (lf 8389615707)) (node (node (lf 99516339626117) (lf 13422362691) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 14967087323) (lf 3490067)) (node (lf 981886983952629915) (lf 1135011022429913244) (lf 1013431976714764448) (lf 3244363)) (node (lf 725166411895472272) (lf 8486430125394151096454) (lf 62129856897071) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 94569074278532) (lf 745549) (lf 7584194641)) (node (node (lf 113809185431687) (lf 16107462768) (lf 113809185431687) (lf 113809185431687)) (lf 16040583343) (lf 8855378520966094717072) (lf 8523735103)) (node (node (lf 100615985488019) (lf 123158724870216) (lf 100615985488019) (lf 100615985488019)) (lf 4362543159) (lf 139103322218715) (lf 3162411)) (node (lf 8117414157133615890572) (lf 140200551833759) (lf 128108608413863) (lf 3424613))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 3288653861) (lf 5167947789) (lf 1007715)) (node (node (lf 10134659219) (lf 131953475846196) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 14564352199) (lf 8389533793)) (node (node (lf 84628054252200188107210772) (lf 15033204832) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 94905178124558541550665754) (lf 140202833862875) (lf 3408183)) (node (lf 8191210140627843072142) (lf 1630403) (lf 7047258185) (lf 3482023))) (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (lf 1532067) (lf 14027448519) (lf 7852564533)) (node (node (lf 29138736029701) (lf 548928) (lf 29138736029701) (lf 29138736029701)) (lf 93091568025198314593337364) (lf 53332287234073) (lf 3482023)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810925) (lf 6510338129) (lf 3227973)) (node (lf 53330676293657) (lf 1630279) (lf 62129722662989) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 1335363) (lf 110511187370119) (lf 110511187370119)) (lf 12684992653) (lf 101553901350691461298487312) (lf 17114833147)) (node (node (lf 810733705035423876) (lf 15033172035) (lf 810733705035423876) (lf 810733705035423876)) (lf 93696104730989123407855638) (lf 14698569883) (lf 3473689)) (node (lf 85837127537679366701088780) (lf 35738356244535) (lf 1859683) (lf 3375445)) (node (lf 417827) (lf 48933166964745) (lf 140203907735783) (lf 131951059927056)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 6912598055) (lf 12175328519692063703106) (lf 132507192074417)) (node (node (lf 113810124955783) (lf 17046986878) (lf 113810124955783) (lf 113810124955783)) (lf 3288719377) (lf 6107586579) (lf 140203773386943)) (node (node (lf 10671546503) (lf 15772221512) (lf 10671546503) (lf 10671546503)) (lf 35737953542169) (lf 123709890863261) (lf 3309867)) (node (lf 86441664369572614550798358) (lf 1144019321196298398) (lf 1071984270166999206) (lf 3359079))) (node (node (node (lf 11074183301) (lf 15771861020) (lf 11074183301) (lf 11074183301)) (lf 10920940896786848186376) (lf 15906513101) (lf 679987)) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 14967005383) (lf 1729451534465237056)) (node (node (lf 101715094462613) (lf 131956428636256) (lf 101715094462613) (lf 101715094462613)) (lf 12550824091) (lf 15101321375) (lf 3359035)) (node (lf 18144022437905) (lf 46734412161093) (lf 16175145161) (lf 3252619))) (node (node (node (lf 1677795335) (lf 15771877406) (lf 1677795335) (lf 1677795335)) (lf 4094042157) (lf 16040714439) (lf 7986798647)) (node (node (lf 46732801187861) (lf 15033172032) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447603) (lf 1777865) (lf 3178765)) (node (node (lf 87421711769747) (lf 16912449643) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665309) (lf 106389051217826615441096736) (lf 3342663)) (node (lf 123705863954589) (lf 12027736546106338197510) (lf 110016824881924623630434348) (lf 10939924496))) (node (node (node (lf 9887797121270329483268) (lf 688163) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 123709085573265) (lf 17114816699)) (node (node (lf 17044108140551) (lf 15435874371) (lf 17044108140551) (lf 17044108140551)) (lf 101717107957911) (lf 53332555817045) (lf 3277083)) (node (lf 103914386186389) (lf 69823350956087) (lf 107598678076773038304280612) (lf 3490133)) (node (lf 1466531) (lf 99135754527523827993837576) (lf 140203907735727) (lf 86871619387416))))) (node (node (node (node (node (lf 548871) (lf 10201071640) (lf 548871) (lf 548871)) (lf 3557072901) (lf 128106595147913) (lf 8855513644349823500462)) (node (node (lf 95118293049477) (lf 1335396) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 123709085556881) (lf 139104127525053)) (node (node (lf 10268893331) (lf 16107044931) (lf 10268893331) (lf 10268893331)) (lf 828762948696850582) (lf 53332555767837) (lf 3522847)) (node (lf 121506840682645) (lf 69823216672815) (lf 108203214782563847118798886) (lf 3440993))) (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (lf 56628540137479) (lf 1794255) (lf 1085497268139327664)) (node (node (lf 7674566190327676371080) (lf 109963242962996) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583834161) (lf 102762974726248130400632900) (lf 1148555359906676926)) (node (node (lf 13745439023113) (lf 819284) (lf 13745439023113) (lf 13745439023113)) (lf 12416639129) (lf 1135028616763637916) (lf 3375413)) (node (lf 122608365609119) (lf 96716463925156082222497824) (lf 62129454243941) (lf 3539303))) (node (node (node (lf 4764917767) (lf 10940039198) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 14832738445) (lf 1859795)) (node (node (lf 15944596496403) (lf 12214632502) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 118761350283414) (lf 3252619)) (node (node (lf 6789122479188201341064) (lf 1925220) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026781) (lf 14967070879) (lf 3375425)) (node (lf 18143888220177) (lf 55531042086981) (lf 1007723) (lf 3416479))) (node (node (node (lf 4899020805) (lf 12080930868) (lf 4899020805) (lf 4899020805)) (lf 7315234829) (lf 1712209) (lf 15571026104)) (node (node (lf 86321931657349) (lf 16107044928) (lf 86321931657349) (lf 86321931657349)) (lf 828761849185206420) (lf 14564270233) (lf 3244303)) (node (node (lf 120407194820755) (lf 139654083887216) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971869) (lf 123710025113761) (lf 3490121)) (node (lf 123705863938201) (lf 13893165191) (lf 1080994218401956012) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 10201235480) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 8560262142083443769480) (lf 7584211053)) (node (node (lf 9961593105863934074886) (lf 1335403) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819226791) (lf 132505178546321) (lf 1139548160517701820)) (node (node (lf 100615582834823) (lf 17046683715) (lf 100615582834823) (lf 100615582834823)) (lf 35737953558581) (lf 68725718556701) (lf 3457321)) (node (lf 8117288054694580748428) (lf 140200551866527) (lf 108203214782563297027211302) (lf 3539297))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 819750800901554310) (lf 6241787981) (lf 974947)) (node (node (lf 7674638256168252833928) (lf 126455917625396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 102762974726246480931749908) (lf 8523751521)) (node (node (lf 48930482233353) (lf 16107044948) (lf 48930482233353) (lf 48930482233353)) (lf 4228358203) (lf 53332689936415) (lf 3506485)) (node (lf 122608365592719) (lf 680003) (lf 7047274569) (lf 3342701))) (node (node (node (lf 13355786375) (lf 13087522846) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 5436465223) (lf 8389566549)) (node (node (lf 15944596496389) (lf 131953610063926) (lf 15944596496389) (lf 15944596496389)) (lf 1482805) (lf 53332287332425) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 15435915366) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311925) (lf 17114587295) (lf 3522881)) (node (lf 53330676293661) (lf 112713432342661) (lf 2056427) (lf 3383707))) (node (node (node (lf 4899151881) (lf 1335360) (lf 4899151881) (lf 4899151881)) (lf 12684992677) (lf 62128917192777) (lf 8389615675)) (node (node (lf 702645114753925252) (lf 13423370312) (lf 702645114753925252) (lf 702645114753925252)) (lf 34638307581975) (lf 14832853203) (lf 3375385)) (node (lf 981886983818403986) (lf 1135011022429847708) (lf 1013431976714698912) (lf 3293515)) (node (lf 1335331) (lf 1646665) (lf 69826438291535) (lf 9664495632)))) (node (node (node (node (lf 1335431) (lf 10201423896) (lf 1335431) (lf 1335431)) (lf 98967120789636) (lf 647235) (lf 7584194609)) (node (node (lf 96217938927759) (lf 16912449571) (lf 96217938927759) (lf 96217938927759)) (lf 16040452239) (lf 1728595) (lf 8523604031)) (node (node (lf 10671546515) (lf 13422592072) (lf 10671546515) (lf 10671546515)) (lf 35737953558553) (lf 123709890977949) (lf 3195179)) (node (lf 1302559) (lf 140200551768223) (lf 127008828350631) (lf 3457381))) (node (node (node (lf 11074084997) (lf 10469802012) (lf 11074084997) (lf 11074084997)) (lf 10920940896786848202788) (lf 7315496973) (lf 1007699)) (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 14564352151) (lf 8389533761)) (node (node (lf 84628054252196339615170568) (lf 126458870415456) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819341499) (lf 123710025195679) (lf 3473719)) (node (lf 1318945) (lf 1728707) (lf 7584161865) (lf 3359091))) (node (node (node (lf 13355901063) (lf 10604019742) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 14966989007) (lf 7852433461)) (node (node (lf 46730922074117) (lf 1597504) (lf 46730922074117) (lf 46730922074117)) (lf 93091568007182266614972436) (lf 15101272265) (lf 3514795)) (node (node (lf 50029859676187) (lf 139653412798566) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810909) (lf 6510321745) (lf 3293509)) (node (lf 53330676293649) (lf 56630151028807) (lf 62129722662957) (lf 85771570872336))) (node (node (node (lf 84122371432581) (lf 1597603) (lf 84122371432581) (lf 84122371432581)) (lf 15906349229) (lf 123709085573321) (lf 16980599003)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 93696104703966975552176150) (lf 16846119067) (lf 3490073)) (node (lf 85837127663781805736280084) (lf 35738356244511) (lf 6913040483) (lf 3391829)) (node (lf 811043) (lf 99135754527527676485877828) (lf 132507192058063) (lf 138548129792016)))) (node (node (node (node (lf 873787397950718084) (lf 139648178307096) (lf 873787397950718084) (lf 873787397950718084)) (lf 3691307015) (lf 1695949) (lf 1085498367919587536)) (node (node (lf 927837191354310790) (lf 100067638165556) (lf 927837191354310790) (lf 927837191354310790)) (lf 7583703087) (lf 1794259) (lf 140204511707358)) (node (node (lf 12282224791) (lf 131954818023496) (lf 12282224791) (lf 12282224791)) (lf 3825639449) (lf 139103322218653) (lf 3326251)) (node (lf 86441664369572614550798350) (lf 1144019321196232862) (lf 1044962122311188646) (lf 3408231))) (node (node (node (lf 7231862348606289805445) (lf 131951865233436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483375) (lf 14027432077) (lf 111830139851395718072385586)) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (lf 3691405331) (lf 14967005335) (lf 3162371)) (node (node (lf 101715631349911) (lf 138553498501216) (lf 101715631349911) (lf 101715631349911)) (lf 16845856923) (lf 140202833862863) (lf 3391803)) (node (lf 35736342749209) (lf 55530505183301) (lf 131957033582792) (lf 3449251))) (node (node (node (lf 40133852209159) (lf 131951999451166) (lf 40133852209159) (lf 40133852209159)) (lf 3288702989) (lf 13893165199) (lf 1900760)) (node (node (lf 46732801122309) (lf 819264) (lf 46732801122309) (lf 46732801122309)) (lf 103916265447589) (lf 1777817) (lf 3244301)) (node (node (lf 102815008792731) (lf 16913358972) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021045) (lf 123710025212121) (lf 3375433)) (node (lf 88521357598865) (lf 13893181639) (lf 139104396091597) (lf 98965710602256))) (node (node (node (lf 9887797121271134789636) (lf 1335380) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288719399) (lf 132505178595473) (lf 2072701)) (node (node (lf 30238650343447) (lf 15436636262) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091751) (lf 68725718605909) (lf 3440925)) (node (lf 121506572230805) (lf 35738356146207) (lf 107598678058756990325784612) (lf 3539285)) (node (lf 1859747) (lf 99135754527527676485877768) (lf 132507191861423) (lf 10200834072))))) (node (node (node (node (node (lf 548883) (lf 10201096216) (lf 548883) (lf 548883)) (lf 6778429477) (lf 8560262142083443769540) (lf 9372026984762365821102)) (node (node (lf 112710479093893) (lf 15435874339) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 132505178579089) (lf 139105000063196)) (node (node (lf 87421443301511) (lf 16107724912) (lf 87421443301511) (lf 87421443301511)) (lf 855785096552431766) (lf 68725987057693) (lf 3375401)) (node (lf 103914654638221) (lf 69823216672799) (lf 108202919607636519910162470) (lf 3473761))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 100617059360903) (lf 1794243) (lf 974965)) (node (node (lf 7674638247921714299016) (lf 12080283700) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703057) (lf 102762089264516544363790356) (lf 8523849841)) (node (node (lf 18143619768329) (lf 15435874388) (lf 18143619768329) (lf 18143619768329)) (lf 12416622745) (lf 1826911) (lf 3391797)) (node (lf 105014032031895) (lf 1597507) (lf 57731273498697) (lf 3178861))) (node (node (node (lf 4765048839) (lf 98966650126366) (lf 4765048839) (lf 4765048839)) (lf 1417379) (lf 15906480269) (lf 1728691)) (node (node (lf 29138736029715) (lf 126456051843126) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 122060287819926) (lf 3260675)) (node (node (lf 7969714099905612644488) (lf 16107044964) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860085) (lf 140202699612319) (lf 3408193)) (node (lf 35736342732825) (lf 55531042021381) (lf 1941739) (lf 3441021))) (node (node (node (lf 1677860873) (lf 12214255651) (lf 1677860873) (lf 1677860873)) (lf 11879686309) (lf 53331750412361) (lf 2056315)) (node (node (lf 99516339658901) (lf 16912449600) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 1794139) (lf 3522833)) (node (node (lf 837756402579759250) (lf 139654889193596) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905906333) (lf 123709890896033) (lf 3539273)) (node (lf 123705863938193) (lf 127007486173319) (lf 1957999) (lf 109960827043856)))) (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 8560262142083443753096) (lf 62129856946257)) (node (node (lf 9961593105864873598982) (lf 1925283) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11745419407) (lf 132506252353681) (lf 139104060407996)) (node (node (lf 10268893319) (lf 17047249022) (lf 10268893319) (lf 10268893319)) (lf 3825655861) (lf 105181121531399715726983196) (lf 3506473)) (node (lf 8117414157133615939724) (lf 105015642808479) (lf 128108608643271) (lf 3375461))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 1035927981531652258) (lf 7315529805) (lf 974931)) (node (node (lf 1543675923) (lf 12080472116) (lf 1543675923) (lf 1543675923)) (lf 97318457409680) (lf 102762974726248130400518164) (lf 8523751489)) (node (node (lf 84626873552489231146975240) (lf 16912449620) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 4094124059) (lf 69825498701855) (lf 3522869)) (node (lf 8191075032088930599054) (lf 811075) (lf 62129454227529) (lf 3285391))) (node (node (node (lf 11208351879) (lf 109961766567966) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 7449747535) (lf 8389566517)) (node (node (lf 29139004497941) (lf 138550679928886) (lf 29139004497941) (lf 29139004497941)) (lf 93089501971846011145191444) (lf 53332287332377) (lf 3416479)) (node (node (lf 1269787) (lf 15772467302) (lf 1269787) (lf 1269787)) (lf 35738221912093) (lf 140202699514015) (lf 3547567)) (node (lf 35736342700049) (lf 109964384813188) (lf 1941613) (lf 3441023))) (node (node (node (lf 84122371432583) (lf 548899) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 53331750363153) (lf 8523833403)) (node (node (lf 810733705035423890) (lf 688195) (lf 810733705035423890) (lf 810733705035423890)) (lf 93694038668630720082395158) (lf 14832853147) (lf 3408153)) (node (lf 981886983952621714) (lf 1135011022027194524) (lf 1013431976446263456) (lf 3342667)) (node (lf 303139) (lf 44535120453701) (lf 69826438291503) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 15771828248) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 876623) (lf 132507192107241)) (node (node (lf 113810124972175) (lf 16912769148) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 6107603027) (lf 115457101795695841518534718)) (node (node (lf 12282159251) (lf 126457259802696) (lf 12282159251) (lf 12282159251)) (lf 3825655833) (lf 139103053766813) (lf 3244331)) (node (lf 18144022454295) (lf 860289795624386718) (lf 131407143297191) (lf 3506533))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 10920940896786177097736) (lf 14027432133) (lf 811091)) (node (node (lf 14161191059) (lf 139650057355316) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 14967054535) (lf 8389402689)) (node (node (lf 84628054252200188107210760) (lf 15033262176) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12685107355) (lf 15101321423) (lf 3506487)) (node (lf 18144022470681) (lf 1859779) (lf 16175145191) (lf 3506547))) (node (node (node (lf 13356032135) (lf 126454441230366) (lf 13356032135) (lf 13356032135)) (lf 1053944579064430754) (lf 16040730831) (lf 8523800679)) (node (node (lf 46732801155093) (lf 13422362688) (lf 46732801155093) (lf 46732801155093)) (lf 93091568025196665124454420) (lf 1843417) (lf 3547567)) (node (node (lf 50029725442067) (lf 16107044971) (lf 50029725442067) (lf 50029725442067)) (lf 68723570745373) (lf 53332555735073) (lf 3211591)) (node (lf 88521357631641) (lf 56629748359175) (lf 68726792429645) (lf 86871082516496))) (node (node (node (lf 110510650499205) (lf 13422362659) (lf 110510650499205) (lf 110510650499205)) (lf 15906218125) (lf 114912858284177) (lf 16980598971)) (node (node (lf 17044108140563) (lf 819267) (lf 17044108140563) (lf 17044108140563)) (lf 93696104730989123407757334) (lf 9224371956933029675162) (lf 3522841)) (node (lf 85837127663781805736230924) (lf 35738356211759) (lf 1053968771877191842) (lf 3424597)) (node (lf 1351843) (lf 99135164195684672269221896) (lf 132507192058031) (lf 139647641436176)))) (node (node (node (node (lf 1089541) (lf 86871887822876) (lf 1089541) (lf 1089541)) (lf 6912663591) (lf 1679555) (lf 1085498367919587504)) (node (node (lf 82209907429036952849072136) (lf 12080119860) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4362477613) (lf 1728659) (lf 140204511707326)) (node (node (lf 12282159239) (lf 138551887888456) (lf 12282159239) (lf 12282159239)) (lf 4362543129) (lf 139103053652125) (lf 3178801)) (node (lf 88521357615255) (lf 1144019320927797406) (lf 1071984270166769830) (lf 3424615))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 876591) (lf 14832738501) (lf 2056419)) (node (node (lf 14161240211) (lf 109963377180726) (lf 14161240211) (lf 14161240211)) (lf 3959840787) (lf 14161600663) (lf 3187075)) (node (node (lf 101715631349909) (lf 139653010145376) (lf 101715631349909) (lf 101715631349909)) (lf 9224227824150620029082) (lf 123710025097375) (lf 3244349)) (node (lf 53328528793625) (lf 55531042054213) (lf 893035) (lf 3187075))) (node (node (node (lf 4899020807) (lf 138549069316126) (lf 4899020807) (lf 4899020807)) (lf 7315267629) (lf 16040845519) (lf 1900728)) (node (node (lf 86321931657363) (lf 15435874368) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447573) (lf 15101272265) (lf 3293453)) (node (node (lf 120407194837147) (lf 17046683755) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021021) (lf 123710025212113) (lf 3408201)) (node (lf 123705863954585) (lf 15503794375) (lf 139104396091565) (lf 100065222246416))) (node (node (node (lf 86321394720901) (lf 15033172003) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 123709085556937) (lf 8389500989)) (node (node (lf 30238247673863) (lf 876611) (lf 30238247673863) (lf 30238247673863)) (lf 105015777091735) (lf 51133398294557) (lf 3490077)) (node (lf 121506572230797) (lf 69823350956063) (lf 107598678076773038304034852) (lf 3293533)) (node (lf 1351717) (lf 99135754527527676485861384) (lf 140203773452495) (lf 10939990040))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087473688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6778298373) (lf 7969930299079227113608) (lf 9372022478413690945710)) (node (node (lf 112711552966797) (lf 15436374118) (lf 112711552966797) (lf 112711552966797)) (lf 11879702671) (lf 132506252353737) (lf 139105000063164)) (node (node (lf 100615985504407) (lf 16912449603) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 68725718556749) (lf 3408169)) (node (lf 121508719763613) (lf 105015911309471) (lf 108203214755541699262988326) (lf 3490145))) (node (node (node (lf 2483134469) (lf 10469507100) (lf 2483134469) (lf 2483134469)) (lf 127005875364007) (lf 1053962173398220994) (lf 958547)) (node (node (lf 7674638256168252850316) (lf 123157382692916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91882494649641645491191824) (lf 102762974726248130400632852) (lf 8523849825)) (node (node (lf 48930482233367) (lf 876628) (lf 48930482233367) (lf 48930482233367)) (lf 101717040857240) (lf 69825498701915) (lf 3424565)) (node (lf 122606218076311) (lf 565315) (lf 7047274597) (lf 3244397))) (node (node (node (lf 10134560903) (lf 10603724830) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 8707854109071898083468) (lf 137454121795762)) (node (node (lf 46730922074131) (lf 12214689846) (lf 46730922074131) (lf 46730922074131)) (lf 12282388627) (lf 122059885166742) (lf 3293443)) (node (node (lf 7969822190145161576596) (lf 16912449636) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738221977645) (lf 17114587343) (lf 3440961)) (node (lf 53328528777241) (lf 97926090784102505085681668) (lf 1958123) (lf 3539325))) (node (node (node (lf 40133852274697) (lf 12215148598) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 62127843434569) (lf 8523849851)) (node (node (lf 99516071190661) (lf 17046683712) (lf 99516071190661) (lf 99516071190661)) (lf 846777897163456660) (lf 8255135771) (lf 3391763)) (node (lf 981871590655615122) (lf 851282596235411612) (lf 1013431976714764496) (lf 3162443)) (node (lf 123705863905425) (lf 15503777927) (lf 69826572574823) (lf 9664364560)))) (node (node (node (node (lf 1597573) (lf 10201366552) (lf 1597573) (lf 1597573)) (lf 98967590576290) (lf 647245) (lf 62129856946225)) (node (node (lf 87420906365063) (lf 16107044899) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 8265082710607389065360) (lf 2089087)) (node (node (lf 12282175639) (lf 13422461000) (lf 12282175639) (lf 12282175639)) (lf 31339772813337) (lf 105181121531399715324264476) (lf 3522857)) (node (lf 8117414155484147122316) (lf 140200551833775) (lf 131407277777095) (lf 3391845))) (node (node (node (lf 9463472261) (lf 10469670940) (lf 9463472261) (lf 9463472261)) (lf 1035923583015338118) (lf 7315497029) (lf 974899)) (node (node (lf 82814444134824463330082835) (lf 15772057652) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 131953275027628) (lf 14967054547) (lf 8523620417)) (node (node (lf 84628054144109948558278664) (lf 17046683732) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8254873627) (lf 15101321435) (lf 3359031)) (node (lf 8191210140627843104910) (lf 1614019) (lf 7584161893) (lf 3342703))) (node (node (node (lf 13355835527) (lf 10603888670) (lf 13355835527) (lf 13355835527)) (lf 1925295) (lf 7449731143) (lf 7852564565)) (node (node (lf 46731190542357) (lf 139650191573046) (lf 46731190542357) (lf 46731190542357)) (lf 93091568025198314593337380) (lf 48933972287513) (lf 3449251)) (node (node (lf 17044376608787) (lf 131956831289446) (lf 17044376608787) (lf 17044376608787)) (lf 68723839311901) (lf 1843297) (lf 3178821)) (node (lf 53328528744465) (lf 112163408068740) (lf 68727060930661) (lf 3244417))) (node (node (node (lf 110510650499207) (lf 1597475) (lf 110510650499207) (lf 110510650499207)) (lf 15906218149) (lf 62127843385361) (lf 8255135803)) (node (node (lf 810733704834072708) (lf 1597524) (lf 810733704834072708) (lf 810733704834072708)) (lf 93696104730989123407855654) (lf 14967070875) (lf 3424537)) (node (lf 1286173) (lf 1564735) (lf 1013430876934635680) (lf 3293521)) (node (lf 319523) (lf 40136939708425) (lf 110621361578709332567638062) (lf 9664552976)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 3691372583) (lf 876635) (lf 132507192074449)) (node (node (lf 113811198713999) (lf 17046683683) (lf 113811198713999) (lf 113811198713999)) (lf 4362477615) (lf 5704933395) (lf 140204578693311)) (node (node (lf 100615985488007) (lf 13422649416) (lf 100615985488007) (lf 100615985488007)) (lf 4362543157) (lf 139103322218701) (lf 3260715)) (node (lf 34636831121431) (lf 1144019321196298414) (lf 1071984270166999238) (lf 3539301))) (node (node (node (lf 11074117765) (lf 10469859356) (lf 11074117765) (lf 11074117765)) (lf 10920940896786848202760) (lf 14832771277) (lf 811059)) (node (node (lf 10403111059) (lf 12214337590) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 14967054487) (lf 7584096321)) (node (node (lf 84628054252200188107194376) (lf 15772418144) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12819325083) (lf 17114603743) (lf 3522871)) (node (lf 35736342749213) (lf 1613893) (lf 15638257865) (lf 3539315))) (node (node (node (lf 1122313) (lf 10604077086) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 14966972615) (lf 8523800631)) (node (node (lf 29139004465157) (lf 688192) (lf 29139004465157) (lf 29139004465157)) (lf 93091568025198314593222676) (lf 15101272217) (lf 3383707)) (node (node (lf 10404369013426501148690) (lf 16108052592) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 95509714816837451367415836) (lf 6510223393) (lf 3293511)) (node (lf 88521357631633) (lf 12027628456416746422278) (lf 68726792429613) (lf 9663963152))) (node (node (node (lf 110511187370117) (lf 13423108168) (lf 110511187370117) (lf 110511187370117)) (lf 8707709976289488437388) (lf 132506252353743) (lf 17114816731)) (node (node (lf 30238247673875) (lf 1597540) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957927) (lf 1810525) (lf 3244315)) (node (lf 103914654638235) (lf 35738356211743) (lf 107598678076773038304280644) (lf 3473749)) (node (lf 1368227) (lf 99135754491495030974873608) (lf 140203907735759) (lf 85772107743256)))) (node (node (node (node (lf 872488965) (lf 10469269532) (lf 872488965) (lf 872488965)) (lf 6912532487) (lf 1794253) (lf 1085498367919390896)) (node (node (lf 82209907429036952849055752) (lf 12080144436) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7583703085) (lf 14698569875) (lf 140204511576254)) (node (node (lf 6715326495144419672198) (lf 139651399532616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 1135030266232520908) (lf 3211569)) (node (lf 88521357582479) (lf 35738356260913) (lf 1071983720075411622) (lf 3457383))) (node (node (node (lf 4764803079) (lf 139648446742556) (lf 4764803079) (lf 4764803079)) (lf 876603) (lf 15906480325) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 12214501430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 122060287918278) (lf 3195139)) (node (node (lf 119307280490633) (lf 15435874404) (lf 119307280490633) (lf 119307280490633)) (lf 1548349) (lf 140202833862815) (lf 3277117)) (node (lf 35736342749201) (lf 46734143692805) (lf 909419) (lf 3219847))) (node (node (node (lf 1677795333) (lf 139648580960286) (lf 1677795333) (lf 1677795333)) (lf 7315234853) (lf 16040714383) (lf 1769656)) (node (node (lf 99516071190675) (lf 876608) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571364) (lf 123709622395033) (lf 3326221)) (node (node (lf 120407060603027) (lf 17047576702) (lf 120407060603027) (lf 120407060603027)) (lf 103915996946589) (lf 123710025212065) (lf 3424585)) (node (lf 123705863954577) (lf 13490512007) (lf 132507057627309) (lf 9664200720))) (node (node (node (lf 95118293082253) (lf 15033720928) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 114912724066449) (lf 114852565098911132447113276)) (node (node (lf 30238650327059) (lf 1925187) (lf 30238650327059) (lf 30238650327059)) (lf 855785096552530086) (lf 53332555767885) (lf 3522845)) (node (lf 121508719730843) (lf 69823216705591) (lf 1892455) (lf 3318163)) (node (lf 3557138469) (lf 128106595147973) (lf 140203773452463) (lf 98966247473176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3a4b3c2bf0601 0x35416849698f86 0x12fa4b5c2b30ca6 0x1f2c397496d8a8e) (w 0xbc44b8c6eb12df 0x25ce06a82b30262 0x1a6a3e0c7c30f81 0xcd40b649758c7e)) (q (w 0x25e60c5819112ef 0x14ce29e8533084d 0x13024bdc6710d09 0x1f2c3e4497d8212) (w 0x14d41ed84c48f93 0x714067812c92ff 0x260e06682d09303 0x2616459897b1169))) (q (q (w 0x261e27184e11221 0x261c40484dd1019 0x1c9c3dd86fa930f 0x262e3e187449313) (w 0x18ea4c6c6710d11 0x196a3d9c6d70f66 0x24cc488898f8b6e 0x1c9e3dd87269323)) (q (w 0x15ea4c9c96f0e45 0xe4418049958c6a 0x26663e18772932f 0x26260ba898905a9) (w 0x1e1e3a487890f0d 0xe8c4c5c98b0e49 0x55a4cec2cd1337 0x1dd20abc4e7065e)))) (q (q (q (w 0x5d425586fb0f76 0x139e29c84c0865f 0x13124cfc6710d0d 0x268e2a589a187be) (w 0x18a43a3872705ad 0xbba4cec99d0746 0x18a416649a58e5e 0x1b4c37e42cd85ae)) (q (w 0x1c643bf876a85af 0xb8237ec2410832 0x189c25649a78586 0x1b3c3ba84a5894a) (w 0x5c628181710df6 0x189e12086cb0e35 0x1a22367c6370af5 0x152c4be46fb86c6))) (q (q (w 0x102421a840a8e37 0x10d613282548813 0x1a323bac7c30e49 0x26a628e897d8bb6) (w 0x1de44d5c7890e55 0x26be25482d3135b 0x12a43c987b10eed 0xd8c17049b18af6)) (q (w 0x26d61c482549367 0xb5616a86390955 0x26ba3bcc7890ef1 0x78c46c49af8ca6) (w 0x78c0ea8850936f 0x26ee2e6868c9373 0x1e624dec5390989 0x27063c689bf8f96))))) (q (q (q (q (w 0x161a4e1c6450605 0x19cc27a49c59382 0x272628b8566938f 0x12a24e5c515084d) (w 0x1c6412049cd8c72 0x273e27b856e8e33 0x27460ee853f0ad9 0x13d24e9c51b0df5)) (q (w 0x6a0afc49f02be 0x40c24fc8431096 0x5d2425c109021a 0xc0c43349d58a0a) (w 0x26ca4ebc1f703f2 0x1c9c3e249b3857e 0x1f163dd87c48e4f 0x24b24c5c98b05a1))) (q (q (w 0x22924ecc91d0996 0x202a4edc8a30996 0x20024eec8090996 0x226a4efc7ff0642) (w 0x277e4ef8323064a 0x278645e84cb117d 0x196a4f1c37905dd 0x1c1a4f2c4c90b22)) (q (w 0x27a639289e78f86 0xa8c2d782cf0466 0x1eec3a349eb840a 0x18e416849ed8e12) (w 0x27c60e087f893df 0x1d7e3c187bb0ebd 0x1f424f9c6710d35 0x1ee436049f580d2)))) (q (q (q (w 0x27e6003871513ef 0x1c224fdc36104a9 0xd6c4fd47098f76 0x1c4fb876886b7) (w 0xacc16749f78832 0x27f615f82e293f7 0x27fe3b987c30eb9 0x145427a4a0187e6)) (q (w 0xacc1774a0382ba 0x28a503c30b140b 0x195c5034a098102 0xd741b282549417) (w 0x272e28e89ca86bb 0xe5a506c2050af5 0xe5e0d881ad066e 0x1d9a364c6cb0d91))) (q (q (w 0x1b2e20c86d90f7a 0x128c507c6350aed 0x1e3e36687730f1e 0x9ac12a4a118eba) (w 0x259c17182e1070e 0xb143234a13857e 0x269e07089a6858b 0x16bc50ac2050465)) (q (w 0x286607489b2942f 0x259a505c3791415 0x286e40087ff13be 0xb2c50ec2e9064d) (w 0x288631a84a8943f 0x129a511c6730c8d 0x2896329850301b2 0x19d421385e104a9)))))) (q (q (q (q (q (w 0xd7434686890ce6 0x1abc4014a279396 0x28ae16583269453 0x15ea514ca291035) (w 0x8aa516c2050b62 0x12d4350828b05f6 0x1a82517c65b0cba 0xc9c17d8a31896a)) (q (w 0xa2c5184a338596 0x28c602a81f70456 0x28c41748a3313bd 0x197432d85951452) (w 0x12d434d4a298b22 0x2352518c6710cb6 0x8aa519c8db077a 0x12d432d4a358516))) (q (q (w 0x109a51cc591146f 0x188430e84510bbe 0x28d43504a3b8762 0x165402a81f71472) (w 0xbec51b86a0946b 0x1884134861a9473 0x28d451c865c84d3 0x95251ac5950b22)) (q (w 0x1e243b146798cf2 0xfec51ec70d1473 0xa8c2d9846b046e 0x1bd636a86f4947f) (w 0x128a520c0f30269 0x33c4114a43877a 0x1b0c3608006948b 0x1b0e36b89a48d83)))) (q (q (q (w 0x269625289ff07e9 0x239a523c6ed026d 0x1dca524ca350d6a 0x16c4252823513ce) (w 0x18e425349e7877a 0x29263538a489497 0x236c4a2806b147d 0x1ac2d883f8949b)) (q (w 0x228c1de88a8949f 0x189e31387ae94a3 0x1ebe46183bd1179 0xb7a529c06b1059) (w 0x1b543874a55857e 0x295e3b282370e1f 0x278a39bc6d50e6d 0x16cc1fd4a598626))) (q (q (w 0x1b543964a5b88d6 0x1cb64fc82408dab 0x27f24fcc0cf026d 0xc7451f49fd8642) (w 0xef450084ac947f 0x258c4a485ad08d6 0x11ac1f944ad923e 0x1c5638a82409403)) (q (w 0x1a8a52ec06b026d 0xfe252fc2ef06de 0x1d745274a6180d6 0x2512531c7730d9a) (w 0x296c1fc8a658b62 0x1da420c4a5b80d6 0xd7c1ac82548ed3 0x29a6470882714cf))))) (q (q (q (q (w 0x29ae1de85ad07e5 0x29b648f8a311239 0x95411586750589 0x7dc31082690506) (w 0xb160e888e684d3 0xd8c37d864105c9 0x3540fe88b514df 0x1c3409b82350182)) (q (w 0x1d8c36886d30de2 0x1ac2d883f90ec2 0xef432e82c50612 0xf444b28949107e) (w 0x13dc4f28591042a 0x7dc5368a2f0a06 0xf742ca859100aa 0xc240358134858b))) (q (q (w 0x29c602b81368da3 0x239a51fc06b147d 0x18b431c82ef0742 0x1dcc38684a3046e) (w 0x1b5c36686d30e5e 0xfe43ad875d0ec6 0x89c467806b0b62 0xef43278309042a)) (q (w 0x118c03589a48d9b 0x20fc06784ad04d2 0x193c1de86cd144e 0x19744af89490962) (w 0xf441d88a310cb6 0x16542c8805503ee 0xf841ee89e50b26 0x12b45178964895b)))) (q (q (q (w 0x1540fb8a6d058a 0xb161ee85950b22 0x12b639287c30dd9 0x25a43ae46cd826e) (w 0xb6c135820e8da7 0x1c9635788d485b7 0x8d250bc2a3142d 0x296c2d887650e1e)) (q (w 0x28be067882c944f 0x244a518c9690e0d 0xe41704a5b8b5e 0x29ce13582e094db) (w 0x1ac52683bd144d 0x194c06a82d2944f 0x296632b8a5894eb 0x1bc43b0c7b10ec1))) (q (q (w 0x291606a8a4494ef 0x4da164c0bb0591 0xac41724a7994ee 0x29f61908a5494f7) (w 0xbd253fc32112cd 0xb12540c65701f6 0x2a0e5148a490d56 0x10dc51d82670d19)) (q (w 0x1c961ee87249477 0x178402a8a3b04d1 0x29341028a269477 0x109c12a8a3b1162) (w 0x191c2e586730cea 0xec4184832105ee 0x197410a81f707a2 0x27942c985950b22))))))) (q (q (q (q (q (q (w 0x196a113c22707c2 0x16441138a278962 0x293635788e2844f 0x209c4d2c0cf1349) (w 0x2a1603586af1466 0x2a1e0e881c7104d 0x1a2427b89cb1509 0x19cc323832705b2)) (q (w 0x187423185db084e 0xf441d88a4d04d2 0x93c1f083dd0b2a 0x1540fb822b0506) (w 0x2a0c39282270cba 0x27945148a49058a 0x4d2113c5910b26 0x289c113472592e2))) (q (q (w 0x266437642278b22 0x1af435d80069397 0x24741de89468d77 0x239435782c48d7b) (w 0x289e1c28a80858b 0x28a452482270589 0xb163d8870a844f 0x1b5453a470b8de2)) (q (w 0x19e62e58678949b 0x2a0e25389cb0261 0x29d60f681f114e9 0x22da542c0fd0269) (w 0x1bba544c315063a 0x19c434e46ef8f76 0xbd431782ec9517 0xbd6357892e85db)))) (q (q (q (w 0xa2c54588d7044e 0x952546c2270b2a 0x19cc33a84271476 0x12c451f86471256) (w 0x24a446b890f07c2 0x164410a83d10762 0x8ac17b85930b2a 0x2a341ee805503ee)) (q (w 0x196c1138a2913ca 0xbca17bc5910cba 0x34409b44b18566 0x8142d882348b27) (w 0xbdc524892c8b2b 0x1cbc1794227844e 0x1b5e07d82f78dae 0xb424f2c07f014d))) (q (q (w 0x4d24d5c6f31356 0xaac0534a2994ee 0x28fe035884c9477 0x1982524c06b0b29) (w 0x136c32d4a7789b6 0x29de1918a76951b 0x1cbc547c7cb0e09 0x194c06c898a8e5f)) (q (w 0x2a461bb8a069317 0xdaa549c4e30cc1 0x91c1b6426b84d6 0x7dc115436986d2) (w 0x164454682268457 0xdae26a865a844f 0x16441138a35127a 0x1646190865c86db))))) (q (q (q (q (w 0x133c11b8a3d07f1 0x8ca51ac06b077a 0x133c4904a3d8e1e 0x18ac2bb4a959222) (w 0xb4c31b8578952f 0x3ec3928a809533 0x4da392c3790626 0x1ac2d982370e16)) (q (w 0x2a6e03582369503 0x137432f4a9d8b66 0x2a8626a865e953f 0x2a82551c6350b01) (w 0x33c4124aa58612 0x2aa604980a8954f 0x1bf2555c50b094d 0x4ba556c15102a6))) (q (q (w 0x1eec3e64aaf9396 0x1f362da865c8f77 0x2ac612182470735 0x12a2559c9ff07f9) (w 0x2abe0da80cf155e 0x12fa3c8c7c50f21 0x29b453e47c58a6a 0x14bc25f4a6d857e)) (q (w 0x12742614ab58936 0x26542544ab7822a 0x130a55cc64f077a 0x1f922b0c4c70ac2) (w 0x1e8255dc06b00ca 0x14fc34f4abd8f12 0x2b0632784a8957f 0x1d8a561c8db1466)))) (q (q (q (w 0x84416f4763957a 0x1e6a55ec2470582 0x1541814ac58f86 0x148c2b34ac780a6) (w 0x2b2e36983f89593 0x2b362f585ed0df9 0x1312567c5b70cc1 0x1240a44ad18212)) (q (w 0xd4c28582d495a7 0x11f42b742d581b2 0x1e442bc4ad58a2e 0x19242eb82010cfe) (w 0x24642dc89568f23 0x2b663c4879495af 0x1e7256dc5cd0d0d 0x14cc422479d8f76))) (q (q (w 0x1e7a299c8a1115e 0x2b143b9479f8f62 0x1eee29c856c8ee7 0x15b21aac3550f21) (w 0x15ba3c8c4770a6a 0x144c2b44ac58a32 0x2a3c3cc4add8a5e 0x243c2dc892a8f33)) (q (w 0xa0c085822e951f 0x2b7e17f830103ee 0xb563bb872905a9 0x1a52570c9ad0955) (w 0x138432f4ae38c16 0x1e4e3d8879295cb 0xc60a48031028d 0xb8c170833304d5)))))) (q (q (q (q (q (w 0x1ec60ad833c84d7 0x10d2573c68712b5 0x18f434e4435850a 0x2bae23783fc95d3) (w 0x1a576c4390add 0x14dc26246c98d92 0x2bc603483fc95df 0xe6a114c2290605)) (q (w 0xe3c4da4af38666 0x1a7414782fe936b 0xc0a57ac671071e 0xa2e15f89670516) (w 0x15cc2c14af784aa 0x259c1458af295f3 0x29ce53982e295e7 0x1fc257dc5370981))) (q (q (w 0x1d2a57ec2a30542 0x26d44b3474b8e9a 0x2c0613282ae95ff 0xb841458a1315e5) (w 0x2bd41ad4b03857e 0x2b643794af5857e 0x12402680a0960b 0x1bcc56c857a960f)) (q (w 0x193c557812f0c6a 0x2a24401412f836a 0x4400480ea955f 0x2c2602882fe95b3) (w 0x2aae32980d91555 0x1f7c585c2a511c5 0x1c0e3a68702961b 0x19e2587c107028d)))) (q (q (q (w 0x2c46350869f0bf2 0x2c4e15f8107132d 0x19e412a838b0d3d 0xdc1368210962b) (w 0x7dc116403783ea 0x181e2e38606845b 0xfa2301c5c70c05 0xed42ba43e98762)) (q (w 0xf3e1d783ce8aeb 0x25fa1d7c3af0799 0x7dc11743cd89a6 0x18162e38604845f) (w 0x8422f1c5c50bc5 0x7d4109421183ea 0x83e0fa820e8427 0xb2216dc1f505b5))) (q (q (w 0xc7c58942c98672 0x10d60fa843492ff 0xf222ecc5bd0bb1 0xea41eb43c9874e) (w 0xf661d483d887af 0xf1a2f7c5bf0bdd 0xc3c4b543c7874e 0x268e08c89a292d7)) (q (w 0x29b2534c86b14d1 0x13643304a6d8642 0x278e32b89e29627 0x28b250bc317142d) (w 0x192c16a4a2d8ca2 0x2af61288abc85ab 0x25ca392c1bb0e49 0xc5c4f54973861e))))) (q (q (q (q (w 0x28d62d88a3493d7 0x284a566c5bf1599 0x33c0974a138516 0x1b1e3638006825f) (w 0x1a35fc6bf000d 0x1b9c05740078d8a 0x2be37480ae8d8b 0x902373c7110481)) (q (w 0x1c5c12046e98e26 0x1c4639c83308483 0x1062198c73b0661 0x1dac20c47138ece) (w 0x10663b684188e2f 0x18ea39cc7b70c75 0x1f2c388463b8f6a 0x1b163e186c48e23))) (q (q (w 0x1bca198c7c30661 0x1e2438046f38f12 0x2be3c480ae8e03 0x1b9237fc74d0dfd) (w 0x1ef437346e58e9a 0x1c4e3de87128dcf 0x1ba235fc7bf0d7d 0x1ee43a846e98f7e)) (q (w 0x1e3d680068e77 0x1b72120c7ad0481 0x1dfc3a946dd8efe 0x1d463bf87568e9b) (w 0x1df23a9c77f0edd 0x1dfc36347578efe 0x1c5e3bf87168d8f 0x6a36fc7410dbd)))) (q (q (q (w 0xecc00d44218842 0x1d06437801a8767 0x6a3b3c9010035 0xec400d43a5874a) (w 0xed61da801a8763 0x6a20ec41d0035 0x23dc00d4425884a 0x1db6475801a8ed7)) (q (w 0x6a3b7c8ef0035 0x242400d477d91a6 0x1e26486801a8eff 0x6a3d6c9050035) (w 0x23ec00d47b59176 0x1ee6403801a8f6f 0x6a3dec8f30035 0x1f8c00d47bf9142))) (q (q (w 0x6e415801a8f87 0x109a00cc019084d 0x3c21347cb90e6 0x5600a8426801f) (w 0x15d2213c88d0f95 0x7e4164457583f6 0x1d060f587408593 0xe923b3c88b0ecd)) (q (w 0x7ec1da43a590e2 0x1dae441876a876b 0x1dba3b6c8770ed9 0x21ac3be476f90f6) (w 0x1dfe44a877e8efb 0x1eb23c4c8990f11 0x219c3da47ad9122 0x1ede44387b68f6b)))))))) (q (q (q (q (q (q (q (w 0x1ef23dcc7fd0f71 0x218c3df47bd90fe 0x1f0e3ec87c28f7f 0x27aa00dc8210035) (w 0x81454c47cb8ca2 0x1f8e102857c8fb3 0x1b3e10286cf059d 0x201e1a4834b1079)) (q (w 0x20ae15b82b50e59 0x19443ba89690d9d 0x21be4b485788d9f 0x21ce298853b0029) (w 0x22362f182730d11 0x1bf2180c9b50601 0x15ec2de825d085e 0xa441ca48a18af2))) (q (q (w 0x22ee33889f30d3e 0x234e4a483bd123d 0x23ae1be8377119d 0x159a446c88d0d09) (w 0xddc45e48ef88ee 0x1e4c2bc48f3909a 0x2c1c18148f78e52 0x24062a5839491f7)) (q (w 0xb04482c03905bd 0x1d3c1e34909957a 0x125c24a89f6921b 0x27de06784a493d7) (w 0x28cc0678a7907f9 0x2a1c413806b08d6 0x29e61b188d511ae 0x4dc54cc9cb0949)))) (q (q (q (w 0x2c6628180cf162f 0x1dd44cc89cd05a1 0x86410f872c939b 0x2c76338869e9637) (w 0xb8401c826f0421 0x1a34344864105be 0xb0448482e08073 0x2c7e07b86c09213)) (q (w 0x15cc2f3821d0b05 0x2c8e31f84c29643 0x191a592c21d15f1 0xb043d844bb8976) (w 0x4d417582368f63 0x81c15c872c964f 0x8ca594c23505de 0x280a595c1ef03da))) (q (q (w 0x280e33985430936 0xb0c24e8113017d 0x2c9a05fc0e102b2 0x1b22593c70f0dea) (w 0x4d406980c701fa 0x31c0984b2d826e 0x1643644b2f81ee 0x2cbe5978b2d00be)) (q (w 0x2cc607b82bb05e1 0x2c72599c4f90945 0x3d40984b358a96 0x11042f140f5818e) (w 0x18e431682f0966f 0x1bac4cc896f094e 0x2ce607d81310dda 0xb9259dc63905e1))))) (q (q (q (q (w 0x1a22106c0e9041a 0x90439f4b3d8cea 0x994108424186ae 0x2cfe07d81348e7f) (w 0x15cc5a0c21d0b0d 0x2c8632b8b209687 0x25b25a2c4410d11 0x30c3634b4787b6)) (q (w 0x5400c877c9693 0xef41fe4b4b801e 0x543c44b4d80d6 0x2aa5a7c95f001e) (w 0x16025a8c07d00ea 0x4d25a9c5730bce 0x220207cc05901f2 0x7b40f98b558af2))) (q (q (w 0x2c7e07e8b1e96af 0x26825acc0fb05e1 0x173c2bb49a18232 0xe9c1d688f5120e) (w 0xeac1d384a296b7 0x1c4c3d285d896bb 0x7f411a47138b7a 0xa9c373871c96bf)) (q (w 0x2d861ee84be8e3b 0x27ca5b1c25d0bb1 0x232c46288cf0be2 0xea41d38a4e96cb) (w 0x2da62e0857896cf 0x8d25b5c6370b0d 0x1e3a5b6c1ef03da 0x239a2eac5d50786)))) (q (q (q (w 0x23325b7c8470a96 0x10c2c34b6596ca 0x9fc13d8af88087 0x17c069813684f7) (w 0x12941e189ea96e3 0x10a5b9cb5d094e 0x152c34f40418082 0x22dc33883910087)) (q (w 0x2dd6472884711ce 0x2d8a5bbc54b10b9 0x29ec1774b79885a 0x1b0439082a704fa) (w 0x7f412b8231040e 0x1c865bb896484af 0x1ed253dc5730aed 0x2dde00780150032))) (q (q (w 0x2dee07e80f70d7d 0x2df617286410d11 0xae438f8b7b05e5 0x15f2153c71d054e) (w 0x1734342471d96c6 0x1ac1fd471f8ce2 0x2da62de8b6896f7 0x2a125bfc46d07f9)) (q (w 0xac11a4a8580b2 0x6400a876a8057 0x17c11c4b81801e 0xb1411b4b83840e) (w 0x8e25c3c6f1170b 0x16725c4c1370e16 0x46c1834b8b8be2 0x2d2e4708b4a971b)))))) (q (q (q (q (q (w 0x1afc37482171171 0x16f42e08576971f 0x2e4607d82f28b7b 0x267a5c9c5f713e5) (w 0x2e5e1b08b958bba 0x29a484c90904a9 0x152423d81ad02fa 0x5f608c808f002a)) (q (w 0x2e6604a847b014d 0x11ec2f983e108c1 0xec25cdc549012a 0x17e41ad4b9d8032) (w 0x1c625cfc98d13e6 0x165a5d0c297053a 0x1a7a5d1c4c70c86 0x2e963388b97136a))) (q (q (w 0x24225d3c21f0b0d 0x3ec514490986b6 0x19645924a2987fa 0x2eae3cc82369753) (w 0x2eb6378876107f9 0x8742bd8a310469 0x87411a4baf8ae6 0x2ece1bf87189763)) (q (w 0x25bc59dcb3b0945 0x4d437686eb1332 0x2c942278586976b 0x87432c85730b4e) (w 0xaec1c0872c889f 0x3ec5c882ed0572 0x8cc12e8578976f 0x2e445db86290402)))) (q (q (q (w 0x1e6c39b870f12d2 0x8043134bb78f46 0x8d415c83810bde 0xb145c882ed164a) (w 0x1bac378896f137e 0xe0610e865901f6 0x3cc2f7c3d10989 0x4d44b88a268c4f)) (q (w 0x165c14782549723 0x177431e86750b36 0x2e425dcc68d0d12 0x1b1c5d94b9181f6) (w 0x8d414c82071652 0x195c39b870f046e 0xd7c1c78b108533 0x1abc48f4bb394ce))) (q (q (w 0x1ad448e8ba51777 0x2ef648c887711aa 0x2e5c5584bbf80d6 0x12dc53f828b1212) (w 0x235435a891d0cbe 0x24641908bbf10ee 0x265c5dd490980d6 0xc844848bbf8236)) (q (w 0x242603588d5057e 0x196410e8bb71649 0x17c448a85a70ae6 0x245c43a89f30bca) (w 0x643b64bc191d2 0x24745e08bba9787 0x16402f8a3f0d6a 0x2c525e0c06b117a))))) (q (q (q (q (w 0x2e5c58e89f30522 0x2f164b88b30972f 0x1ad448e8b971775 0x246443b89131782) (w 0x1bec5294bc180d6 0x2f0a5e3c4f70a06 0x1bec28e800f002a 0x2f1c59c80cf14a6)) (q (w 0x246433885410a8e 0x193c35a891d1776 0x22f451f88f3121e 0x152c5dd48f380d6) (w 0x244c4848bc111e6 0x243a479c06b11aa 0x23ce03588f3099a 0x2efa484c6b51239))) (q (q (w 0xe6a51fc321057e 0x29fc14586710cea 0x12bc25b85750c8e 0x24742c8865f0b6a) (w 0xc8451f8bbd0d6a 0x235448c88bd057e 0x294e35a892c947f 0x2ef6494887b174a)) (q (w 0x4da5dfc0c1162d 0x3042bd8b05960a 0x15cc52a82e103fa 0x22544ad89511766) (w 0x20825d9c2bf107a 0x18545d2899f06c6 0x2ece5d989f30b8e 0x28641b1821114a9)))) (q (q (q (w 0x2ef65de82f49433 0xc8452a8a6d0421 0x193c35a8bb29783 0x1a044b24bb39632) (w 0x191c231861f0d5e 0x1d845e08575169a 0x90c127828f0506 0x12cc09a822f0de2)) (q (w 0x259c17f80f3023a 0x16442da865f0b62 0x12ce15f83210d6a 0x187c340c5cd0f1d) (w 0x1d845a684630aa6 0xa4414286ed0de2 0xccc079839b026a 0x12cc5588bc115e6))) (q (q (w 0xef42c885b51766 0xc842d88bbd0c9e 0x2ece35a89468967 0x2ef64a18883174a) (w 0x2ef45e1c6af1291 0x265c17a44b38966 0x8d25dec2bf0642 0x3040fe81370e16)) (q (w 0x299c5098a55178f 0x854145883d12b6 0x1a1a5e4c2bf0606 0x2f2e12a835b0bba) (w 0x2f2c1248a191071 0x8bc56384c70c7e 0x1ad45e485910b6a 0xa2c2d883bd1632))))))) (q (q (q (q (q (q (w 0xe1c15f83210606 0x2f0c08d8bbd14fe 0x12cc08d89d7132e 0x47a259c2bf0642) (w 0x2ef626084bf00a6 0xeca5e6c6b51199 0x191c00780150032 0xb042fb85150a3a)) (q (w 0x19c44f98b9f0aea 0x2d94466857f1176 0x2324304868f0d6a 0x12cc58c882510ce) (w 0x3d45b886c096cb 0x1abc46740f581f2 0x22fc3d78b6501f3 0x2d964798a3f0966))) (q (q (w 0x219c4648b971799 0x28fc2598b6501f2 0x2d7c4fe44b391e6 0x1df437880e9058a) (w 0x47408a8215026a 0xafc4b382ff01e6 0x1a9c47348678642 0x2c5c0608a73136a)) (q (w 0xafc470886b0a02 0x2e945588a1892cf 0x2384435896711ca 0x2f1a5afcb19104e) (w 0xc0c5098a55042a 0x2d7c1c6811b14d2 0x28cc58c882710ce 0x16c415f832111ae)))) (q (q (q (w 0x236c43588e1116e 0x12ce4798a3f0966 0x15d453f86970c8d 0x197c2da84af096e) (w 0x1a5e19082bf0b22 0x29fc5798ab11781 0x24a434b82f495e7 0x12bc3234b5f91ae)) (q (w 0x1a5c32f85cb0b92 0x2bca34bc321057e 0x1a5c190865f096e 0x2d3c53389a8896f) (w 0x44357883f12be 0x2f242c885b5045e 0x16c41de86b51632 0xafc19083030516))) (q (q (w 0x150c2a489d71786 0x2d7c19084b70236 0x286447244b78d2e 0x2c644138ab112ce) (w 0x2c5c27b818c92cf 0x29a412a80c1010e 0x68c0d48a131696 0x150c2a4838d070e)) (q (w 0x209c43389670236 0x238451985b11632 0x1a5c25b88db10d6 0x21e51f832116be) (w 0x2dda0d1c11f0985 0x15042a3898d0a3a 0x233407c83631192 0x1ebc58c88250d6a))))) (q (q (q (q (w 0x12cc04388b7117e 0x18f42cc408791e6 0x3e62da85f10d36 0x85410e892505ea) (w 0x4d4375896f05da 0x165a0d4c37701f6 0x17c4113869b0c7a 0x1e8a07cc5b501f2)) (q (w 0x12de17784b38e6e 0x191c2f282b115f2 0x2c42433c6590d36 0xd7c53389678726) (w 0x21ec5cb8a52947f 0x6a60d4884f1252 0x25c609a897105d9 0x149e29485270ed1))) (q (q (w 0x2c7c3608bc50269 0x235c0d482f48a53 0x24220d4c08711e6 0x2422529c36f163a) (w 0x25c407d884d172e 0x3e448a821d14a6 0x2c5a529c91910ee 0xf845d14ab189ee)) (q (w 0xf842ce4b5f8be6 0x294c5dd4b658be6 0x1bd458f813494a7 0x81c10087a30e2a) (w 0x2e8e24a8b3296ef 0x2e8423284690e2e 0xb143b08237169a 0x193c37686f11332)))) (q (q (q (w 0x2d3238bc3bd0b62 0x2ebc3b283d908ca 0xe841008a35164e 0x2cb458f87590e2a) (w 0x1c5c09a8a8516e2 0xef42d8864f0e2f 0x2c9a5d2c37506e2 0x2c9e2de87970742)) (q (w 0x225c5d780f91109 0x17942c24bbb83da 0x3e435089bf11f2 0xeb45b3890b0eb6) (w 0x2c9c5dd8ba50752 0x16c4327836f06f2 0x2e5c42a4585877a 0x2c9e4a8894d110e))) (q (q (w 0x1d842bb8b791699 0xbbc398873312d2 0x14a43d387150572 0x15cc32c8baf040e) (w 0x3f41de85b10c9e 0x3e45934b7992e2 0x1b0e3618704964f 0x2de438a82370572)) (q (w 0x2ebc10385290402 0x3f432783bd0b62 0xe8a5bcc65912e2 0xd5c11b89ed93da) (w 0x1cf45bc823b052e 0x2ebc10382010a52 0xef42d8864f0cb2 0x2d3a11dc97101fa)))))) (q (q (q (q (q (w 0x2fc2da89a916be 0x217c4a98a0306c6 0x8ec5938965107e 0x2c6430482cb0d6a) (w 0x25c407d80f3077a 0x241a1abc5850d5e 0x7f427b850114de 0x4dc11a8b5d0182)) (q (w 0x1d7437a870f1332 0x193c5b388290eca 0x14a61de8b190b62 0x1d641ec865915f1) (w 0x26fc51c8b2d07f2 0x1e5c3c687950dea 0xd5c20a85bf0b7a 0x3f41de85b10c9e))) (q (q (w 0xd5e294858512e2 0x7cc5b68a310af5 0x80411c452983da 0x1d543a886e91742) (w 0x2d341fc846507b2 0x4d437882c50ec2 0xef4294837105d6 0x85c10e864f0b62)) (q (w 0x1a0437645858436 0xd8c09a84f7133e 0x221c41a80fb173e 0x3e45938951129a) (w 0x2d3a39ecb190c9e 0xf8433987518032 0x257c44c8bb90df6 0x1d42593c3631352)))) (q (q (q (w 0x14545b2875192be 0xd8c2da89a9164e 0x1cf44b2883f12a6 0x87458c86b50d5e) (w 0xef42948357042a 0xd5e3278a530b62 0x214c39ec0fb12e1 0x252458e8b9706de)) (q (w 0x220c35a86af128e 0x3e45e14a539286 0xd5c529821d127e 0x14045df82e486af) (w 0x2c44472864106be 0x209c4358b1d0d3e 0x19144334a539632 0x2c5c06082e50c82))) (q (q (w 0x1f3c51f86b90a02 0x25c407d8b1f108e 0x7f41038a5306de 0x3e446e8575175e) (w 0x2344434860911ce 0x236c32788e110d6 0x156235ccb19104e 0x11b427b8b4d0ebe)) (q (w 0x2e6c1f087df1772 0x16c4470886b0b6a 0x2ebc5bb8b248ebf 0x1a4c348875f11ba) (w 0x2344434837f0706 0x195c2d8864f11be 0x239450189a91696 0xe0e58c88270d4e))))) (q (q (q (q (w 0x95a348c5b516bd 0xa6409b82370182 0x1e8c39b86f50e1e 0x2de410085ed164a) (w 0x3f434888dd175e 0xe0c4b880f301ee 0xd8c50189a91696 0x2e44353884711ca)) (q (w 0x21a430486b90cae 0x16c432788df11a2 0x95e58c882711b6 0x15c437482010af5) (w 0xf441ec859b0eaa 0x1d845a683f908ca 0x4d437686f112d2 0x16c4327837f05d6))) (q (q (w 0x86c10b821d042a 0x19cc1f08b4a8533 0xd8c37d89a91772 0x21ac27b850111ca) (w 0x2d2a175c5b511c2 0x3ec34888471406 0xd8c4d48bb501e6 0xa6417586a711ca)) (q (w 0x16d407c88e70cae 0x209c12b821d11ba 0x2354519864f1632 0xd5c46d886911be) (w 0x6a604388f30352 0x95e497854b109d 0x95a14cc37906ee 0xa644b880fb0d5e)))) (q (q (q (w 0x247c2a5884c84af 0x25242a588528533 0x2e2a1abc37906ee 0x24941c1c5b5146e) (w 0x85410e86af125e 0x21c47988d704ae 0x284452742578352 0x10641ec8b6309f2)) (q (w 0xef432787590f56 0x152c42b45ed8b62 0xddc39e469192ba 0x242c2a588488d27) (w 0xdc41ba87168d73 0x193c1de85b10a52 0x2d8c54b8b288dd3 0x1c3c4b48237053a))) (q (q (w 0x2d343b2875d0e6e 0x16c4294840f08ca 0x156238bc64f077a 0x1d8427f84690f0a) (w 0xf6451a8a4f0bda 0x295a2f6c759077a 0x119438b8b4d052e 0x3dc2d887ab0bda)) (q (w 0x8d22f6c97101fa 0x1b243788207058a 0x3dc07e85ed165a 0x1ad4374823b12e2) (w 0xef42d885291632 0x8c438e423b8c9e 0x7f419f8b7c8463 0x13dc11882390746))))))))) (q (q (q (q (q (q (q (q (w 0x1c3c4b487850ab2 0x1d943ae87610e96 0x1ad42078465169a 0x8c62d883bd0c9e) (w 0x17b627f84690ab1 0x17b420c89eb1665 0x1d743b089990f0a 0x1eac11883d9149e)) (q (w 0x2dc459680c10eb2 0xef42d88529026e 0x161410d821d0c9e 0x27aa118c2cb0476) (w 0x119458b84a301a6 0xff42f685858aa6 0x1bbc4cc87610f06 0x86c11886ed0de2))) (q (q (w 0xef42d885290476 0xa6434886b90e42 0x193c35a85250596 0x247c1c189148477) (w 0x16f42c283fc8533 0xef42d88b670bda 0x25a43b087830532 0x85410e821b1332)) (q (w 0x1bb437886ef03de 0xddc07d813512e2 0x1494304864f0476 0x8741c1893e8477) (w 0x214c07d8971042a 0x8ec1ab89490a96 0x1a0430d423b8d5e 0x23742da85f105d6)))) (q (q (q (w 0xff422584630702 0x1bb4378876107f2 0x239c5b780fb026a 0x193c46f88690c12) (w 0xa6658c88270b62 0x2d2a1abc3631351 0x2cea1c0c5430a92 0x23744cc896f05d6)) (q (w 0x4d410e86ed0dd6 0x211c07d8b91070a 0x1a9c47283570702 0x2c6441382990cae) (w 0x236c46a8a330c9e 0x21c0d482570476 0x2eac2c3408791e6 0x169c2b98659043a))) (q (q (w 0x1334268890e8353 0x265a043c0870477 0x1adc48d42578236 0x1ac175c8d50533) (w 0x14a62d98a648707 0x8dc2c2c70b0269 0x1a0635b892a8bdb 0x1a4615f832104ad)) (q (w 0x267c50c826f14a9 0x22444ab896115ea 0x20ec35a832112c6 0x251446583bd1632) (w 0x1a0414c86af0d6e 0xb8214cc0870706 0x3cc060828b14d2 0x1d9437a8135026e))))) (q (q (q (q (w 0x235c5198b4d1632 0x16c423582bf0642 0x236c47188d5116e 0xa6604383830532) (w 0x1e3a374c06b121d 0x267c34485cd09ee 0x15445a6470b8ce2 0x1e3c376875d0462)) (q (w 0x267c34485cd09ee 0x25844b1867106c6 0x2c6441d86b50d5e 0x255449583bd0c9e) (w 0x1adc29489451206 0x239453c870a8463 0x1d7435586b111ce 0x28cc327846b07fa))) (q (q (w 0x8c446d88e311ae 0xa6417585290706 0x257a043c23b010e 0x8c62e385cb0d36) (w 0x2cbc15d86d70dd5 0xf5c3aa87590d7e 0x1645db844f0b0e 0x87432c857300be)) (q (w 0xe0e0c180ea8533 0x1b5e07983d1098d 0x30452a81fd13cd 0xc0c5098a69042a) (w 0x21ac15f811b0516 0x173c3c7471791c2 0xa9a38ec64f0a02 0x26fc11b8b2504fe)))) (q (q (q (w 0x1d943ad87370e1e 0x8042ab8b4d04ff 0x2ebc32c821d040e 0xef42d881cf03a2) (w 0xa9e03584d10c9e 0x23741538691116d 0x21a44738b6f01f2 0x74442388df11a2)) (q (w 0x15da153c609037a 0x2d34389875d12d2 0x16c42aa84f909fe 0x1556268864f077a) (w 0x2c9213fc21d04fd 0x27ac2f284a30ee6 0x11a41e883d508c2 0x155413f8b4d149e))) (q (q (w 0x15cc5d782070402 0x25423d8b9b11ba 0xd5c1c08b4b0892 0x195c35388e51406) (w 0x237c4688869150e 0x7443ef81bd108e 0x193c1de85b1039e 0x9fe304806b09a2)) (q (w 0x13dc280803911c9 0x46c145871714d2 0xa9a1c0c8db0642 0x193c385427f84fe) (w 0xa9c35588e6854f 0x1d7438e88e506c6 0x9fc471846b169a 0x13440358381116e)))))) (q (q (q (q (q (w 0x211c46b85b1077a 0x71c54388db11aa 0x21e04381bd03a2 0x9fe1ed83df1739) (w 0x622153c6591681 0x1eb21c0c2e5006e 0x15564ab8019002a 0x155e23f83cb0819)) (q (w 0xec40fc8a23084d 0xa3c11543b5876a 0x155a115c59b0b2e 0x17242ba455780ea) (w 0x102c01a84048d23 0x10161508b0a806b 0x2582385c90505c1 0x238a38bc6b70d6a))) (q (q (w 0x1c86472871d8d62 0x1adc465473d8e2e 0x22dc32d85b90ebf 0x21c26c865f0642) (w 0x1e0e14886028ee7 0x267a3c2cb1d13e6 0x16e438b47cf968a 0x196c2dc8721010e)) (q (w 0xbb2390c08709b2 0x540d1486781e6 0x1f3c2e2800f04fe 0xb642a58541133e) (w 0x191c3c281f90586 0x16e432f8321168e 0x19c426c865b0b6e 0xddc14c89708347)))) (q (q (q (w 0x1482161c21d01f6 0xd6c58a888d041a 0x1eb4106c3930836 0x152c4d18b1d0f0a) (w 0x253c26682c310b6 0x223c4ab892b1122 0x153c4a2890312aa 0x19c42dc85a107d6)) (q (w 0x68c24d849d0c8a 0x136432d85b70d22 0x267a161c121010e 0x11fc20348f38bc6) (w 0xb0a1e5c0750796 0xb0e39087730d6e 0x26fc54585e515f1 0x4d44b886eb06de))) (q (q (w 0x87432c80fb0532 0x1e14106877c8533 0x211c5b789a3163a 0x235c46e84cd0532) (w 0x234446f886b11c2 0x126c16188db10d2 0x19c40d18645093a 0x48434787730e42)) (q (w 0x16e42d083eb0a9e 0x136432d85b70d22 0xcfc56d41a3810e 0xa663af88b6841b) (w 0x16e40d186af12c5 0x1adc04384d90cb6 0x1c8635588e28587 0x16e40d182c311ce))))) (q (q (q (q (w 0x68e04384d90cb6 0x101a161c49d0765 0x126c5a543cf879e 0xd42ab84bf08ea) (w 0x1d7e26c85b707ba 0x57432382d90311 0x3a45a3800f0cee 0xf6c23a803485b3)) (q (w 0x155c16c849b1696 0x1df403e88e10cc2 0xd605f84d91346 0x2d4405182871601) (w 0x1f41ff84010076 0x29a41c0428780ea 0x191434f8393034a 0xa1c25f84c50c7e))) (q (q (w 0x1d7c34880350b72 0x152c4d1877d01d2 0x196a01ac0bf09b2 0x16e4390428789b2) (w 0x1f7c01a88e7050e 0x71c0d98a87108e 0x68c0e781bd03a2 0x1bfc0b94035810e)) (q (w 0xaa404980a6810f 0x17e41c9869c8347 0xc8457a8bc0839f 0x1a1c1378a7c850f) (w 0xc843388af5050e 0xb6622a8604850f 0x2dfa1c0c75907b1 0xddc178447580ce)))) (q (q (q (w 0x884177466181f6 0xbca110c65906ea 0x112c2c0475f8446 0xf441f9444d889a) (w 0x2a401780a68ee7 0x24162a084be805f 0x265e07d837705d9 0x1a3c2cb836d0b31)) (q (w 0x284622c83e886db 0x136c32f4a138b1e 0x28d6239856c9433 0xe661cc824d0739) (w 0x12aa1cec4f70ad1 0x294e3ca8a378ef2 0xfa252bca130d35 0x270c2614a658096))) (q (q (w 0x163c30149c3821e 0x1dcc25f4a7988b2 0xfa22a8c5250aa2 0x127426184c108ae) (w 0x76c08281488ee7 0x11c0a54a9780da 0x29cc1084adb828e 0x1fc0554b0b85c6)) (q (w 0x165c1138598964b 0x290e3278a42844f 0x2c9e3bb87930af5 0x2ca604982830141) (w 0x2400880eb04d5 0xafc5848a7e965b 0x27de1de89f69613 0x148212fc25f0e25))))))) (q (q (q (q (q (q (w 0x13645674b2f8836 0x2bae0338aea959f 0x1a3433a826f15ed 0x27da52aca550d12) (w 0x14e457949f7899e 0x2b1c26a811d098a 0xef42524ac7857e 0x168c2bc4af78996)) (q (w 0x121c2b64b338ae6 0x7c41774b3b89a6 0x19c3f04b4583de 0x2d1e0d981e5026a) (w 0x2cfe03281b9167d 0x1c0c51c85510331 0x28b42d887970f2a 0x7041d683a711ea))) (q (q (w 0x23b22a8c8e906ee 0x154647485510996 0x14b42f2869b1215 0x1c0410e81990b16) (w 0xbc439987350f3e 0xeb41d481c106ee 0xc2445c865901e6 0x162e4b588ec8a5b)) (q (w 0x14144858b1d120d 0xb5c178817306f2 0x162c391872b12de 0x20141a480cd038a) (w 0x57408481a51052 0x13cc0a6852d1092 0x23e432c84c101e6 0x136427884bf07ba)))) (q (q (q (w 0xc2445c82b309de 0x162e2b488f08a5b 0x13bc276852d8a5a 0x2d4626788ec969f) (w 0xb4439586f30262 0x2d3c47488f50ca2 0x20a41a480cd038a 0x201408f819d02ba)) (q (w 0x3cc45c82b30612 0x2d3e27884ef0982 0x4ec07985510b15 0x14b426081091092) (w 0x5342608b4f0276 0x22e427684ef09e2 0xd2c34489068a5b 0x1dec36a896b067e))) (q (q (w 0x23b432980d50952 0xeac26484db100a 0x2dc2964551874e 0x13cc45c85510982) (w 0x14b627684ef09e2 0x23c4476806b1631 0x132426c84d511d2 0x20a442484c1036a)) (q (w 0xe9c0af8163016e 0x13b427784f109e6 0x58e29688d082bf 0x2d9a296c3dd0ae9) (w 0x260447a86f10ec2 0x14b4474806b099e 0x234418488ff0c8e 0x23b44148325100a))))) (q (q (q (q (w 0x161c2d388f48a5b 0x87417987330f3e 0x15461d683a90cb2 0x1ac2678b190b15) (w 0x154447c458b874e 0xac42c588e907ba 0x20a40e288ed0a5a 0x3cc08f819d02ba)) (q (w 0x13cc45c84c1097e 0x234427684ef09e2 0x227c192880502be 0x2d720afc30902c6) (w 0x192c28081351396 0x1bec424890701f6 0x74458c882902ba 0x23a447888ed00d6))) (q (q (w 0x57c26484d909aa 0x227c19288d1100a 0x22e41d3830902c6 0x23d20afc4ed09e6) (w 0x4d43788761149e 0x57442480fb037a 0x132445c83a70752 0x23a403584d511e2)) (q (w 0x58e26d880509b2 0x20a4158c1c71631 0x2014476806b02c6 0x135426d88e911e2) (w 0x58e1d384c909b2 0x242a296ca990261 0x78c2b445518d52 0x2a662dc8a128b17)))) (q (q (q (w 0x57e0af81630cbd 0x22e40af831111a1 0xc4c0e8813082bf 0x33c28184a482c7) (w 0x16d45a088f89633 0x16841f9846b1206 0x1d841d683a70752 0x7742b44b4f8f3e)) (q (w 0x142c5ae4b5f89c2 0x26b41684b6f8c96 0x2dde2fc86a096e3 0x2de624384d30acd) (w 0x15aa5bfc0fb1091 0x2ddc5e54b9d891a 0x2dde33888ff10e2 0x25e25cfc5f10d35))) (q (q (w 0x7740b34085810a 0x14ec3504ba583c6 0xe925dac5f71757 0x11dc5dbc019001e) (w 0x2efe47f84371777 0x20a25e0c0d905a1 0xea45a04bc582b2 0x12045dd4b41875a)) (q (w 0x17dc2a686a09777 0x2f2c1c98b76978f 0x2dde33888ff10e2 0x3a5e2cbc51091) (w 0xcd458a87cf0a9a 0x5ac0b38247049a 0x2f2633888ff10e2 0xc9418480351009)))))) (q (q (q (q (q (w 0x242a5e7c70b179b 0x23445e48bd18d5e 0x2f3e1b18bce97a7 0x28325eac5b711f1) (w 0x23d4506c3ad074e 0xeac25187770f26 0x2f5e2d08653074e 0x87451eca3d0f2d)) (q (w 0x23e41518205141a 0x16e42db890311ea 0x16845eb84cb11d2 0x136c329830b0cb6) (w 0xd8c192870a97b3 0x952385cbd9113e 0x56c0e7833f172a 0x3ec36a884912d6))) (q (q (w 0x354251852d0ef6 0xeac47f88710ca6 0x227a5ecc671074e 0x13345ec8bdb806a) (w 0x1c2c402831303a2 0x1abc35b890b1206 0x242a385cbd311a2 0x199433887b30cae)) (q (w 0x1a243d9c3ad0756 0x1dc436a896b067e 0x133406a84a90ef6 0x194c15983a70756) (w 0x1a243388bd097b3 0x1d7436788f497bb 0x1dc47484cb07f2 0x196c0a285a100ae)))) (q (q (q (w 0xe9c1d484db0212 0x19c40e74bdf81c6 0x20141858bde839f 0x5b427b88ed17b2) (w 0x2f7419f833502ee 0x1c2c27b8bcf113e 0x234447683a517a6 0x2afa385c8b902be)) (q (w 0x3a5e7c6710726 0x2f4e2b7853d0872 0x15a25eec4e116be 0x1de425484c90a72) (w 0xeac06a896b0e56 0x23d25efc653074e 0x240c47483f70b5a 0x120456a80570eb6))) (q (q (w 0x118c00781450f66 0x15bc29e81a70d0a 0x20142708b5f17ba 0x227c159865317be) (w 0x76428d836302f2 0xcfc19a816d02d6 0x5e61d388ff0752 0x76426a8bd30ad1)) (q (w 0x1a34344867502da 0x69e0bc88ff0a36 0x2efc3d9c6ad1205 0x2d7e26a853d0ada) (w 0x23a42678067162d 0x1f8418980cf079a 0x7740ef819d100a 0x145c0078b5f0366))))) (q (q (q (q (w 0xcec485868909ee 0x20a40b581671792 0x1c2c4788179034e 0x22e41d388ff11da) (w 0x5e646883a502be 0x15345bb86b71205 0x28620d3c6af1216 0x69c007454d864a)) (q (w 0x23c447f86fb0a3a 0x2344320833913a6 0xb2419c816d02d6 0x5e61d2815f02f2) (w 0x1e5a0d3c4790ad9 0xe9616982c98daa 0x115e26084570985 0x14d42a38bd111e1))) (q (q (w 0x131c1f085748e17 0x234432388ff0e16 0x6405d80b7017a 0xc9444f40bb91fe) (w 0x1a2422086868aeb 0xc9417040bb8176 0x2d7e2dc865a8e17 0x2dde0e081cb1789)) (q (w 0x640b489a90f65 0x135426085350a72 0x2efe05b80bd11fe 0x2efc5e2c6af11e1) (w 0x13542734bbf9216 0x19c45df88d089cf 0xb4205dc0bb0cea 0xeac32980d915c2)))) (q (q (q (w 0x1c1c11c4ae1874e 0x1b3c10282a3177f 0x1dcc2da88f51206 0x15c1d385a10806) (w 0x5dc44f81450cb6 0x2cc468833f06c6 0x2dc05e84db0986 0x139c5e286b89793)) (q (w 0x13045e2c1690326 0x2f4605b80bd09b6 0x5dc5e48309028d 0x2f4426d80b70166) (w 0x2ce05d833511a2 0x1caa5e4c4cd1631 0x6ec4b581990e02 0x212444f837701f6))) (q (q (w 0x23b45e2815906c6 0x2f40a684c10a4a 0x2f619a833f016e 0xd8c0bf8bd9113d) (w 0x140c043877a82b3 0x56441480cf1632 0x135447888ed16ee 0x5341d380bd0992)) (q (w 0x2cc40288d1067e 0x57c45c81790176 0x2ce16482ce810f 0x2ee32c85ab1681) (w 0xcdc34f40bd91f2 0x5e632c8b4082b3 0x23420acc33b02b1 0x5fe48388f10d6a)))))))) (q (q (q (q (q (q (q (w 0x241c19dc6a911a1 0x2dde2d0865a9633 0x234444f821d1521 0x5fa5e2c659064a) (w 0x23fc5dd417f810e 0x91c19b8b109777 0x15b44e881e302d2 0x196a0b4c8711776)) (q (w 0x14dc485487189c2 0x2f4e29b855097a3 0x5a45ecc6b31205 0x13845e986a91216) (w 0x57c043817f120e 0x23d43248b5a82bf 0x23425e9c90702d3 0x16d41b5415f82be))) (q (q (w 0x2f7e2da865a97bb 0x2d025f0c5a106d5 0xe924e0cb5b1382 0x2b2a1d2ca0d040a) (w 0x23a45ad806b099e 0xea42da85b71206 0x16844838649074e 0x23a42678a4e97c7)) (q (w 0x28e45ad89030b72 0x2d043cd87a112d2 0x23b45f188f90cb2 0x241c32483a70752) (w 0x201447a836b0b42 0x22e4043817f02be 0x57e0ef856c810f 0x1f844cb848d1092)))) (q (q (q (w 0x16ec3d182a10e6e 0x15fc5a0821d0352 0x23d418a85a10752 0x2f8e5f188ec82ff) (w 0x1ac47a817f11f2 0x2f9629b84d507d6 0x12fc5f3c49b02d9 0x2fa600883df1346)) (q (w 0x2fa44748be511a1 0x21c45c853702b2 0x14c2604be589aa 0x1ab44684be9897e) (w 0x2f9458c890a97d7 0x2f965a787769633 0x14042668bd717b5 0x2c6447888ed062a))) (q (q (w 0x2d7258cc9071172 0x192c28084cb17ca 0x3bc28c856896bb 0x2e940a48145064a) (w 0x23a400a8b5d11e2 0x126c1ef804b07c6 0x4447f8be9098a 0x23b426d810d0012)) (q (w 0x14dc19d890a87bf 0x16e44e089028677 0xcec4788b5d11d2 0xf7c476864b0b42) (w 0x1a94485433b920e 0x23a45ae88f10a6e 0x23e42da85b71206 0x241c1ef88ed0676))))) (q (q (q (q (w 0x21c45c8b19100a 0x304172889e8677 0x1bd44b48133141a 0xf7e1fc87650eba) (w 0x2014267831500d6 0xe9c1d480f3021a 0x3ec1ef4b198c9e 0xea4267831500d6)) (q (w 0x2af21efc64f074e 0x6cc0cd4abd864a 0x15c034808b028a 0x2e3c11c82170dc2) (w 0xd1c1518a9106ee 0x23f4436841311a2 0xc3400280030002 0x1b5416784db1172))) (q (q (w 0x30439b870f0e06 0x81418683a50f2e 0x2af444f82b3145a 0x84458c83df100a) (w 0x91c1948339066a 0xeb41d3884902da 0x24008814d1172 0x16d448185a1010e)) (q (w 0x23d432785b711d2 0x7f4537400191da 0x28342bd8829113e 0x25a406084f70a06) (w 0x1ddc3ae84a91486 0x132c2358b4f14d6 0x1494000853911e2 0xeb41d383ab0752)))) (q (q (q (w 0x240c19d85a11172 0x193c2db88e90b6a 0xd2000c8ed11ea 0x23c44028003862a) (w 0x842002c4d509b6 0x46458c816d048e 0x445f484c50c8a 0xe92045c8f50012)) (q (w 0x227c18a82b301aa 0x193c26d8005100a 0x4644bb400591ea 0x4400084c50116) (w 0x16dc474808707ce 0x22e42d088ed000a 0x13c42778be88003 0x21c45c80050002))) (q (q (w 0x1a1a000c8ed0b42 0x5ec345408b866a 0x22c0b5836305ca 0x173431f86450936) (w 0x15dc5f4889f03fa 0x143278a0d0af6 0x441d683a711ea 0x132c500408b8b42)) (q (w 0x13120a6c3a70752 0x2f14402417b87c6 0x197c4858849144e 0x135429b8539154a) (w 0x2f1432f419b843a 0x227c50588d08673 0xce435c865f064a 0x1abc4684339843a)))))) (q (q (q (q (q (w 0x265c46843a58d72 0xce44028315074a 0x66e0cd88f1043a 0x13644028a6111d1) (w 0x22c0cd84c909b6 0x1e8439b89691472 0xea45a087a30f36 0x447c85a1074e)) (q (w 0x21c45c833b11da 0x23a42d888f48003 0x52045c65b09b2 0x130c26284530936) (w 0x14426c840b0812 0x14476419b8092 0x22e045865b000b 0x1c7a000c8b90002))) (q (q (w 0x290c5ad857709ee 0x5343ae899912d2 0x23d447488ed0996 0x16842da85b71206) (w 0xeb41d383ab0116 0x5645f3408b9216 0x2bbc29b811917d2 0xf9c04588f109aa)) (q (w 0x196432b88f91216 0x4445c80010c4a 0x7642b44001810e 0x194c06a84a8810f) (w 0x28b2045c3a70756 0x240c47a814d0da6 0xeb41d385a10b6a 0x1a6c3c1869e8673)))) (q (q (q (w 0x240c32489c08677 0x241c2d085b911ea 0xf7e1f184c6874b 0x2fa21f1c63f0d11) (w 0x2bb434644098c7e 0x104e29c89a08817 0x13c60ec8b7f168d 0x159a345c0151775)) (q (w 0x545db46b98a6e 0x11dc47f868a8da7 0x1b4e47f86d28d17 0x5ea370c2850c3d) (w 0x14bc4e3417b821a 0x14bc29a86d28e07 0x14c433b84f48e3f 0x23fe1a98ae090db))) (q (q (w 0x23424bbc3251541 0x227c15988ff0616 0x23b4483882912ee 0x268627b85170a32) (w 0x241c1598aa511fd 0x23b44c583a291ff 0xc2c1bb83490542 0x234442487e11052)) (q (w 0x6cc0ee81e703c6 0x25dc44f82b30ade 0x16d43d9498b9342 0x1e7c4d0cb4111f2) (w 0x21242d086610e66 0x2f4432b85390cb6 0x19864c5880511a2 0x26862d089bf1341))))) (q (q (q (q (w 0x1eca368c4cf0da1 0x1b4447647b38b72 0x268437587b311d2 0x212448580fb0376) (w 0x14e429b8aa10cb6 0x2014330862f11a2 0x262c40283151316 0x16d405e88e88c5f)) (q (w 0x23445ec80bd8b72 0x12ac3b889bf0cb6 0x241c414864b019e 0x13dc28b851911da) (w 0x262c402862f0ace 0x18be45c83a70756 0xeac255864f11e9 0x3cc3684661874e))) (q (q (w 0x1dec37a83e1098a 0x1b4c47680cf0cc2 0x13dc35989070a22 0x23e42db88e90ace) (w 0x7144df85a102f2 0x1986192880511a2 0x1984414851b17c5 0xc94402871f0ace)) (q (w 0x16840bc88f911ea 0x78c1934661937e 0x1b4438f856c8da3 0xd2446846d18c5e) (w 0x1b5416786d11052 0x28b432882050f2e 0x23d4330889f0566 0x5e447c85b711d2)))) (q (q (q (w 0x18bc45c83ad074e 0x197c18485a1137e 0x1b461bc82f08cc3 0x57a330c6610cb5) (w 0x1f84424815f8a7e 0x8dc39b8065132e 0x8745a082a30f46 0x1964192880511a2)) (q (w 0x274442447b38612 0x22e446883271522 0x2d043d18737113e 0x197c3d98659043a) (w 0x1984382865b0b42 0x1ece5f5890b1172 0xc944028b5116cd 0x23d4516889f0cbe))) (q (q (w 0x1ecc47c85b711d2 0x19843ad878d0cb6 0x23a2330c3ad074e 0x19642dc817f00d6) (w 0xc9440288d106d6 0xd2457088ec82ff 0xc9c0f188d11052 0x227c15984f70612)) (q (w 0x159c2b6817f1172 0x240c5ef88f90e3e 0x2a8445c862f0cc2 0x20a426789a482ff) (w 0xea427b851311da 0x13c42b4462f874e 0x2a9445c8b6f1052 0x1d744cc87650dea))))))) (q (q (q (q (q (w 0xe9c0bf846307ea 0x18bc476806b0752 0x2d440bf846300d6 0x13c624d8be887eb) (w 0x20a432f88ff0ae9 0x15422bac4f70a26 0x126c468800110da 0xfd440288ed0aea)) (q (w 0x154633d88b911d2 0x196c1d2c3a517a9 0x23e424d8b608c5f 0x154431786618cb2) (w 0x23e22a8c67b1172 0x8dc05d82150b3e 0x1d943ad870f137e 0x16cc152806907ee))) (q (q (w 0x114448188e90fc2 0x1a2c239847908aa 0xe9c1d485510da6 0x2a940bf84631172) (w 0x1d744b481688aa3 0x1f842d9806907ee 0x11cc23c890311d2 0xe9c1d486d30d16)) (q (w 0xe920b4c67b08c6 0x20141fa88e90cc2 0x13d4476865b0aea 0x42a8863d0c86) (w 0x22e40bf81690cf6 0x167c32184be82d3 0x8dc05d821511f2 0x1d943ad870f137e)))) (q (q (q (w 0x1f84152806907ee 0x1154228890311d2 0x1b4c345847308f2 0x118c1d383a90a22) (w 0xe9632d85a1154a 0x23e42cf863d1119 0x26fc11b80bb042a 0xfdc3b2875b0e1e)) (q (w 0x23a43f082a500d2 0x11e422a84511206 0xea4369868b08e6 0xfd65528463074e) (w 0xfd4339849b09e9 0x22e432d85a1074a 0x5a4483817f0002 0x268446840018e3e))) (q (q (w 0x196c338890b0cae 0x2f4c21c84370d0a 0xfdc3ae875b12d2 0xe9c1d485b300d2) (w 0x11f447484631172 0x120c3f084811206 0x626a817f0002 0x28320a6c14d11d9)) (q (w 0x2f3447841698ca2 0x136432f417f8002 0x5a444f817f074b 0x23d40bc879b12d2) (w 0x168445c85b711f2 0x5fc002865e82d3 0x5320bcc5a11172 0x168405d87a11472))))) (q (q (q (w 0x4478816911d2 0xce447640bb9172 0x5e444f80bb11f2 0x4478816911d2) (w 0x22e42d980048177 0x2ec32d84d911d2 0x2ee1a582ce800b 0xf74115819b0b35)) (q (w 0xc2401a414d8b6e 0x145af890282d3 0x153444f417989b2 0x2f43cd8969145a) (w 0xeb40bc88e91172 0xe9c002890311ea 0x2aa002c4db0cb6 0x23d2055c4850102))) (w 0x22c3bb876116ce 0x22e418a88ed17b6 0x201400088f109a2 0x60bc88e9000a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,99512312324121),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,89464347826472361778020357),(23,7674638256168252850309),(24,7969822190145161576581),(26,99512312332313),(27,1351821),(28,1139531664621764789),(32,108203214755541699262603271),(33,140204511314079),(66,4462669916623847844076646281920645),(67,8302034753247350349981),(85,72845344589573134576918664),(87,129660319644891343849947155),(89,107900909315477521983488036),(93,762608847411594596365847904292),(95,99516473909395),(122,65968618583418611683686307851619524633),(124,1148550411634589793),(151,141574247927619700844751997859378682314760),(166,1053969321565954230),(171,1270082716897075218),(172,140202632241307),(175,9408852906269245431953),(177,693275741697858329887904022548),(180,101716973068313),(184,1967611634693308826187292821585932),(189,999917878424838279),(190,328071086113613713493833922336332071444615),(209,72845455265533977341075596),(211,8302034751047723122833),(212,31133566412662354511003656),(231,1148557009375060127),(262,139104999022653),(263,12081004709),(264,11544076420),(265,12080947332),(272,93695551342177711003418671),(275,1071984270166999137),(276,8523224525002509566087),(277,8560329705973257519238),(278,126456052433063),(279,126455515504774),(280,15772401790),(285,109957673066521),(288,2515281252579394438835855339831324),(299,1148519072331612319),(303,307042983687519092713074475045),(308,42041724016742633953750715407327879302),(309,76169374120719644240347284),(317,108203214755541699464142895),(319,70730204146716782342979716),(323,9408979016952738914466),(325,828762948898250902),(332,131953609941046),(339,13208337187768711561271),(344,240186967125648063265830543368),(353,116009349464196),(354,3481897),(356,2924853),(358,11363464596172608667668),(362,128150748948012475185659933),(363,3514653),(364,1144046262788169902),(365,12685090981),(373,131954817900616),(374,11437260579666835849238),(378,139644486975553),(379,124825944559043676800860182),(384,631420148985217471730276384918),(407,19275672131039408277628379748389519372),(408,126035017979635242799349786),(413,9408965509455546138830),(426,309521885896220999690804895773),(427,1139543210634682525),(429,9335106447525834768546),(430,9335106447525364908189),(436,138551150149788),(437,1900769),(438,1148548762434330850),(448,1837524728295251974),(449,8154186043692512592004),(459,628940642055360348704992313486),(460,139650796011678),(462,1013431976445870173),(466,1646776),(471,13423386756),(472,896305396087570564),(473,950348591616016516),(474,626461136084909589234153734276),(483,11953868503918762827780),(484,11953940561512800755716),(485,7969916788280344584325),(486,123708951306390),(487,65289669023569476798447748),(491,1468216364308684806),(492,1468229558850871302),(495,999914579889930375),(497,139102986592444),(500,1035941177416278150),(514,16106528785),(516,138003609223303),(517,76472860116369143634559136),(521,1013428676904345735),(524,15053020595190753755202),(526,923326993851793540),(528,932334193106534532),(530,986377388634980484),(531,119860593524899),(538,1053947328648847525),(550,108203214755541699263078479),(551,1612345298226110519),(555,118761350357142),(570,812120101421584147895967490065),(591,711649014467035166),(594,12544200349672429617172),(598,2531609),(600,93696104703966975753502742),(601,2941239),(603,108505446021268330798006310),(605,1126024166623297687),(627,123709152288918),(632,122060489293959),(659,119688342092277903713206338),(660,16106987593),(662,1866199586675050582155596822396948),(665,8302039248048467902494),(678,1482905),(682,8855419053362740494448),(683,8560262140434175893637),(688,1013425378168152214),(706,89765988985562362099712008),(709,8302034753247350333593),(712,15570755765),(713,693273020434118520414937350149),(714,89464237222579010938388488),(734,13134604256868827963460),(746,8458074324795254058360452026114125),(748,13429788193594314162220),(753,131957301805228),(758,2109588493153420484209160646475784),(759,122060287426631),(769,1080995317645164718),(770,1144046262788145326),(771,1144045712428351662),(787,122060286779415),(797,129359564235807841105625138),(828,1148555905367113890),(832,131947905581121),(840,1884387),(841,1785012994253444884350391602585608),(843,1148550411097399477),(860,1148541614803321040),(861,14351864145614343290884),(862,1135017065582338117),(863,14499438098204019703812),(864,14647012050793696116740),(865,89767095817241578590060582),(866,126033542186047456325828627),(867,14942159955973048942596),(868,15089733908562725355524),(869,9924825742699498405954),(870,93392766444406249623814152),(871,126034354072493372836610101),(872,767561212105432901075004178454),(874,3547445),(875,122059884126231),(878,3318029),(879,3350797),(880,8892402629995650343087),(882,3547409),(883,14352044302795457003554),(884,109956800126985),(887,3449113),(889,3514649),(890,3547417),(893,1139548159443640477),(894,2150158270771006118241827568320546),(895,3547421),(896,3514655),(897,9335065932174169096346),(900,3449129),(901,846776247694598292),(903,3547433),(904,124826092160020613624643610),(905,307042983687519092713074475052),(906,14610298719827390726178),(907,138554572021825),(908,14905446625006743552034),(909,1148536666329440409),(910,131949784735808),(912,131949918953536),(914,314463368744842560120769683464),(915,3121461),(918,2150098843603384418178676142686212),(919,2548009),(923,3547447),(924,130568490055422470280331314),(925,3252549),(926,16913399905),(927,11879620740),(928,80273342496803),(933,3547457),(934,3318085),(936,1144034165945630846),(937,3318097),(939,3318109),(943,767558491468895913001336619015),(944,3481929),(945,2941257),(947,80273342496875),(948,14610298737421724516418),(949,80273342496868),(950,900800198816596040),(951,80273342496852),(953,8486475161387136082054),(954,3416373),(956,3514709),(958,80273342496832),(959,1134987379439861884),(961,1080995317645164735),(962,9408979020254428250318),(963,2892097),(964,1143994578694602878),(967,8458052039456695282286245492465732),(968,1085491219751624864),(969,3481957),(972,2941225),(974,3137895),(975,3481959),(982,1080944183911415920),(983,900819986737045558),(984,75564874335441879479607453),(986,819735405523927094),(987,1035908187637710950),(988,684627416702812184),(989,1013428677374115999),(990,1008886589873487968),(991,810728206269186100),(992,3416445),(993,657604719426961424),(994,1013428677508718790),(996,3383679),(997,34155880939183128199970854),(998,16175128760),(999,1148557009979285692),(1004,7221300425027028199148616990236692),(1009,107598678076773038304034869),(1027,1134992872366907445),(1045,2150098842092411620113824656441348),(1061,84122774044702),(1075,11437661403332273954854),(1078,9408852908469007302810),(1079,126034796825896133218549796),(1080,15571099801),(1081,9408893443614701092999),(1094,1139548160786137292),(1104,32519705015408352836630375904680141983094006906914),(1117,9408979010355870482590),(1129,1144024264971296837),(1141,1144014365272825887),(1143,8892344075504718643407),(1145,9408979020252683141292),(1147,93393799696301145501483044),(1149,3732416506929978754610264835981447),(1152,9408843885324619137198),(1154,1148538315999953094),(1156,1135017063770292289),(1158,14315051745353585434628),(1203,77077913330971473979130015),(1204,3416421),(1205,11363577188362450542617),(1206,1148536666329833670),(1207,3383607),(1208,1785005566613209172068741805162504),(1209,2393542236369772647757286555721750),(1210,140203706269907),(1211,15100977305),(1212,544759509646406076895413289100),(1213,140204713017564),(1214,1139543211641512124),(1215,1148518522441425049),(1216,693272114071808711919443034120),(1217,762606125262424593148619759641),(1218,8707854093673433104436),(1219,119303454654488),(1220,19275672069133640936976286897315938316),(1222,140204712886460),(1223,15503917257),(1224,1008925070632681544),(1225,2548021),(1226,107598678058756989319151652),(1227,93694149349095161534341145),(1228,3416405),(1229,93391917921215851992055840),(1230,1318510146938183532983522861252628),(1231,140204713017532),(1233,1148536665725460615),(1235,846777897163399315),(1236,1139543210634739869),(1237,84931318742799567664070676),(1238,2793781),(1239,1785062519713513823478733091405844),(1240,19275915559573569796066474858350149652),(1241,9334881264245931221140),(1242,9408893424920318804130),(1243,725165861937872960),(1244,725165861937872926),(1245,139102986403949),(1246,1013428676703019158),(1247,3383655),(1249,7969885253736097693849),(1250,107900983300638041969311782),(1252,9335065933273479381197),(1253,2793753),(1254,8458052033411365059301916618956820),(1255,1013428677374115933),(1257,1139548159779184797),(1258,703187724824897537175839735820),(1259,101166009729078),(1260,1135017065582436441),(1261,900818888030887988),(1262,900803494868099096),(1263,101708449873944),(1264,900819987542515766),(1265,93696436785893249061896230),(1266,62870636653085369849487502),(1267,16783369646371238130460163769230327816),(1268,2531625),(1269,2150145892881844370974053398265860),(1270,89765140462371964467937312),(1271,93091568128783305247465492),(1272,5829855727766254919704),(1273,140204713033950),(1274,684626313096658953),(1275,102762421323924269040902169),(1276,693273021504043187489242030088),(1277,93091568025198314727579684),(1278,100617461989524),(1279,2793801),(1281,139102919057565),(1282,93696104730989123407880230),(1283,93696104744503220824875046),(1284,62871706505693199774892168),(1285,11437553318590417379366),(1287,107598678076773038304157764),(1288,1076486768202145926),(1289,1076488417469587590),(1290,89464348029144242762154022),(1291,10920981453923647135782),(1292,1507481),(1293,7010447377619986317336),(1294,101716906410039),(1295,101715026567221),(1296,102762974757773327792111636),(1297,1139534965237235890),(1298,102762273731957281459183645),(1299,93696436745360301518741529),(1300,141572087769837562967040294505719246561288),(1301,101717040627765),(1302,13134536697924534435893),(1303,7379400237759766667285),(1304,2924841),(1305,109956867596352),(1306,8302034751047723458720),(1307,129661574212671980068962324),(1308,3514697),(1309,72845455256526777146785932),(1310,13171443673779413499940),(1311,5172611206760463164503430465314973),(1312,84630378686081858195890184),(1313,102762421323925919114084425),(1314,810733700538114069),(1315,125731532119097580047204360),(1316,89464237222579010938388505),(1317,102762974726248130400378900),(1318,130869356172006858332340249),(1319,99135643847059385736527897),(1320,900818887225417780),(1321,107900909459608654924251156),(1322,5132029052160115058566575663890582),(1323,77078245421930237054738566),(1324,93696436785892698970439705),(1325,109958746939464),(1326,84628054328774576381829140),(1327,51512757470156380170823662293486026790),(1329,103064652760806930554322969),(1330,1035941177416278153),(1331,8633927506343123763357),(1332,851279847052804124),(1334,103366375415941),(1335,9335043392731864080532),(1336,84629862177247794328444948),(1337,828761849185280148),(1338,11363577186163292921881),(1339,15570755737),(1340,1080995317846433966),(1341,107598678076773038438522948),(1342,103366375415972),(1343,104465887043734),(1344,2292130184724515444331334531751956),(1345,19275672138467955724196192034754838548),(1346,84628054252212832960716807),(1347,85768416796697),(1348,12214280217),(1349,140204713033918),(1350,1900697),(1351,128100621516872),(1352,93696104744499372399837215),(1353,127556839211161),(1354,1008916274136948761),(1355,7969822189595405721735),(1356,1085498917473804422),(1357,89464347903043452860153881),(1358,89464679944436779632082969),(1359,15101141176),(1360,1843384),(1361,108203214782563847118676038),(1362,1843257),(1363,6715317451105014849557),(1364,62870636662092569238446216),(1365,102763306749625409194074141),(1366,17613853160286055090968586459025743899),(1367,100065759199289),(1368,4482630425546116066844792238276616),(1369,103064763441275221303656456),(1370,123709756735686),(1371,118760544854163),(1372,7221379649562506678158902086107156),(1373,109960826658825),(1375,1148555359033999519),(1376,102762421305909871135719444),(1377,102766073761236465626906644),(1378,8302007725051778171037),(1379,9371959400527962742919),(1380,623989790068521253647259631772),(1381,107900466719729889510457352),(1382,2576140873485644109582156943425570),(1383,15503794360),(1384,999917877820907673),(1385,65288783413198209519108231),(1386,9335065929974206242976),(1387,129208253546568),(1388,85772108734599),(1389,7969822190145161560199),(1390,1013430327178428573),(1391,69520245219352135872159897),(1393,945824577910340335370110746686),(1394,15101001881),(1395,1126029664986824828),(1396,140203706310846),(1397,812122821762932697843544301585),(1399,1148541614534738070),(1400,99135754527527676485861393),(1401,9371774752393350332566),(1402,631425893227562073486848860322),(1403,102762421346446116274118676),(1404,108203214782563847118823462),(1405,1148541614534836374),(1406,131951059542065),(1407,631420148985217473379543826582),(1408,131953275027621),(1409,628944268906646712829074391188),(1410,107899876279781799720288264),(1411,6494006103054195196039),(1412,855785096552554631),(1413,828761849185075332),(1414,131951059533873),(1415,65288783485255803959713940),(1416,9408924967160610390178),(1417,15570903224),(1418,77077655076553892289593503),(1419,1866199586675050582155596822380552),(1421,2150190453584585897408795909439492),(1422,140204712902846),(1423,119988322814686348131360772),(1424,108203546837467972772864055),(1425,138003206422678),(1426,62870636653085369849487496),(1427,103065206235202130920636452),(1428,52896666541324006669254792),(1429,1333122668064800803),(1430,623979512796935325616924983431),(1431,1008927827197288604),(1432,93696104730989123407650835),(1433,107598678099293235598630948),(1434,140204712640671),(1435,131957301944492),(1436,157906306158329487247986210662206088093716),(1437,1085491220154228896),(1438,139102986404027),(1439,84628054252212832893607953),(1441,108203214755541699464314935),(1442,11437512784544570728483),(1444,1002751380351690879196421210116),(1445,119860593524800),(1446,812120101569158107083519369241),(1449,886403455877045606638934597702),(1450,107598678076773038102446115),(1451,1603345246266916899),(1452,767558489956262898957153460249),(1455,16175005897),(1457,13429788193594314162225),(1458,1085495069048955046),(1460,13134604256868827963428),(1461,108203214755541697383784486),(1462,1333122668064694280),(1464,103065206037019005284663316),(1465,3791284592382776944835789979695616435442204676),(1466,567521727065014302),(1467,1769577),(1468,1085491220154384585),(1469,99135754527527676485877785),(1470,9335043396581295685780),(1472,1053962173398220900),(1473,89464348029144242426421253),(1474,15680200867803912519688),(1475,10367538574575561654280),(1476,2109588493153420475201961391718408),(1477,9408924972660920205478),(1478,855784546461073567),(1480,2576083914037667158376979762454536),(1481,1148557009375445199),(1482,1148557009375166637),(1483,631425893486019173392600809631),(1484,72845418376549429549342860),(1485,1085494517682135185),(1486,8892344075504718184593),(1487,1148555360108077278),(1488,14905446628855839596578),(1489,102762974748767778006278212),(1491,108203214755541699262988295),(1492,13208364209916567396407),(1493,1148548761964372158),(1494,84930876147055783683063816),(1495,2353017036685331531930215423180808),(1496,89464348038151442151014408),(1497,138545176780865),(1498,1148550411231813822),(1500,5132046387553528947709637396234402),(1502,67103352927907749632868498),(1503,15348159474477140574216),(1504,762606126184779812882075762717),(1505,139644688408641),(1507,1148550410023714975),(1508,12544222866020157857817),(1509,626473226634512921529914081442),(1511,1148557008301318303),(1518,16175128801),(1519,16175128792),(1520,1843305),(1524,122060287918215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751149,get4 s2751149 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751149 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1302002c0f305e5 0x1c40a4408b8936 0xc8c00040718216 0x12c4e140bd9432) (w 0xa841d141798092 0x66e29b869a82ff 0xc1a19cc53b1725 0xd8c17243ad8722)) (q (w 0xfde359892c87eb 0x643b744f591ae 0x15464948015001e 0x299c2bac38b0f61) (w 0xaac15482550cf2 0x13041f382c28c5f 0x2040c542c3898a 0x1bec44e43e78a32))) (q (q (w 0x198606780d5104e 0x27c2345c363104d 0x189417846d383a2 0x36c36446298c52) (w 0xe4c021471f8192 0x643dc40438ce2 0x1d6e40a800f002a 0x1c0e288849b0e05)) (q (w 0x520b5c33702d5 0x2a2a19bc47308fa 0xccc12a47b1936a 0x9ce344868504e6) (w 0x15564ab800f0aa9 0x24123d9c82b05a1 0x5ac0d647e18936 0x6b60738a7282d7)))) (q (q (q (w 0x20a608784d70989 0x20ae149845f0c05 0x1a82424c03510f9 0x21041b785e50a96) (w 0x265c5a28af9112e 0x1c144b789bf13c6 0x223c44282a31656 0x7bc2d085b90b6e)) (q (w 0x7c405d48b983e2 0xd205dc64d03da 0x43c3fd48f5863a 0x21a4550887d11ea) (w 0x1d0247cc3210516 0xafc17080b1023a 0x23e41ad8a6d0642 0xa1a47fc1eb1112))) (q (q (w 0x2a02482c1eb1112 0x132443a888f0546 0x21f432f84dd0f9a 0x7bc0e2831d11ea) (w 0x207c3fd88690642 0x8bc3a080e101be 0xb8447f83030182 0x222447c835b14da)) (q (w 0x262e19082bf03d6 0xafc1708a6d01d5 0x1abc43e49a18642 0x4443489a115ca) (w 0x23e41ad88971316 0x241419081eb1112 0x21f428d8a54920b 0x241407287fb11ea))))) (q (q (q (q (w 0xd6c17088ff10d2 0xafc0f5888911f2 0x2a8443e48f98642 0x132432f48ff8d6a) (w 0x262e1908aa0920b 0x26862dc86b1111d 0x8d44d2c5b11101 0x1ac09a86f1058a)) (q (w 0x21f40e881ed03de 0x3cc19089051316 0x268458949c1863a 0x262c43e89c110ea) (w 0x21a447c88930642 0x1ac4f388809343 0x2cb41178acf10ea 0x7b40f789050a16))) (q (q (w 0x207c18181211126 0xafc533826b0182 0x21a418e88f914fe 0xc844d0828b1112) (w 0x21e2135c87903d6 0x1c343798137099e 0xc74060806b16da 0x16e4359888e9383)) (q (w 0x27062d089c110ea 0x10d43a0826d160d 0x1f5c1c380e104aa 0x7140e68841103e) (w 0x22240f581b30376 0x9b44e0865c84db 0xb7c18188f91126 0xafc13582e114da)))) (q (q (q (w 0x268453f83210516 0x1ad4434426b90d2 0xc8432f84e110fa 0x9ac3fd88f91126) (w 0x2cac5188b5684d7 0xa8c55286490b9e 0x9b644785a11102 0x20a23a0c10f0985)) (q (w 0xef42bd47d78a6e 0x23e60f981ed1053 0x2caa4d0c065026d 0x16e444749c18546) (w 0x269443a49c390ea 0x271e26e865a934b 0x27e24d2c5a1134a 0x207c2648879038a))) (q (q (w 0x225c33889d30cb6 0x1c344b786f314b2 0x7c40f782350e0a 0x1fec18989a503da) (w 0x9ac432886912ee 0x1ac4e38874903f 0x207e4bb87fb103e 0x220432c88b910d1)) (q (w 0xc5440f85b7110a 0x9ac43289770ff6 0x17343128b54903f 0xd6c1b7899f168a) (w 0x225c29f8bcf163a 0x7c44cb8a591082 0x25a40f9888903d6 0x8d4382896f0e0e)))))) (q (q (q (q (q (w 0x269440f887500d6 0x1fec18a81ed03de 0x21a4135886512ee 0xc940b487fa83d7) (w 0x207e00187fa8c4b 0x21f413588651432 0x7ac43e862503d6 0x18961b78b3483d7)) (q (w 0x207a420c5f11515 0x207e13588650a9a 0x196c2da826d10d1 0x221440f887d09aa) (w 0x224c13588650cb2 0x16d4136481f83d6 0x21a40f588930cb6 0xf44577426d89aa))) (q (q (w 0x278c2c380f3112e 0x7bc4b789bf05e6 0x270a0f9c1f303e2 0x8d4595806b0546) (w 0x196c2d081f30e0a 0x7bc26a826d110a 0x207c135886503da 0xc943fd88690612)) (q (w 0xc2419287fb1092 0x7ac47f889283e7 0x27020f5c86903e6 0x21bc38341f38622) (w 0x9b607984c684d7 0x7ac43083170175 0xdb62f8836c8177 0x178a40fc33f1375)))) (q (q (q (w 0x220213ac44504ea 0x7ca424c87511f2 0x2b920f9c733058a 0x146c344486f8646) (w 0x22e636a87a29113 0xdb2229c4530add 0x16c447c436d8b6a 0x3540e88a5c91f3)) (q (w 0x136443e87fb10ea 0xc5c26484d509b6 0x212243ec1eb10c2 0x21f432d85a10b72) (w 0x1ca439587930de6 0x21260f588610ca6 0x1c3c503839f1655 0x23e432c87970e6e))) (q (q (w 0x21944408875110a 0xc8c2d085b90b6a 0x1fec26d8a190cb6 0x7bc42482cf14ea) (w 0xc5c32981ed03e2 0x21a443c81eb10c2 0x7bc50b8880873f 0xe7c44781eb10c2)) (q (w 0x21264348729058a 0xc8c43281f31415 0x7bc1848a750ff6 0xe7c44781eb10c2) (w 0x7be2d0884910f2 0x7ac430831914e9 0x2d5a0f9c84910f2 0x267c38385cd12d2))))) (q (q (q (q (w 0xb3c44b8b2b067e 0x286418481ef0546 0xe7c44781ed03e2 0x7ac43088790ca6) (w 0x7cc3fd85a11092 0x7ac05d889283d7 0x1fea05dc8691092 0x2ec43481f3151a)) (q (w 0x7ae29b85688177 0x1a320f6c48d0f75 0x145c20541ef8bba 0x7ce2f7858683e3) (w 0xe7e0f3848d0ad9 0x2c2205ec0bd1009 0x134c209440b8642 0x17be18989968827))) (q (q (w 0x2a4a1f3c1e507cd 0x16a459047fb8b6e 0x21262d18b52900b 0x1f8a158c4cd0561) (w 0xc5454247e38ca2 0x11d6268847490c3 0x1f3a3b9c0110ee5 0x194c4e647cf8ce2)) (q (w 0x21a62d88b4c90cb 0x17523c7c64f0f1d 0x19443ec45d58c96 0x21d62d38bae8fb3) (w 0x5f243cc32115e5 0x2c078417d83ae 0x169c5d440ed81da 0x212632a884881e3)))) (q (q (q (w 0x1752434c4cf10d1 0xc8456345d58a0e 0x24008838290fb 0x814328857a8707) (w 0x32c5a448818ae6 0x27d440440cb8176 0x9d40c848859576 0x10439642758d1a)) (q (w 0xb3c13e832b015a 0x2814179823305a6 0xacc39b870f0daa 0x9f605d821d0cb2) (w 0x9f41198259059d 0x874159870f0daa 0xa04361823284fb 0x87432c85a704f6))) (q (q (w 0x2b4363427b81e2 0x15ec179802d0082 0x1dd44b4896f05a6 0xacc32887070e0a) (w 0x19642b982e90002 0x2ec10e85a7040a 0x9f401082d2815b 0xba400082b30daa)) (q (w 0x19a424b873884fb 0x183c5b186c7078e 0x228401283ef085e 0x9f43cb857b0af2) (w 0x2b411a8233007e 0x1c64373874d0f4a 0x113c17480010ca2 0x196410e85a70b0e))))))) (q (q (q (q (q (q (w 0x814159827b0ae6 0x2b605d80f10b7e 0x9ee33784990e71 0x19ac1e389eb0e71) (w 0x10bc3b487130e76 0x125448642818176 0x19bc13d87390d76 0x183c12e80ad0502)) (q (w 0x15ec2bc83ef085e 0x4328827d0f2e 0x3c42df844f05d2 0x161c11a803f0466) (w 0x15cc32c821d0b4e 0x82c169425d8176 0x87c02c823484f7 0x129c4d682cc8503))) (q (q (w 0x1a1434384f7067e 0x2c0ec816c8657 0xdc108818f0322 0xb9434685dd031f) (w 0x1904339867506c6 0x3040678661104e 0xfbe28d8826878f 0x153440180cf078e)) (q (w 0x145437d43c791b2 0x10ac4f544998ce6 0x21a456184a507aa 0x28e43bc80c10b0e) (w 0x1e343ca8b7d137e 0x21d42bb81fd040e 0x234446f8573043a 0x28cc327868d0b9a)))) (q (q (q (w 0x235403588db0b62 0xf94134442b8176 0x23745dc859908a2 0x196c26484d90856) (w 0x17ec22488e110d6 0x195c19288030612 0x26344738321116e 0x2354267842a84d3)) (q (w 0x9a42da85b911ba 0xc8440188b70cae 0x239c2248309064a 0x95446b8039131a) (w 0x18f431f86750bba 0x238443586fb0d1a 0x2abc01a403986c6 0x1292134c54d1006))) (q (q (w 0x29f406081fd164e 0x193c26582691366 0x236c46a8a330ae6 0x16842da85b911ba) (w 0x200a134c65d06c6 0x235c134832502d2 0xe427b851b11b2 0xe624c83571696)) (q (w 0x176423887530f51 0x15ec2bb842d0402 0x1d843c981c310d2 0x27dc0358777162e) (w 0x200a0b4c64f099e 0xf1c0b482698a9a 0x1124290854f154a 0x182433d841b0846))))) (q (q (q (q (w 0x23542d08039104e 0x28cc2da88dd0ae6 0x13dc46d88d70b72 0x11d403c817082d3) (w 0x145c0aa88d9150e 0x1eac5a586bb0dbe 0x1c4c2ec84e50f4a 0x112c1ea82070402)) (q (w 0x293c2bd8577085a 0x1ddc3b0879310d2 0x200c26789f7019e 0x234427b81690a9a) (w 0xe441386090cf6 0x23742b988d50b42 0x193c2dc8a330b6a 0x55605d88db11ae))) (q (q (w 0x195437382bd0c75 0xd6c35d88e704f2 0x1a343d286650ce2 0x17342ec89eb0d0a) (w 0x112c1ea82070402 0x293c2bd8577085a 0x1de43b0879310d2 0x200c26789f70eee)) (q (w 0x237c470886b0a9a 0x193c2b9867b11a2 0x17ac2c041698176 0xf4c33888e70caa) (w 0x8042e687130d0a 0x1e4c3cf857b0aee 0x5c62b9867b11a2 0x211a134c4cf04d1)))) (q (q (q (w 0x22dc07980fb09ce 0x200c190806b0266 0x2b0c249854d1542 0x5c43bb86f104d2) (w 0x142446c83c7154a 0x5540b484fd0a06 0x182446b8a330c9e 0x23742d08039104e)) (q (w 0x16e446a88db0b6a 0x556190865e8073 0x2abc1b5803511b1 0x153401c85911006) (w 0xb4c164857a8073 0x250c5c041698ca2 0x17741b0868c82e3 0x14dc26b839e84d3))) (q (q (w 0x4400480ee857b 0xd8624d84c681df 0x15aa1e3c4530ad1 0x1f621f2c4810a32) (w 0x12c262442b92d2 0x174c37e442d808e 0x2ec2bd8579085e 0x114e1ee8ab4885f)) (q (w 0x11c6004806f079d 0x2ab223ac1bb0269 0x2ec56644e58176 0x160605d8b1a8a43) (w 0x1a2ccc0bb0d75 0x2ec35f40078176 0x183e05d89ea8bd7 0x1b0231dc0bb0d91)))))) (q (q (q (q (q (w 0x2ec36346618176 0x19ae05d87188cd3 0x2dca337c0bb0e29 0x2ec37e46bb8176) (w 0x1b0605d8ba08d7f 0x3d2120c0bb0481 0x2ec58f40f58176 0x1b1e05d87b28d87)) (q (w 0x202a05dc0bb0e3d 0x81416946c989b6 0x24f435b89628dbf 0x1ab435789388dcf) (w 0x1ef2373c6e70dfb 0x24dc00c800f002a 0x1c6631d84188e2b 0x1c7e28e85150eb5))) (q (q (w 0x26fc17986370b05 0x127408a84c085e7 0x1ce6066882e8e5b 0x2b2c2bb473b81aa) (w 0x1d4e18f828a8e9b 0x1e9616183e90989 0x11441f485f10921 0x90c12683668923)) (q (w 0x1eae4da86a28f53 0x1ece32983491781 0x8e238cc3b90e31 0x1cbc11b488f840a) (w 0x224e10e8a048e5f 0x225e10e80fb05d9 0x257a450caa1126d 0x98405648f98d3a)))) (q (q (q (w 0xacc44982cf06fe 0x26fc4b787750caa 0x1c1c4b485790e0a 0x9862d38573040a) (w 0x8ca47fca3d0af1 0x27a4167490d84c2 0x194410282b30472 0x26960328236932f)) (q (w 0x26b62e285cb0d09 0x186a4e0c05115a5 0x273649b89c3891a 0xab415785b5044e) (w 0x171412785c70492 0x172c0cd45c98b92 0x26b44ad419b8b8e 0x814328890c93a3))) (q (q (w 0x1602486c5a7043a 0x149a4f1c2b5056e 0x1abc47045278cc2 0x17142e389cd13cf) (w 0x93c12482af055a 0x27ae1de8880939b 0x270e2e285c71385 0x274627b850113a1)) (q (w 0x27c6129824f1201 0x13dc1d187870ab1 0x17144cf89ad067e 0x1a741b788e1052a) (w 0x171c2e5869b0a4a 0x1e1c35a895a8f0f 0x205418e81d109a2 0x118c2458919151a))))) (q (q (q (q (w 0x257c4e189370c36 0x92415682af139a 0x23842e2824f0b8e 0x24661918a188f0f) (w 0x93c34e82531202 0x24062e385cb0d36 0x8e41028697115d 0xa543a389f10e12)) (q (w 0x250c1278249055e 0x1c2603588e1063a 0xcfc35a899f12b5 0xc740e887090746) (w 0xdbc47082950b8a 0x1c2448088148e13 0x171c2e5869d0d36 0x182456b87870b42))) (q (q (w 0x1e1c1278249055e 0x24061c88abe8e13 0x26b64df8b6b05dd 0x1c240cdc19b126d) (w 0x25a44f589288e13 0x270e10282390e0e 0x1ac45780d5162d 0x250c1de81d1006a)) (q (w 0x273450c8814939b 0x153440a49d193a2 0x279c4af49f1915e 0xc744f849e78e12) (w 0x43c18249f1862e 0x24341cd88c90646 0x15341cf88af0a72 0x17244a6829504a6)))) (q (q (q (w 0x250c156870912be 0x27c44f3893709aa 0x23841278249055e 0x253414a89c2860b) (w 0x27c44a185a10b92 0xc1440a806b11c2 0x924157860915ae 0x26f21cdc787049e)) (q (w 0x225c176885901e6 0x8dc1e8870512de 0x232410e83790352 0xe6c457865f0642) (w 0x1354182881500d6 0x250c4f889e7126e 0x924157860915ae 0x25344708295049e))) (q (q (w 0x257c3c385a10b92 0x1ac11c43058e12 0xcfc1a58ae68737 0x512384c5c50b96) (w 0xfa23c3c4c314ca 0x28c450a485980aa 0x168456b894313d6 0x8542e4894d052a)) (q (w 0x9241578609060a 0x270e4708317049e 0x22ba4f3c31d1535 0x27d649489c30a9a) (w 0x22bc19080351141 0x205418e89291386 0xc1411688e113ea 0x19724e1c24f0b92)))))))) (q (q (q (q (q (q (q (w 0x1abc4af869d05f6 0x270c30d848d126e 0xc1415682af045a 0x172c12488e10b92) (w 0x8b62e2824f0b8e 0xbee50a879915f1 0x24dc182c6b711c1 0x255c4f9865b0ab6)) (q (w 0x1a142e3822d0c3a 0x23822adc5cb0b8a 0x256c2ad895f0d5a 0x171c116861d12ae) (w 0xde447c455b8b8a 0x17262e385cb06de 0x171c2e5853f0d35 0x156c35988e08f33))) (q (q (w 0x171c116861d12ae 0x354432455b8b8a 0x274247cc4cf0632 0x23844f88ad7120a) (w 0xc14450855b1252 0x146c34243059142 0xb0a450c5c50b96 0x270e0ee81090062)) (q (w 0xd9a4e8c993059d 0x1e6445083950642 0x81432882ce8f33 0x13dc4e6892893e3) (w 0x23842e285cb0d0a 0x2736182830909a2 0x2742027c04f07d1 0x24da4e8c2050ca2)))) (q (q (q (w 0x172c342855d139a 0x8b42e285c70c3e 0x8b62ad895715ae 0x8b44ad86b50335) (w 0x66e470895f0462 0xef4116c4cf162d 0x7144948231819e 0x2284342883909ee)) (q (w 0x1abc354893712b6 0x172c03588e10336 0x2b5c18283090b8a 0x27420cdc55b1286) (w 0x196444987090566 0x238446488af0b92 0x66c40a8323064a 0x255c2da894d1286))) (q (q (w 0x66e2ad83050612 0x257c4cf87991515 0x1adc356895b126e 0x171c12488e10d66) (w 0xc142e28253049e 0xad4167419b8336 0x93e15c82ee8493 0x94e06a83bd10c9)) (q (w 0xad610383c50af5 0x1982182c06b07f9 0x8d22adc66f0436 0x9f6102857304fa) (w 0x19822e2c3bd1329 0xa3411745c781b6 0xe442e4c1b1009a 0x20722e5c1d9075a))))) (q (q (q (q (w 0xeb6412883f075a 0x172a384c51b14dd 0x14645a545cb8a7e 0x19411c47998a26) (w 0x8141a482cc902b 0xd1c10482cc9073 0x219618f83028413 0x2192015c0210055)) (q (w 0x6fc1d14865857e 0xa7c14d866e9143 0x141c27d87688537 0x24c428d8832853f) (w 0x244428d882c89f7 0xfbe1f788d88a0f 0x19ba124c3450491 0x1c421a2c37306f6))) (q (q (w 0x8ba0cac197032a 0x146c41b4197809a 0x16042c1437b926a 0x1c4610e85888cdf) (w 0x952457c5ff13e5 0x66c1ae42558336 0x23260cd8a6686bb 0x26d221ac19b0869)) (q (w 0x66c1ad48e18336 0x24a60cd8b1486b7 0x2bd249bc19b1605 0x66c57f49438336) (w 0xc060cd8300929b 0x52007c19b001d 0x66c00c40158336 0x21ce0cd88728033)))) (q (q (q (w 0x2f2a4abc19b172d 0x66c0be495b8336 0x257e0cd8a3e82fb 0x9fa143c19b050d) (w 0x66c139427f8336 0x5360cd814c84e7 0x18ba3d8c19b0f61 0x66c19b462f8336)) (q (w 0x66e0cd87aa866f 0x20fa3d5c00f0f7d 0x2656412881d12fe 0x1ed21bac3750cd5) (w 0x1dfa4dac00f0032 0xcdc00789cd8032 0x26324e8c47d08e6 0x543db49f586c6))) (q (q (w 0x1a6a4fcc00f0032 0x543d54a018c7a 0x15cc2bc47ab8032 0x28361c98254940b) (w 0x6c251ec2c11175 0x266082809902d6 0x41600780151399 0x5ae1a083470cd5)) (q (w 0x273640680d5114d 0xb8a51fc1cd0fa5 0x15ea52ac1f903ea 0x3544584a598ae6) (w 0x3643ff4a61902e 0x15f2532ca450fee 0xd744c64a678b9e 0x29be0ec884694d7)))))) (q (q (q (q (q (w 0x95253ac1e3104d 0x2d2a540c38d070e 0x2a9c4004a858a2a 0x38407487b8950f) (w 0x79c3e94a9b8fee 0x544da4aa783c6 0x2ab6281883e936b 0x1c62038c4df00e1)) (q (w 0x45c3de44df877e 0x34c31d47198222 0x11dc2b540c7818e 0x41c0ee81468c77) (w 0x78c2708146955f 0x20fc067881a957b 0x20c4067880c957f 0x207406787f89587))) (q (q (w 0x2408580ea958f 0x20c0c44acb8162 0x95433c85748107 0x2b36246856e8aeb) (w 0x223434284390ad5 0x187a2b5c6710a7e 0xa140d845fb8bf6 0x2b4e2fa8226850b)) (q (w 0x2b5e07288c905cd 0x62479c7cf11e5 0x18a2570c5130a32 0x4d2314c6eb12de) (w 0x1d841fd4ae7975a 0x2bb628d808687f7 0x233a494c9671251 0x182435686e710de)))) (q (q (q (w 0x2bce2fe89f292cf 0x1eaa57ac6110aed 0x20ea57cc5110a2e 0xe341834aff83c6) (w 0x2c0e240856e871b 0x258a584c7750f65 0x2c563548b138d66 0x25ca043c53f010d)) (q (w 0x1cc24b9c1bb06ee 0xc2c3684b099612 0xdc41ba46d18566 0x29ae28d8a6a86eb) (w 0x20fa58cc4e10ad9 0x14745424b1b81b2 0x2c7e4df825c950b 0xb4c0b48723078a))) (q (q (w 0x194c102857304c2 0x196a590c30d0566 0x22f4271c5b709c6 0x11b45784b27918a) (w 0x2cae2da893e95e3 0x1e5c3c6870f163d 0xacc2b982050af2 0x1a7422e8b1c963f)) (q (w 0x16dc4e34b2d8ce2 0xe9e1d384de938f 0x1ddc36a87930fb1 0x207c3ec44df8ef6) (w 0x19cc34447d9859a 0x2d1601c889c9683 0x9722cdc0510b35 0x25a4162879f056a))))) (q (q (q (q (w 0x15cc32787310e66 0x1db25a3c2b3040a 0x2d2600c800f002a 0x2d2a5a6c4ad0599) (w 0x9525a7c5110a2e 0x99c30e4b518bba 0xaa45544b538bba 0xa0e141861c9553)) (q (w 0x169c5aacb471125 0x17e43d84b5786f2 0x28125adc35d06ca 0x2d763c98a058b4e) (w 0xa0a5b0c7290b9a 0xdbc4ce4283851e 0x2d9e30a87b096c7 0x20c25b5c2a11339))) (q (q (w 0x17745b34b6d838a 0xe2e1c58a0c96cf 0x6c2506c51b1319 0xc8c32f4b6f9502) (w 0x2c862d38b2096e7 0x5225bfc6031515 0x2e22083c323020e 0x2c3a5c0c065039a)) (q (w 0x10e44464b0f8646 0x2e3e0f280a8911b 0x2e5e27081e30add 0xd9a5bfcb2d16fd) (w 0x22343424ba18666 0x2e9615987b2911b 0x5b20ffc1ff059d 0x134c22944ef89de)))) (q (q (q (w 0xd862a0836088a7 0x1b42440c5a71101 0xeac30746d18cae 0x183e2a589568757) (w 0x27aa13dc65104f5 0xc5444b49578b62 0x224e32c8892912f 0x1c42486c30d1219)) (q (w 0x193c15a47118cb2 0x27ae3248a66856b 0x2b22bac8c90ae9 0xc3413040ad861a) (w 0x270e29c89c284c3 0x28f2129c4cf04a5 0x4404c4a3d857e 0x25ce07d89728133))) (q (q (w 0x24da533c30d168d 0x193c4d8493794aa 0xbee2d382fa9363 0x1aea58fc5a7163d) (w 0x81412e46bb8c9e 0xcae329832a84bb 0x224a217cb69085d 0x19441304893861a)) (q (w 0x270e26b89c284c3 0x299a04cc4230131 0x194458f4a678b4e 0x976186825c963f) (w 0x1972560c3bd1581 0xd6c3e74b478b72 0x7c44da4ba98eb6 0x16cc2d5894e975b))))))) (q (q (q (q (q (q (w 0x1a3433a8b50975f 0x4da5a8c35d0d12 0x22c25dbc1cd00ce 0x1ca25dcc8ab0f9a) (w 0x2d841664b5d96ba 0x283428d833f0d0a 0x224a5b0c671040a 0xb1412e49939326)) (q (w 0x1d0c1d14bbb937e 0x2f2e21e8684978b 0x8ca5e6c641060d 0x71409842338b52) (w 0xbde17b86ea979f 0x1fda5e8c53b1469 0x20825e9c1cb03a2 0x3c2410c7fd019e))) (q (q (w 0x1cc0a24bd58bca 0x19d4137818e97af 0x63e24c868d16fa 0xe8a517ca2f1011) (w 0x2f66379833f0e92 0x22d25edc0d91049 0x36441a4be39636 0x2f9e199839497cb)) (q (w 0xd8c28d818f0df5 0xa161428396831f 0x20d21cbc34d0745 0x1a1a37dc811019e) (w 0x17c447085dd16a6 0x26ca5a9c6711082 0x9525f5c7f71536 0x1f6259ec35b167a)))) (q (q (q (w 0x1f66102877512d2 0x824166820b0d8d 0x1dd421542098ca2 0x7e40fb83028857) (w 0x144428b85508d8f 0x11bc1fd86f097db 0x20ba1fdcbb700ce 0x5ac1044bef8a36)) (q (w 0xd0c1a6866a8413 0xd3632886de8687 0x2e72335ca6f104d 0xa8411c46df83ca) (w 0x14a452d891a94df 0x2e765ad89a894b7 0xb32047c08f0145 0x2fc611c89e993d2))) (q (q (w 0x7c45f783c70aa1 0x27c25f9c33f0692 0x26fc0564bf58566 0x2fe6192889c97ef) (w 0x23fa5fdc6b71161 0x81432882fb0c16 0x35c12e460b8ae6 0x1dd4162879f069a)) (q (w 0xc3415987310e66 0x17663d385d881af 0x187a3d3c5250ab1 0x2092133c5dd04ce) (w 0x205a5fec8b70692 0xe525ffc8030d6e 0x2242600c243048e 0x1adc5a54c038d6e))))) (q (q (q (q (w 0x2fec44e4c058aaa 0x300e601886a97f7 0x1c3c36a802b0699 0x81458f8a050f2e) (w 0x87415986510b4e 0x2c7e36a89f08057 0xacc015820d13e1 0x2d365a68136841b)) (q (w 0x58a603c349019a 0xacc1a480cd1356 0xac309860a82c7 0xdb4443460b843a) (w 0x12cc078461383f6 0xdbc2f282ed110f 0x26ae10e8b1d13e6 0xb32604c6e711cd))) (q (q (w 0xf042bd4c0b8592 0x159a2bdc5b1040e 0x8146034c0d88e6 0x1c52603c1c5063a) (w 0xcfc5e24c0f965a 0x1d141d14bc592de 0x1ab440d4c118542 0x1ab44674c13902e)) (q (w 0x1ab448d4c159196 0x109c1d94c17923e 0x216c356885e9833 0x246c2d489149837) (w 0x1945c24baf975e 0x1945df4b858e66 0x1f641028c1d854a 0x304e6098802983f)))) (q (q (q (w 0x308645886ad1169 0x2bca58fcb1f0f45 0x9a459e4af38a76 0x1c3c10e827c84d3) (w 0x16bc186860a84fb 0x2cf64c9820c8c17 0x952537c06914dd 0x1a2c44e4c238552)) (q (w 0x309631c89f08d17 0x822613c27104a9 0xd0a110c6690442 0x32c1a14c298cd2) (w 0xd0e15288148197 0x20564a9802b1291 0x2efa615c6710419 0x74c3e94c2d80d2))) (q (q (w 0xc744004c2f8396 0x134c25f4c318622 0xbf434f4c338a6e 0x30d626a85370cc6) (w 0x204c61bc8f511bd 0x222c539894d021e 0xc845508935057e 0x30ee06a89269873)) (q (w 0x30ec61ec9191025 0x231c0608c39115a 0x1adc49a4c3992ba 0x20e44ac8837141a) (w 0x1b54166833f0d66 0x10542d7842f0f2e 0x170420b823d047e 0x8f6102865111fa)))))) (q (q (q (q (q (w 0x237c11e8bdf12a9 0x18e44d8423f9282 0x8142d883bd02d2 0x249c20bc941082b) (w 0xc6c11f84d9122e 0x231c2e089191026 0xa1c4ac423f92ba 0x1f344aa888b0d62)) (q (w 0xc8455089350642 0x231c61c823f115a 0x249a11fc94b12ba 0x222e49a842f899a) (w 0x249a47ec4c915de 0xf7461cc917099e 0x197a61fc8fd1877 0x310631f869f05fa))) (q (q (w 0x14dc6208c3b097d 0x204c4458c3f0992 0x231c4a5823f1232 0x10bc61e423f92ba) (w 0x21bc463442f918e 0x30ee2dc89549117 0x133c19d85b9122d 0xdac49388fd08b2)) (q (w 0x132431f8c4112ea 0x30ec1f448fd8a6e 0x256422c86b306d6 0x2fa417e8b1d0d42) (w 0x237c47e8afb097e 0x241429b84c90afe 0x10bc49a888b1026 0x8fe11f895d118e)))) (q (q (q (w 0x197c26c8417122d 0x10be2e0892701aa 0x105e06a85c1082d 0x178a217c31b085d) (w 0x267c3e7826f16ce 0x9be2c8894314fa 0x24d42178c371159 0x2552217c23f1542)) (q (w 0x196c2dc8941047a 0x35420b891709b2 0xc8445688df124e 0x8fc4ae88c70612) (w 0x231a11ec813085e 0x8f411fca190646 0x196c2dc8c38847b 0x132446f86ad12aa))) (q (q (w 0x1fbc29286de882f 0x8e41d082a10d2a 0x1e5c3c6870f0f92 0x301c5b4883706f6) (w 0x19540358651040a 0x16e44a589171282 0x1684356895517be 0xc8432d88ad11be)) (q (w 0x153c55084d50612 0xdee20b85bf0b86 0xdec49a86af11bd 0x256435488de86f7) (w 0x16f21bdc81306f6 0x27bc2534417877a 0x133406a8130885f 0x8f411f837a8b7b))))) (q (q (q (q (w 0x85c2ad423d918e 0xdee2198078847f 0x142c16887270cfd 0x10ce1a9864d01b2) (w 0x192c06c8b711555 0x15f62d7857c8ab7 0x2dc19a817702c9 0x19cc0458689033a)) (q (w 0x5de38185110ad2 0x1f5219ac0f30265 0x1f7a2dfc1cd0376 0x17062df88470372) (w 0x12fa2e1c055060d 0x14d460645e387b6 0x191c2c686908e07 0xef453d458d897e))) (q (q (w 0x1c9e47b834c8c8f 0x178e29a84d30bc5 0x1a3425485cd141d 0x28d23f7c99912d2) (w 0xfa241bc4d30a6a 0x1542445c451002a 0x14d40d348ad8906 0x231e2978176834f)) (q (w 0x23de2618539023d 0x7fa47ec5371639 0x191425f41ff86a2 0xec41d984be86a3) (w 0x4e41da84c2920b 0xf1c13a81f10c7e 0x6c28d81e31112 0x1dfc26a833f0692)))) (q (q (q (w 0x1e2209cc7ad0d66 0x9d61b7837911fa 0x2bec29b858f12e9 0x1ab4079878915de) (w 0x1cc4414862b05e2 0x1e4c2d683bd0d9e 0xacc10282cf0e52 0x1acc3bf82750ca2)) (q (w 0x196c2dd81390ede 0x135418483230f6a 0x4e63b587ad07d6 0x135432d8a99097d) (w 0xed6359892a84eb 0x1b245b9494391ae 0x27b411c494b8242 0x30224f6c2a100d2))) (q (q (w 0x1c862a786e70e42 0x27be20a86351581 0x28d62a385410f55 0x30ca53dc5b91525) (w 0x1eda549c53712ea 0x1eb254cc8910bce 0x3400b85e716be 0x2d7a555c4db0026)) (q (w 0x1acc44a4b6789b6 0x22543ba8c2a96d3 0x1dac50a86b30e0e 0x224410e85a90546) (w 0x1efc3da8b670f6e 0xc241928323029a 0x3400b877d03f6 0x1acc4484b678026))))))))) (q (q (q (q (q (q (q (q (w 0x136c5b3865e96e3 0x53455587b696cf 0x4c00680170646 0x2d1c54c4aab83f6) (w 0x4c00680170ff6 0x1fee5b388991556 0x1ccc3cf80f11105 0x5341bc87b71126)) (q (w 0xc9419187bf0f6a 0x5c009800d03f6 0x2a845a386e69533 0x5c3be88991532) (w 0x2a663fd8013001a 0x1dac3db836f1679 0x16dc3df87b516fe 0xc2419283230b72))) (q (q (w 0x5c32f86710cb6 0x136c1258013001a 0x1dac58f80f09557 0x534159834b0f6e) (w 0xc9419187bf0f6a 0x4c00680170612 0x536555889503f6 0x22540a68a7b16e1)) (q (w 0x1df43fd8a991556 0x536009800d002e 0x184c09c8c0310fd 0x1efc0a6876d0efa) (w 0x340098a19064a 0x284c2624139802e 0x152c08489f30ff7 0x220a53dc4db0cb6)))) (q (q (q (w 0x29ec24f8377167a 0xc240a6877d0ce2 0xc8c3da83250f7e 0x5c009800d1432) (w 0x27c44414a7b8272 0xacc54887310eea 0x1fec34d4a998696 0x212c38d854b0c7e)) (q (w 0xc2426d8a991086 0xc8c3da83250f7e 0x2a3400b8013001a 0x87432c8a7b112a) (w 0x286419187b50272 0x4c00680170efa 0xdac43f4139829a 0x1ed419189d6829b))) (q (q (w 0x43c009800d002e 0x4c00680170f6a 0x226435688908ff7 0x1dac5ab876e9097) (w 0xc2c4258bdf0f6e 0x1fec32b854d0f7e 0x1df426d81391132 0x1ff4009800d002e)) (q (w 0x1fee29b89f28273 0x11343fec3d307e5 0x171e06485c69097 0x131a4ebc45b0361) (w 0x1a8431f85f707d2 0x11441f44a7b8d3e 0x27be06a89ee951b 0x218a54cc6b710d5))))) (q (q (q (q (w 0x30406a882107ea 0xfd609081f503f2 0xacc3918bbb0e51 0xde45bf88989043) (w 0x27ba555c24b06de 0x2a640a649ef899e 0x2c7e21b8568829b 0x3400b86b30ef9)) (q (w 0x1ab444c4b3d8026 0x2cf444a87fb1133 0x5342db877d1426 0x3400b8a9910fe) (w 0xfd45414b678026 0x13dc0d9864f099e 0x15b443d80f30926 0x14d426284bf0ace))) (q (q (w 0x92e125860505b2 0x109c0d085170ad5 0x17f457782fd1176 0x231c12588fd0a6e) (w 0x1dac09c82511542 0x4c006801709aa 0x2da40fb81fb0b3e 0x16dc3b68aa516ce)) (q (w 0x2a6443f8609029a 0x4c00680170efa 0x7de33b833a829b 0x22620fdcb3d1129) (w 0x944122836716c2 0x2a84184814d0f6e 0x4e41fa8a9910fe 0x1df443d865303f6)))) (q (q (q (w 0x5c00680130f7e 0x92c47988988497 0x7ec3be82450c12 0x4c00680170ed6) (w 0xd8c5068898848b 0x2a6443f81fb048a 0x4c00680170efa 0x18dc29c81f28497)) (q (w 0xbbc42181f381e6 0x25bc4df85ef05da 0xb9419f83a30e86 0x92c00d80eb038a) (w 0x1964555821d0546 0x168412281550f6a 0x2a8418484d50cb6 0x4840a687b703f6))) (q (q (w 0x5c304877d0272 0x7d4009800d03f2 0xeaa0a6ca9910fe 0x7344d041f588ce) (w 0x7ee4dd857683f3 0x26f2122c4d5097d 0x912125c4d70212 0xecc1d882518a6e)) (q (w 0x301438a42d9829a 0x109420e842105b2 0x1e2216cc609029a 0x127a16cc2d90d5a) (w 0xb645a543f58a72 0x53420e84250842 0x14f40ee80988ad7 0x14f62978be88133)))))) (q (q (q (q (q (w 0x18162aa800f0ad5 0xcde23e83370032 0x15a41e3856f0a62 0x1bc047478989ba) (w 0x11e424187509133 0x156e1a9855a9343 0x26644b485c50945 0x161411c45c58c9e)) (q (w 0x12c610e84b08b0b 0x22a119c2a30465 0xbdc09a49bb8a86 0x1312111c05b0446) (w 0x2ec222ec45908ba 0x166c11549bd80d6 0x166e1f087c48457 0x6223e2c57302d1))) (q (q (w 0x5b2506c0b1016e 0x8143e244ed89da 0xcfc31a81fa8f8b 0x26644b488f90952) (w 0x14bc04541fb8ca6 0x132c5af891e9507 0x8744e24a998992 0x27162d385731102)) (q (w 0x27c44e283c11041 0x24ba555c6590566 0x13645af4a999532 0x1e9629c87a4967b) (w 0x1a6c17e858f15dd 0x1a825b0c5370d3e 0x2bec1288a1305fa 0x271c5b0863f0812)))) (q (q (q (w 0x2d86550853709aa 0x9d45b3c6b31161 0x2bec45982fd0d42 0x135431f84090ce2) (w 0x9d6550889d0a6e 0x1ac5b4ca65162d 0x133c52884f70a32 0x16e445285671146)) (q (w 0x180c54187ab0902 0xe3c17e845d0376 0x240434f869b108a 0x277c44e8b6104ea) (w 0x13541748aa10646 0x9d61b58aa50a6e 0x9fe13f83db001d 0x15a42b784810a65))) (q (q (w 0x1aa438d88b48a67 0x22cc2758a1917f2 0x120423b8af90f56 0x13840c981dd0a66) (w 0x14ce3548bf889d7 0x77427084eb0f75 0x240635288b489d7 0x28645fc84eb16cd)) (q (w 0x4ec22884c496e3 0x2ec629a83c70ace 0x21620f85190109 0x26a5ddc0e30289) (w 0x4f401d409b8526 0xa4e35488b4827b 0x10e42b781410279 0x1a1416d843f088a))))) (q (q (q (q (w 0x16d4610413d8d12 0x15bc09d856107d2 0x19c431f88710012 0x2ec446387ab027a) (w 0x22cc44e84e11432 0x5042408c208283 0x1eac09e8671113a 0x138450c8bb1118e)) (q (w 0x16e461041419166 0x1eac09e86710282 0x21c427088c71762 0x4f64598a19113a) (w 0x50641b813b0799 0xf441f081a91155 0x1f6c26282a100d2 0x14d418481e70276))) (q (q (w 0x11543fd8c2085b7 0x228c16d8b190f22 0x4f457c85350282 0x21bc50c889d1136) (w 0x4f645484e11166 0x22c425f89751201 0x2c643c8845108aa 0x4f4270853505b6)) (q (w 0x4844ef8bf91152 0x25bc4338aee85b7 0x8dc3548705116a 0x111645583e9043a) (w 0x1a422285b516cd 0xddc45185a10542 0x1acc15e88b0888b 0x1f6c35488b5027a)))) (q (q (q (w 0x2dc442282db088a 0x4841848bf913be 0x4f4438800909c2 0x2fe216dcae51146) (w 0x22c4222cae50d66 0x4f443882db0b72 0xb6e354889c827b 0x197a2b0c5371169)) (q (w 0x14d457c88b30a66 0x1582299c56109c2 0x79c56642db85b6 0x1a34138808890e3) (w 0x12042ed8447172e 0x14d459e87ab075e 0x22cc438813d118e 0x3084270853305b6))) (q (q (w 0x2262b0868f113a 0x286431f813b0981 0x13842b38569111a 0x1acc45942718112) (w 0x9c6458889d04e2 0xb6e45884451165 0x16ec3df849d0b35 0x28640a0817b0cb6)) (q (w 0x138413882db15f2 0x219a09ec089027a 0xf4438284c512de 0x5ee0d482370283) (w 0x1684451821d00d2 0x2f7c32d8b3d1156 0x2fe44ef82a106ee 0x2a9442287db1432))))))) (q (q (q (q (q (q (w 0x48409e84eb073e 0x22604488a909c2 0x2f9a09eca010b3d 0x9c64f98a8b0a96) (w 0x196c32e84db064d 0x11160d0856c85b7 0x197c13ac275064d 0x1eaa275c4d50112)) (q (w 0x147428a8a351726 0x1a6413887ce8a67 0x2fec4534271946a 0x18e4521456189d6) (w 0x1e6c39b899905de 0x8742cfc0f10f46 0x27cc45585e50cb2 0xb6c13883110b6a))) (q (q (w 0xdbc45488a51136 0x19c413984f7113a 0x2cf44ed88a310c6 0x13ac45388b30ac2) (w 0x1ffc4ef8a1884e3 0x1ac18e82b085b7 0x208c13882e905b6 0x2cf429988a314a2)) (q (w 0x19c443182730ac2 0x229c44e88b3114a 0x176c5fd427189d6 0x1f3c3d4851d130a) (w 0x10c1c788bb146a 0x13ac4538271049a 0x2fea021c8b30d1e 0x97c414424d8bf2)))) (q (q (q (w 0x2ee423285730c8e 0x5cc35b855902a6 0x266437f87930f02 0x140c4fb877b0eee) (w 0x9341ae882314ca 0x228c4ed87ff0b42 0x218c1d28a190cba 0x2294454864f113e)) (q (w 0xcfc21485251516 0x70458e8a350f9e 0x229c59a8845113a 0x9c6459804311fa) (w 0x22a41de806b162d 0x2cd4422889d0382 0x133428182710612 0x22cc02188fd114e))) (q (q (w 0x16dc5bf42b1914a 0xb6e26c8b3d0cb6 0x22943ff8a650561 0x28d43e7835d1046) (w 0xb6c4518863163a 0x167a158c8b30086 0x277c10e83770cb2 0x210445582b10242)) (q (w 0xb6c45189db17f6 0x218c1ae88230a06 0x2a2c2f288a51152 0x227458e8a350f9e) (w 0x23f44538b35108a 0x9c418488b30086 0x2a2c47e88a7049a 0x2272021c8b30086))))) (q (q (q (q (w 0x10c59e824d9842 0x44c48242719146 0x2272158c2c30232 0xb6e02188b50d5e) (w 0x16ac2c38763149d 0x2c0c3d544eb8ae6 0x14ce463879115f2 0x158623b84810f55)) (q (w 0x7642b38a651561 0x2da22cfc1b30a72 0x99a3b1c4f70a36 0xd9e3d483670c0e) (w 0xfa43778a411645 0xebc1d180090e8e 0x6143ed84470542 0x19d419f836703ca))) (q (q (w 0x1eac2ed86850d1a 0xdf43b185670a6a 0x158444e859f108a 0x196c2dd85330366) (w 0x133c52884d5118e 0x22cc1f58043116a 0x9c40358aa50afe 0xb6c45380890ffe)) (q (w 0x77c3dd4271914a 0x14ce0f2856e86cf 0x22ac26a8bdf0499 0x10c16d88a704e2) (w 0xa4c04482748087 0x2b9a044c043113a 0x9420dcc46f0372 0x93631f84091426)))) (q (q (q (w 0xfe2138c53709aa 0xae411f427587aa 0x81c1358b828527 0x196c53c84be84d7) (w 0x158634f863f05b7 0x218407e821b05ed 0x269217bc62d0c72 0x18fc34f459f854a)) (q (w 0x56e0ad81888ddf 0x1d1e3f084f107d1 0x198204dc45f0135 0xe9a02dc06100b6) (w 0x25b222fc3d507a6 0x1154228866192ea 0x136c084808a8ec7 0x147e211851e8f57))) (q (q (w 0x57a020c0410ebd 0x14dc3c244898912 0x101c21f8bca8ebf 0x151c4f9443f8972) (w 0x128a3dfc5f70973 0x27ca069c0d30756 0x19c434f82730522 0x15a40f284908947)) (q (w 0x2b02248c6990ace 0x26641de85cf141e 0x127408f47db92d2 0x1ffe29b84bf15de) (w 0x143223fc47f1131 0x1eb2208c50f0822 0x534448450d8ad6 0x143e24d8a22829b)))))) (q (q (q (q (q (w 0x20722b5c483171d 0x42c11447ad8376 0x29cc18089369047 0x3a42864301857e) (w 0x2bf4586484181c2 0x34e06984a4908b 0x41e0ee84e1020d 0x218e26b852f0ad9)) (q (w 0xdea309c6130299 0x14c40bb437b84c6 0x1eae2a187aa90cf 0x105a015c30d0055) (w 0x134c38144178c9e 0x14f624d853c8e07 0x20e23b1c5470ec5 0x193c3234839862e))) (q (q (w 0x224618d89ee8c8f 0x20a244cc4791159 0x19340ff48298c9e 0x2e005808483ff) (w 0x2712042c4d71761 0xc740fc489b8cb2 0xbde18a82f683f3 0x972330c5470cc1)) (q (w 0xc344cb425d8566 0x20561868814913f 0x26f2452c30d1555 0xef42e248a98b56) (w 0x1f162d387c48b8b 0x2e02180ca550601 0x19645aa48ad8542 0x22d632c8b569163)))) (q (q (q (w 0x1020b1c31902c5 0x115c3c340418cb2 0x836186820c88af 0x6e213ec5a704f9) (w 0x3f411141b980ce 0x10fe31f843e8447 0x22ca0fdc0d503f5 0x2c423c3c81901aa)) (q (w 0x1d043da48bb91c2 0x5c23a0c3b10766 0x642480c48108ee 0x260a482c51b06c6) (w 0x11fa4b6c64d06a6 0x144c2c5447f8102 0x9401081688b17 0x9844fd82351042))) (q (q (w 0x8142b982b3043a 0x260e192865e8043 0x1eea451c9771145 0x1e924c2c539163e) (w 0x77401881490096 0x1e96084824b09ae 0x22624cbc48313f1 0x79428d856f15ba)) (q (w 0x26960f28adc9133 0x26942b78479132d 0x265e26a81e50a36 0x176c4d2c6ad129d) (w 0x159c4458244937b 0x27164fc85350e06 0x263431f8953137a 0x60446e88890d1a))))) (q (q (q (q (w 0x60626a88c70a36 0x12044a786ad11b9 0xf1c0f589f912a6 0x231c28d81810ade) (w 0x2dc3b9418189aa 0x14e42b189790316 0xfa4122456389aa 0x1a1431f85630812)) (q (w 0x146c21c843b08fa 0x10ee20d84d5118e 0x253c595820516d5 0x21544a9837d0d5a) (w 0x6cc0ec853701aa 0x2e5c2b785671022 0x196c4cb87ed0a36 0xcfc550830909aa))) (q (q (w 0x24941b188ab11ba 0x22ae4d289528ac7 0x27e43b1853511de 0x146c46e85630876) (w 0x6060c084d5118e 0x237221dc4d51389 0x18fc4a9843b137a 0x604444868d131a)) (q (w 0x60628d84d5118e 0x102425f847d07d1 0x10ee31f841b0ace 0xc242b1c7b311c9) (w 0x265e4c180429113 0x2a824dec5b906d5 0x48416582e9064e 0x53c12d823e938b)))) (q (q (q (w 0x5cc4c4899d05da 0x6dc194896f05ae 0xe54391872b100e 0xc24444820511ca) (w 0xacc174890712b2 0x20f406c885d0ca6 0x1004509425b86de 0x251c00e825b0cc6)) (q (w 0x1a6c34f84250522 0x13c433b80f30206 0x1eac2c5808b156a 0x13dc21b8763020a) (w 0x14dc44a85691632 0x96e40c892d09aa 0xca63d987751821 0x1fcc185880706ee))) (q (q (w 0x79c41e88e510ba 0x96c0d981e303ba 0x96e1598819125a 0x2c5a2c5c7630ad9) (w 0x2474267806b0d7a 0x17bc0af885c9113 0x1e8c03287370fe6 0x9141e885870352)) (q (w 0x196410e863f0546 0x254419d89610ae6 0x22244e389bd128e 0x1684472853709aa) (w 0x24b4550830906d6 0x106c211852293b7 0x6cc27b856513b6 0x27be496883d019e)))))))) (q (q (q (q (q (q (q (w 0x124460084011869 0x2dc148816504aa 0x1a6c34f819d02b2 0x126c278867710da) (w 0x2254082808b156a 0x135429b85670ec6 0xcec2c7865a82b3 0x1af40dc41658d36)) (q (w 0x2bec2d0830901e6 0x258431f836b1542 0x133c24187f30902 0x159c23e891d125a) (w 0x2b9a0cec53709aa 0x16b455080f30612 0x5944a386bd098a 0x21742678067033a))) (q (q (w 0x6cc0f181d91032 0x24743b18463125a 0x1fcc240896108fa 0x13542b381590906) (w 0xb9407583830a6e 0x2419980430422 0x47c6008395138a 0xa440d082fd119a)) (q (w 0x25d409d869f1032 0xd44550863f093a 0x14dc26a84c504a2 0x2224067883c81d7) (w 0x185c2b384f70a32 0x163c184833b125a 0x106c26a836b1542 0x3ac0d985370d36)))) (q (q (q (w 0x96c43788cc82cb 0x84626a8819132e 0x5941ee8b5f0675 0x3ac108853709aa) (w 0x27bc10841658836 0xec121820e84b7 0x3b43bf86a10ac2 0xee0aa872d05fa)) (q (w 0x110c01d89ef1199 0xffc20185670a32 0x84409089d1137a 0x18fc57d8aa1083e) (w 0x14dc0b2840906d6 0x96a01dc0eb09aa 0x217408f819d15c2 0x2d8435088cd0342))) (q (q (w 0x2bec01d83e91426 0x59431f840906d6 0x14dc26a841b01d6 0x166a01dc2110242) (w 0x87417289510c8a 0x3ae2c2897103fa 0x1ffc0238009079d 0x133c48e827f079a)) (q (w 0x168403282a101d6 0x27141bb804306d6 0x2254466831301f6 0x6cc49682110242) (w 0x135408287630ada 0x1bba023c85d0a6e 0x14dc1e685e305fa 0x8dc10f83aa81d7))))) (q (q (q (q (w 0xee44cc82c5094e 0x2c5c37686f10406 0x24742678bb7115a 0x2a845b0895101d6) (w 0x6cc22489590b42 0x2a9429b87630ada 0x84403281210f0e 0x55445986530542)) (q (w 0x1fcc023865b09aa 0x7940ec8183030e 0x41447287630ada 0x14dc26a8513125a) (w 0x2a0c291404789ee 0x9fc12240eb89aa 0x1a8431f867704e2 0xdac55082fd0d3e))) (q (q (w 0x11c29141658a6e 0xdac30b82da830f 0x33c47281c513b6 0x1a6c34f892d0522) (w 0x61c211849b0cee 0x20f40758165119a 0x135444a84f7008e 0x15a2023c2110a6e)) (q (w 0x14dc26a804702b2 0x15a421b856c808f 0x14dc023803b02b3 0x85c614403b89aa) (w 0xbb459883a30436 0x1bac379896f0e92 0x7403282a11302 0x44c0ef877f0fe6)))) (q (q (q (w 0xc4c0d9890712b2 0x2e42c6404781e6 0x195c5f48047023e 0xec4b288cd06f2) (w 0x2e626a865b0242 0x133c4c086291671 0x10b4203891d00d6 0x33c090885d023e)) (q (w 0x59607988cd0626 0x12f40b28119008d 0x15b40d980b9093a 0x23341bc865709aa) (w 0xfea023c03b12ca 0xf744b0891d099e 0x2e61e884d517be 0x2e44a881a9128d))) (q (q (w 0xf4418980650542 0x161c2b989468173 0x225c10e87330f3e 0x59601d89650cae) (w 0x5944a883dd1111 0x2e43f981df10ba 0x25941bc81b307a2 0x196c2d083130076)) (q (w 0x18fc02340b989aa 0x15b405c84c5048a 0x11e06788cd09aa 0xc2c05cc3290fe5) (w 0x265c0f382b3100e 0x25941bc80471032 0x15b40d9883d0076 0x11e47288cd09aa)))))) (q (q (q (q (q (w 0x1da41d5805b04e9 0x18b424a84971096 0x1ab4472405b899e 0x61e2d8888e82cb) (w 0x26143dd84510209 0x774270824b0f56 0x83e31a8a36833b 0x157c075843d008d)) (q (w 0x2a8419181e30276 0x188a023c4f7125a 0xe8c4a882950b6a 0x25844b787451126) (w 0x6dc35687230eea 0x110441e88070f66 0x218c29a81050a32 0x239455280471632))) (q (q (w 0x217401d8965070a 0xc8c46682b3033a 0x2a8419288b3125a 0x6cc0f380b8808f) (w 0x2e5c2b7883d100e 0x23942708aa5008e 0x217401d8965070a 0xc8c46682b3033a)) (q (w 0x24b455083251166 0x25842408104808f 0x2e609d81651506 0x1204075c6ad12c1) (w 0x2e42b4852f020a 0x2a8447284e1010a 0x2e6023803b12ca 0x3cc41e8b0905e1)))) (q (q (q (w 0x846159808b15ba 0x844082847701d5 0x2e42ae84370aca 0x195c1c2892d008e) (w 0xc9446688e51166 0x67442e8aa10646 0x1384552803b12ca 0x1de03b8bba808f)) (q (w 0x2e603281cd0bd9 0x416356803b12c9 0x4140cec9bd12c1 0x13140798970820b) (w 0x21743dd85390366 0x13ac392846307a2 0x251c35e821d060a 0x2f7c1b589510b42))) (q (q (w 0x2064267806b154a 0xde432b84d5008e 0x41448e803b12ca 0x28e43568961125a) (w 0x3aa108c03b12ca 0xec4b284d517be 0xbbc0f9885c81d7 0x8742d5889705da)) (q (w 0x1cd43d080eb12a2 0x259432b83790422 0x41448e84d50076 0x3ae0238819154a) (w 0x1dd41a680d104b9 0x1ccc3cf82c50e62 0x3ae07588e4820b 0x10543bd86371499))))) (q (q (q (q (w 0x133c06a82051122 0x26644b48ab883e7 0x7cc0aa80428423 0x247407588cd154a) (w 0x251c26a80471032 0x26c2023c19d125a 0x1222075c9af0c6e 0x5944b2419d89ba)) (q (w 0xbea01dc0470076 0x2082023c21d0cb2 0x19a41044165878a 0x125424b83a68413) (w 0x2d6212dc4a5094e 0xad41d54271870a 0x293c31a82f70896 0x25a43b08ac110d2))) (q (q (w 0x1bb437885091332 0x16c40e28137162e 0x7ca13ac06b077a 0x31c1c042958636) (w 0xbee31a8a4285b7 0x160a182c0f50689 0x308a194c5e90432 0x76456243458556)) (q (w 0x2260448aa086a3 0x22445386b50085 0x298c5214043913a 0x1304262849307a2) (w 0xe0620d851e8113 0xf621c1c07f1475 0xfe41fe87590896 0x2f5a063c123018e)))) (q (q (q (w 0x1841fe40e381c6 0x7de21181f68247 0xe9e08489d7169d 0x205a027c45b009d) (w 0xb421ecc83b019e 0x36415983491336 0xfee33b869e85a3 0x19b415c837f0661)) (q (w 0xcc6281892c8573 0x9da1bfc31f0601 0x1adc4a243fd83fa 0x27c372876487ff) (w 0x27e033846f15d6 0x1432149c2bb0525 0x1552200cb0b01be 0x15b42db847d03ee))) (q (q (w 0x20dc26e853706d6 0x107e2a081f68807 0xacc1a681650f89 0xacc082889282cb) (w 0x104e209850c820b 0x10f613f845d0cc1 0x1432045c5410115 0x22ea220c11d022a)) (q (w 0x148c381445b8a6e 0xf6c29a84608913 0x106c21184888923 0x10c52287388913) (w 0x14f41e680148937 0x2de225ec4d3023a 0x256c021451f8a5e 0x157e2a688188abb))))))) (q (q (q (q (q (w 0x15862808505105d 0x202a2c1c9ff0949 0x29dc40c458d9296 0x185e26a88c68bd3) (w 0xfea311c03b1275 0xf8433043fb8a62 0x120c2b746298bfa 0x69c4da85170cc3)) (q (w 0x146c346466d83ce 0x1f8c19f8bfd0b9a 0x8e438389690d9e 0x185c33687dd00d2) (w 0x2302336c20509b6 0x1ebc33682998532 0x16bc2bf85b7164e 0x233415188bf0612))) (q (q (w 0x277c46588b70d66 0x136c32d88c30242 0x2a1c0fe87088b6f 0x1c3c5db839b0182) (w 0x2bac46687650dea 0x10c26785af0d66 0x19b6151880103e6 0x12a4434863515e9)) (q (w 0x1bc44cc89690ec2 0x2a1c0e281370dda 0x193c2d7818f104a 0x7cc02184cf00d6) (w 0x1fba377c8c31002 0x4dc58b86ed09ee 0x69c5d647098c9e 0x30416e87090366)))) (q (q (q (w 0x16bc30b86ef0612 0x135402184cf00d6 0x7cc45b866d0fba 0xb7646183091002) (w 0x230416e86b31199 0x7cc45b8043006a 0xc2445e87af1002 0x190c11542dd9186)) (q (w 0xf8429a859b098a 0x22fc16e88ca8457 0x13644c742dd8b6e 0x10a16ec2dd0b6f) (w 0xb74550454d8a9a 0x55402142998532 0x19b6356892e85bb 0x2522377c53915d9))) (q (q (w 0x305c46a47398d5a 0x1ce446d4759852a 0x19b446b47398eb2 0x1ce660980430e72) (w 0x236c46b829511a9 0x196c5b087388eb3 0xa64437898b09aa 0xa544954739938e)) (q (w 0x21bc4e388171236 0x2c5a3c3c043128a 0x1e8628580cf038a 0x1ce426a81550f0d) (w 0x253449b41558532 0x100407381ad021e 0xc840a688171046 0x23d447141ad857e))))) (w 0x20a20d6c1ad1272 0x1e4c28084cb05f6 0xbee39587790e52 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,99512312324121),(2,93697322468299567371010086),(3,1805979735667294212),(5,68009641239055924328562821),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,2576153253188748146221171691937845),(21,486445391383289909),(23,7674638256168252850309),(24,7969822190145161576581),(26,99512312332313),(27,1351821),(28,139104395632704),(29,16913277052),(32,7261870192367526728186649626689543),(33,1474612),(35,33249260523575838853472304),(39,126457260597391),(45,267917366081851534907446259885672749303423917843750916),(56,68009493773203469805756551),(59,65289410570969868984828037),(65,56825896815999337094086789),(66,1013430876330467481),(67,9408852908468805558429),(68,36890458254918344791048843449365725209),(69,140202431152278),(71,62870046294216368882516103),(76,8301967165713808564359),(77,131402243891334),(79,18777455028960228797898645005754572812),(85,72845344589573134576918664),(86,108202661339683947196882988),(87,129660319644891343849947155),(89,107900909315477521983488036),(92,2109588495873798771286550450978833),(93,15089819494550180372486),(94,548888),(95,99516473909395),(99,3657463786973103314387329370848929339878318086),(101,2150098845719558013830939430526982),(105,462803294968578417144156475555498315423750),(107,11474338740137988890653),(113,65287897924442826694860933),(117,17282012686477014779928353361143037972),(118,98966516727957),(119,98966516703367),(120,1612349146651205687),(122,8052809885671217246543738617192473),(124,1148550411634589793),(130,31133566376633557492080665),(131,1013410532143865992),(145,812120101089506725772176596997),(151,141574247927619700844751997859378682314760),(156,1335320),(158,9408911461311678300326),(160,735403486687817724713964593190),(166,1966243),(170,131956899323958),(171,1270082716897075218),(172,1013431976446238880),(173,56826413324834500674486412),(175,9408852906269245431953),(177,2352999700989981488929754174398486),(178,31133566480216348921602068),(180,2109620692288900960889202582781972),(181,14905446628856040955950),(184,119860593524836),(187,1139534415682822360),(188,7969822202789545189511),(189,302206633091305193239576160383526664192008),(190,4888607949871400943553112620277895),(191,96716463925156082222366737),(192,1139537164662710374),(195,89464237222579010938470408),(199,1139534412930850964),(202,1022575346901097381969671741463),(203,126455515504783),(205,77078245444448234050519202),(206,1148541613527785617),(209,72845455265533977341075596),(211,1013428677307007121),(212,31133566412662354511003656),(214,8855477610052092076144),(220,18777455028960228797934673253017763857),(231,1148557009375060127),(245,1148541614803320992),(246,8892344072202156761233),(247,1139543211641372845),(248,9335065929974206136480),(249,3726625148993588863001),(250,2292174754193703449684779915591684),(251,1148549861811667163),(252,10330573033780363296785),(253,4650049776204838419509675913482319057916436505),(255,11363757330148387864621),(260,3434459057080132688472545014616032333994704900),(262,93096623288784281955393589),(263,129661574244201025952579604),(264,1032473428561955796015093415956),(265,12080947332),(272,1900524953319499691610939207660619462489658291267838197764),(273,19608202243916197124102777795615334407),(275,1071984270166999137),(276,8523224525002509566087),(277,8560329705424709869750),(278,1866192155408037411030059903516680),(279,126455515504774),(280,2048751176628414366454058640941064),(281,89464680079549716792393764),(285,109957673066521),(286,876598),(287,262463237744594294381683556356),(288,307041168527758110209454997532),(290,123709958013126),(292,93091900318794869966807076),(293,123708346982553),(294,631425288949317887835567227080),(295,93696104730990772742447142),(296,140202833756358),(297,1032472521277227706945060118553),(298,102266259734690),(299,1148519072331612319),(301,56494542842844045061542538519756570630),(302,108209781791927237838544900),(303,307042983687519092713074475045),(304,10957937993567776989237),(307,9335137999663073304749),(308,9335137989765656592546),(309,2353026940507877404984060261113861),(310,122059885166615),(311,9408978989464948220066),(312,767561212105392368128266330137),(313,9335178522162974015650),(314,144296506862987210064686292997679054266388),(317,93091014604860055328292869),(318,8783169758512061568340150786121781),(319,981896882443313314),(320,89464348038151440875855879),(321,1085497268139057319),(322,628940642055373859503874424974),(323,1148557005482795170),(325,828762948898250902),(329,32038969437731422795522052),(330,454910296507981849),(332,131956898971702),(333,1783487581959700529),(335,119688268305299409180672066),(339,13208337187768711561271),(344,8523395679929217835140),(346,13134550210374361849861),(348,15385156547615750807578),(350,1148550411231371409),(353,8523395679929217761412),(354,3481897),(356,2924853),(358,11363464596172608667668),(360,19275530104648536072677763754773184541),(362,128150748948012475185659933),(363,3514653),(364,657599221734449217),(365,252565460565896254307178815494),(366,14497013812),(373,131954817900616),(374,11437260579666835849238),(377,68627683121560512525266279196591964182),(378,139644486975553),(379,3247000785980670287879),(381,765084727047605651275338293284),(384,828762948898046100),(386,3122248622141093839601626577713147928715190297),(404,108203214796074646000910383),(405,42041906553433175445235715178368368660),(407,19275672131039408277628379748389519372),(408,1134975282328608797),(410,84630378686081857726087176),(411,8855450585157538005193),(412,1148557009375469775),(413,9408965509455546138830),(417,89464680084048367275155473),(418,1085469776657268881),(422,11363649243757330972692),(424,8302007725051778162845),(426,309521885896220999690804895773),(427,1139543210634682525),(429,1139514621721690274),(430,1139514621251829917),(432,140202431004822),(435,1013428677374107793),(436,138551150149788),(437,1900769),(438,140203907670242),(442,14905446628856175190060),(445,1207024624592855044),(447,824258247879999636),(448,138553499295951),(449,72845455256526777952116878),(453,1148522919883980959),(454,6752310067929776644246),(459,792301272474860606769944854557),(460,139650796011678),(461,89464347903043452860137497),(462,1013431976445870173),(463,8892344075504449691793),(466,1646776),(467,42041399458570964043330749967222644800),(469,32039670540121858879045636),(470,440756830163169145189180882972),(471,13423386756),(472,896305396087570564),(473,950348591616016516),(474,131949784629313),(483,1013430876934627488),(484,11953940561512800755716),(485,7969916788280344584325),(486,123708951306390),(487,65289669023569476798447748),(491,1468216364308684806),(492,8855139800492855173141),(495,999914579889930375),(497,139102986592444),(498,8892344075503711551645),(499,8301958157414907936913),(500,1035941177416278150),(503,1139532208202579996),(506,8302039216159544344606),(507,138546049089601),(509,140202833830078),(510,8707709976289488240677),(511,131948107014209),(513,9408920465210988560496),(514,16106528785),(516,138003609223303),(517,104465887043719),(520,12839492374438441811996),(521,8855450575808333234308),(522,250093509865237177021543915540),(523,13134563722822712729673),(524,15053020595190753755202),(526,923326993851793540),(527,140203840553179),(528,932334193106534532),(530,986377388634980484),(531,119860593524899),(533,126034501659974903068532756),(534,122060287320199),(535,56498437090246746967971531993240739860),(537,309521886043722871594081992733),(538,105015844151461),(541,75868581696523863821320397),(542,631415314462638734617643073686),(543,626465065462789748402316451976),(544,131953677492356),(546,68010268680583499658551447),(550,108203214755541699263078479),(551,1612345298226110519),(553,127008694296777),(555,569517707814067435283716161684),(557,9408924968809408069794),(558,131406136729750),(559,262474421489152474352848510994),(568,65289669023569476798521479),(570,693273020766173423990835691528),(575,61964864567030738534408327),(580,1135030815048671388),(584,8781663603365007401102),(588,139102919237789),(589,98966515687445),(591,711649014467035166),(593,1148557008100360354),(594,12544200349672429617172),(598,2531609),(600,93696104915636708130070550),(601,2941239),(603,108505446021268330798006310),(604,140204713033935),(605,1126024166623297687),(606,1013422079834775687),(623,103064911087296948749115412),(625,15503794329),(626,2150128559605231334346751075393563),(627,123709152288918),(629,2393579379407613799390024682487833),(630,995397782834733202),(631,1004404982089474194),(632,122060489293959),(634,16912359508),(637,1139532208471277596),(643,9335047906772287815708),(646,131951194325124),(647,139103389311154),(655,1085491220020158665),(656,314470321470415540720478142508),(659,2576128492272046993798198600974340),(660,16106987593),(662,1866199586675050582155596822396948),(665,8302025743848535466129),(670,123709756735623),(678,1253428),(680,119860593524820),(682,1080983771162443888),(683,8560262140434175893637),(685,309511609325692409056575504413),(686,76473782548131926531915828),(687,138550612819992),(688,85770296369245),(689,762647231101605338014045061149),(693,68009641311112967805321352),(698,77075699505508196780597405),(701,13134604253569890197509),(702,107598678099293235464142884),(704,262474420603587145679784525828),(705,12138371980050819481620),(706,2109588493153420475201961391734792),(709,9408852909568317579424),(710,12281610264),(712,15570755765),(713,693273020434118520414937350149),(714,89464237222579010938388488),(716,1751936540138848260),(717,1040455223477944527),(719,89464680084048367409373201),(731,1892553),(734,693275741587137331949958537238),(735,711647910324084761),(736,86871082541081),(737,7342659925882862485639),(738,1032473428561973812063675949092),(739,14647097636781151133702),(740,69521425837985653746557078),(741,631418941572030871144412455062),(746,126035128849273411341033549),(748,14610379814311725465644),(753,123709152682185),(756,1135034661728124952),(757,1769950938648330244),(758,2109588493153420484209160646475784),(759,11437274089914821238809),(765,8892393607403165581487),(769,1080995317645164718),(770,8855419053362740609158),(771,1144045712428351662),(773,4353940564784974323765),(775,9408979020800895238303),(777,17114095718),(779,16980386011),(785,16912449632),(786,140204712386623),(787,122060286779415),(788,140203236458703),(791,631422264494694302494345109649),(797,8892344075504718569632),(803,107598382910852910686052425),(816,8302025743848334164113),(820,1823994134176776196),(821,1013398431139610652),(822,139645560717377),(823,3991994022093203360272890240184331783192592388),(828,1148555905367113890),(832,131947905581121),(837,1139514613868953628),(840,1884387),(841,1785012994253444884350391602585608),(843,1148550411097399477),(860,1148541614803321040),(861,56494340006368608151984496294695583748),(862,1135017065582338117),(863,262470492037476332793191841836),(864,1819512527936503857),(865,14647012062339038109700),(866,126033542186047456325828627),(867,101167352012950),(868,14563311640),(869,9924825742699498405954),(870,93392766444406249623814152),(871,126034354072493372836610101),(872,11437553318590417379350),(873,711652310518341665),(874,3547445),(875,122059884126231),(878,3318029),(879,8892344075504718160017),(880,8892402629995650343087),(882,3547409),(883,139654084689985),(884,109956800126985),(887,1139534415279677597),(889,3514649),(890,3547417),(893,8486204919017993052181),(894,131956428759105),(895,3547421),(896,3514655),(897,123709823770825),(900,2821300177236061059605807082560269325929971720),(901,846776247694598292),(903,3547433),(904,13208364209916567142455),(905,307042983687519092713074475052),(906,1008926177124515936),(907,138554572021825),(908,8264965591174996852832),(909,1148536666329440409),(910,131949784735808),(911,9335047910074916995096),(912,17047617633),(914,314463368744842560120769683464),(915,19275996696640531701629424409501794324),(918,122060287697043),(919,11474343218998134751240),(923,3547447),(925,85765463941141),(926,16913399905),(927,11879620740),(928,65287971693400873659039798),(931,77077507502626044577956040),(933,3547457),(934,19275996696640531701773550594036367368),(936,1144034165945630846),(937,824258249356419222),(939,3318109),(940,109955458179097),(941,981897982155882520),(943,9408979020254428274894),(944,3481929),(945,140202229768399),(947,80273342496875),(948,14610298737421724516418),(949,80273342496868),(950,900800198816596040),(951,80273342496852),(953,1035946674974015635),(954,3416373),(956,3514709),(958,80273342496832),(959,1134987379439861884),(961,1080995317645164735),(962,9408979020254428250318),(964,9408920465212263964832),(967,1032474637598514425730978979908),(968,1085491219751624864),(969,3481957),(972,1013431426018943040),(974,3137895),(975,3481959),(976,2535519103595555746691447169163272),(978,68009678312702350829281433),(979,106393699810843989130215456),(980,103915929854108),(981,14698143897),(982,5829873724570430832665),(983,900819986737045558),(984,9408979019151762096290),(985,93090424349583742737989661),(986,819735405523927094),(987,1035908187637710950),(988,684627416702812184),(989,1013428677374115999),(990,1008886589873487968),(991,140204713058511),(992,3416445),(993,657604719426961424),(994,31133566403655155122061332),(996,3383679),(997,34155880939183128199970854),(998,16175128760),(999,140204712763580),(1003,1148541613326655641),(1004,1032518465439133596883714744340),(1005,69288544868725441439903952752473612308),(1008,140202431152326),(1009,13134568226422339960885),(1021,140204713033953),(1022,812120101642945080629511397444),(1023,631417430082782515724538806406),(1026,13208440776058035019831),(1034,9371981886635228192821),(1039,139102985756733),(1040,11400551763843150684164),(1044,107598235323386772274618404),(1045,131957436235919),(1051,123708951306400),(1052,11363649248705133125652),(1056,1080963426908545158),(1058,16107307057),(1060,13208440776058035019846),(1061,59489605733910268203474826212166672452),(1068,1035941177416278183),(1072,10330573028283274960903),(1074,824258248752439446),(1075,1148557008301678808),(1076,12101519022650443767833),(1079,15100993689),(1080,8892344074404938064017),(1081,1148541615004549255),(1082,287233222680611878931852984328),(1084,1144014922814046358),(1086,1144038012692635783),(1088,1603338098971279413),(1090,109961364504585),(1091,1400679964164792375),(1093,8486484173537817460935),(1094,1139548160786137297),(1097,1396172513494884405),(1099,11437445230550092865561),(1100,9335065929970984558676),(1101,3800484181234002878517),(1103,31435797822529465640943624),(1104,792301272474878625566702166033),(1105,1013419877589385268),(1106,31133566426180850310111285),(1108,89464311009555305910796313),(1109,1144046262183313473),(1110,257518126937719569975123017745),(1111,1148557008704356527),(1112,257522661737839316826541449269),(1114,314467903544966811121168605237),(1116,2941237),(1117,9408924967160140628130),(1123,139103322202328),(1124,851279847053607069),(1129,1144024264971296837),(1136,1148522920622260386),(1141,1144014365272825887),(1143,8892344075504718643407),(1145,1148557009308057772),(1146,99512312406041),(1147,4564094347368889908504461973799046),(1148,1032467685131204875410242707481),(1149,3732416506929978754610264835981447),(1150,140204712927422),(1151,2353026940507877404984060261220388),(1152,1085491219885858916),(1154,76472859940697968619978892),(1156,1135017063770292289),(1158,4685936921012873895984),(1164,1499289),(1172,9408924967159402348703),(1179,9371774752393350267028),(1185,16107151444),(1189,12282175572),(1195,13134545706773861965877),(1199,631422266007381370179618594973),(1203,1143998425575465014),(1204,3416421),(1205,11363577188362450542617),(1206,93091900048575593386844185),(1207,3383607),(1208,1785005566613209172068741805162504),(1209,292180448775620523464566497305),(1210,140203706269907),(1211,15100977305),(1212,544759509646406076895413289100),(1213,140204713017564),(1214,1139543211641512124),(1215,1148518522441425049),(1216,693272114071808711919443034120),(1217,14496997529),(1218,1013428677172789407),(1219,119303454654488),(1220,19275672069133640936976286897315938316),(1222,140204712886460),(1223,15503917257),(1224,1008925070632681544),(1225,1391668913867513909),(1226,54709649410832983379918876),(1227,118757524471860),(1228,3416405),(1229,93391917921215851992055840),(1230,1318510146938183532983522861252628),(1231,140204713017532),(1232,9371959419221404950654),(1233,1148536665725460615),(1234,1080990362929774657),(1235,846777897163399315),(1236,1139543210634739869),(1237,631425892784452860511609348118),(1238,68627683121558699099494753616309706790),(1241,9334881264245931221140),(1243,725165861937872960),(1244,725165861937872926),(1245,120411020058774),(1246,16175079625),(1247,3383655),(1248,7969822193993922060423),(1249,8523409173135913902233),(1251,15503990985),(1252,9335065933273479381197),(1253,2793753),(1254,8264952076524132671509),(1255,1013428677374115933),(1257,1139548159779184797),(1258,703187724824897537175839735820),(1260,1135017065582436441),(1262,900803494868099096),(1263,101708449873944),(1264,900819987542515766),(1265,262474420603564631530274086916),(1266,62870636653085369849487502),(1267,89464347903048400662478873),(1268,10957636226550998532116),(1269,107599010140684363212816420),(1270,2109551357672841624860279863246865),(1272,11363649245956555579442),(1273,140204713033950),(1274,1148557007965823133),(1275,102762421323924269040902169),(1276,1035947774888738918),(1278,100617461989524),(1281,139102919057565),(1282,13134604257418516668452),(1283,93696104744503220824875046),(1284,62871706505693199774892168),(1285,11437553318590417379366),(1286,6936696433976968110220),(1288,1076486768202145926),(1289,1076488417469587590),(1290,89464348029144242762154022),(1291,10920981453923647135782),(1292,1507481),(1293,7010447377619986317336),(1294,101716906410039),(1295,101715026567221),(1296,102762974757773327792111636),(1298,102762273731957281459183645),(1299,93696436745360301518741529),(1300,141572087769837562967040294505719246561288),(1301,101717040627765),(1302,13134536697924534435893),(1303,7379400274594278998037),(1304,2924841),(1305,109956867596352),(1308,3514697),(1310,9408979010355534913694),(1311,5756032705080064180249),(1313,102762421323925919114084425),(1315,125731532119097580047204360),(1316,89464237222579010938388505),(1317,102762974726248130400378900),(1319,99135643847059385736527897),(1321,107900909459608654924251156),(1323,77078245421930237054738566),(1324,107598678058758090038738980),(1325,16107765865),(1326,84628054328774576381829140),(1327,51512757470156380170823662293486026790),(1328,8855247886883912065045),(1330,810733705034899477),(1331,11474338740140002172981),(1332,851279847052804124),(1333,9408979012004332454045),(1334,103366375415941),(1335,89464347903048401199333393),(1336,84629862177247794328444948),(1337,828761849185280148),(1338,1013398437112578076),(1339,15570755737),(1341,631422266302677904593914085510),(1342,103366375415972),(1343,104465887043734),(1344,860288145685758111),(1345,123709756735638),(1346,1139532215585316928),(1347,6715317487940734992405),(1348,12214280217),(1350,1035942826683719814),(1351,128100621516872),(1352,93696104744499372399837215),(1353,1148548761964323014),(1354,1008916274136948761),(1355,7969822189595405721735),(1356,1144046804959764569),(1357,6678405983748827086872),(1358,89464679944436779632082969),(1359,15101141176),(1360,1843384),(1361,108203214782563847118676038),(1362,1843257),(1363,1013398437112283152),(1364,72845455265533977341075592),(1366,9371648620262064889941),(1367,68010047175525681025196180),(1369,103064763441275221303656456),(1370,123709756735686),(1371,118760544854163),(1373,109960826658825),(1374,8301863581822666064020),(1375,9371648634557662142485),(1376,102762421305909871135760404),(1377,8264843990133075779605),(1379,5829873772402676318229),(1380,623989790068521253647259631772),(1381,824244503850426503),(1383,15503794360),(1384,999917877820907673),(1385,8892375605650314879073),(1386,9335065929974206242976),(1387,55617266207344130883035289),(1388,85772108734599),(1389,7969822190145161560199),(1390,1013430327178428573),(1391,69520245219352135872159897),(1392,1013431426018943123),(1393,945824577910340335370110746686),(1394,15101001881),(1395,17281748995341499385625023305551626248),(1396,140203706310846),(1397,812122821762932697843544301585),(1398,9335065933273478979741),(1399,1148541614534738070),(1400,99135754568064471178706961),(1401,1148557008704381135),(1403,102762421346446116274118676),(1405,1148541614534836374),(1406,131951059542065),(1407,8855450553817697746972),(1408,131953275027621),(1410,107899876279781799720288264),(1411,6494006103054195196039),(1415,7969817686545936883860),(1417,1144046255204180033),(1418,139654083878977),(1419,1866199586675050582155596822380552),(1420,1013431975908999321),(1421,9371648620261259255829),(1422,140204712902846),(1423,8302034751047857709216),(1424,38387195256953955764576276),(1425,138003206422678),(1426,62870636653085369849487496),(1428,52896666541324006669254792),(1429,132506788348004),(1430,140204712779966),(1431,1008927827197288604),(1433,107598678099293235598630948),(1434,140204712640671),(1435,131957301944492),(1437,1085491220154228896),(1438,1974473),(1439,84628054252212832893607953),(1440,139102986657980),(1441,108203214755541699464314935),(1442,139104394674228),(1443,16174883000),(1444,981897982156275784),(1445,119860593524800),(1446,1785000614852978234564148115701768),(1447,1139534415615606848),(1448,9335137989765186732189),(1449,77078356138428975969394850),(1453,77078356138405333248000157),(1454,11400610314489818816548),(1455,16175005897),(1457,3874101184638529718682525918035988),(1458,1085495069048955046),(1462,8264843959344669401113),(1463,549700692145365843807275499662),(1465,14497013913),(1466,567521727065014302),(1467,1769577),(1469,99135754527527676485877785),(1470,9335043396581295685780),(1471,9408979020254427988142),(1473,89464348029144242426421253),(1474,93997819650032719882297361),(1475,10367538574575561654280),(1476,2109588493153420475201961391718408),(1477,9408924972660920205478),(1478,855784546461073567),(1480,2576083914037667158376979762454536),(1482,1148557009375166637),(1483,1013430876397346969),(1484,72845418376549429549342860),(1485,1085494517682135185),(1486,77078356138414129341022365),(1487,1148555360108077278),(1488,860291444757594268),(1489,102762974748767778006278212),(1490,93090424349583742872231965),(1491,108203214755541699262988295),(1492,5172640912485112403328507330101272),(1493,1148548761964372158),(1495,131956832010345),(1497,138545176780865),(1498,1148550411231813822),(1499,693273021061361875310730182673),(1502,67103352927907749632868498),(1503,15348159474477140574216),(1504,762606126184779812882075762717),(1505,139644688408641),(1506,94000955637065344941948960),(1507,1148550410023714975),(1508,12544222866020157857817),(1510,1130507972356915350),(1511,693273020766173422891324063764),(1512,9408852906269178667168),(1513,702645111263600673),(1514,1612420065151197239),(1516,84934011989955626131652640),(1517,6715317451105015078933),(1518,16175128801),(1519,16175128792),(1520,1843305),(1521,9371756723147742289941),(1522,8486204891529061244949),(1525,626453277218428258123119820824),(1526,1139534415615606868),(1527,1139534415614607388),(1528,257509664124927370043053998088),(1529,5132006768635977921441615959269429),(1530,11363649245956555595829),(1531,124825391359385098349092908),(1532,101715093749812),(1535,131951596675096),(1536,105015575683230),(1538,1080983771162443873),(1541,13171245515396144726036),(1543,77078356061860083910819936),(1545,139654084100120),(1546,1144046258961784886),(1547,1144046260169801793),(1548,65894242622850078675615876),(1549,1144046257351172126),(1550,125732454672487242516340753),(1551,42041297776616652524376622769591451665),(1554,11363649258601207758901),(1555,851282595832676493),(1558,125732122491482328101322769),(1559,702640713217089569),(1560,100065759207481),(1561,1148541614132109510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751149 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246c14a8a19102d 0x10c4a2892b159e 0x100614c8155035a 0x24ac14a85b71235) (w 0xc8c40b8043128a 0x55414c81ad0802 0xa641918bfe835b 0xa542db88d48803)) (q (w 0xc8402188db11ae 0x267a200c4010532 0x20ca39cc33f0b9a 0x10023c3c82d052a) (w 0x251a200c1ad0d6e 0x100450c47ef852a 0x1b341a647f397fe 0x201e47a80428d9b))) (q (q (w 0x2352411c6b711b5 0x2f2441348638d6e 0xc044cc82291082 0x10c3ae82bf11ea) (w 0x11ac14a83bd10d2 0x1fcc0d6829910c6 0x6b44118401159e 0x210635b88d68453)) (q (w 0x1612114c1ad0452 0x1ac26881d10546 0x3cc18d820511ae 0x23d446b44d18b5e) (w 0x243c268892290db 0x1fcc0d6886d0086 0x13462008acf0452 0x1a2a436c2951045)))) (q (q (q (w 0x1d7447289991792 0x236c51988690d62 0x21b402188f514da 0x6b4268886308d6) (w 0xa6411484410fe6 0x3aa114c401159e 0x2362200c4150c6a 0xa1e0a682870dce)) (q (w 0x105631186b311b1 0x28644064287850e 0x24c45678911052a 0x622143c2870086) (w 0xa1c490446b89da 0x55411481ad0532 0x244426c8990835b 0x10c49081f3050f))) (q (q (w 0xc241918321101a 0x5541148931035a 0x20320aac57f0532 0x2cf453b891103e6) (w 0x16d446c83171242 0x6b649888c102aa 0x10a114c11b10a1 0x23040d682998b22)) (q (w 0x200a0d6c1550b6a 0x2f740aa44d18eb2 0x1464289800e89db 0x1ac61be89ec8d17) (w 0x1e4c395820f1459 0xd4c06c82d5059a 0x248a107c50b040a 0x206a16ac64b0c92))))) (q (q (q (q (w 0x25243acc91f052a 0xdb42f88ae88fe7 0x6b627681ac8be3 0x13b642982951099) (w 0x218e2408519172d 0xa5402188f5116d 0x22fc46184db1002 0x5545ef84d9117a)) (q (w 0xa54496486d835a 0x1fca2f4c9470bd2 0x220c444cb530d5e 0x814200488383e6) (w 0x2222200c3bd0b62 0xc240d688830272 0x10c3e6832309a2 0x5542da886d0b22))) (q (q (w 0x145428e85509107 0x21ec5a982f4911f 0x13440d685e91106 0x164402187cd0646) (w 0xbd60aa85b510da 0x21dc48788891239 0x10c0d684d105ea 0x1f3419185b50b22)) (q (w 0x2f7c26c886d02aa 0x1ad426842f582aa 0x2f7c0d684d90bd3 0x10c17a87cd0646) (w 0x5542da886d0b22 0x6b601a804282ab 0x8ac56e88630ea1 0x27ac0f189630b6a)))) (q (q (q (w 0x1ca417d8793127a 0x136c1de815505d2 0x27c41a588e68457 0x1fcc107883f0456) (w 0x247c2d883bd040a 0x55418686530566 0x1a444f422b9292 0x26840f887f5067e)) (q (w 0x78c0428b970ea2 0x185c26d85b10a36 0x26844e740859542 0x1de43fa84ab03ce) (w 0x227c395863500d2 0x2f8c1a487b302d2 0x24f430b8085107e 0x2f7c4b182a30d6e))) (q (q (w 0x16c410284db11ce 0x25944a488d30fe6 0xb2c48f830d0456 0x21632981550566) (w 0x2f7c4b186b312c9 0x14ca115c8e709aa 0x9d441f42f58a36 0xc4c090895d157e)) (q (w 0x3ec0dc42fb899e 0x79460d87f50373 0x1d440f8843906a2 0xd8c346863f0b36) (w 0x234c17d851b13a6 0x133c11586171292 0x16cc47381550626 0x10c26a8bdf12c6)))))) (q (q (q (q (q (w 0x206a115c91f010a 0x214021822b12ee 0xbee042854c8457 0x214021800302a9) (w 0xbec40d822b127a 0x2f7c39040858b6e 0x38c03683b28457 0xb244f5406d828a)) (q (w 0x24ba071c205069a 0x152c1584085810a 0x1742e3829a828b 0x92411f8595142a) (w 0x1e5c38786d503fe 0x38c2be80c901b6 0x192c17480010b9e 0x16c410283bd0566))) (q (q (w 0xd4c44f40c9861a 0x7fe5ee880c81c7 0x20640ff86b3102d 0xa4c17641ff9006) (w 0x926174800105e2 0x2bcc29b88af1751 0x2f7c60942938c2e 0x2a84193829309aa)) (q (w 0x7fc0aa813905d2 0xe9c2b441ff901a 0x13840ee824b0a72 0x32446d429391b2) (w 0x2f7c46b88d511c6 0x270c1258bf907ba 0x211c27082930c46 0xde41c288df11b2)))) (q (q (q (w 0xa4e1b78155010a 0xa6e2708b1f1631 0x2eaa17dcb4b0a6e 0x1a407143a78bfa) (w 0x138c32f88d517f2 0x16bc0aa8b1d0c46 0x2f7c47182a511b6 0x29d43ef853709c2)) (q (w 0xe9c1fd82fb03ce 0x38e359885a80d3 0x77414d86b30aa9 0x14dc58e862301c6) (w 0x2f7c1d3806906ee 0xdbc0aa84e107f6 0x1acc59a862280d3 0xdbc26d8bdf1272))) (q (q (w 0x55446c837710a2 0x7fc09c829300d2 0xa4e359893880d3 0x27c21d3c6b30c45) (w 0xf760db83491336 0xbc40ca80ff047d 0x15f431586310ba6 0xe8c49083bd1052)) (q (w 0x18c4b787930e8a 0x227c39187290eea 0xba400089f10f96 0x81432885af126a) (w 0x18e18882a30566 0x23cc28a8c01181d 0x18c19f86890f9e 0xba40c983dd1062))))) (q (q (q (q (w 0x55415982a30622 0x24c435986230ce2 0x295a031c8d91272 0x152c0a284c50012) (w 0x264403188510212 0x188c338865b09c6 0x2f7c49c857f0d66 0x236432f83250086)) (q (w 0x1a40ff813909b6 0x3fe35488d880c7 0x1b9c0a2c4db17bd 0x18e0ff88d900c6) (w 0x3c28b888d0acd 0x131426083e10c7e 0x1ecc41d41958586 0x1cc4495851b0eea))) (q (q (w 0x3cc09d86d10ad2 0x7c211fc2b3032a 0xb0e19f834915fe 0x6cc0f38afd0745) (w 0x2bf445087f087bb 0x1d141ee856f0906 0x145c16189f10eea 0x14d429c855510b6)) (q (w 0x1ab44a28617047e 0xacc5ef8ae5154a 0x554270867b132e 0x1ecc419423f810a) (w 0x6416c43fb9246 0xb6628b800f002a 0x2bcc16c85370945 0x164627088670a67)))) (q (q (q (w 0x1dd42b7874507b9 0x145c16182cf111a 0x25142aa8651040a 0x2bcc33888670b22) (w 0x2f7c4cb82b3047e 0x138455281550cf6 0x17f4228813c847f 0x246c414892a827b)) (q (w 0x2514315840314b6 0x4f454185548587 0x3cc29b8b190536 0xb0c50382f1042a) (w 0x25bc3c9874507ba 0x2fd439187290eea 0xacc5528945040a 0x1aa40428bdf0696))) (q (q (w 0x1a409c823f0c46 0x7fc03184e102aa 0xa6e4c18042827b 0x7fc03184e1027a) (w 0x4e411f86230d66 0x4f60ff806300d2 0x11cc46b80c911a9 0x13842b48b190f32)) (q (w 0x32653a882711be 0x32429d853105f5 0x235a064c15514ea 0x55415980c90866) (w 0x173c0ff8063154a 0x1a94042423f827a 0x238a11fc23f0587 0x4f4270823f17be))))))) (q (q (q (q (q (q (w 0x4f446d81ff00c6 0x15e41a980b2847f 0x173c2d780c9040a 0x2145ef88e311b6) (w 0x193411f86310cce 0x138455281550566 0xa6c09e81ff00c6 0x2ce0ff806309c2)) (q (w 0x1f7c36782a51859 0x28cc0f88483067e 0x223433988d71696 0x209c53a8b97078e) (w 0x296c46a84e107de 0x32646d820511c6 0x3cc0ca852515c5 0x1f243c982f10afa))) (q (q (w 0x1c8c394863112de 0x3641a681690c2e 0x238c4e38a5b1466 0x81432882b317be) (w 0x6560aa865711b6 0x14dc5798b4f0945 0x32446b8195010a 0x23944e38bdf132e)) (q (w 0x2a94270813d0166 0x4e40ff806900c6 0x128c2fe8a8480c7 0xb243f1406993e6) (w 0xcfc2e689f10167 0x2d2c54287cf12f6 0xacc03485470a82 0x364413872102aa)))) (q (q (q (w 0x4e451984cb0802 0x236c0aa830d0b5e 0x238c03184e311aa 0x1c74472899711ae) (w 0x1a60a284db00c6 0x32657885c50eb9 0x4f618680d90801 0x10a034c0691005)) (q (w 0x1ad403141458e16 0x13c452b419580d2 0x18a0ffc7e10a82 0x136c5ef806907fe) (w 0x1abc042423f901e 0x18c5ef8716854b 0x173405942c980d2 0x147419f897b17ea))) (q (q (w 0x7fc1de8c050f9e 0x19c448d892b0b42 0x1adc32d8629132e 0x1a418880630456) (w 0x2f7c11f819502aa 0x4f44cb40b38592 0x246c495883b0996 0x8fc0ca815500c6)) (q (w 0x18c05986b717be 0x1a2059c4db00d2 0xa9209ec0630d6e 0x206403180690f7e) (w 0x1a20ffc1950166 0x9a2115c0630d5e 0x15dc27b857115a6 0x16c409c89690f1e))))) (q (q (q (q (w 0xef4327806313ba 0x10c404823f1016 0x206409e88170b6a 0x1d6a164c1950166) (w 0x2143e780f90a82 0x206403181ff0456 0x128a0ffc0b3032a 0x1a0c23180850f4e)) (q (w 0x140c30e86210d5e 0x1fdc5e985f50552 0x1f440ff836306b6 0xb243ae878115e2) (w 0x27742d880690272 0x8fc40583bd00c6 0x205c2da80431012 0x6540598819027a))) (q (q (w 0x1a1421b848e83ff 0x18745b2863d0552 0x17d414182270c36 0xa92113c5b50a9e) (w 0x1734113835b133e 0x10c09e881703fe 0x206403180690272 0x2ffa034c1950166)) (q (w 0x1a416583270f9a 0x2cc0aa806305d2 0xe4c0d740638b6e 0x1fc2ba40698126) (w 0x3062059c0690312 0x1a94471413d801e 0x5430241898d52 0x6be0678274832b)))) (q (q (q (w 0xc49c86ad11b1 0xd449841ff8086 0x18c0ff8154806b 0x34c2e8874c83ff) (w 0x18d432783bd05b6 0x2142113c4cf1486 0x3cc07d84c10a96 0xbdc113846715ce)) (q (w 0xba40008a430926 0x133c0358b17126a 0x31c09a4227877a 0x1ddc37a876110c2) (w 0x458b82270ef6 0x1ac1de84cf05d2 0x86c23382da844f 0x4cc4f38869149e))) (q (q (w 0x1ddc37a870f0ec2 0x133c17480010ef6 0x8ae151806b077a 0x1d344f985cf0c45) (w 0x18d425f83d10b1e 0x3cc1158a430926 0x6ec428854b0112 0x16840aa857f044e)) (q (w 0x1ac32783bd099e 0x27d41d3422780c6 0x133c49a81af1062 0x554001822709ee) (w 0x24e446c8063006a 0x2a2400189211222 0x214031815505d2 0xd6021898f03fe)))))) (q (q (q (q (q (w 0x7fe52189cb0269 0x128a113c6b31235 0x14cc60b422b85b2 0x246c11386230c2e) (w 0x8aa113c54f029a 0xea115c5370c2e 0x8ae314822b0d66 0x146457085130329)) (q (w 0x6cc514885a847f 0x159c2b4808708c6 0xef40d7883b047e 0x25544958945099e) (w 0x55431485370456 0x18c03585a1029a 0x65600c81948457 0x3042c281fd16f9))) (q (q (w 0x216c3848afd01f6 0x10e41a881b303ca 0x18fc2cd855503e2 0xd8c4e9851b0d1a) (w 0x7c603181550c2e 0x65213ac1e50cc1 0x79413a8add034e 0x7c458a803a8507)) (q (w 0x1ab44aa81af1076 0x1ac1748a89077a 0x18c2678155010a 0x7c4356894483e3) (w 0x24aa0f8c085044e 0x2140f882a58d5a 0x18c54482270456 0x7c62d0815505d2)))) (q (q (q (w 0x1b8c03d840f0119 0x3ec36180cf0db6 0x4d404f8137013a 0x1bd423782e90002) (w 0x133c57587650dca 0x173c1ce878e80f7 0xac4074818f0076 0x70c2e088270a72)) (q (w 0x85c100807b0366 0x2a741cd8b830436 0x2bac3b2875d0e1e 0x2a240a687df080a) (w 0x236c471815505d2 0x1ee031806b099e 0x2360d387990505 0x185c0d389851695))) (q (q (w 0x1bb419a409d91ca 0x27428587db0112 0x33c0da88470a72 0x193c031806b099e) (w 0x23441340898366 0xba454481b30112 0x18c46d88e302aa 0x4da044c5a100f6)) (q (w 0x1d7409a8861018e 0x133c17480010dda 0x118c434409d80d6 0x13dc37887610ade) (w 0x209c06789f7026e 0x5541748a89011a 0x236c031806b099e 0xbdc0fa408d9332))))) (q (q (q (q (w 0x12a42848ae7040e 0x33c4fb80fb025e 0x7940ef8827108e 0x22404e8999011a) (w 0x133c035864f00f6 0x235447188db1466 0x15fc0f888df11ae 0x10c0318a89131e)) (q (w 0xd42d0815505d2 0x11d201acbdf0cb6 0x9b44b8407b81f6 0x16742cb82150c86) (w 0xde42f880848113 0x2482046c15506de 0x236204ec03509aa 0x6ec4b8409f89aa))) (q (q (w 0x2144035821501f6 0x12d42a589111716 0x18c0aa84d509b2 0x31e5cf85b50992) (w 0x1aa4042836d0c7a 0xc2401a809f011a 0x19c4063412f8f9a 0x222063c08d010a)) (q (w 0x2e6c2a487e9039a 0x2d9410a872510a2 0x126438a83e10be6 0x24c40d7883106ae) (w 0x136449a891100d6 0xe404680c709aa 0x1f34184812f0c46 0x10c03181550b6a)))) (q (q (q (w 0xe604e80350992 0x24c2044c5fd0971 0x1c5424c8831035e 0x27cc2ff835b0f9e) (w 0x53404e84c90086 0x24d403181550626 0x188c04484d91222 0x135437389390d66)) (q (w 0x1ea046c039006a 0x1f3c1bb81bb17b2 0x15042a5871510a2 0x1324151806b011a) (w 0x244403181550626 0x1acc311808909b2 0xd426a86e71272 0xd601a809f0072))) (q (q (w 0xd4001c0030085 0x4f201ac15500c6 0x136448d4039802a 0x48435b84d080f7) (w 0x236031803509b2 0x1f3c34484e90329 0xc9c3e6409d8ce2 0x554174808d00f6)) (q (w 0xd403181210596 0x1ec26a828680f7 0x14740ca407b8afe 0x1aac495408d8a2a) (w 0x2872063c4d51242 0xd40aa82cb0242 0x31c097c7cd00c6 0x164c256827a818f)))))))) (q (q (q (q (q (q (q (w 0x1a3c390413d80c2 0x7ca097c12f031f 0x7cc49841c3861e 0xc3c063812f03e3) (w 0x1ec0318155006a 0xc3c0f840c789aa 0x135403d8155025f 0x5520f8c03500c6)) (q (w 0xd4031807b0386 0x7d63798a5c8387 0x25ac46d872b03a2 0x85606a830f067e) (w 0x150407c88231289 0x70c10a87cf02e2 0x18c0aa803503e2 0x214044807b0992))) (q (q (w 0x1ac36640f9818e 0x126c41781c702e3 0xc3c15982cb111e 0x1ec264806302aa) (w 0x248406380850112 0xd407c892309aa 0x15442ed868080f7 0x25ec25188d70a82)) (q (w 0x22407c892100f6 0x135406380850c26 0x34409e407b8afe 0x31e420892a8113) (w 0x55417483270cbd 0xd416580630242 0x7cc488407b80f6 0x4bc48840f99262)))) (q (q (q (w 0x1aa435388d8825f 0x70e1fb892a827b 0x1ad41bd806711a9 0x1be436c81570cfe) (w 0x3f400f80070b32 0x27540b980fb01ee 0xb5c3e381370262 0x141439586d50de6)) (q (w 0x4326896d06a6 0x55418782b305d2 0x71c01a80cd0b6e 0xc3c0fa400780c6) (w 0x24740318155006a 0x158a033c07b0b6e 0x1c49680670e56 0xc3c15981c70476))) (q (q (w 0x3342db807b02aa 0x13b2003c03500c6 0x156c24980f909ce 0x3cc07d81c511ae) (w 0x3342db8133026e 0x188c4b6872b0de6 0xc3c159807b000e 0x19e0318155006a)) (q (w 0x5d436d806506f5 0xba400081250d86 0x1cac16b8353019a 0x3e618782b312da) (w 0x10cc07c8bcf1465 0x156c2528633004a 0x1bcc06685b70a16 0xacc4b6872b0ef2))))) (q (q (q (q (w 0x18c0aa8035061e 0x188c2db80670dd2 0x19e031807b000e 0x3e603185b70dd1) (w 0x16dc3598bdf1235 0x16dc07c84cf11aa 0x18c03d80070c46 0x235207cc0670992)) (q (w 0x1cac37985b71302 0xd418782b312da 0x10ca092c06302aa 0x10c40ab83c90b9e) (w 0x12ac37b874f1236 0x124c361859917be 0x14e415884e7003a 0x49c426817302ea))) (q (q (w 0x3cc07d80f701fa 0x133c4888877024a 0x16dc17480010a16 0xb5c1a9864d019a) (w 0x188c4b6872b0ef2 0xc3c159807b000e 0x13240318155006a 0x196a00ec0f900ce)) (q (w 0x24ac16185b714ae 0x1314004863f17be 0x213c29c82b109ce 0x55403180f301f6) (w 0x71446b40fd90f6 0x7449080fd025a 0x1bcc03384c901f2 0x1c311896d0e56)))) (q (q (q (w 0x1ec0aa830f0566 0x1e01a8063019a 0x55418781f3128d 0x24b403185b7123a) (w 0x17a200ec03500f6 0x16dc01a80630242 0x2f7c41d401d803a 0x19e26a88270d66)) (q (w 0x1ec3118bdd0311 0xef42d681b881f3 0x238c42387df099e 0x3f646a88db11ae) (w 0x94c06a86ed176d 0x251449587f1099e 0x3f41a586b31236 0x2f7c11f80870506))) (q (q (w 0xc3c07c80850c52 0x16dc0318155006a 0x1ec311806709aa 0x18c097815480cf) (w 0x19c49080350b6e 0x3072003c007003a 0x2f4411f401d8856 0x1a8201ac4dd0f12)) (q (w 0x14dc26a869f049a 0x1d8c222845c80c7 0x19e29b875f0ff6 0x1a6c20d84551591) (w 0x148a03dc1f70676 0x106c2b3856d03c6 0x44c26040858846 0x71451f4087893a)))))) (q (q (q (q (q (w 0x3f610e823281f3 0xba089c51904e9 0x14c40fb402f868a 0x82c0b44125800e) (w 0x12c5464127878a 0x13c03f89e50142 0x4be29a88ee8097 0x4c60f484710ffd)) (q (w 0x1a72099c4811391 0x2e820aac5f90dc2 0x55e338869d04ce 0x10a0b4c54b1251) (w 0x29fc02140e581ca 0x108c2a087468373 0x7c65368042838f 0x2c605a80b115f5))) (q (q (w 0x10a05ac35f0085 0xb7c02141f5864a 0x85617180428417 0x10a10bc2e10085) (w 0xb9402142278642 0x8ce17380428457 0x10a074c0e90085 0x37c02140e181c2)) (q (w 0x39e073804281bf 0x10a126c31f0085 0xb040214253857e 0x9d61ac804284db) (w 0xda2109c2cb0425 0xd8c021427b8596 0xafe4d980428563 0x10a160ca7d0085)))) (q (q (q (w 0x232402142c394d2 0xb3e4fe80428593 0x10a16fc97f0085 0xd6c02142e194e6) (w 0xa2e145804285c7 0x10a05fc0bf0085 0xd5c02142e58c1e 0xbc634b804285cf)) (q (w 0x10a17bc95f0085 0x274c02142fb96fa 0xc7e2058042861f 0x10a190c8790085) (w 0x18bc021432590fa 0xcd624c8042864f 0x3b2077c2cb01dd 0x1d4c02140ed8596))) (q (q (w 0xd5e16587a886a7 0x10a1acc8650085 0xb2c4e6435b926e 0xd8e51e804286bf) (w 0x10a1b4c2cb14c9 0x15d4021436d9536 0xe6e1658a608727 0x10a1cec9950085)) (q (w 0x269c02143c795ae 0xf765f580428793 0x10a1f0c2cb1741 0x9bc021426984d2) (w 0xc06180804284df 0x10a1f7c9050085 0xdfc02143f78abe 0x10e059804286ff))))) (q (q (q (q (w 0x2492059c2cb02ad 0x135c0e34157800e 0xffe1598bc08597 0x7da077c0ef15b5) (w 0x200a201c16d09de 0x2002202c8170d66 0xf3407982fd1356 0x197c47e85370ebe)) (q (w 0x2a9440784050076 0x153c4c380071022 0x29ac098440587d6 0x106c239883708b2) (w 0x1d7c03387fb0522 0xf32098c14d11fa 0x53647e875f05fa 0x102e26e865f000e))) (q (q (w 0x196410e84b701e1 0xec2058130881f 0xf3a098c00709ba 0x14dc3ff8009085a) (w 0x1164239841b00ce 0x23f43fd84d30ebe 0xf3e35988dc80cf 0x29418380750881)) (q (w 0x1e0c3018289051e 0xbf4260440b9056 0x190431f840b0d42 0x106c003807b153e) (w 0x494291847d0886 0xcda205c4dd0cf6 0xa3c5c6433788e6 0x7a41c886a10c06)))) (q (q (q (w 0x15b4291840b0836 0x19ec03d86410ace 0x13740928337000e 0x28ac32f428f8a6e) (w 0x106e14784dd0817 0x19fc0fe833f0455 0x1e6c4b487c11666 0x8742e785730b0e)) (q (w 0x1acc45b88db0cb2 0x196c2d08007079e 0x137429b856709ee 0x1e21e7c125066e) (w 0xad41ba80650dba 0x25a4176812d02ea 0x1e6c39b86f50dfe 0xd3c1aa85870f46))) (q (q (w 0x20ec2b98659043a 0x253c4aa88cb11c6 0x1c1e783d9128a 0x13dc32d85a1154a) (w 0xcdc26e85370ace 0x19ec24481950852 0xf444a180f3024a 0x19043328c3315f6)) (q (w 0x106c29b807b0c7e 0x137400382d50cf6 0x1e62028131051e 0x1e40d985370ad9) (w 0x1e6092833709ba 0x1c144df8bd51525 0x8740d4823707a2 0x354102801c851f))))))) (q (q (q (q (q (q (w 0x19414788b705ba 0x1f7c42285a30b9e 0x237447188d711b6 0x7655284dd000e) (w 0x8142d3806517e1 0x1acc4a2894f0fe2 0x70c06a834b108a 0x1cbc2f741c38cf6)) (q (w 0x216c3f8821d00ca 0x2114359894f1196 0xb7432d85a1000e 0x7940ec801d0386) (w 0x13745528079006a 0x760988405000e 0x7da03cc0bf0825 0x15b459d833708a6))) (q (q (w 0x152c56841318a6e 0x10c03482c88387 0x4e43a087b88087 0x144428b827e80d3) (w 0xa3e0ec83e484ff 0x2fca1a7c8b90419 0x8406b82a1154e 0x169c10e8a0b121a)) (q (w 0xce45f640d78ca2 0x235c06b892f12f6 0x248c01585cd118e 0x35e2a68aa509c2) (w 0xd5633b85410d35 0x20dc56a81770329 0x14dc2c543cf89a6 0xf96239808487b3)))) (q (q (q (w 0x10ba202c46b0321 0x104e32987751332 0x5fa057c14f015d 0x1e4c52c417f8e96) (w 0x2204016825c8837 0x170a016c2b3069a 0x89c137405380a6 0x10ae19b856684df)) (q (w 0x64603e80e90321 0x135455a853d07d1 0x159c21d888a885f 0x10ba218c63f097e) (w 0x2e52211c0070846 0x73e0e7816906ba 0xd40c181250855 0x2cbc2514035803a))) (q (q (w 0xd76003841f0f0a 0x134c29b88670855 0xb6628882d8883f 0x1d42215c51712f9) (w 0x134c463883715aa 0x10ce3138588885f 0x202a21cc00713f1 0x250221dc73b06d2)) (q (w 0x16a20bc917082e 0x27dc56080610a12 0x26fc51c8779026e 0x1e5c3c687950dea) (w 0x33c1de85730b4a 0x2dfc1ab868880b7 0x17f45bf40618ce2 0x11163d888e10c02))))) (q (q (q (q (w 0xef42d2841b0eed 0x1a2220dc64f15ee 0xe32228c687166e 0x191a1c6c11d044a) (w 0xcc441e44538b4a 0x135c0d343318ac2 0x34402f8b4c834f 0x11602283f881a3)) (q (w 0x32222ac4b3054d 0x3262d884cb077a 0xe4a22cc26d0679 0x118e5548327164a) (w 0x972064c2050191 0x9843c680db137e 0x1dca12ec9571642 0x40e26d80070206))) (q (q (w 0x119e46088a51261 0x61e10289e9030d 0x11ae2a485430e29 0x127c03e80730141) (w 0xbfc0858101051a 0xc0416488e115be 0x1f54072814505c2 0xba416f824d073a)) (q (w 0x42e09c868f04a6 0xe4c03e80331651 0x44416782e10f72 0xc7c0dc82ff06da) (w 0x2f4c1c88253044e 0x74c08586d30fa2 0x4e40d981cb0382 0x46c2e483068217)))) (q (q (q (w 0x6cc129853f0722 0x286a0a2c10b101a 0x89c181428d85d2 0xa341c7822f0603) (w 0x99447d428d84a6 0x2d403f82c1044e 0x1a8a132c25311c2 0x54439818d09e6)) (q (w 0x11e4241823f0c06 0x1fc58380a30556 0x5211fc04d0092 0xaae5da848d1412) (w 0x15ac05484790029 0x11640b082ab055e 0xb2411f867904aa 0xc1c024804d044a))) (q (q (w 0x4e4129828d04ca 0x1f4408e80a98fee 0x5143fc81b7037e 0x5860d9810b101a) (w 0x2d403f8a0d0809 0x14c40cd4225848e 0x11e4241875b0cee 0x8fe05080a30512)) (q (w 0x28c11f848d055d 0x1ee2051c1390142 0x28c03e823f822a 0x8fc01982ce8147) (w 0x28e112880d0146 0x19dc33c80970eb5 0x2c0cdc5370336 0x2dc1f3819a8017)))))) (q (q (q (q (q (w 0x28c04d800b0f72 0x2a40b0836d044a 0x42c40681390366 0x6fc3e881b70fee) (w 0x1f5a005c1450ff2 0xd4c1ac822f00aa 0x42c0db8851021e 0x2a04dc00b05be)) (q (w 0x1f5c41840a3821e 0x12402a814301ca 0x28c1a98359045e 0x42c005824d0136) (w 0x24c0cb400b8366 0xeb429f83910362 0x94c17480f9103a 0x7140dd868f0366))) (q (q (w 0xe3c0dc40558016 0x24e1298301045e 0x24405384350581 0x144c28c801508f2) (w 0x7da048c07f016a 0x634277816d0dbe 0xe2405a807f0122 0x94c2e5884311c2)) (q (w 0x16fc04981b90022 0x6ec0d982530b96 0x6e2008c0550016 0x74400888510722) (w 0x46c008c00b0376 0x62c13a840280ab 0x3a429b81910dbe 0x2ed4071409180fa)))) (q (q (q (w 0x238442e80910d16 0x3a403e822507de 0x210c08a811d093e 0x4411480550b7e) (w 0x6cc00581d10376 0x15408d881c80ab 0x2c0dd81c50022 0x7140db87f88017)) (q (w 0x443d687f68023 0x21440dd880c8023 0x72c00d40558da6 0x70440e40918f7a) (w 0x2db440640938396 0x6dc24f409b97a6 0x28e07380df0036 0x1f52005c0070015))) (q (q (w 0x207424f81c900e6 0x6c03987d2814f 0x40405381b7037e 0x6cc0a38adb0296) (w 0x2b2c4e08302814f 0x94c27080a70146 0x1e92051c24d0366 0x9340d9809900e2)) (q (w 0x1c605181210272 0x39c06f813f00d1 0x2aba034c12105d2 0x1c4083806909c2) (w 0x2af2034c24d0146 0x43c03480e5049a 0x1fa40e4883080d3 0xcc1a983c7185e))))) (q (q (q (q (w 0x6cc073814300e6 0x1a40908139049a 0x3941bf4071821e 0x2c126835a80e7) (w 0x136c54b4099821e 0x26406f80918122 0x1cc41881c90fd2 0x43c034824d10a2)) (q (w 0x244617407380e2 0x93407280df0126 0x1cc1ad807100d2 0x1c6087824d0016) (w 0x70441880e506b5 0x1a40878071036e 0x23a034c00b049a 0x7443f440718092))) (q (q (w 0x74c40640738fa2 0x10d4583408f839a 0xb2403f87bd0582 0x2a041c380e901c2) (w 0x6e41ad83030516 0xb02048c25310fe 0xb2403f8b070e7e 0xa2c54080e906da)) (q (w 0x4e40dc835b0606 0x6cc129809103a2 0x1cc02a816f0016 0xbfa048c069011e) (w 0x2a0416480331652 0xb8410b821500fa 0x4e41b687b90067 0xca049c16f04a6)))) (q (q (q (w 0x74443f871901d2 0x24408b81110126 0x94c02a808f00e6 0x127a019c0690366) (w 0x6ec0f883c9023a 0x1aa442f40918236 0x244158803b0016 0x246019811b0376)) (q (w 0xf74049c6a90075 0x24440d811d02de 0x24600580690066 0x3a407083250f85) (w 0xcc00581cd06b6 0xc941b640998122 0x1a4005809906b6 0x266048803302de))) (q (q (w 0x13458080370141 0x3a40d9850d0092 0x12616482c101c2 0x8bc190803700e1) (w 0xb241608049091a 0xd6c36383030516 0x2c0d98253000e 0xce04c80910066)) (q (w 0x45c0058ad906b5 0x2e03480330022 0x94c181828b045d 0x4400580070236) (w 0x2e11380690066 0xce2a085470329 0x10c42978535084d 0x6c28d830f05ce))))))))) (q (q (q (q (q (q (q (q (w 0x185c11387b5035e 0x1ef40038aa109aa 0x1db426781f3100e 0xc743b587670a1a) (w 0x1dbc59e813910d6 0x2d2200dc77f0a1a 0x1074212850d167a 0x1201bc01b0842)) (q (w 0x1dac1598a670cb2 0xc5c3a084c3043a 0x1dbc1d983b109b6 0x108420e84250872) (w 0x13dc0fd40058036 0x3542de852d0dda 0x7441de8319099e 0x1dbc14a80368093))) (q (q (w 0x1dac3be80050f72 0x1ef4403877c800b 0x15343dc80379542 0x23dc122404d800a) (w 0x89c0d687bd09aa 0x15343dc804d0612 0x1400d83b30762 0xe600c8038800b)) (q (w 0x6a026c487066d 0x8ec4ee401b802e 0x1c629c846a80d3 0x2dfa039c08f00e5) (w 0x75c23f408f800e 0x26623984908123 0x2fd2050c4e10535 0xc2c5d240a3861a)))) (q (q (q (w 0x2a62698130814f 0x182a05bc0070675 0xc5445440df8cb2 0x11e186804681c7) (w 0x592072c5a90651 0x194c1ff40e7861a 0x3f618880fc81f3 0xba080c31b1491)) (q (w 0x2cec1e7402f801a 0x42e18e88ac820f 0x22d2088c30d1161 0xea416d4115861a) (w 0x36e06d8126822f 0x88a08ec30d04f9 0x12bc21f41278cb2 0x862d380208263))) (q (q (w 0x83a036c1e100d9 0xc2c168413f8c9a 0x51618d81708287 0xb2021c1d70085) (w 0xdc4449402d861a 0x175c4b789bf015a 0x1dac051802b0e46 0xc8c0fa87b50696)) (q (w 0x1df400387b7000a 0x2082056c4db0cc6 0x28c3b7814b81b6 0xd2c18b87410566) (w 0x16843b585730a9a 0x1edc3be84db015a 0x1409080070272 0x1ad41b587bc815b))))) (q (q (q (q (w 0x143400285b90efa 0x2b43dc82950eda 0xda002c76f0ed6 0x1405687b9044e) (w 0x1f0c0f6849e806f 0x14340d981cd0376 0xc3de877d09aa 0x2b43dc80370f6a)) (q (w 0xfd42624139800a 0xf4426a80f301f6 0x1dbc26783bd09d6 0x1ef44de876d0cb2) (w 0x1dac002850d0006 0x1edc01b87b5043a 0x58605687b9000e 0x5842f683a112e1))) (q (q (w 0x1ac3b784cf0272 0x1ef44de877d0eda 0x1ed40018315043a 0x1edc3b585a7006e) (w 0x2b43dc850d000e 0x2d40414037800a 0x3a40d0838b034a 0x262431c832e8107)) (q (w 0x194c0118025003e 0x18e431a8726803f 0x81432984df094e 0x9600388dc8047) (w 0x8d2056c3170801 0x1d74383805d008a 0x540078036808b 0x2cec211800f8032)))) (q (q (q (w 0x6626a81590f22 0x27e202ec4d5025d 0x1c31185170a6a 0x213a09cc4e90a9e) (w 0x37401b41618a72 0x43c0a4814702f2 0xadc16940dd8062 0x1acc49d40c5818a)) (q (w 0x5263cf802c828f 0x1ccc3ba8969058a 0xfc443a41658e62 0xc2446082051136) (w 0x132414d865f16e6 0x196a0b6c0071266 0x5b20b8c0070b76 0x2444498864f077a))) (q (q (w 0x127401b416d9242 0x1c6c4d1810900ee 0x7d203bc8511372 0x23641bb865f0222) (w 0x44600389330b4e 0x4440bccb731181 0xc8c46041119242 0x1dc08889308317)) (q (w 0x446264816d00ef 0x24c44d585470119 0x1acc19f8623131a 0x1d0c11b812b0746) (w 0xbb4399896f058a 0x16a410e880d062a 0x24e415180071266 0x4ae08880f3167a)))))) (q (q (q (q (q (w 0x21442a58b1d028d 0x24e4095836f06ee 0x2c72095c8d9167a 0x24e20b6c6710976) (w 0x24ec359818d96be 0x197c17e82f902da 0x230446c80070d22 0x232095c4c90256)) (q (w 0x267c4bd8365088a 0x314094820882db 0x86438786d50472 0x2ccc47f8797043e) (w 0x188c0b685cd04d6 0x15cc10286510d66 0x24d443f88f11262 0x1c49985a90c12))) (q (q (w 0x28ac46c83090546 0x634088880d074a 0x2cf414940c58992 0x10f4046412991b2) (w 0x188c158898d0f9e 0x21fc0628b3d0252 0x2a54264812b0116 0x5e2045c111101a)) (q (w 0x31606c893101ce 0x312088c3bd027d 0x248404588310992 0x297a062c0071266) (w 0x1c4415385e50c6e 0x87432c896f137e 0x6dc27281728253 0x1324062829a8257)))) (q (q (q (w 0xddc5e285ee818b 0x151c09fc851013a 0x71443f835d0a96 0xa8c10e84151062) (w 0xe9418482271182 0x13245af88d91272 0x24cc26789110116 0x3144068921000e)) (q (w 0x8145b1808e82db 0x151c04e893106ae 0xa8c359893b06ba 0x24e4418834910fe) (w 0x71418c891116be 0x2484561880d1062 0x133c0b688d9011f 0x22c062880d1242))) (q (q (w 0x1154449408b8992 0x1dd44b4814882db 0x24c4398873304c2 0x23041bc854d1126) (w 0x22c49e84c916e6 0x526003893311b2 0x5e61028c0b12ad 0x1b9a0c6ca951019)) (q (w 0x22e46c808b167a 0x64654081ab0705 0x22e04581490319 0xa743608375049d) (w 0x17c1018bf08293 0xb8c21b815480bf 0x19c42ed87cf0d0a 0x34009801a82ab))))) (q (q (q (q (w 0x63636a80a28037 0x114c52c884b04bd 0xccc22841958ae6 0x3a0cbc3951802) (w 0x187a0cdc5170a22 0x6963038267055a 0xa4433887d7032d 0x134c57781a10ff6)) (q (w 0x19ec00d841f04fe 0x22ea00dc0a911fa 0x1b2c1bd41ab83de 0x5cc0ba8153004e) (w 0x21623b8084804f 0x6be49687ef1031 0x3a0d8c2951289 0x177c30f41b988ee))) (q (q (w 0x1e4400741bf8902 0x102450884be8383 0x72e34f86a10c7e 0x3a0e9c27b04ed) (w 0xce40cd41ed8266 0x176c00741ef8946 0x78c0ac800e83e3 0x14dc26b82cb010a)) (q (w 0x5660cd84a2810b 0x22ea0f7c53703dd 0x3c34685410bba 0x2e745ad87bf0e3e) (w 0x6aa0f9c8011032 0x2d6c00785410a2a 0x3a0d5c7bf173a 0x120400741f58a82)))) (q (q (q (w 0x5541aa800e83ef 0x9b410541fb8f7e 0x56629b81588407 0x131431f83d10251) (w 0x82625880f30982 0x246a105c3d90ebd 0x11740ac41b18362 0x57402141598ff6)) (q (w 0x5540fa40438a8a 0x7b20aecb1d0f7e 0x5de29b833902ee 0x131a0f6c11907bd) (w 0xda028c85900a2 0x3600b800d0026 0x4a2009c449001d 0x24ba00bc4b10dae))) (q (q (w 0x11ec0074129955a 0x254c4ab894883eb 0x15245b7420f923e 0x46c23d80950706) (w 0x171210ac00d03ae 0x14740074217840a 0x26a400986be8433 0xd045a0833f068e)) (q (w 0x345a88279067e 0x128c2a081f08027 0x7c600687bf12f6 0xcc03085e107c1) (w 0x1c4bd84a3131a 0x1da2030c1f1001a 0x302c440421f87a6 0x1445e64223840a))))))) (q (q (q (q (q (q (w 0x2f1c34f8a7b0c7e 0x14600383910236 0x253a112c6a9125d 0x8d600382298d6e) (w 0x37626d832301b9 0x13dc0f886af12a5 0x1ad44a88235000e 0x163445f4235800e)) (q (w 0x8fe08780dc8477 0x17344a2802b1195 0x205c4bd84db16e6 0x35427b86b712c6) (w 0xb32123c6af0e7a 0xcfc4a2820516ba 0x258c4bd898d0b9a 0xc5c27b86b712c2))) (q (q (w 0x1a0435782470ca6 0x24ba123c2350d6a 0x1abc126c92d03e2 0x93e27b86b5048e) (w 0x97e27b81f11785 0x251a028c54b00a1 0x1abc3ac425f84be 0x98627b8b3d03e2)) (q (w 0x8143e2863901d5 0x2cf448e40eb8b4e 0x97e12f8261035e 0x233c009818d0f2d) (w 0x2f0c357895d041e 0x13dc59e81f116e6 0x136c27f84f9000e 0x4e12f8121017a)))) (q (q (q (w 0x154c1f985c7043d 0x1e544b48a39008a 0x24744ec888101d6 0x48405e83170d7a) (w 0x251c2d3820512b2 0x4c59e84f909fe 0x1abc094401384be 0x93c009833100c2)) (q (w 0x13dc35a8235048e 0x73435881608027 0x226400787e70266 0x5ac21184d500ba) (w 0x249c490890f1016 0x2cf433d824d0b4e 0x248c102831704f2 0x24ca094c00d16a2))) (q (q (w 0x35c45f41618302 0x1c0b0894b1242 0x35e00381610252 0x28ac2dd814d0cd9) (w 0x248426a8aa10cb6 0x24ba094c0071256 0x24840f186ad03d6 0x35c09484db1256)) (q (w 0x13dc33d84110eae 0x108a06bc16f0026 0x1ae411241298a3e 0x174094800f0902) (w 0x7da0b5c92109aa 0x1745cb81818252 0x1d8c21880b6831b 0x49429b8567009a))))) (q (q (q (q (w 0x5ae0b583b4824b 0x4c27b80d70c46 0x73614a893081af 0x87e59e81f79222) (w 0x2dcc46081151261 0x24f410f880d09b6 0x8960f8800702c2 0x88c37688f91225)) (q (w 0x206a11ac0d5025a 0x1f4410289ed06fa 0x8d4404880f0ff2 0x241f48b2301e6) (w 0x61422383b7075e 0x2e5c2b788850366 0xd440898685067e 0x16842ed89a90902))) (q (q (w 0x185c32d800f0612 0x89426a805d1542 0x1c0b08b3d03e2 0x6143568938830b) (w 0x302c599422589ee 0xcfc4988205046b 0x24f44bd898d0b9a 0x1c0b08653044a)) (q (w 0xd7c27b81851272 0x25ca112c80d0632 0x1dc0b842478cb2 0x136c49c86ad127a) (w 0x4c06b8185044a 0x1f645df422589ee 0x205c0328945040a 0x168418487f10736)))) (q (q (q (w 0x13541418afd0cb6 0x93e356824d9542 0x252212fc5371291 0x97e006825f0946) (w 0x3541a187d90e0d 0x16ec20f881b0fea 0x934127825f040a 0x2a841848283000e)) (q (w 0x93e26a865b0b42 0x93c5cb804d02e1 0x894127c4d50c2e 0x35c00984f7030a) (w 0xb1c0c88b8c844b 0x68c11780370e5a 0x3c04085570122 0x34245821503ae))) (q (q (w 0x16e4003811b1376 0x154538840c8103 0x2042dc848b0de6 0xedc48887e90e56) (w 0x5e408582cd1182 0x8142d380e70446 0x22c311834b1262 0xc641af80071266)) (q (w 0x13640fb4081901a 0x51c49c880d0102 0x20600980d7044a 0x70c48883d108cd) (w 0x8fc354893d00ee 0x1c499834b03aa 0x28c4537409189b6 0x244410285a712ae)))))) (q (q (q (q (q (w 0x1aa449e80771262 0x24cc11f81e10fd2 0x1de18b84db000e 0x8745488a671261) (w 0x214403b88c10cb2 0x20400389330122 0x35c00982250c46 0x88c250810a80ef)) (q (w 0x206c2d3820501aa 0x1aa44a989490fea 0x3c24081130d72 0x1c27b805d0252) (w 0x20618b84d50696 0x6c2048c6b3129d 0x2c5440b8537006a 0x188c04084d50d66))) (q (q (w 0x1dc06b8013044a 0x2c4c26a81ea8103 0x2040f1818d0d52 0x4c112862309ee) (w 0x1c092407780ee 0x19d4613408189aa 0xedc3428357088e 0x88c2ed84810856)) (q (w 0x185c02e8923001e 0xa94006880b0e76 0x20bc1a48061125e 0x55c490880b0632) (w 0x1b9a06bc16b0c46 0x142c3118061043e 0x42e27b8831101a 0x9543038345037d)))) (q (q (q (w 0x1a141ab81a50cea 0x3c2ed84810856 0x185c030800700ba 0xe341394125801a) (w 0x18fc3228a8d00a6 0x159c26084c5009a 0x135400385390236 0x2812029c00d0c2e)) (q (w 0xa743c980f50bb2 0x267439486ed0942 0x81441c87d90446 0x14241a4837d128a) (w 0x240c40b883b10b6 0xda43298007129e 0x135432d85a1062e 0x28ac0298011024a))) (q (q (w 0x4a635684f71542 0x1e4c18285d31409 0x267439486ed0942 0x81441c87d90446) (w 0x217c1a482a31292 0x206c4b189531216 0x14c0088129107e 0x1684174823d024a)) (q (w 0x184550865b1456 0x194c00384f70c46 0xc5c08584d506d2 0x159c47781808253) (w 0x20626a85370102 0x4a428586a9107d 0x35c27b810b0102 0x35e03b801309ee))))) (q (q (q (q (w 0xa92085c6ad1075 0x252c45f4129824a 0x5ae3548622828f 0x20449789210252) (w 0x100449841299242 0x1b9c0458b3d1222 0x188c03080d9062e 0x18627b88310a16)) (q (w 0x18427b812502d5 0x29c1bc899282f3 0x204437810b182a 0x26940bc806109ee) (w 0x2522085c00702f2 0x254c43788cf01ce 0x204003810b1636 0x35c09484f700c2))) (q (q (w 0x4e00984f700ee 0x764147863b001d 0x4bc00740618a72 0x134203bc133118e) (w 0x239206bc013167a 0x412073c8d90a02 0x55c49188bf0636 0x39c46b41058d92)) (q (w 0x4a60c788d88217 0x1944015881f0041 0x4ce2dd865c8043 0x35e06b80130251) (w 0x8d2094c1f111cd 0x235c328820501aa 0x26342e6833f11b6 0x239c47188dd12f6)))) (q (q (q (w 0x13dc094831b000e 0x4a600988030026 0xc6c440806b1609 0x4c094810a82f3) (w 0xefc09140d781ae 0x130c03781308247 0x2adc1e58441000a 0x7a43cd884907a2)) (q (w 0x3c2b3856f0fb2 0x1344381804d11b6 0x239c55284d50e76 0x23742d488030102) (w 0x14c30b88e3000e 0x153c3118aa11456 0x236c06a8c1e80df 0x1bc14187df11ae))) (q (q (w 0x2a9426a854f0c46 0x1c46e85a91006 0x142c46b406f91c6 0x4c60c488e68253) (w 0x35c009806f0102 0x26f4268418189ee 0x35e00980d70302 0x173446d802b116d)) (q (w 0x9450c897b0646 0x236a0c0c4f70e42 0xc24010c8b70042 0x7c432f88e716e6) (w 0x13dc46c810b0302 0x4c06b802509b6 0x179c02388da8217 0x188c4378020808f)))))))) (q (q (q (q (q (q (w 0x239c2a780250252 0x209c55284f70102 0xa0c42280468043 0x11e471808111ce) (w 0x22da094c1890075 0x26dc0c6823f008e 0x94085854f0042 0x13dc00980d709b6)) (q (w 0x125c24a845e8027 0x2664525834c8043 0x8a023c6530eea 0x160c09140d78b9a) (w 0x2a0c007410b877e 0xb8a091c4d3079a 0x341724181801a 0x63e006855c8313))) (q (q (w 0xc9a0c8c00d05ed 0x3413441a3801a 0x6c6006826e834b 0xd120dfc00d1175) (w 0x3403641d5801a 0x78e006845a80db 0x9fa0b4c00d02d1 0x341ae41eb801a)) (q (w 0x73e00681ce83ef 0x55210ac00d08c5 0x340d54155801a 0x7be00681ee8357) (w 0x20a0f9c00d03e5 0x340fd4083801a 0x566006815883f7 0x572021c00d0085)))) (q (q (q (w 0xa4337400d801a 0x169c2b986550a42 0xf4c1d540299102 0xee431a80410b0e) (w 0x1de42528a25077e 0x3e4398879b0e56 0x36432c82b30826 0x11943fe40418996)) (q (w 0x5440a7802881f3 0x5cc0ba826302a6 0x26fc3c982d7140a 0x1c8c394872b0786) (w 0x194c06c82cd0446 0x12740364029840a 0x294c440406d88ae 0xf542934153876e))) (q (q (w 0x129c5bd8559092e 0x1bd44cc87610f16 0x4dc1dc86ed0de2 0x42e085806b162e) (w 0x129c12d8635174d 0x1bac2328999137e 0x4dc08583ed0dda 0x42e32a806b162e)) (q (w 0xc6c08581d111c5 0x240c4aa891b0736 0x194c3558817129e 0x1c5d784c9018e) (w 0x57655984a48217 0x26644df8aa3094d 0x4dc1f686ed0dd6 0x734490421f962e))))) (q (q (q (q (w 0x896488880d039b 0x2dea085c10b09aa 0x26643b084a70042 0x1ac0ae86ed0de2) (w 0x24bc14a89488043 0x42c40d822f923e 0x8a446e410b8026 0x8f410f80208453)) (q (w 0xcc4f980170bca 0xcfc31684930f9e 0x2664209896f094e 0x19c409b86ed0dd6) (w 0x354329806b0636 0x5c0e884d0802f 0x1c5d780c70452 0xbac39e84c917fe))) (q (q (w 0x860e68910802f 0x135408580170449 0x65a00bc1710026 0x1fec0ac82910342) (w 0xce338820b11fa 0xd240e28413148d 0x1aa446b40c781aa 0x5660f0823e8217)) (q (w 0x92c3dd89851115 0x146c127419783ba 0x77643788ca8343 0x22da0b8c4db02e1) (w 0x5c400b420b96e6 0x136450f865e802f 0x101a10fc01702e3 0x7a4249807502a6)))) (q (q (q (w 0x20dc2f1850d0236 0x13455b84bd0246 0x146c28b819b01aa 0x1bc46b88c703d6) (w 0x194401288b711b2 0x1c8426c862311b6 0x4c10f88030262 0x1d6356806f802e)) (q (w 0x14c08d81eb0989 0xa2029c4d90a72 0x932014c3170692 0x6ec014883b0a36) (w 0x253c40b805310b6 0x46e4958903000e 0x251408d8b150c45 0x4c03a89391196))) (q (q (w 0x5c0378171047a 0x53c2c040758e42 0x285c50281730ba6 0xdcc162879305ae) (w 0x17c4ce87290e56 0x68441f83491072 0x14c217885f0366 0x252410286b30c46)) (q (w 0xa8c497865301aa 0x258c49e88cf0b52 0x1d440d89531216 0xc5c0b8823d0e42) (w 0x5c003801300de 0x17e26c840a80a7 0xeac308852b0ab1 0x1e041e2832b0502)))))) (q (q (q (w 0x3ac2e685d10e0e 0x13340de8023008e 0x235c5ba820501aa 0xba411e88db11ba) (w 0x19ec3388b7700be 0x238c34784d9000e 0x3b2037c73d0636 0x7404080a90306)) (q (w 0x200c03788d900eb 0x2cb417e84c480df 0x1132075c3db0a8e 0xcac2ac86bb0c5a) (w 0x1e043cd80590ef2 0x2d34068872b0b9a 0x13341668023008e 0x2a3c2b982050736))) (q (w 0xcfc35b894f128a 0x3ac3c28525013a 0x19c432d865f0b42 0xc5c26c83eb000e) (w 0x17c174823d03a2 0x11e037871700de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,53330005360665),(2,80273342496821),(3,231),(5,100609676443681),(6,1148557009375182900),(7,14631420108),(8,711654513232584737),(9,761909),(10,119860593524871),(11,16107765813),(12,132506252460192),(13,9408979020254092533913),(14,9408920465210988494996),(15,1866192151478474986872263139205125),(16,1008916274136653849),(17,2190757759251323307425931586871316),(18,835648),(19,212523987742980980700956184073507477238047535863595024),(20,1416241616946128244303446600935818894887870493),(21,486445391383289909),(22,886472673890805450350734532661),(23,72845455315073572302602373),(24,7969822190145161576581),(25,77078356133924276428013750),(26,631421963886755568996356169880),(27,9798992004),(28,119860929085644),(29,16913277052),(32,9683608126280009352570466333707112780040079982621),(33,77077101390495557019115572),(34,1029997548003702126207446581255),(35,631421963000996536056124186649),(36,42038944987389951777354750123716059158),(37,569512871704852527901645709457),(38,123709689569481),(39,126457260597391),(40,1148550409553895583),(41,139654084100149),(42,1008893188150665249),(45,3980827314777149895676534146266260549711142937),(46,132506252443855),(47,110513133649973),(48,8892344074405072330909),(49,1148546013185245374),(51,631425893449107672497282007192),(52,109961364119641),(54,4665489059389050127770934213509265),(55,77077876342895084632014901),(56,122609238007904),(57,1008889889078911009),(58,9408920465210988494901),(59,9335137992517187502296),(60,72543851117021866593648692),(61,5172638446277694988786426493730972),(64,17114603740),(65,77076068372827429485453364),(66,631425591254546256987340120217),(67,122060287500435),(68,2048741269480695421768562722938885),(69,15033172057),(70,1139542661952815261),(71,5172569111356526136410601450643509),(72,1080990362795556929),(73,138553565634625),(76,1071980420265484430),(77,1008892088639037473),(79,14563409984),(80,15100747828),(81,1387164214594297909),(83,11363577191111229612061),(84,140202833682592),(85,72845344589573134576918664),(86,30528623955072464405831700),(87,1062177338530972410665328869395),(88,1148541614534336659),(89,631425893486037180095065718837),(90,103915459944500),(91,1148555360040894670),(92,2109588495873798771286550450978833),(93,15089819494550180372486),(94,548888),(95,87421711704116),(98,1148541060550230105),(99,1866199586674939901702699705638920),(100,30528956027997586175991825),(101,2150098845719558013830939430526982),(105,462803294968578417144156475555498315423750),(107,4807188598122388792115127002767380),(109,257522057164249041770960535557),(110,824246703276368022),(111,508963389520142389),(112,86321663205428),(113,10920936402533539414041),(114,13208400243661388660783),(115,1135030257641496640),(116,86321663090740),(117,77078356025825239376535735),(118,85772108734517),(119,65288783381670813104136245),(120,1612349146651205687),(122,8052809885671217246543738617192473),(124,812120101642985617424204243012),(126,10920981455023158779940),(127,123153826160736),(128,10920927395334150471705),(129,13423026323),(130,977381180335177781),(131,1139534415682674848),(133,8523849812),(136,37782658488106155298431005),(137,1013428677172764817),(138,38387195256953956435681333),(139,30830744697985379854360582),(142,1072164277162116890666522304565),(146,9335137992517052760117),(147,2089306088687998771623656480251911),(148,138554573070463),(149,25942836127355921462632722268036149248402267545620),(151,1085491220020134095),(153,131956832010424),(156,1013432526536933478),(158,15033426045),(159,1563334790684322478357807722285923099594124622568511242265),(160,735403486687817724713964593190),(161,2352969983477604496554597858672669),(162,250090486997141690403250184212),(163,10268344374),(164,8194861038366854468185079851393062),(165,51343540962837332450311919438758584370),(166,631425893449107672497282031799),(170,1148557009375305780),(171,835668),(172,100615851286673),(173,56826413324834500674486412),(174,2109598406346506572403574967533576),(175,9408852906269245431953),(176,1139537160098857056),(177,2352999700989981488929754174398486),(178,1400676115739500597),(180,140203907186847),(181,138546988712001),(182,31435871780650793260474421),(187,1148557009375469784),(188,2089338279663119262912613810642964),(189,302206633091305193239576160383526664192008),(190,4888607949871400943553112620277895),(191,130868618329269356407816209),(192,139100905914420),(194,626470505776308710862695702581),(195,250085953045716302076619948040),(196,1148557009374928948),(197,1008908031625003062),(198,1085491220019650713),(199,9335178533707510562868),(200,77077913330979169688068148),(202,147290537076717270251550363698488612552073578784274987616305709122),(203,69521536644577826289475737),(205,139103322218702),(206,1148541613527785617),(209,77077913128300693647663156),(210,1139543211641258036),(211,1013423726350508177),(212,31133566412662354511003656),(213,1148557009375125661),(214,53330072469529),(215,1134990677303173173),(216,140204712583220),(220,1085491219885859020),(223,1148550411030290604),(224,8892344073305426854048),(225,1148536665524134041),(227,1148544363515281608),(229,9408875427566454374590),(230,1008859097988505625),(231,1148557009374929053),(233,623993112917222048522187145269),(234,132503634845841),(238,1080987615895617590),(241,1148550411231617196),(245,1139534415615566023),(246,999914579890004103),(247,140204713058529),(248,140204713058524),(249,77077913038224850594218008),(250,1085487370991141009),(251,9408979020254025597084),(252,10330573033780363296785),(253,1148557009375576116),(255,137489364143073185485440026091551218384904),(257,846779546632224820),(260,562197982910791166726536700171831979991093),(261,118757523980342),(262,93096623288784281955393589),(263,107603769927629314915475509),(264,1032473428561955796015093415956),(265,11074043957),(266,5172611198900157805622016743637044),(267,1032473428561973812063675949109),(268,1139532216391024797),(272,1900524953319499691610939207660619462489658291267838197764),(273,31133566403657354346668052),(275,12416639028),(277,846774597487591476),(278,1866192155408037411030059903516680),(279,1144024264971034649),(280,2048751176628414366454058640941064),(281,846777896022474804),(285,5637586968),(286,876598),(288,307041168527758110209454997532),(290,123709958013126),(291,255042247597059115217592770585),(292,6287839163020111049453155861577732),(296,140202833756358),(297,12282388532),(299,1148519072331612319),(302,38387195256953956972552245),(312,767561212105392368128266330137),(314,103916399468596),(321,8855450586257518993553),(322,628940642055373859503874424974),(323,123152148201544),(330,454910296507981849),(332,15570755636),(333,14496768052),(335,119688268305299409180672066),(344,139100905775156),(346,13134550210374361849861),(348,15385156547615750807578),(350,1148550411231371409),(351,9334881264244320534580),(352,103366375276596),(353,851275991380033564),(354,3481897),(362,1024117),(363,3514653),(364,9335065932723051700289),(366,14497013812),(368,828760199582089268),(371,1139543210634485812),(374,11437260579666835849238),(376,1148550411097399348),(377,68627683121560512525266279196591964182),(378,9335065929974407209105),(381,9335043396580154703924),(391,1139548159778988084),(410,139102919041076),(423,108510427488870803932897333),(432,140202431004822),(433,9408979010355400523828),(435,1013428677374107793),(436,702645110458195989),(437,1900769),(445,1207024624592855044),(448,138553499295951),(459,792301272474860606769944854557),(460,139650796011678),(463,8892344075504449691793),(466,1646776),(467,138546049187905),(486,123708951306390),(491,1468216364308684806),(497,139102986592444),(498,76170628670472685729947801),(507,138546787024920),(509,93093043944873144455962674),(510,8707709976289488240677),(517,118759470858293),(519,33249260523579137455480882),(521,1032469801304868081667202785300),(523,1603391425688174677),(524,15053020595190753755202),(525,255046177048816334215395442708),(529,15101288648),(533,1139543211977056444),(534,122060287320199),(535,9372085523858725273726),(537,7261652348771088906859682587787287),(541,85772107948053),(551,1612345298226110519),(553,13134568225872584286281),(554,11474343244840013709367),(558,131406136729750),(568,65289669023569476798521479),(616,109961363849269),(626,2150128559605231334346751075393563),(629,2393579379407613799390024682487833),(634,16912359508),(637,1139532208471277596),(643,9335047906772287815708),(647,139103389311154),(660,16106987593),(662,1866199586675050582155596822396948),(678,1253428),(701,13134604253569890197509),(719,89464680084048367409373201),(735,711647910324084761),(736,86871082541081),(746,126035128849273411341033549),(757,1769950938648330244),(759,11437274089914821238809),(765,8892393607403165581487),(779,16980386011),(785,16912449632),(786,140204712386623),(787,122060286779415),(820,1823994134176776196),(821,1013398431139610652),(837,1013431426018943109),(840,1884387),(841,1785012994253444884350391602585608),(864,1819512527936503857),(865,14647012062339038109700),(866,126033542186047456325828627),(868,14563311640),(874,3547445),(887,1139534415279677597),(889,3514649),(890,3547417),(893,8486204919017993052181),(894,131956428759105),(895,3547421),(896,3514655),(900,2821300177236061059605807082560269325929971720),(903,3547433),(905,307042983687519092713074475052),(907,138554572021825),(914,314463368744842560120769683464),(923,3547447),(924,140204711977021),(926,16913399905),(934,19275996696640531701773550594036367368),(941,981897982155882520),(944,3481929),(954,3416373),(956,3514709),(962,9408979020254428250318),(963,7379400237758491623449),(968,1085491219751624864),(969,3481957),(972,1013431426018943040),(974,3137895),(975,3481959),(976,2535519103595555746691447169163272),(981,14698143897),(983,900819986737045558),(989,1013428677374115999),(991,140204713058511),(997,34155880939183128199970854),(999,140204712763580),(1004,1032518465439133596883714744340),(1026,13208440776058035019831),(1027,53330676449305),(1034,9371981886635228192821),(1040,11400551763843150684164),(1051,123708951306400),(1052,11363649248705133125652),(1058,16107307057),(1076,12101519022650443767833),(1079,15100993689),(1080,8892344074404938064017),(1082,287233222680611878931852984328),(1090,109961364504585),(1091,1400679964164792375),(1095,1139532215585316948),(1097,1396172513494884405),(1099,11437445230550092865561),(1100,9335065929970984558676),(1105,1013419877589385268),(1109,1144046262183313473),(1129,1144024264971296837),(1141,1144014365272825887),(1152,1085491219885858916),(1156,1135017063770292289),(1164,1499289),(1195,13134545706773861965877),(1203,1143998425575465014),(1204,3416421),(1207,3383607),(1208,1785005566613209172068741805162504),(1210,140203706269907),(1212,544759509646406076895413289100),(1213,140204713017564),(1216,693272114071808711919443034120),(1228,3416405),(1233,1148536665725460615),(1238,68627683121558699099494753616309706790),(1246,16175079625),(1247,3383655),(1263,101708449873944),(1264,900819987542515766),(1265,262474420603564631530274086916),(1267,89464347903048400662478873),(1270,2109551357672841624860279863246865),(1273,140204713033950),(1275,102762421323924269040902169),(1281,139102919057565),(1289,1076488417469587590),(1291,10920981453923647135782),(1292,1507481),(1295,101715026567221),(1296,102762974757773327792111636),(1299,93696436745360301518741529),(1301,101717040627765),(1303,7379400274594278998037),(1305,109956867596352),(1308,3514697),(1313,102762421323925919114084425),(1319,99135643847059385736527897),(1323,77078245421930237054738566),(1331,11474338740140002172981),(1335,89464347903048401199333393),(1347,6715317487940734992405),(1352,93696104744499372399837215),(1356,1144046804959764569),(1360,1843384),(1362,1843257),(1373,109960826658825),(1376,102762421305909871135760404),(1377,8264843990133075779605),(1379,5829873772402676318229),(1395,17281748995341499385625023305551626248),(1398,9335065933273478979741),(1399,1148541614534738070),(1403,102762421346446116274118676),(1405,1148541614534836374),(1415,7969817686545936883860),(1418,139654083878977),(1419,1866199586675050582155596822380552),(1422,140204712902846),(1429,132506788348004),(1434,140204712640671),(1438,1974473),(1439,84628054252212832893607953),(1441,108203214755541699464314935),(1442,139104394674228),(1443,16174883000),(1446,1785000614852978234564148115701768),(1465,14497013913),(1467,1769577),(1474,93997819650032719882297361),(1475,10367538574575561654280),(1476,2109588493153420475201961391718408),(1480,2576083914037667158376979762454536),(1482,1148557009375166637),(1484,72845418376549429549342860),(1489,102762974748767778006278212),(1497,138545176780865),(1502,67103352927907749632868498),(1511,693273020766173422891324063764),(1514,1612420065151197239),(1517,6715317451105015078933),(1520,1843305),(1522,8486204891529061244949),(1526,1139534415615606868),(1527,1139534415614607388),(1531,124825391359385098349092908),(1535,131951596675096),(1554,11363649258601207758901),(1560,100065759207481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751149 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x23406a80d712f5 0x22c498808f1242 0x197c5bb814d01d6 0xc5c26c83eb000e) (w 0xe9c037804700be 0x24e202cc04700de 0x11e023805900ea 0xd4076405997fe)) (q (w 0x1644068537003a 0x13640098053008e 0x37c4714047802e 0x22dc26c8b7280a7) (w 0x9601288db00a6 0x14e01280071155 0x1f2c382834117ed 0x8744a485d3142e))) (q (q (w 0x259c15986ad102a 0x11c0298025000e 0x1abc0124059802e 0x24ac08a81dc80bf) (w 0x258c4a2805f1272 0x11c012805300b2 0x1adc1434053802e 0x253c35989510036)) (q (w 0x9202cc3eb000e 0x6c311405f8d6e 0x188a037c9310d66 0x1acc01587cb0e72) (w 0x164037821d0566 0x230c43789308057 0x286400d818a80df 0x17c01586b30c46)))) (q (q (q (w 0x52c495402b804a 0x15cc2d38671041a 0x9418b87170566 0x17c5b988ca80bf) (w 0x18fc57d405f89b2 0xf9405480b70276 0x24e400d85371542 0x164015894500be)) (q (w 0x1364023802500a6 0xa544924017802e 0xb14080401b927e 0xf0412c86f113c6) (w 0x2d345c48137028a 0x1ac18d820502f2 0xae14a88c2804b 0x22fa012c1bd0049))) (q (q (w 0x94427402b8056 0x962d588ed1246 0x11e11786af09a1 0x31c41984fb0309) (w 0x27b2029c923099e 0x3c1be842b067e 0x4bc3f3884f0b7e 0x20bc5f788990dde)) (q (w 0x77c095884e80b3 0x11243c887e705ae 0xa5c14e82a10e56 0x61c41c8bed0776) (w 0xd2406681250446 0xa54476805902de 0x8f400d8053040a 0xdac5508a1f0b42))))) (q (q (q (q (w 0x1ac0e684d50846 0x213200dc317000e 0x714014879103be 0xbd409287870336) (w 0x245448b88e9091a 0xa626a8913000e 0x1dd43ec88390a0d 0x1f9415082390e0e)) (q (w 0x169c06a8029110a 0x2444489890f040a 0xc5c003801b122a 0x5c023822f02d6) (w 0x1fda00dc4d10026 0x702014c43b1072 0x108c014811303ca 0x1f44357880d09aa))) (q (q (w 0x1e5c38786d514de 0x16ac102880b12ae 0x2044404881b101e 0x5c00383170036) (w 0x1ad44a8401b89a2 0x29c0e788348053 0x1dec07d86d510aa 0x3541de8af70a5a)) (q (w 0x245449f88c5124a 0x58a023c1d10632 0x223c417865101f6 0x14e49188bf109e) (w 0x3dc39b86d50441 0x2bdc04480490ef6 0x214c42b81270b4a 0xc641598247109a)))) (q (q (q (w 0x5d2024c0d503a2 0x1894029405986f6 0x5c0f887bf020a 0x1cc444988bc80a7) (w 0xcfc063841300d6 0x2cd45ca878706de 0x35418c8169039e 0x12401588bc80bf)) (q (w 0x102c023805300be 0x6c03480070002 0xae009801709a2 0x9648780251249) (w 0x1cac36d82d700b1 0x169c011883901ea 0x23a448a8913109a 0x104c032806b0dda))) (q (q (w 0x1e1c1a480c7003e 0x6ac11e843b004a 0x1c01582e900a2 0x6c03481d10632) (w 0x7e009801709a2 0x7c48486b5035d 0x110c0e9401f89a2 0x2400a82130a32)) (q (w 0x295c30a85f70c32 0x2bec577863f12ea 0x5dc51581e305fa 0x14dc1b581cb0cbe) (w 0x8426a84230102 0x5c00d8007003e 0x290c1a58c248013 0x1b5408e877903e6)))))) (q (q (q (q (q (w 0xda43cb87950f36 0x203c0568957042e 0x204c03483170b56 0x194c40480071022) (w 0x7943e840159016 0xd2c08889ed0fee 0xdbc18481b3040a 0x6440785a11032)) (q (w 0xdac0bb80630cbe 0x5440684d50a6e 0x6c00488091016 0x2cf400b801309a2) (w 0x97446d4009802e 0x235446b800711ba 0x3040ed8b0e802b 0x814064841b0fbe))) (q (q (w 0x235c00a88b711b6 0x1c46e88d509b6 0x1e7c01688da802b 0x1ccc3ba8969058a) (w 0x8741c282ef0e62 0x237432a82b3061a 0x54423820b000e 0x47200ac4db11ce)) (q (w 0x83c10b87970f36 0x2a6446789490ca6 0x254c4ae891f125e 0x5400385a10d5e) (w 0x136c5b984db0cb6 0x136c0038196802b 0x974498401b8f56 0x24cc26d8b731182)))) (q (q (q (w 0x24f44888921000e 0x22da00dc0150036 0x235c46d825d10de 0x235446e88e711b2) (w 0xe7c3f6401f800e 0xd240db813913da 0x20d40928379040a 0x23140b08855127e)) (q (w 0xc5c00389151266 0x196c2d08b730cf6 0x146c0c6402189b6 0x1e7c016893107f6) (w 0x1ccc3ba8969058a 0xacc1bc88930e62 0x69c0cd4023862e 0x29bc3ee887103ce))) (q (q (w 0x8144ab87970e1e 0x230445e88bf1186 0x2dcc2d080210046 0x5ac18b84db0cb6) (w 0x6e00a801b003e 0x37407780310009 0x233c0f3810f0646 0x26fc537811d0fea)) (q (w 0x1e5c3c682050e1e 0x16ac329820f1292 0x257448f892f127a 0x7c18b801b12a6) (w 0x40c26d8007002a 0x251c0b28a90802b 0x6e32c821d10ba 0x4744138159116d))))) (q (q (q (q (w 0x106c3cb879b01b2 0x8144ab82170fbe 0x194c26585a50192 0x237446f88d711b6) (w 0x7c200fc00711aa 0x2f9401487bf0432 0x249449f84cb015a 0x7c00381c7122a)) (q (w 0x20ca010c4db002a 0x244c4a089230082 0x8c1a780f08047 0x1f3c19f80b30bca) (w 0x3c21b85a10a3a 0x1efc33881f10cb6 0x8e10e8007038e 0x72c1e8836f02d9))) (q (q (w 0x6a012c54b0386 0x15cc2d380250d6a 0xc5c00380231766 0x8426d8015003e) (w 0x25e43df83808037 0x14214807d001e 0x2e8c084810d0832 0x1de405d806d01f2)) (q (w 0x1e5402281e10eba 0x3045ed87dd042e 0x1ebc2d58957040a 0x22f446180ad0192) (w 0x40c09080bd13c2 0xc5c2a78007038e 0x8426d8015003e 0x6c0a38653047a)))) (q (q (q (w 0x1964104878c800b 0x255c29b8aa514ce 0x235c46d88b70b56 0x6e46a88dd11b2) (w 0x21431181111069 0x24cc492893f02ee 0x246400d8317122a 0x20c200fc4db000e)) (q (w 0x248428e80ad01b2 0x3c06289111262 0x71c3df81f103de 0x1c26d89190036) (w 0xa841b781428043 0x1fac0e588330392 0x1bc15e8537010a 0x246400d89231262))) (q (q (w 0x188c326800709b6 0x15ec48740238042 0x1ca4410879301b6 0x169c2b982b30146) (w 0x4440428824804b 0x940a388c1117a 0x188c326834b0046 0x6c18b801f0042)) (q (w 0x1c00a8919000a 0x5c0048b3d09b6 0x121400740058026 0x4e0da88268013) (w 0x18200ac54903d9 0x12040dc40179406 0x25440b088348037 0x86002854c803f))))))) (q (q (q (q (q (q (w 0x1447381b1116d 0x964b789ac8047 0x852014c96f05e5 0x80a015c00503ae) (w 0xda016c00504ea 0x1405a4031810e 0x116002822a8083 0x94a023c0050465)) (q (w 0x141584049800a 0x14e00282be80a3 0xb0a02cc0050581 0x144ef405f800a) (w 0x18e002829880c3 0x602034c00505c1 0x1405f406d800a 0x1d6002818880df))) (q (q (w 0xb9a042c005031d 0x141204087800a 0x23600282f08113 0xbea047c0050321) (w 0x140d6409d800a 0x29e002830e8147 0xcd2054c0050345 0x145a240ad800a)) (q (w 0x2d600283628167 0x201a05bc0050349 0x1416e40bb800a 0x2fe00288a2817b) (w 0xfda001c0050005 0x1407040c5800a 0x3260028226818f 0x3a2050c0050141)))) (q (q (q (w 0x1403c40cd800a 0x2e002800a80f3 0x552068c0050535 0x1404140d5800a) (w 0x36002800c8107 0x10a06bc00503f5 0x19640124005800a 0x1543494025843a)) (q (w 0xc4c045812110a2 0x33606680368087 0x9c2012c3d10049 0x2fc40440d98cae) (w 0x36e0a882b8817f 0xa64df84330051 0x7e206ec4cd0115 0x2206fc065170e))) (q (q (w 0x162004c0a508f6 0x45c56040a583fa 0x31e06380cc81c3 0x3361e28a210569) (w 0x26fc3b085a50329 0xf4422a82ec81d3 0x87426084bf01e6 0x1f40ad802e81d7)) (q (w 0xbe0eb80c7006e 0x238c059813d11c9 0x1f607f80378d5e 0xf8c04e8015018d) (w 0x1914022401580a2 0x1c2407980c1098e 0x1fa403982a10172 0x203418e808b1262))))) (q (q (q (q (w 0x464142817c808b 0x75c23d8095005e 0x1c41e88015008a 0x10c27581fd00de) (w 0x3c03583bd10ea 0x2cf405680871222 0x87403e893b00a2 0x22c34780c91182)) (q (w 0x24cc32a85a71272 0x24c4490864f000e 0x2364010880d063a 0x5f4063402f806e) (w 0x54023804503aa 0x7f403883d1005a 0xef443a804309d6 0x21c488800f00d6))) (q (q (w 0x24ec0288b3d015a 0x24e4045821d0d52 0x1c49986550b4e 0xc7449889210c9e) (w 0x5601b8021101a 0x14402980c10e11 0x1ac1de86a91276 0x23040058b471222)) (q (w 0x203418e802f002a 0x24e404589210042 0x1c49989310b4e 0x1c4a00ac03711b2) (w 0x80427e850907a6 0x21d458b84eb08a6 0x193c56183bd00b6 0x24d4478808b1262)))) (q (q (q (w 0x2034035821d1062 0x1aa459e89111242 0x1c49986551272 0x203418e80150136) (w 0xb601b88d90042 0x1bc427e850901d1 0x4dc017cb170dd6 0xef402d806b0d52)) (q (w 0x2484488864f1586 0xb446080c9168e 0x84406809b063a 0x24c446c80151062) (w 0x24e449a88f10116 0x1c01b89330caa 0xc5410e8b90802b 0xde3558014805b))) (q (q (w 0x236400a86090df9 0x5c4194015806e 0x37a01bc54f09f6 0x33c3f580458542) (w 0x214c01b87bb03be 0x1ac49184cf0e4a 0x244c480880f0b42 0x841b5821d154a)) (q (w 0x25144de861709aa 0x24fa01bc01511b6 0x2a8201bc037000e 0xdc46180478192) (w 0x236a01bc947002a 0x5a01bc0370d52 0x11dc2fd40178a36 0x146036819b0d06)))))) (q (q (q (q (q (w 0x146c043805d001d 0x3c2029c9bd0846 0x187c2f286950f3a 0x1a140f486650552) (w 0x1d6c24085db0ade 0x1dc02e80b70a4a 0x2f440089bd0846 0x1c408865509aa)) (q (w 0x118202ec01500a6 0x114c04b878d004a 0x1a1c19e85cd010a 0x1b41548050804b) (w 0x1a1c30a802480a3 0x191424e816700a2 0x1e4407581e90c7e 0x1740cd84770a6a))) (q (q (w 0x26f4211868f0732 0x2f4400836b0b42 0x1c408857309aa 0x9600a80531016) (w 0x5ea028c1410351 0x1f44442805d8542 0x26f429c801903be 0x204410e836b0b42)) (q (w 0x135405e8801000e 0x1b4012809280db 0x2f405f880106f2 0x8440b89bd09aa) (w 0x200a012c037002a 0x96012806d8042 0x1b02037c9bd0029 0x30c33480cb01b6)))) (q (q (q (w 0x4b4103829707aa 0x1bcc07189e71686 0x1ccc39a82c50f3e 0x225c10e806b0e62) (w 0x55c493890f105e 0xde417480010cae 0x2ba038c0fb0376 0x1d542f582bb092e)) (q (w 0x2d0c096803f07ae 0x1e7c37982b5089e 0x1cc4399873512d2 0x28bc48a8573112e) (w 0x4842678007105a 0x1ce07d82e90002 0x1c035802d003d 0x7e00a854f105a))) (q (q (w 0x105c124829d072d 0x25a44b78749019a 0x1bb437586f31332 0x1cc00f80cf179e) (w 0x3ec03780710c9e 0x195c1bc80530376 0x7e00a854f0c46 0xbe09b805b005d)) (q (w 0xef442a864f158e 0x1c427806b099e 0x20740088857109a 0x1444f3405b8242) (w 0x1ac0ef87e70542 0x243c26a8019043a 0x1f92028c53902ae 0x77c10e8abb00ba))))) (q (q (q (q (w 0x133c0038019122a 0x11202ec5390992 0x28bc48a87e5043a 0x189c27540458242) (w 0x2c5c37d821d12e2 0x13dc55d8045077a 0x6403b81b303be 0x14402e800709aa)) (q (w 0x7c4de805b0a72 0x48401b837900a6 0x153c3118657004a 0x2cc1748001002a) (w 0x7e00a854f0c46 0x193c3d784cf005d 0x2094543865500d6 0x231400088bd117e))) (q (q (w 0x4400384d5017a 0x153c311803700a6 0xbe00a8121137a 0x13dc03587af0459) (w 0x22f445f8a870366 0x135405e801900ee 0x26f40178539002e 0x542a786230242)) (q (w 0x9400f823d0166 0x2f8400a854f0c46 0x112c0704017802a 0x1d8406c83f90c72) (w 0x1bac378899912de 0xb4573821b0dda 0x3ec0358b91026a 0x1754069401f877a)))) (q (q (q (w 0x2352016c6491332 0x1aa4423402f8d52 0xbc08584cf003e 0x3a00fc025006e) (w 0x6cc2e087910226 0x135400b8025003e 0x11600a89bd0846 0x544de801f002d)) (q (w 0x440098846803f 0x940908045003e 0x235c28582308023 0x2aec01786a90cd6) (w 0x14e400c81b303be 0x544de80110326 0x4600b8025006e 0x2f400b86a9116d))) (q (q (w 0x2f8400a84d50022 0x2e1444b4011802a 0x232c42287f1043a 0x135428d80bd0506) (w 0x940948007129e 0x216c00a88e306fa 0x53c36240138022 0x1d542f582bb092e)) (q (w 0x2d0c4c0803f07ae 0x1e7c37982b5089e 0x1ccc39a80cf12d2 0x3ec44b892b0e62) (w 0x2f42dd88cb07d6 0x238c26a89030cb6 0x20ec003894f0ae6 0xdc42d837d0026)))))))) (q (q (q (q (q (q (w 0x195400a88e3004a 0x4e0088007129e 0x14e426a8aed0251 0x5e00880150026) (w 0x1940798b871301 0x66c42287f1079a 0x874495856703be 0x16ec465804d020e)) (q (w 0x135430b865b017a 0x14e44718007129e 0x4c00b883b0126 0x4400a88e3004a) (w 0x44003894f0b4e 0x4600a8aa5006e 0xd9c3ef40138d5a 0x1c3c513859f108e))) (q (q (w 0x87402687a30e6e 0x237440185bb100a 0x28430b865b116e 0x153c3118007013e) (w 0x236c00885af0c12 0x5402380150026 0x4c35280108027 0x143a008c015154a)) (q (w 0x35434c800f016a 0x1d406b800d0f7e 0x4e15080b8801b 0x2a401580ab03e9) (w 0x2cf4495401583ae 0x1b240684017921e 0x96001801f9016 0x9411d80bb11ad)))) (q (q (q (w 0x4449740259242 0xbe050880a8057 0x25d42f785e5110d 0xdbc02880eb109e) (w 0x87426a85370396 0x22fc00385a50ae6 0x5c1f581571246 0x94015801f154a)) (q (w 0x24ac46b8025008e 0x5c35b8920802f 0x13d2012c02f003f 0x7c26e80bd00ce) (w 0x484497890f000e 0x4400b8609004a 0x16ec1b5801e804b 0x182401283eb000e))) (q (q (w 0x15a200bc8d7002e 0x2f5200fc8370d16 0x3ac39989750f3e 0x15cc2d383770bde) (w 0x8440d4025843a 0xbe008802b8176 0x13dc24980f303fd 0x159c12284c50366)) (q (w 0x6c26a8aa50032 0x1ac26789bd0846 0x6ec349401b802e 0xf4400d853910be) (w 0x233c32c821d09d6 0x206c05e84cf00d6 0x26f4010891f11a6 0xbc49e8aa509aa))))) (q (q (q (q (w 0x4400389531292 0xac49e402f802e 0x1e2015c01111ce 0x188a00fc1d9003e) (w 0x3ac58a863f014e 0x169c00f885f11d6 0x153c01789490ae6 0x254c46784d5154a)) (q (w 0x47a00fc011000e 0x1c1201bc1e908e2 0x2642cf85e50052 0xdc0ef819f0fea) (w 0x145c2628245093a 0x1342b381eb05b2 0x2c543118617085e 0x258c4a485a7003e))) (q (q (w 0x1354552854f005e 0x239c01580a11036 0x254c467821d0cb2 0x4448f8011000e) (w 0x13941968088803f 0x113c0cc83a30402 0x1c043a180fd01ca 0x1cd44b782c50f3e)) (q (w 0x17bc2148b150e66 0x3c47580fb0376 0x14e429a852f10be 0x15cc485895d0a4a) (w 0x2a944b182a31292 0x44467821d0cb2 0xfac2dd836a806f 0x1c4a98037003e)))) (q (q (q (w 0xac050881b005e 0x135405e801111ce 0xc404401f8056 0x21d2015c8bd1222) (w 0x3c02b85df07fa 0x1fc5cc864f002a 0x3e00b81d70152 0x141b08119018d)) (q (w 0x75c054804b001e 0x312002c169011e 0xb2007c80d0d6a 0x279c3618707053e) (w 0x143f482a10026 0x20c410383d307aa 0x1e8443a84eb0086 0xef42d88659043a))) (q (q (w 0x24cc46086230c9e 0x3740358931126a 0x4003800f0146 0x5c59e80210056) (w 0x230410e8042800b 0x3c051806b1266 0xac00380050a96 0x846188b3d0042)) (q (w 0x84402080a4800b 0x4dc3d086ed1062 0x244431183bd00d6 0x2c00780a31262) (w 0x12406480690182 0xc74007400b802e 0x13240df85a10016 0x1405e808d00c6)))))) (q (q (q (q (q (w 0x1a4459e800d0042 0x1172002c01f000e 0x7dc4f987850106 0x3aa005c007163a) (w 0x3e350897506de 0x4e46080bb1001 0xc200ac0bb17fd 0x94428800b1346)) (q (w 0x1c499893109b2 0x151c02a813e8017 0x874311800b0a96 0x203449982a30d66) (w 0x1c01580151272 0x840098005003e 0x3c430688688017 0x25a44df8a3908a6))) (q (q (w 0x8dc38387050e1a 0x24cc151806b043a 0x14a44988939101a 0x4c0058015002e) (w 0x2e00280070042 0xc7418880211001 0xe94099400b8016 0x1400580c9000e)) (q (w 0x2364001806c800b 0x9c2294003800a 0x1bfc3c9833f00be 0x1194236846900b2) (w 0x5740fe877b0eee 0x1a4060841b15ee 0x28cc0df806b0486 0x234459e808d11aa)))) (q (q (q (w 0x1c46e85a711be 0x37401180e711b6 0x211c0108803037a 0x12400f80c904ae) (w 0x1446c8003116e 0x8c39e8011002e 0x4400288d90006 0xa8406780de8007)) (q (w 0x57c0ec87eb1066 0x1ac267869310a6 0x244c4078b2b043a 0x16840508aa51186) (w 0x8da002c0170366 0x19a40048149110a 0x13c509803d085a 0xad417680f3098a))) (q (q (w 0xaec2218737082e 0xe43d187050f1a 0x18640788029081e 0x3c07585e50bee) (w 0x16842b98659043a 0x2600b81cb06de 0x1fb442a86f5167d 0x293c0f281d90eca)) (q (w 0x6c3d083d1106a 0x245426783bd00d6 0x2a9400380091022 0x1421180010142) (w 0x14dc00c80810aca 0xdac55080c9167a 0x1f72000c01709aa 0x7943b2867d02fe))))) (q (q (q (q (w 0xf444128a4f0e9a 0x133c035801b0f42 0x18445e87af0ae6 0xb540028001118a) (w 0xec0d9856506de 0x2cf400680190396 0x20455280070d22 0x2a84064853709aa)) (q (w 0x7c001836b0b42 0x1acc4a24001802e 0x205c03287f0800b 0x232a004c1a90d66) (w 0x1404880090d66 0x2ef41e8819d108a 0x1ec058863f04a2 0x16ec01d8035003a))) (q (q (w 0x2a9400380010066 0x32429b84d50142 0x7c001836b1542 0x1e644fb88268003) (w 0x13dc59e85f711aa 0x1dc405088030102 0x15cc00785e50052 0x168432c853711b6)) (q (w 0x22dc10e8aa506d6 0x237400f8aa10192 0xc26a80070002 0x18fc5de4005802e) (w 0x1f7c03d80b1033a 0x16ec2cf8035003a 0x1c1400288e30066 0x87400785e50052)))) (q (w 0x200c45b85730cb2 0x168400088db11ba 0x135429b836b0192 0xc55280a11542) (w 0x7003e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h20 h64 h96 h106 h107 h114 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751149 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3924,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u20 Z896 20),Z1850,Z2852⟩,⟨⟨Z288,(R Z4001 u114 114),Z288,Z288⟩,(R u21 Z1144 21),Z2051,Z3193⟩,⟨⟨Z541,Z4093,Z541,Z541⟩,(R Z1390 u123 123),Z2341,Z3465⟩,⟨Z709,Z1570,Z2615,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3942,(R u1 Z37 1),(R u1 Z37 1)⟩,Z954,(R u101 Z1894 101),(R Z2910 u128 128)⟩,⟨⟨Z400,Z4037,Z400,Z400⟩,(R u20 Z1199 20),Z2128,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z565,(R Z4115 u106 106),Z565,Z565⟩,(R u124 Z1424 124),(R Z2377 u106 106),Z3547⟩,⟨Z756,(R u64 Z1615 64),Z2647,Z3791⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3961,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,(R u121 Z1268 121),(R (R u107 Z2219 107) u123 123),Z3321⟩,⟨⟨Z608,(R Z4142 u114 114),Z608,Z608⟩,Z1501,(R u107 Z2420 107),Z3613⟩,⟨Z787,Z1728,(R u37 (R u21 Z2719 21) 37),Z3874⟩⟩,⟨⟨⟨Z156,Z3983,Z156,Z156⟩,(R u21 Z1085 21),Z2009,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z491,(R Z4074 u96 96),Z491,Z491⟩,(R Z1337 u122 122),(R u124 Z2268 124),Z3384⟩,⟨⟨Z654,Z4163,Z654,Z654⟩,Z1544,Z2468,Z3656⟩,⟨Z814,(R u107 Z1808 107),Z2799,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3928,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,Z1868,Z2859⟩,⟨⟨(R Z294 u69 69),Z4006,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1159 85),Z2055,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u107 Z545 107),Z4100,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1394,Z2347,Z3510⟩,⟨Z718,Z1592,Z2619,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R u1 Z42 1),(R u1 Z42 1)⟩,Z982,Z1905,(R u57 Z2918 57)⟩,⟨⟨Z404,(R Z4042 u114 114),Z404,Z404⟩,Z1218,Z2141,(R u64 Z3268 64)⟩,⟨⟨Z580,(R Z4119 u106 106),Z580,Z580⟩,Z1447,Z2390,Z3568⟩,⟨Z766,(R u37 (R u1 Z1672 1) 37),(R u20 Z2654 20),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3967,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),Z1958,(R u57 Z2951 57)⟩,⟨⟨Z469,Z4060,Z469,Z469⟩,Z1282,Z2223,Z3327⟩,⟨⟨Z616,(R Z4147 u114 114),Z616,Z616⟩,Z1512,(R u107 Z2426 107),Z3618⟩,⟨Z791,Z1735,(R u101 (R u85 Z2745 85) 101),Z3880⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z3987 u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1106 85),Z2022,(R u57 Z3111 57)⟩,⟨⟨Z502,Z4079,Z502,Z502⟩,Z1341,(R u101 Z2304 101),Z3408⟩,⟨(R Z668 u69 69),(R Z1549 u96 96),(R Z2484 u128 128),Z3665⟩,⟨(R Z824 u96 96),Z1814,Z2813,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z932 u84 84) u114 114),(R u37 Z1875 37),(R u64 Z2873 64)⟩,⟨⟨Z333,Z4010,Z333,Z333⟩,(R u85 Z1170 85),Z2060,(R u64 Z3220 64)⟩,⟨⟨Z550,Z4105,Z550,Z550⟩,(R u20 Z1399 20),Z2358,Z3517⟩,⟨Z723,Z1598,Z2630,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z990 20),(R u37 Z1912 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z434 65),Z4046,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R u107 Z2198 107),(R u64 Z3278 64)⟩,⟨⟨Z588,(R Z4133 u114 114),Z588,Z588⟩,Z1470,Z2411,Z3574⟩,⟨Z775,(R u101 (R u65 Z1698 65) 101),(R u20 Z2663 20),Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3972,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R u57 Z2955 57)⟩,⟨⟨Z473,(R Z4065 u96 96),Z473,Z473⟩,Z1311,Z2241,Z3335⟩,⟨⟨Z621,Z4152,Z621,Z621⟩,Z1518,(R u64 Z2443 64),Z3635⟩,⟨Z796,Z1765,Z2765,Z3895⟩⟩,⟨⟨⟨Z176,Z3991,Z176,Z176⟩,(R u85 Z1110 85),Z2035,(R u121 Z3132 121)⟩,⟨⟨(R Z511 u106 106),Z4085,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1364,(R u101 Z2320 101),Z3436⟩,⟨Z693,Z1554,Z2488,Z3707⟩,⟨(R u21 (R u1 Z847 1) 21),Z1827,Z2837,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3938,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z943 20),(R u37 (R Z1888 u5 5) 37),Z2892⟩,⟨⟨Z344,Z4016,Z344,Z344⟩,(R u20 Z1188 20),(R u57 Z2083 57),Z3257⟩,⟨⟨(R u107 Z556 107),Z4109,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1406,Z2370,Z3524⟩,⟨Z747,(R Z1602 u96 96),(R Z2642 u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3956,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1015 20),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z446 65),Z4051,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1248 57),(R u107 Z2207 107),(R u64 (R Z3286 u60 60) 64)⟩,⟨⟨Z594,Z4137,Z594,Z594⟩,(R u85 Z1490 85),(R u107 Z2415 107),Z3589⟩,⟨Z782,Z1723,(R u124 Z2690 124),Z3854⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3976,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R u57 Z3014 57)⟩,⟨⟨Z478,(R Z4070 u96 96),Z478,Z478⟩,Z1315,(R u124 (R u107 Z2257 107) 124),Z3372⟩,⟨⟨Z645,Z4158,Z645,Z645⟩,Z1532,Z2457,Z3651⟩,⟨Z807,(R Z1791 u43 43),Z2777,Z3899⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3995 u106 106),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,Z2046,(R u121 Z3144 121)⟩,⟨⟨Z517,Z4089,Z517,Z517⟩,Z1370,Z2330,Z3446⟩,⟨Z703,Z1560,Z2563,Z3713⟩,⟨(R u85 (R u65 Z873 65) 85),Z1842,Z2841,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3925 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u20 Z897 20),Z1854,Z2855⟩,⟨⟨Z290,(R Z4002 u114 114),Z290,Z290⟩,(R u85 Z1156 85),Z2052,Z3204⟩,⟨⟨(R u107 Z542 107),Z4095,(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1391 u123 123),Z2342,Z3467⟩,⟨Z710,Z1571,Z2616,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,Z956,(R u101 Z1895 101),(R Z2911 u128 128)⟩,⟨⟨Z401,Z4038,Z401,Z401⟩,(R u20 Z1200 20),Z2138,(R Z3263 u123 123)⟩,⟨⟨Z567,(R (R Z4116 u106 106) u114 114),Z567,Z567⟩,(R u124 Z1430 124),(R Z2380 u106 106),Z3563⟩,⟨Z760,Z1627,Z2648,Z3792⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3962,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨⟨Z460,(R Z4057 u114 114),Z460,Z460⟩,(R u121 Z1271 121),(R (R u107 Z2220 107) u123 123),Z3322⟩,⟨⟨Z612,(R Z4143 u114 114),Z612,Z612⟩,Z1503,(R u107 Z2421 107),Z3614⟩,⟨Z788,Z1729,(R u37 (R u21 Z2720 21) 37),Z3875⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3984,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1086 21),Z2011,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z496,(R Z4075 u96 96),Z496,Z496⟩,(R Z1338 u122 122),(R u124 Z2269 124),Z3385⟩,⟨⟨Z657,Z4164,Z657,Z657⟩,Z1545,Z2470,Z3658⟩,⟨Z816,(R u107 Z1809 107),(R Z2802 u114 114),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3929 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1869,(R u64 Z2861 64)⟩,⟨⟨(R Z323 u5 5),Z4007,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1166 85),Z2056,(R Z3209 u122 122)⟩,⟨⟨Z546,Z4101,Z546,Z546⟩,Z1395,Z2348,Z3512⟩,⟨Z719,Z1595,Z2620,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z983 u84 84),(R u37 Z1907 37),(R u57 Z2920 57)⟩,⟨⟨Z405,Z4043,Z405,Z405⟩,Z1224,Z2142,(R u64 Z3272 64)⟩,⟨⟨Z583,(R Z4120 u106 106),Z583,Z583⟩,(R u21 Z1449 21),Z2391,Z3569⟩,⟨Z770,(R u37 (R u1 Z1677 1) 37),(R u20 Z2657 20),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3968,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),(R u37 Z1959 37),(R u57 Z2952 57)⟩,⟨⟨Z470,Z4061,Z470,Z470⟩,Z1288,Z2234,Z3328⟩,⟨⟨Z617,Z4148,Z617,Z617⟩,Z1513,(R u107 Z2427 107),Z3619⟩,⟨Z793,Z1751,(R u101 (R u85 Z2746 85) 101),Z3881⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3988 u96 96),(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 Z1107 85),Z2028,(R u57 Z3112 57)⟩,⟨⟨(R Z507 u106 106),Z4080,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1358,(R u101 Z2307 101),Z3432⟩,⟨(R Z669 u69 69),(R Z1550 u96 96),(R Z2485 u128 128),Z3668⟩,⟨Z830,Z1818,Z2823,(R Z3910 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z933 u84 84) u114 114),(R u37 Z1878 37),(R u64 Z2874 64)⟩,⟨⟨Z334,Z4013,Z334,Z334⟩,(R u85 Z1171 85),Z2064,(R u64 Z3221 64)⟩,⟨⟨(R u107 Z551 107),(R Z4106 u114 114),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1400,Z2359,Z3519⟩,⟨Z724,Z1599,Z2636,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3953 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z1011 20),(R u37 Z1915 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),(R u107 Z2200 107),(R u64 Z3279 64)⟩,⟨⟨Z589,Z4134,Z589,Z589⟩,(R u85 Z1475 85),Z2412,Z3577⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),(R u20 Z2666 20),Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3973 u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),(R u101 Z1986 101),(R u57 Z2956 57)⟩,⟨⟨Z474,(R Z4066 u96 96),Z474,Z474⟩,Z1312,(R u107 Z2254 107),Z3337⟩,⟨⟨Z622,Z4153,Z622,Z622⟩,Z1519,(R u64 Z2449 64),Z3639⟩,⟨Z797,Z1771,Z2766,Z3896⟩⟩,⟨⟨⟨Z178,Z3992,Z178,Z178⟩,(R u85 Z1111 85),Z2042,(R u121 Z3137 121)⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,Z1365,(R u101 Z2322 101),Z3437⟩,⟨Z694,Z1556,(R u57 Z2490 57),Z3708⟩,⟨(R u21 (R u1 Z849 1) 21),Z1839,Z2838,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3939,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z944 20),(R u101 Z1889 101),(R Z2906 u128 128)⟩,⟨⟨(R Z352 u69 69),Z4034,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u20 Z1189 20),(R u121 (R u107 Z2102 107) 121),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u107 Z557 107),Z4110,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u20 Z1408 20),Z2371,Z3525⟩,⟨Z748,(R Z1603 u96 96),(R Z2644 u123 123),Z3786⟩⟩,⟨⟨⟨Z87,Z3957,Z87,Z87⟩,(R u21 Z1050 21),(R u101 Z1935 101),(R u57 Z2929 57)⟩,⟨⟨(R u65 Z449 65),Z4052,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1251 57),(R u107 Z2209 107),Z3317⟩,⟨⟨Z597,Z4139,Z597,Z597⟩,(R u85 Z1493 85),Z2416,Z3591⟩,⟨Z783,Z1724,(R (R Z2696 u84 84) u114 114),Z3861⟩⟩,⟨⟨⟨Z150,Z3977,Z150,Z150⟩,(R u21 Z1079 21),(R u101 Z1997 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z479,(R (R Z4071 u96 96) u114 114),Z479,Z479⟩,Z1325,(R u124 (R u107 Z2259 107) 124),Z3375⟩,⟨⟨Z647,Z4159,Z647,Z647⟩,Z1533,Z2462,Z3652⟩,⟨Z808,(R u107 Z1796 107),Z2793,Z3901⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3996 u106 106),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1130 21),Z2047,Z3158⟩,⟨⟨Z518,Z4090,Z518,Z518⟩,Z1372,Z2335,Z3454⟩,⟨Z704,Z1561,Z2565,Z3715⟩,⟨(R u85 (R u65 Z875 65) 85),Z1843,Z2842,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3926,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z898 20),Z1865,Z2856⟩,⟨⟨Z291,Z4003,Z291,Z291⟩,(R u85 Z1157 85),Z2053,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z543,Z4096,Z543,Z543⟩,(R Z1392 u123 123),Z2345,Z3508⟩,⟨Z711,Z1572,Z2617,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,Z979,(R u101 Z1898 101),(R u57 Z2914 57)⟩,⟨⟨Z402,(R Z4039 u106 106),Z402,Z402⟩,(R u20 Z1201 20),Z2139,(R u64 Z3266 64)⟩,⟨⟨Z570,(R Z4117 u106 106),Z570,Z570⟩,(R u124 Z1436 124),Z2382,Z3564⟩,⟨Z762,Z1659,Z2650,Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3964,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1061 85),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨Z462,Z4058,Z462,Z462⟩,(R u121 Z1274 121),(R (R u107 Z2221 107) u123 123),Z3323⟩,⟨⟨Z613,(R Z4144 u114 114),Z613,Z613⟩,Z1507,Z2424,Z3615⟩,⟨Z789,Z1732,(R u101 (R u85 Z2736 85) 101),Z3876⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3985,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1103 85),Z2016,Z3105⟩,⟨⟨Z497,(R Z4077 u96 96),Z497,Z497⟩,(R Z1339 u122 122),Z2276,Z3399⟩,⟨⟨(R Z665 u69 69),Z4167,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1546,Z2476,Z3660⟩,⟨Z818,Z1810,Z2806,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,Z1870,Z2862⟩,⟨⟨(R Z326 u5 5),Z4008,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1167 85),Z2057,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u107 Z547 107),Z4102,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u20 Z1396 20),Z2352,Z3514⟩,⟨Z721,Z1596,Z2623,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z984 u84 84),(R u37 Z1908 37),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z408 1),Z4044,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1229 u84 84) u96 96),Z2143,(R u64 Z3273 64)⟩,⟨⟨Z586,(R Z4122 u106 106),Z586,Z586⟩,(R u21 Z1455 21),Z2392,Z3570⟩,⟨Z772,(R u37 (R u1 Z1678 1) 37),Z2659,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3969,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R u37 Z1961 37),(R u57 Z2953 57)⟩,⟨⟨Z471,Z4063,Z471,Z471⟩,Z1309,Z2236,Z3331⟩,⟨⟨Z618,Z4149,Z618,Z618⟩,Z1514,Z2428,Z3620⟩,⟨Z794,(R (R Z1762 u106 106) u114 114),Z2753,Z3883⟩⟩,⟨⟨⟨Z172,Z3989,Z172,Z172⟩,(R u85 Z1108 85),Z2029,(R u57 Z3118 57)⟩,⟨⟨(R Z508 u106 106),(R Z4081 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,Z1362,(R u101 Z2311 101),Z3433⟩,⟨(R Z670 u69 69),(R Z1552 u96 96),(R Z2486 u128 128),Z3670⟩,⟨(R u21 (R u1 Z836 1) 21),Z1819,Z2824,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,(R u37 Z1880 37),Z2886⟩,⟨⟨Z335,Z4014,Z335,Z335⟩,Z1182,(R u57 Z2070 57),Z3237⟩,⟨⟨(R u107 Z554 107),Z4107,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u20 Z1402 20),Z2365,Z3521⟩,⟨Z725,(R Z1600 u96 96),Z2639,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1013 20),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z441 65),Z4049,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),(R u107 Z2201 107),(R u64 Z3280 64)⟩,⟨⟨Z590,Z4135,Z590,Z590⟩,(R u85 Z1481 85),(R u107 Z2413 107),Z3578⟩,⟨Z778,(R u101 (R u65 Z1704 65) 101),(R u124 Z2678 124),Z3840⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3974,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u57 Z3010 57)⟩,⟨⟨Z475,(R Z4067 u96 96),Z475,Z475⟩,Z1313,(R u124 (R u107 Z2255 107) 124),Z3339⟩,⟨⟨Z625,Z4154,Z625,Z625⟩,Z1520,Z2450,Z3644⟩,⟨Z804,Z1775,Z2770,Z3897⟩⟩,⟨⟨⟨Z180,Z3993,Z180,Z180⟩,(R u85 Z1112 85),Z2044,(R u121 Z3138 121)⟩,⟨⟨Z513,(R Z4087 u114 114),Z513,Z513⟩,Z1366,Z2325,Z3439⟩,⟨Z697,Z1558,(R Z2537 u114 114),Z3710⟩,⟨(R u85 (R u65 Z862 65) 85),Z1840,Z2839,Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z3940,Z35,Z35⟩,(R u20 Z945 20),(R u101 Z1890 101),(R Z2907 u128 128)⟩,⟨⟨Z378,(R Z4035 u96 96),Z378,Z378⟩,(R u20 Z1193 20),(R u121 (R u107 Z2106 107) 121),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u107 Z558 107),Z4112,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u20 Z1411 20),Z2375,Z3545⟩,⟨Z751,(R Z1604 u96 96),(R Z2645 u123 123),Z3787⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R u21 Z1052 21),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z450 65),Z4053,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1254 57),(R u107 Z2211 107),Z3318⟩,⟨⟨Z603,Z4140,Z603,Z603⟩,Z1496,Z2417,Z3601⟩,⟨Z784,Z1726,(R u37 (R u21 Z2710 21) 37),Z3866⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3979,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1080 21),(R u101 Z1998 101),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z486,(R Z4072 u96 96),Z486,Z486⟩,Z1326,(R u124 Z2266 124),Z3378⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,Z1536,Z2463,Z3653⟩,⟨Z810,(R u107 Z1799 107),Z2794,Z3902⟩⟩,⟨⟨⟨Z284,Z3999,Z284,Z284⟩,(R u21 Z1131 21),Z2048,(R u64 Z3173 64)⟩,⟨⟨Z520,Z4091,Z520,Z520⟩,Z1373,Z2336,Z3456⟩,⟨Z706,Z1563,Z2567,Z3747⟩,⟨Z883,Z1844,Z2849,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z899 20),Z1866,Z2858⟩,⟨⟨Z293,Z4004,Z293,Z293⟩,(R u85 Z1158 85),Z2054,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z544,Z4099,Z544,Z544⟩,(R Z1393 u123 123),Z2346,Z3509⟩,⟨Z713,Z1591,Z2618,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3946 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,Z980,(R u101 (R Z1904 u69 69) 101),(R u57 Z2917 57)⟩,⟨⟨Z403,Z4041,Z403,Z403⟩,Z1206,Z2140,(R u64 Z3267 64)⟩,⟨⟨Z572,(R Z4118 u106 106),Z572,Z572⟩,(R (R Z1441 u84 84) u96 96),Z2385,Z3566⟩,⟨Z763,(R u37 (R u1 Z1666 1) 37),(R u20 Z2651 20),Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3966 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z463,Z4059,Z463,Z463⟩,(R u121 Z1277 121),(R (R u107 Z2222 107) u123 123),Z3325⟩,⟨⟨Z614,(R Z4146 u114 114),Z614,Z614⟩,Z1511,(R u107 Z2425 107),Z3616⟩,⟨Z790,Z1734,(R u101 (R u85 Z2742 85) 101),Z3879⟩⟩,⟨⟨⟨Z159,Z3986,Z159,Z159⟩,(R u85 Z1104 85),Z2017,(R u57 Z3106 57)⟩,⟨⟨Z499,(R Z4078 u96 96),Z499,Z499⟩,(R Z1340 u122 122),(R u37 Z2296 37),Z3403⟩,⟨(R Z666 u69 69),(R Z1547 u96 96),(R Z2482 u128 128),Z3661⟩,⟨Z821,(R u107 Z1811 107),Z2811,(R Z3907 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3932 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z931 u84 84) u114 114),(R u37 Z1873 37),Z2863⟩,⟨⟨Z331,Z4009,Z331,Z331⟩,(R u85 Z1168 85),Z2059,Z3211⟩,⟨⟨(R u107 Z548 107),(R Z4103 u106 106),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1397,Z2355,Z3515⟩,⟨Z722,Z1597,Z2626,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3950 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z985 u84 84),(R u37 Z1911 37),(R u57 Z2922 57)⟩,⟨⟨Z429,Z4045,Z429,Z429⟩,(R (R Z1230 u84 84) u96 96),(R u107 Z2197 107),(R u64 Z3274 64)⟩,⟨⟨Z587,(R Z4123 u106 106),Z587,Z587⟩,(R u21 Z1467 21),(R u107 Z2409 107),Z3572⟩,⟨Z774,(R u101 (R u65 Z1692 65) 101),(R u20 Z2660 20),Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3970 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1068 85),(R u37 Z1970 37),(R u57 Z2954 57)⟩,⟨⟨Z472,Z4064,Z472,Z472⟩,Z1310,Z2238,Z3333⟩,⟨⟨Z619,Z4150,Z619,Z619⟩,Z1516,Z2435,Z3632⟩,⟨Z795,(R (R Z1763 u106 106) u114 114),Z2764,Z3889⟩⟩,⟨⟨⟨Z174,Z3990,Z174,Z174⟩,(R u85 Z1109 85),Z2030,(R u57 Z3124 57)⟩,⟨⟨(R Z510 u106 106),(R Z4082 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1363,(R u101 Z2317 101),Z3434⟩,⟨Z671,Z1553,(R Z2487 u128 128),Z3694⟩,⟨(R u21 (R u1 Z842 1) 21),Z1822,Z2830,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z941 20),(R u37 Z1885 37),Z2891⟩,⟨⟨Z336,Z4015,Z336,Z336⟩,(R u20 Z1187 20),(R u57 Z2074 57),Z3253⟩,⟨⟨Z555,Z4108,Z555,Z555⟩,(R u20 Z1405 20),Z2369,Z3522⟩,⟨Z730,(R Z1601 u96 96),(R Z2641 u123 123),Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1014 20),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z443 65),(R Z4050 u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),(R u107 Z2203 107),(R u64 Z3284 64)⟩,⟨⟨Z591,Z4136,Z591,Z591⟩,(R u85 Z1487 85),(R u107 Z2414 107),Z3579⟩,⟨Z780,Z1712,(R u124 Z2681 124),Z3841⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R u57 Z3012 57)⟩,⟨⟨Z476,(R (R Z4068 u96 96) u106 106),Z476,Z476⟩,Z1314,(R u107 Z2256 107),Z3341⟩,⟨⟨(R Z644 u5 5),Z4155,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1525,(R u64 Z2455 64),Z3649⟩,⟨Z805,(R Z1787 u43 43),Z2771,Z3898⟩⟩,⟨⟨⟨Z182,Z3994,Z182,Z182⟩,Z1128,Z2045,(R u121 Z3143 121)⟩,⟨⟨Z515,(R Z4088 u114 114),Z515,Z515⟩,Z1369,Z2329,Z3445⟩,⟨Z700,Z1559,Z2562,Z3712⟩,⟨(R u85 (R u65 Z868 65) 85),Z1841,Z2840,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3941,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u20 Z946 20),(R u101 Z1891 101),(R Z2909 u128 128)⟩,⟨⟨Z379,Z4036,Z379,Z379⟩,(R u20 Z1195 20),(R u121 Z2109 121),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z559,Z4113,Z559,Z559⟩,Z1423,(R Z2376 u106 106),Z3546⟩,⟨Z755,Z1608,(R Z2646 u123 123),Z3789⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3960,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1057 21),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨Z455,(R Z4054 u106 106),Z455,Z455⟩,(R u121 Z1265 121),(R (R u107 Z2217 107) u123 123),Z3319⟩,⟨⟨Z606,(R Z4141 u114 114),Z606,Z606⟩,Z1500,Z2418,Z3602⟩,⟨Z785,Z1727,(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3980,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u21 Z1083 21),(R u101 Z2000 101),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z488,(R Z4073 u96 96),Z488,Z488⟩,(R Z1336 u122 122),Z2267,Z3380⟩,⟨⟨Z651,Z4161,Z651,Z651⟩,Z1543,Z2465,Z3654⟩,⟨Z812,(R u107 Z1800 107),Z2795,(R Z3903 u96 96)⟩⟩,⟨⟨⟨Z287,Z4000,Z287,Z287⟩,(R u21 Z1133 21),Z2050,Z3183⟩,⟨⟨Z524,Z4092,Z524,Z524⟩,(R Z1389 u123 123),Z2340,Z3458⟩,⟨Z707,Z1566,Z2594,Z3756⟩,⟨(R u20 Z894 20),Z1847,Z2850,Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
