import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2505831 : Store4 := (node (node (node (node (node (lf 155653) (lf 16174686383) (lf 1810525) (lf 3178785)) (node (lf 96217938911367) (lf 954875284611965060) (lf 106390194929469984315408416) (lf 3490145)) (node (lf 18143888236565) (lf 15906611405) (lf 68727060930637) (lf 117658348077086)) (node (lf 385063) (lf 14430134419) (lf 25233981528) (lf 385063))) (node (node (lf 11074084997) (lf 12819325083) (lf 105181121531399715726917660) (lf 3178801)) (node (lf 14161240211) (lf 113812943986823) (lf 13134568226422339960868) (lf 3211631)) (node (lf 18144022454295) (lf 16040730831) (lf 1135037413527748780) (lf 131955623329876)) (node (lf 1333122667527831560) (lf 9003002018649834291348) (lf 14020102025499227553884) (lf 1333122667527831560))) (node (node (lf 11208302727) (lf 1564735) (lf 139103053717661) (lf 3350935)) (node (lf 1237015) (lf 99135754527527676485861384) (lf 13208364209916567142438) (lf 3506553)) (node (lf 53328528793629) (lf 62128917192777) (lf 111225898279995991999184944) (lf 138553901154406)) (node (lf 11879686309) (lf 1777753) (lf 70926889525345) (lf 11879686309))) (node (node (lf 13490004101) (lf 42336097181701) (lf 123710025162911) (lf 3342667)) (node (lf 1237129) (lf 14631420108) (lf 860261) (lf 117657408552976)) (node (lf 15100813469) (lf 123709085556881) (lf 2056437) (lf 15100813469)) (node (lf 4228243471) (lf 123709622493385) (lf 3416479) (lf 4228243471)))) (node (node (node (lf 1204359) (lf 4093943829) (lf 68725718605909) (lf 3375401)) (node (lf 82209907356971112272592904) (lf 47834058006599) (lf 9445746397715736690848) (lf 3228003)) (node (lf 51131384602653) (lf 1695823) (lf 13429734148748914294828) (lf 1294366)) (node (lf 6912532487) (lf 51132995510293) (lf 8389615707) (lf 6912532487))) (node (node (lf 13221601413) (lf 68723570860061) (lf 123709890977949) (lf 3424565)) (node (lf 5704425491) (lf 127008023109831) (lf 9003074085041039229124) (lf 3441009)) (node (lf 52229017165847) (lf 13893165199) (lf 1648379043718479918) (lf 138552827412566)) (node (lf 163831125229612) (lf 47834326425623) (lf 14020102025498287898684) (lf 163831125229612))) (node (node (lf 11208417415) (lf 12819325087) (lf 1826911) (lf 3260741)) (node (lf 2080563207) (lf 7969930299079227113608) (lf 9076870068535266164902) (lf 3277179)) (node (lf 1297089471455674396) (lf 101553901350691461298487368) (lf 132507191877809) (lf 2064508)) (node (lf 11611185293) (lf 6510288983) (lf 17249050865) (lf 11611185293))) (node (node (lf 9887797121271134789636) (lf 55531042021381) (lf 1008928926708973774) (lf 3490133)) (node (lf 1777801) (lf 7315529805) (lf 860233) (lf 138548129792016)) (node (lf 368677) (lf 8855446076609906966672) (lf 2023651) (lf 368677)) (node (lf 12819226791) (lf 6376104027) (lf 3383707) (lf 12819226791)))) (node (node (node (lf 2483101701) (lf 169328817504276) (lf 53332555767837) (lf 3162411)) (node (lf 7674566190327676371080) (lf 47833655336967) (lf 194620404039779) (lf 3391845)) (node (lf 85837127663781805736230924) (lf 6375989319) (lf 132507057823949) (lf 126457259802696)) (node (lf 3288653861) (lf 12544200349672429617172) (lf 16980599003) (lf 3288653861))) (node (node (lf 7231862348606289805445) (lf 11658900734477227884572) (lf 123709890928845) (lf 3359031)) (node (lf 10182981046450943836164) (lf 1035945575865442438) (lf 9003074083391570215076) (lf 3391859)) (node (lf 7010483411371519295630) (lf 53331750412361) (lf 132507191861423) (lf 131956428636256)) (node (lf 1417261) (lf 12617969311018801217558) (lf 9445872513900345131196) (lf 1417261))) (node (node (lf 1140924423) (lf 1548465) (lf 53332690001951) (lf 3227975)) (node (lf 10256777031044682629126) (lf 8560262142083443753096) (lf 7047274597) (lf 3416479)) (node (lf 10805829777) (lf 114912858284177) (lf 9445818464107209818288) (lf 10805829777)) (node (lf 15906218125) (lf 5973385289) (lf 3187075) (lf 15906218125))) (node (node (lf 918828891648401540) (lf 117111747322053) (lf 53332690051105) (lf 3178845)) (node (lf 32437539397651) (lf 7315628109) (lf 132506789388489) (lf 117658213859356)) (node (lf 6778363941) (lf 5704933395) (lf 2056403) (lf 6778363941)) (node (lf 1450033) (lf 104576584825608357357961242) (lf 3244301) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 4228358203) (lf 68725718556749) (lf 3309867)) (node (lf 1543675923) (lf 56630687883271) (lf 59930162274341) (lf 3457383)) (node (lf 8117288054694580748428) (lf 6375989263) (lf 139104127590605) (lf 117661971955796)) (node (lf 1333091880531165192) (lf 8117540287063797563540) (lf 70926889607229) (lf 1333091880531165192))) (node (node (lf 2617434119) (lf 12684992669) (lf 123709890863261) (lf 3244349)) (node (lf 10537312389) (lf 44535120453641) (lf 61029808365607) (lf 3408249)) (node (lf 8191210140627843072142) (lf 53331750395977) (lf 1974385) (lf 131956697071716)) (node (lf 7315234853) (lf 8191327264458147414166) (lf 9445872510601273245884) (lf 7315234853))) (node (node (lf 4899086345) (lf 2105505) (lf 12913153249393756454942) (lf 3195211)) (node (lf 14429708439) (lf 181425459019852) (lf 7584161893) (lf 3342721)) (node (lf 10805813393) (lf 123709085556937) (lf 1007699) (lf 10805813393)) (node (lf 7449485359) (lf 14564384981) (lf 3260675) (lf 7449485359))) (node (node (lf 96216999387271) (lf 125907571875973) (lf 106389051217826615441096736) (lf 3318163)) (node (lf 120407194820755) (lf 15906513101) (lf 1941613) (lf 131951865233436)) (node (lf 15302230181) (lf 14430150867) (lf 16443547861) (lf 15302230181)) (node (lf 7583703085) (lf 14967070875) (lf 3490067) (lf 7583703085))))) (node (node (node (node (lf 141838207991812) (lf 11879686289) (lf 53332555817045) (lf 3211553)) (node (lf 113810124955783) (lf 1026932878649892996) (lf 9445746397716005191888) (lf 3514795)) (node (lf 51131384569883) (lf 14832738445) (lf 68727060930605) (lf 123155906297886)) (node (lf 6912598055) (lf 1744981) (lf 25233784920) (lf 6912598055))) (node (node (lf 13221568645) (lf 1548349) (lf 105181121517887267174711324) (lf 3244337)) (node (lf 7748434236364146507923) (lf 127008023060679) (lf 125909316706469) (lf 3244399)) (node (lf 34636831121435) (lf 14027448463) (lf 1957999) (lf 1736788)) (node (lf 385069) (lf 1761367) (lf 14020102025499227553852) (lf 385069))) (node (node (lf 13355786375) (lf 4228341791) (lf 139103053652125) (lf 3547567)) (node (lf 2080563219) (lf 128106595147973) (lf 9076870068535266394310) (lf 3539321)) (node (lf 53328528793617) (lf 53331750363153) (lf 111225344864161882050265136) (lf 1884262)) (node (lf 11879686285) (lf 53332287348821) (lf 8657969249) (lf 11879686285))) (node (node (lf 13490069641) (lf 55531042054213) (lf 123710025097375) (lf 3359055)) (node (lf 1777815) (lf 1679437) (lf 7584161865) (lf 123154966773776)) (node (lf 1319057) (lf 132506252353737) (lf 2007267) (lf 1319057)) (node (lf 7449600047) (lf 15101272277) (lf 3449251) (lf 7449600047)))) (node (node (node (lf 9798992004) (lf 20670021668) (lf 68725718605853) (lf 3408169)) (node (lf 82209907429028706310520840) (lf 56630151028807) (lf 9445746396616225063072) (lf 3309923)) (node (lf 51131384569877) (lf 5436465223) (lf 13429788193594314162220) (lf 116561655005256)) (node (lf 6912598055) (lf 12544200349672429731908) (lf 8389615675) (lf 6912598055))) (node (node (lf 11074183301) (lf 4094009373) (lf 139103053766869) (lf 3473717)) (node (lf 1946329093) (lf 118211393151111) (lf 9003074085041039229092) (lf 3457393)) (node (lf 52231030448159) (lf 16040845519) (lf 1648378493358686254) (lf 1753174)) (node (lf 1433773) (lf 52232641372183) (lf 141304224653533) (lf 1433773))) (node (node (lf 13355901063) (lf 12819226783) (lf 53332690034775) (lf 3293509)) (node (lf 47830836371463) (lf 8560226109437932765320) (lf 9076870067985174806694) (lf 3309947)) (node (lf 10805829789) (lf 101553310987325458780586000) (lf 9445818464107210014928) (lf 10805829789)) (node (lf 15906218149) (lf 5973401673) (lf 17249050849) (lf 15906218149))) (node (node (lf 86321394720901) (lf 11953868503918762827780) (lf 1008928926708908190) (lf 3359063)) (node (lf 972865490509791368) (lf 6241755205) (lf 132506789404901) (lf 1179664)) (node (lf 303109) (lf 1728595) (lf 2023635) (lf 303109)) (node (lf 11745419407) (lf 8255152219) (lf 3178761) (lf 11745419407)))) (node (node (node (lf 4630585349) (lf 20804255782) (lf 68725987057741) (lf 3195179)) (node (lf 7674638256168252850316) (lf 56629748359175) (lf 15504023779) (lf 3457381)) (node (lf 103914386186381) (lf 7449731143) (lf 132507057823917) (lf 131954818023496)) (node (lf 2617548809) (lf 121510330785941) (lf 16980598971) (lf 2617548809))) (node (node (lf 1105927) (lf 12685107357) (lf 139103322218709) (lf 3408183)) (node (lf 10537312403) (lf 1646665) (lf 9003074085041038983332) (lf 3539315)) (node (lf 8191075032088930599054) (lf 62127843434569) (lf 131957436235982) (lf 138553498501216)) (node (lf 4094042157) (lf 12617996333166656798742) (lf 9445872513900345000124) (lf 4094042157))) (node (node (lf 4899020807) (lf 1548449) (lf 53332689936415) (lf 3342663)) (node (lf 10671546515) (lf 647245) (lf 7584161895) (lf 3441021)) (node (lf 1319071) (lf 132506252353743) (lf 9445818464106941382832) (lf 1319071)) (node (lf 1433647) (lf 6510288969) (lf 3195139) (lf 1433647))) (node (node (lf 918828892453707908) (lf 125907840344261) (lf 70925010329681) (lf 3277149)) (node (lf 87421711769747) (lf 6241755149) (lf 128108541542600) (lf 123155772080156)) (node (lf 6778298373) (lf 6107619411) (lf 1859795) (lf 6778298373)) (node (lf 3288719377) (lf 14967087323) (lf 3211535) (lf 3288719377)))) (node (node (node (lf 4630814725) (lf 8254890043) (lf 68725718556701) (lf 3326251)) (node (lf 5570207763) (lf 12027736546106405347334) (lf 13134568226422340206660) (lf 3178861)) (node (lf 8117414157133615939732) (lf 100949364644900102929432590) (lf 139104127590573) (lf 123159530176596)) (node (lf 1333122667527847972) (lf 9003002018649834406036) (lf 68727732019261) (lf 1333122667527847972))) (node (node (lf 4764917767) (lf 16980091053) (lf 139103322218653) (lf 3277117)) (node (lf 14295474325) (lf 99135754527527676485877828) (lf 13208364209916567371846) (lf 3424633)) (node (lf 8191210140077751713934) (lf 62127843418185) (lf 62129856946225) (lf 138553766936676)) (node (lf 4094009357) (lf 9076798002144061571222) (lf 2105473) (lf 4094009357))) (node (node (lf 9740205138888510980100) (lf 1153025970829394080) (lf 123710025195735) (lf 3244363)) (node (lf 14429642887) (lf 1695949) (lf 62129454227529) (lf 85771570872336)) (node (lf 1319069) (lf 132505178579145) (lf 811091) (lf 1319069)) (node (lf 4228243495) (lf 123709622509769) (lf 3293443) (lf 4228243495))) (node (node (lf 96217938927759) (lf 125908377247941) (lf 106390194929471084095537184) (lf 3342687)) (node (lf 981886983818403986) (lf 14832738501) (lf 68727060930661) (lf 138548935098396)) (node (lf 125355869642884) (lf 14698586323) (lf 16577781975) (lf 125355869642884)) (node (lf 7583703057) (lf 14698569883) (lf 3178773) (lf 7583703057))))) (node (node (node (node (lf 1106053) (lf 16174686381) (lf 68725987057755) (lf 3244321)) (node (lf 1187857) (lf 1026937276964839556) (lf 8302034753247350751392) (lf 3162467)) (node (lf 33537319477269) (lf 15906480269) (lf 68726792429645) (lf 125354929586206)) (node (lf 319495) (lf 51132995625029) (lf 206716776808536) (lf 319495))) (node (node (lf 10000375941) (lf 4094124061) (lf 123709890978005) (lf 3375413)) (node (lf 1220629) (lf 118210990497927) (lf 128108474179749) (lf 3285391)) (node (lf 18144022421519) (lf 14966972615) (lf 62129856897103) (lf 123159664394326)) (node (lf 483373) (lf 48934106488855) (lf 14020102025499227422780) (lf 483373))) (node (node (lf 11208351879) (lf 4228243487) (lf 8265136760400524181660) (lf 3178821)) (node (lf 47830836371475) (lf 128107132035271) (lf 8781695141208057757862) (lf 3187075)) (node (lf 53328528777233) (lf 62127843385361) (lf 111225898279995991730552880) (lf 138554572243056)) (node (lf 15906250925) (lf 5973401685) (lf 1729453183732678752) (lf 15906250925))) (node (node (lf 900799099506311300) (lf 46734143692805) (lf 122610245099679) (lf 3342673)) (node (lf 1319061) (lf 5436448837) (lf 925801) (lf 125353990062096)) (node (lf 1843361) (lf 132505178546321) (lf 2007251) (lf 1843361)) (node (lf 91277957943850287122137102) (lf 14564368585) (lf 3514795) (lf 91277957943850287122137102)))) (node (node (node (lf 1089541) (lf 20670021652) (lf 53332555767885) (lf 3457321)) (node (lf 82209907429036952849072140) (lf 43435608825863) (lf 1859683) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 6376005711) (lf 13429788191944442740780) (lf 123158724870216)) (node (lf 6912532487) (lf 12544200349672429731860) (lf 8255135803) (lf 6912532487))) (node (node (lf 13221666949) (lf 8389107757) (lf 121510733455517) (lf 3506485)) (node (lf 5704491029) (lf 127008023044231) (lf 8707908163813707907236) (lf 3482023)) (node (lf 34636696870935) (lf 8781650092566125265038) (lf 132507192058063) (lf 125359358771296)) (node (lf 1532077) (lf 12617996333166656897094) (lf 139104127525053) (lf 1532077))) (node (node (lf 7305658333200028598407) (lf 1564849) (lf 53332690034719) (lf 3342661)) (node (lf 5838725143) (lf 8560262138234951729288) (lf 1908841) (lf 3342715)) (node (lf 88521357631633) (lf 123709085573321) (lf 9445818464107210014896) (lf 88521357631633)) (node (lf 12684992653) (lf 53332287332425) (lf 17248952545) (lf 12684992653))) (node (node (lf 95118293082253) (lf 11953940561512800755716) (lf 1004422578034032798) (lf 3359067)) (node (lf 1269787) (lf 7315497029) (lf 128108608659657) (lf 86871887822876)) (node (lf 827429) (lf 5839167571) (lf 2023603) (lf 827429)) (node (lf 16040452263) (lf 6376087635) (lf 3211529) (lf 16040452263)))) (node (node (node (lf 4630618117) (lf 20804255766) (lf 53332555702301) (lf 3244331)) (node (lf 7674638256168252850312) (lf 56630687948871) (lf 1876069) (lf 3539301)) (node (lf 121506572181645) (lf 5302181903) (lf 139104396091597) (lf 138551887888456)) (node (lf 3288653833) (lf 121510330671253) (lf 2072701) (lf 3288653833))) (node (node (lf 1543577607) (lf 16980091067) (lf 123709890928797) (lf 3522871)) (node (lf 14295408787) (lf 44535120453701) (lf 1892455) (lf 3252619)) (node (lf 8191210140627843104918) (lf 62128917192783) (lf 131957436039342) (lf 1835104)) (node (lf 7315267629) (lf 135804653068487) (lf 9445872513899808129212) (lf 7315267629))) (node (node (lf 40133315338245) (lf 2105533) (lf 52232909938719) (lf 3490121)) (node (lf 14429642899) (lf 745549) (lf 860263) (lf 3539325)) (node (lf 15100813471) (lf 123709085573265) (lf 9445818463007429755056) (lf 15100813471)) (node (lf 3288719399) (lf 123709622509781) (lf 3227907) (lf 3288719399))) (node (node (lf 9961593105864873598982) (lf 125908377215173) (lf 53332689952801) (lf 3342685)) (node (lf 102815008792731) (lf 14027432133) (lf 131957033582792) (lf 125354795368476)) (node (lf 125905692565637) (lf 5839151123) (lf 16980549861) (lf 125905692565637)) (node (lf 7583703087) (lf 14832853147) (lf 3244303) (lf 7583703087)))) (node (node (node (lf 9463472261) (lf 8254906427) (lf 68725718491165) (lf 3457327)) (node (lf 10109185061857406386195) (lf 118211393167559) (lf 13134568226422340206628) (lf 3309933)) (node (lf 8117414157133615890572) (lf 14027448519) (lf 1080994217999302828) (lf 125358553464916)) (node (lf 1333122666856742920) (lf 9002984002601856041108) (lf 68727731888189) (lf 1333122666856742920))) (node (node (lf 4765048839) (lf 16980091037) (lf 139103053717709) (lf 3326269)) (node (lf 14295408773) (lf 99135754527523827993837576) (lf 13208364209916567371814) (lf 3449251)) (node (lf 1318945) (lf 62128917192781) (lf 62129722499121) (lf 1867876)) (node (lf 7315365933) (lf 9076770979996205891734) (lf 8658067569) (lf 7315365933))) (node (node (lf 9731907719) (lf 1613893) (lf 123710025195679) (lf 3260747)) (node (lf 118208171532423) (lf 1794253) (lf 7584161893) (lf 86871082516496)) (node (lf 15100813469) (lf 114912724066449) (lf 203417839222866) (lf 15100813469)) (node (lf 3154436111) (lf 15101272279) (lf 3326211) (lf 3154436111))) (node (node (lf 113810124972175) (lf 117111747289221) (lf 106390194929471084095471648) (lf 3375457)) (node (lf 981886983952621714) (lf 15906480325) (lf 62129722662989) (lf 1277980)) (node (lf 15302172804) (lf 14295916691) (lf 206716776808536) (lf 15302172804)) (node (lf 11216124826914795126800) (lf 16846119067) (lf 3277079) (lf 11216124826914795126800))))) (node (node (node (node (lf 1204357) (lf 16174686353) (lf 53332555816989) (lf 3293473)) (node (lf 26940249612297) (lf 1630279) (lf 9445746397716005191840) (lf 3195235)) (node (lf 51129505521685) (lf 8707854109071898083468) (lf 68726792429613) (lf 138549069316126)) (node (lf 843815) (lf 51132995624981) (lf 2056315) (lf 843815))) (node (node (lf 11074117765) (lf 8389107771) (lf 139103322218715) (lf 3391797)) (node (lf 1946329107) (lf 127007083520135) (lf 130307497435301) (lf 3342703)) (node (lf 34636831121431) (lf 16040714439) (lf 62129856897071) (lf 126458199326806)) (node (lf 483375) (lf 52232641470535) (lf 14020088513050138345532) (lf 483375))) (node (node (lf 13355835527) (lf 1432179320012783646) (lf 9298167940976811278492) (lf 3227973)) (node (lf 5838659603) (lf 8560262142083443769540) (lf 9076843046387410583718) (lf 3219847)) (node (lf 1297054836638056464) (lf 62128917192721) (lf 111225898279994892218925104) (lf 1966192)) (node (lf 12684992677) (lf 53332287348809) (lf 141304224686305) (lf 12684992677))) (node (node (lf 9887797121270329483268) (lf 55531042086981) (lf 122609976598687) (lf 3391829)) (node (lf 1220745) (lf 6241787981) (lf 7584161865) (lf 126453501706256)) (node (lf 1351717) (lf 8855378520966094717072) (lf 2056439) (lf 1351717)) (node (lf 11879702695) (lf 15101272265) (lf 3547567) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 20669825044) (lf 68725987057749) (lf 3522857)) (node (lf 6493974569610265067656) (lf 56630687899719) (lf 6913040483) (lf 3375461)) (node (lf 85837127663780156267462668) (lf 7449747535) (lf 139104396091621) (lf 125357748158536)) (node (lf 11678310534) (lf 12544182333624451366932) (lf 1702428837122097210) (lf 11678310534))) (node (node (lf 13221798021) (lf 8389107741) (lf 139103053766813) (lf 3522869)) (node (lf 5704425477) (lf 1035941177416278150) (lf 9003056068993060733092) (lf 3359091)) (node (lf 52231030431767) (lf 1712209) (lf 132507192058031) (lf 126458870415456)) (node (lf 12483674284) (lf 12617996333166656897046) (lf 9445872513900345131228) (lf 12483674284))) (node (node (lf 1122313) (lf 2105535) (lf 53332690001999) (lf 3211591)) (node (lf 5838659591) (lf 8560262142083443769480) (lf 7047274597) (lf 3391869)) (node (lf 10805829789) (lf 132505178595529) (lf 8892402629997261095088) (lf 10805829789)) (node (lf 15906349229) (lf 6510288981) (lf 3162371) (lf 15906349229))) (node (node (lf 112711552966797) (lf 11953940565911115702276) (lf 1843297) (lf 3391835)) (node (lf 32437673631771) (lf 5167947789) (lf 132506789404873) (lf 109961632350236)) (node (lf 6778298373) (lf 6107603027) (lf 2056419) (lf 6778298373)) (node (lf 12819226767) (lf 8255168603) (lf 3178765) (lf 12819226767)))) (node (node (node (lf 2483200005) (lf 20804059158) (lf 68725987057693) (lf 3260715)) (node (lf 7674638256168252833928) (lf 56630151012359) (lf 59930162520133) (lf 3359079)) (node (lf 6936696433977169445004) (lf 7449862223) (lf 139104396091565) (lf 1638472)) (node (lf 3288637449) (lf 9003002018649834406084) (lf 70926889607261) (lf 3288637449))) (node (node (lf 4764803079) (lf 139100906021021) (lf 139103322218701) (lf 3178813)) (node (lf 117108525670547) (lf 40136939708425) (lf 61029808365639) (lf 3375481)) (node (lf 8191210140627843104910) (lf 53331750412305) (lf 131407076245678) (lf 126459138850916)) (node (lf 4094009381) (lf 9076798002144061571270) (lf 9335178535360133824700) (lf 4094009381))) (node (node (lf 4899020805) (lf 2105521) (lf 52232641437727) (lf 3162443)) (node (lf 10671546503) (lf 745551) (lf 7047274569) (lf 3383707)) (node (lf 10805829777) (lf 132505178595473) (lf 1007715) (lf 10805829777)) (node (lf 4228259887) (lf 119311441764553) (lf 3252619) (lf 4228259887))) (node (node (lf 87420906365063) (lf 117111478853765) (lf 106390194929471084095537232) (lf 3211615)) (node (lf 120407194837147) (lf 14832771277) (lf 131957033566408) (lf 126454307012636)) (node (lf 11544076420) (lf 6107586579) (lf 16980549845) (lf 11544076420)) (node (lf 3288702993) (lf 14967070931) (lf 3522833) (lf 3288702993)))) (node (node (node (lf 10000343173) (lf 12819341499) (lf 105180088500219139439820828) (lf 3522863)) (node (lf 10403111059) (lf 127007486189767) (lf 13134550210374361710628) (lf 3342701)) (node (lf 1302559) (lf 14966989007) (lf 1135039063399170220) (lf 126458065109076)) (node (lf 1333122667527847944) (lf 9003002017000365523092) (lf 68726792364093) (lf 1333122667527847944))) (node (node (lf 10134560903) (lf 139100905906333) (lf 121510330736797) (lf 3277119)) (node (lf 117108525670533) (lf 99135754527527676485877768) (lf 13208337187768711561254) (lf 3473785)) (node (lf 18144022470673) (lf 53331750395921) (lf 111225898279995991999184976) (lf 131956831289446)) (node (lf 7315234829) (lf 9076798002144061472918) (lf 8658067553) (lf 7315234829))) (node (node (lf 13490004103) (lf 46734412161093) (lf 123710025162959) (lf 3293515)) (node (lf 963857191810515078) (lf 1794255) (lf 7047258185) (lf 116557896908816)) (node (lf 10805813393) (lf 132506252353741) (lf 2023669) (lf 10805813393)) (node (lf 7449468967) (lf 14564384969) (lf 3350935) (lf 7449468967))) (node (node (lf 113811198713999) (lf 125908377182341) (lf 106390194929471083827036192) (lf 3408225)) (node (lf 1286173) (lf 13758931085) (lf 62129722662957) (lf 109961766567966)) (node (lf 1368103) (lf 14698602707) (lf 25233981544) (lf 1368103)) (node (lf 11879702673) (lf 9224371956933029675162) (lf 3490077) (lf 11879702673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2e1e983cf0e15 0x1d3614783c70759 0x1d3e14a844f0759 0x1c6638c83c90e35) (w 0x1c641e783c50e49 0x1c6e1b683ae8e33 0x1c960e381c9022d 0x1d462d085590715)) (q (w 0x1d4e02f80610015 0x1c2348c6d10d21 0x15842da475585fe 0x1b5c33545b58b72) (w 0x1d5e36b86308b73 0x19fc3acc6d10d9d 0x11ec3adc5a10cff 0x12b42b184b28ebb))) (q (q (w 0x143c0168282895b 0x16442d783970736 0xb82259c37b0aee 0x15941cc475f88ba) (w 0x15c41cd43998742 0x8521d0c5770b5e 0x35c0054761819a 0x15ac1df476381a6)) (q (w 0x117c14e83b98772 0x15ae2b385ae877f 0x926124824b035d 0x1d960b281530e05) (w 0x157233ec6d70cf9 0x18a2357c5e90d5e 0x156c24f47678d7a 0x1dae36886668ed3)))) (q (q (q (w 0x1a02335c67d0cd5 0xa8c1de467d8d06 0x1db613883968d03 0x1dbe38b83e70e69) (w 0x1bb23b8c2a50771 0x774109477382b6 0x9c41cc41dd83c2 0x1dde0a581328eeb)) (q (w 0x122a3bcc6310425 0xf9c379477b86c6 0x143c2da477d8dde 0x17fe2f285fe8eff) (w 0xb6430c86790cbd 0x177c30d47818352 0x1b4435c461b8352 0x83c2c087838c4e))) (q (q (w 0x1e1e2c981ae8f0b 0xb3a3c4c14b01d5 0x189a3c5c2cd05ea 0x14542da478d8da2) (w 0x1a0c31645158886 0x1a0c334478f8cd2 0x1e4e27c85b48f23 0xb823cac76b0d71)) (q (w 0x1e662188797884a 0x1a5a3cdc4610771 0x18640d446978dae 0x36c06a800a8c33) (w 0x1e7e1e483b28f3b 0x1b4a3b3c7670da5 0x1d9c2d247a18d7a 0x1e8e21f87748ecf))))) (q (q (q (q (w 0x2f43d2c0b50015 0x1ea603180ea8f4f 0x182a3d5c27f0739 0x11a23d6c6270da2) (w 0x4e4098832507f2 0x1ebe13a84ae88d3 0x18543d8c6b50ba9 0x72c28f47b38006)) (q (w 0x196a3dac4a9095e 0x1ec616c80030f62 0x16923adc75b08ed 0x1ad432d467f8cfe) (w 0x1ee62ab849c8f6f 0x1eee07b842f07fd 0x6ba3dec5190951 0x177211bc237047e))) (q (q (w 0x5b40cd423f8bbe 0x1044056838c8bbb 0x19fe33f847a8bbf 0x14842a981c50a95) (w 0x79c0c745218a96 0x195634186548f7f 0xe2a3e0c2390491 0x15641c647c384c6)) (q (w 0x179436986690b4a 0x178e314862d0bc6 0x17562eb85d50005 0x8322ebc5e90ef1) (w 0x79c12d45e38bc6 0xcbc2a941e783d2 0x179617685a083d3 0x18d2307c5e70c1d)))) (q (q (q (w 0x139c15f46298bce 0x179c31746358682 0x18be3d981a88bcf 0x6a2334c3410575) (w 0x15642d046158c2a 0x155c24d46d3871a 0x196e32d82d88937 0x1b3c1c585590b49)) (q (w 0x1aaa333c5e10cce 0x136c15d46ab8d5a 0x3dc1ff44db84c6 0x1de6313820e8d9f) (w 0x182a3d9c6550575 0x1b443bc47c58d22 0x17442e780028ef3 0x1746356860c8b9f))) (q (q (w 0x11ea306c0c10765 0x18c410b47c78892 0x3cc08d45e98bd2 0x1784313820c8c63) (w 0x189e13f83988bc3 0x46a3e4c4410735 0x50433f47cb81ee 0x13ec2d0467f845e)) (q (w 0x4dc06980fa8f9b 0xde41ce47cf8272 0x1f4e20d838c8fa3 0xeda3eac45f076d) (w 0x6ba3ebc37f08b6 0x12c2119c2330472 0x72408e47d984ba 0x1f762ad84be8fb7)))))) (q (q (q (q (q (w 0x122a354c6bd0d51 0x1f7e21b86bd86b2 0x1a623f0c2b90a89 0xd4c24446998d5a) (w 0xd4c22f84888fc7 0x122a3f3c2e10fcb 0x121a3f4c35f0872 0x1fa43f3845b0852)) (q (w 0x1fa627d85a28fcf 0x1aea349c6ad0d25 0x15f43d0c5a50f42 0x1fb63ee83b08fd7) (w 0xecc3f7c5b90d6d 0x15f43f783ae8fe3 0x1fd612e849e8fe7 0x1fde27484d50e21))) (q (q (w 0x16c23fcc049031d 0x10c26347fb8a1e 0x1ffe26584f48ffb 0xb02400c25d0581) (w 0xbe42454803868a 0x8fe11f8002900b 0x131a403c45b0771 0x124c27588098af6)) (q (w 0x203602c82c09017 0x1ce627284e10e71 0x203e3a381fb0dd5 0xb3a408c48f0979) (w 0x1aa435d4813854e 0x1c00280de8d53 0x37e24784be800f 0x1aee37481fb0e89)))) (q (q (q (w 0x205636f81fb0e41 0x205e1b184ef059d 0x6ba40cc4330735 0x1f4a40dc23b046a) (w 0xa3c1d647d3815a 0x205e1538816903b 0x9b416c87b70c8d 0x207e27d85010f6f)) (q (w 0x208627484e50e25 0x12c2411c0cd0e0d 0x209e2d788258ade 0x5ea414c5bd0e91) (w 0x1d520bdc0270392 0xf6c1df47558052 0x1ebe2bc87ae877f 0x19fa413c575104d))) (q (q (w 0x176c001467f882e 0x174e2e980028bb7 0x272001c5d90005 0x18440d4409d8bf2) (w 0x17e630981a88bb3 0x7920d4c6170351 0x187c0f246118c3a 0x184e32b82d883cb)) (q (w 0xb6230bc65905b1 0x197c16c461d8cba 0xb6633082d88c3f 0xfc218dc6630635) (w 0x19bc1f846578cda 0x1966344849087e3 0x124232ec68d0921 0x1a2c248465f8d0e))))) (q (q (q (q (w 0x124634284908cc3 0x1572331c6b10ab9 0x1b242c7455d8d66 0x19be366858e8cdb) (w 0xc6a2c7c6cb0b1d 0x1b5c32b431b8dae 0xfc636883f08caf 0x1842331c6d10cc5)) (q (w 0x1a0c04e46118d5a 0x17de32185f6813b 0x17620f2c64303c9 0x1b1430945d98d8a) (w 0x124636284908c27 0x17e22e9c6c70ba5 0x1b1c30b45f98d8e 0x190e363865e8c2f))) (q (q (w 0x1942323c6b50c8d 0x1ad432c46518d6a 0x192635286488cb3 0x6a2001c6a50005) (w 0x1a9430e41a98d4a 0x181e33c86068c3b 0x176a325c6790c95 0x19e430f45db8cf2)) (q (w 0x18f6320863c8c3f 0x83a259c2dd0965 0x13e4258464182da 0xe7420085730b52) (w 0x128232fc5790732 0x5b4105467982da 0x1a1602f88168d07 0x1c3a343c2770015)))) (q (q (q (w 0xb42344c4e909c2 0x1a2e1b184f104ea 0xb42346c78d0d05 0x1a96278836304f2) (w 0x168c36a85e70415 0x16ca356c16d09f6 0x15c4358c51d039e 0x15dc1cd839905fa)) (q (w 0x832359c4330742 0x1b162bf86b58f06 0x127c0da82ed0f01 0xa442ea46c7893a) (w 0x1b261d783b306ea 0x16ba365c3c50e35 0x1aa42a346b18d62 0x1aa627183450afa))) (q (q (w 0x155c31586930939 0x5b426e86ad0416 0x9741cf44dd89f6 0x1b36322826a8d5b) (w 0x1d6424e85570b41 0xdbc3d846d18d22 0xd0416046d786e2 0x16cc0e287868e1f)) (q (w 0x62431741c58b6a 0x6ba0c1c1830e37 0xb623c3c20303fe 0xef240bc335067a) (w 0x61c408482b8ae2 0x20be226847a905b 0x1644232837f0f75 0x187c34e850c8f77))))))) (q (q (q (q (q (q (w 0x20ce17683909063 0x1e4a41ac5d10d7d 0x100c41747938802 0x16c4180851c905f) (w 0x20e617f8072906f 0xb2241dc187097d 0x10f43b6483d8542 0x21060c28216907f)) (q (w 0x1b72421c33d0901 0x1dc2422c15f029e 0x6a431f40dd81ba 0x211e10c8771848e) (w 0xa0a424c0a50735 0xee2425c2ff0052 0x162c2d2484d88ce 0x142a114c229109f))) (q (q (w 0x96a428c6130d36 0x176431048538492 0x64250485583fa 0x15ec15183b690af) (w 0x216e0da850a90b3 0x64135823f0c99 0xde41eb83ba90bb 0x21860eb821290bf)) (q (w 0x12fa431c1b30b51 0x75440848658076 0x1a4c35f41d983b2 0x1a4e2478583093a) (w 0x9aa408c03910c9 0xba442d486585ca 0x1c240ab885290cf 0xa8c40448538dd6)))) (q (q (q (w 0x1d1c38b874309de 0x5be0b788569013 0x215e17582f10941 0x2172434c5c90e8d) (w 0x21a43a4486b8712 0x21be15184c290db 0x67224dc49b0b45 0x6d44314871802e)) (q (w 0xde41eb868090c7 0x21d641a81a090e7 0xb0443bc6550d81 0x1bac103874690f3) (w 0x1a6634c86be90f7 0x21f617282e90ea1 0x21fe30f869d0a11 0xe2a440c5890b49))) (q (q (w 0x1f140ce488386de 0x1f162478187093e 0x13444168313097d 0x2162442c187091e) (w 0xb3a443c3d706f2 0xb82444c4ef0546 0x16c2445c34f06b6 0x175c304488d8b26)) (q (w 0x223e29585408baf 0x1202448c43d05c1 0x8040d7433f867e 0xa741704893840a) (w 0x130c0f6818e912b 0x8c16344c3898e 0xa1416342cf859e 0x226601f82c8912f))))) (q (q (q (q (w 0x14d244dc3810015 0x192c34e489d8642 0x1d4234ec50904da 0x1d643b5850504ce) (w 0x227e0c682168ea3 0x228604a801d0125 0x1faa451c45308fd 0x27c07e47eb8ab2)) (q (w 0x229e33e86c0914b 0x7403948a988f6 0x1222455c093012a 0x45403948ad869a) (w 0x2540e180250606 0x17c00540258122 0x70e2198398822b 0x15f2457c50f0b5d))) (q (q (w 0xb82458c76b0d72 0x1043fe48b386be 0x11ec33583ae8083 0x1ff6453847e8cd7) (w 0x1ec09848b58afa 0x22e61a38546916f 0x22ee1dd8325055d 0x9b245ec0cd0d95)) (q (w 0x1d3245fc5cf0c8a 0x124c25547dd8fba 0x230e1bc83bc9183 0xe5a462c32f0aa1) (w 0x53c07d48c786f2 0xe5a09dc13b0272 0xe42464c3e104ea 0x12221e6c3cd04c6)))) (q (q (q (w 0xfb41c648cb86c6 0x1d5c35b43ed87d2 0xe5c016839a919b 0x1e3e3c7820c805b) (w 0x33422881410cd5 0x2fc13b83988cd7 0x2346056820c919f 0x15fa469c57b0779)) (q (w 0x72c0bb48d58d72 0x236613a865e91af 0x16ca340c57b0d01 0x9d41ce48db847a) (w 0x15dc22085b691bb 0x225e167889691bf 0x3aa40cc5771031 0x7605c811d003a))) (q (q (w 0x1a52470c3550911 0xc941de48e38bce 0x5443d448e58776 0xe6c17d839c8f53) (w 0x23a6218839891cf 0x23ae1db804b0775 0x121a476c2ab0771 0x29432f415d82ba)) (q (w 0x197e105820d02ce 0x2372477c0a50419 0x15dc41f48dd8af2 0x164c1fe80fa907f) (w 0x15dc05d87c887fb 0x23c61bc83d90f93 0x160a12cc25901d5 0xa9c16648f389d2)))))) (q (q (q (q (q (w 0x22be2ba88ae854f 0x121a402c8050b69 0x121247ac5cb02ca 0x13842c1448586b2) (w 0x23e61be839a91ef 0x23b2446c50f1119 0x18435248ed81b6 0x23ee1e285828d4b)) (q (w 0x1fea47ec37d11b9 0x15c42d747fb8aea 0x15dc17a82f9072e 0x240603082c891ff) (w 0x240e2bd82a30991 0x1a020aac15508d9 0x9d416343818702 0x11b614e834f09e2))) (q (q (w 0xee402f831f0591 0x2f43d5490581b6 0x241e06082168f57 0xeea463c275118d) (w 0x235c254490986fe 0x235e2b28573095e 0x23f2485c36305a1 0x15dc1cb48fd816a)) (q (w 0xb74235490d8866 0x24460e48176921f 0xee41dd82ad1135 0x15ec439489b8af6) (w 0x244e017817690e7 0x245605480af047d 0x3ea333c40f0ccd 0xd6417042218442)))) (q (q (q (w 0x87c0d7434d869a 0x231e2bc88c6843f 0x4ca3c4c0d70f11 0x50c23f42218442) (w 0x1db6218876c922f 0x176c420c0cf1081 0x6e42d449198c32 0x1d643c6822d0416)) (q (w 0x85c01e83b09237 0x1b0c35b86290b72 0xc2c14d491d819e 0x2486131849e923f) (w 0x132491c6d10d71 0xf5c46e4925850e 0x124c437492786f2 0x24a615a847690df))) (q (q (w 0x15fa495c5e90c11 0x1602496c5bd09ca 0x1dea497c5bf0792 0x74428e477b87ce) (w 0x10344214305860a 0x210e18f848a8a3b 0xe023c9c2230f25 0xc8429b438181aa)) (q (w 0xa02498c54d0aaa 0x56c12d4933805e 0x1a061ef8680926b 0x1452402c4371009) (w 0x15e44254515847a 0x24de1cd811d0732 0x231a433c53d10cd 0xf9447e48c787ae))))) (q (q (q (q (w 0xe061ef838091fb 0x1a2a28ac5c90a29 0xf9c342468b87c2 0x37e26780de8d0b) (w 0x23fa464c5791191 0x15d444648ff85ee 0x1a961f386a4911b 0x12ca236c3d708d9)) (q (w 0x133c34944b38856 0x1d4620c87508d27 0x13223e2c4d10f89 0x20b2262c4c50ad2) (w 0x106443e44c989a2 0x13542708736905b 0x21f60b687848e6f 0x24e6201840d05b1))) (q (q (w 0x24ee247816d093d 0x19e249ec53105c1 0x1a4434687c30f26 0x137c2c186b90ed6) (w 0xc16182811c89bf 0x204431747938b6a 0x82c0eb82190132 0x84c10b819b041e)) (q (w 0x61c314860f0bce 0x66c0d9820a8c5f 0x183c2f3862f127f 0x175c0cd462f830e) (w 0x61c26881d903c6 0x2642ed41d98992 0x127c10b80191022 0x1e343488757041e)))) (q (q (q (w 0x5b4247860b0c12 0x83a2ebc18709a2 0x18262f3862f001e 0x9ac2c483710ab9) (w 0xbb429d885b0bb6 0x12743638013056e 0xdc3048695093e 0x1a6c2eb819d0336)) (q (w 0x221430c85d90c96 0x123c0c384d1097e 0x766264816d03b2 0xdde2c683770ab9) (w 0x162c13586d70ab9 0xbb432d88510c8e 0x173c1b786cc84d7 0x9ac2c683770aba))) (q (q (w 0xbb429d81b503b2 0x1a5424f849d056e 0x66c26488850c12 0x134425f819d006e) (w 0x83a135c48f030e 0xbf42da417382e6 0xdbe17d893285fb 0xdde1c789151271)) (q (w 0x127e10788e3093d 0xa0a264c2190425 0x1296473802f094a 0xeb415d836b0d59) (w 0x1b0432a86b70b72 0x157641487468a77 0x1cb411e843b0f25 0x16f42e1815b0e76)))))))) (q (q (q (q (q (q (q (w 0x122a2ebc5390b76 0xd8c1f0843502c2 0x22bc3a345d98b9a 0x1202305c5bb0b86) (w 0x1b1e2be862f914e 0xe2a366c28f0761 0x22fc36bc2d90812 0x31c10b472d847e)) (q (w 0x216e0ef852a90a3 0x1b2e36587ef11f5 0x1caa3f7c3430d8d 0x15f2442c70908a2) (w 0x10ac448487990f2 0x1ee63dc87e8914f 0x1fa62df85c30e89 0x1d223f9c3c90fe5))) (q (q (w 0x51437648e38b7e 0x50c36d49338dba 0x121a499c9330282 0x77c2a248439086) (w 0x6d4418494183aa 0x16024a1c53f0a8a 0x73410f47a18f42 0x1ddc08c811b03de)) (q (w 0xe406841ef826a 0xee210fc2150426 0x1f5a01fc03f0086 0xa6a021c57b0546) (w 0x146c2d747778ca6 0x138c2c247d78d62 0x11fc173847a928b 0x25261988780928f)))) (q (q (q (w 0x19ca4a5c2770599 0xfcc235461d8c3a 0x21be276886e929b 0x253e38a83430dd1) (w 0x25460e581c10a9d 0x15122f5c5cf0bd5 0xbec17e49538682 0x16d42c8844485fb)) (q (w 0xf2c1d644458b62 0x5941ee848a92ab 0x7440e7811c92af 0x2841fd80fa839f) (w 0x184c338841e8143 0xa4448a865c87f7 0x112c32d441f851e 0x1e344684959889e))) (q (q (w 0x257612f87b092b7 0x2f44afc3e50731 0x179c107496184ee 0x132a4b2c6c312c7) (w 0x5b40d04967831e 0x160c41a819e92d3 0x25ae0c38212906b 0x1b1a3ecc1670fb1)) (q (w 0x140c3c0496d828a 0x25c60c3819e92df 0x1eb60d087ad0415 0x8fc3bb497382da) (w 0x25d602c89688eef 0x25de25589130951 0xeba4bcc0a50d89 0x11c09d497b818e))))) (q (q (q (q (w 0x4ea4bec0090096 0x1260048049008a 0x10cc2bb83790059 0x1fd63fa839e8277) (w 0x16a3eec28f0fb9 0x33c3f645eb8bd6 0x1a5c3ee42998532 0x186c35347dd8b72)) (q (w 0xabe02382ae8fdb 0x12024bfc02b02ed 0x260619c82c105d6 0x260e30a81850ba9) (w 0x26162c483e90b41 0x168e2c582270b45 0x6d62a281b50a7d 0xe624c3c22312f1))) (q (q (w 0x1743c440238046 0x262e02c82be9313 0x175219fc413067d 0x63414c498d819e) (w 0x76c0f184bc831b 0x84c0c8820a8533 0x87c00185fc931f 0x26460de8546843f)) (q (w 0x5b424786090339 0x1da613187689327 0x17524cac0470265 0xc342a24997815e) (w 0x22fc1c54999862e 0x9b41f488829337 0x1b5a441c64d05b2 0x1aba36bc64d04da)))) (q (q (q (w 0xb5c210499d87d6 0x268648f83ac933f 0xf1420485890f41 0x2696133838a9347) (w 0x1aba4d3c03d0339 0x6a431d458f8b1e 0xd8c16341a98462 0xa243d842c789de)) (q (w 0x7ec1a5463b84ca 0x26ae10d86ae9353 0x682438c00f10e1 0x14fa4d6c00f002e) (w 0x13e44d7c30b0626 0x26ce12f82d89363 0x8c20f9c1f30c29 0x1a44250868d037a))) (q (q (w 0x26de43381a0936b 0x6844dcc08d0bd5 0x6ee0d981bb1377 0x1d363a7874d0f6d) (w 0x7d40cf81df0a85 0x1924144826c937b 0x108433886730c26 0x187c330464985d6)) (q (w 0x26fe144828f0ce7 0x1edc32282950921 0x167435789bf04da 0x232248c2eb0c92) (w 0x67c2a0805b0692 0x26fc30f858e80b7 0x65c2a1408d8512 0xb9c0d382c10a56)))))) (q (q (q (q (q (w 0x1714210866f05e2 0x107c357859707d6 0x2b41b68289051e 0xe2436c86a70cea) (w 0x1abc14a86608b1f 0xdb420c85970dae 0x175e2eb86f48b2f 0x27060fc81f50c29)) (q (w 0x196a4e1c2f10a19 0x7ca4e2c4190812 0x13c425641f383ee 0x26f430a41f78a1e) (w 0x16242c685c50a1a 0x107c12f865b0d5e 0xdb414482b7056a 0x149c2a149c782d2))) (q (q (w 0x6724e4c9c10c2a 0x18540f981d50bd6 0x89c10549cb8baa 0x267e169899e939b) (w 0xd244e7c08903f9 0x27444d4853e93a3 0x26e64dc819e9353 0x27460c189cb0335)) (q (w 0x1a343bb859f133d 0x1a441c486791276 0x245433a80af015a 0x22429f81fc93a7) (w 0x18ec330899c93ab 0xe341c7816d05d6 0xa3c1b683c5041e 0x275e0c982c0933b)))) (q (q (q (w 0x60430a49d98426 0x22fa4eec19b13b7 0x277e1c6838f05d6 0x266e169899f1335) (w 0x5b42c749e18eee 0x278e10d866e8b1f 0x137c3a449e587d6 0x82c4f286af083e)) (q (w 0xf141c489c50b1e 0x1b0432a86c30bce 0x23ec35b86bf0d56 0x163e14485bb06da) (w 0x6040d9821b0c29 0x6740d0820b0d5e 0x1f0c15b89c70cc2 0xa3c4ce858f0716))) (q (q (w 0x1b0c2f3860f078a 0x1afc35586b90ed6 0x17541b688fb0d6e 0x8fc36c869f0bb6) (w 0x83c0b689de8b1f 0x1dbc0b280ea938f 0x25c44f3c04f0e6a 0x1df411e871493d3)) (q (w 0x594075825b07ce 0x54c11e825a8efb 0x1c0e38187330de6 0x1d244f5c23d0df9) (w 0x7c4381816504b6 0x1ddc4b5824113d2 0x183c3148597133e 0x19d42ed85bb0d6e))))) (q (q (q (q (w 0x271c05680a5047e 0x179c35c876b0b1e 0xdb41e288fb0d86 0x1d7c384459782da) (w 0x1df407484871086 0x12c23afc70302ca 0x1aea4f4c5750b5a 0x27a441187150f52)) (q (w 0x1df412d80e90ebe 0x12340f8870302ca 0x87403a86af1372 0x14e42eb89c9034e) (w 0x1b642dd80c10b8a 0x18140a485f5047e 0x24622ebc2410baa 0x155c2c584bd03c6))) (q (q (w 0x61c4b585d70b4e 0xb9417682ef0eee 0x97445f82d305c6 0x5a410485970716) (w 0x334060816702da 0x1d642fb860f0c52 0x1adc35f86ab0d2e 0x163c4e380ad014a)) (q (w 0x1b0c2f386b90ed6 0xf1406380cf11f6 0x27040cd44bd86da 0x61c4f045978992) (w 0x19d42ea85c50b2e 0x19822ebc23f0db2 0x89c11686af13a2 0x16662ed85d70b32)))) (q (q (q (w 0x175e3a487930df9 0x1cd43a4843b0df9 0x171429c87650bae 0x175e24a82230b76) (w 0x277235dc1810335 0x6ec2eb82271396 0x9ac3bb891f062a 0x52425e820b0b32)) (q (w 0x163c4e380a5015a 0x175432986d90c0a 0x33406383c5047e 0x179c3078629019e) (w 0x1ae43b586c30bee 0xdb447d86b70d2e 0x2bc0b5820e897b 0x21f44ce89de8b1f))) (q (q (w 0x163c2ed83c506da 0xb9c10e89d88b33 0xe241f584210cde 0x67a381c0ad0cea) (w 0x24640c0821303ae 0xadc12f82d90b1a 0xdb40b487030716 0xadc0d047038512)) (q (w 0x2794118838b0366 0xdb4381820b0436 0x26cc1c54703815a 0x1abc38189c50b12) (w 0xa2431c836d083e 0x1d7e3f081a08e07 0x1d7c0ca88670581 0x142c0d384c90a56))))))) (q (q (q (q (q (q (w 0x271442b81bd136a 0x98c3e1868d0cf2 0xa24147870302da 0x1a443078629078a) (w 0x1afc35586c10caa 0x8fc353869f06da 0x2b42c785d50c72 0x179c35c876b0b32)) (q (w 0x1adc06380cf0d86 0x19d44cd475f91f6 0x1a402d477d847e 0xbcc17389b880b7) (w 0x7740f1805b0fc3 0x17542f8823f0cca 0x16a411c5d30bda 0x8743f086af096e))) (q (q (w 0x1994411891900ea 0x17542fa85f1047e 0x1ddc0c385d30bda 0x17b603489a880b7) (w 0x17b417982e713a9 0x1d410e86af096e 0x16c43081971232 0x8fc34f86651386)) (q (w 0x61c31185f50be2 0x175430281490eee 0x7860f0807480b7 0x7f435784b70a7d) (w 0x65c48c8089043a 0xbb417789b910c2 0x16c1c588bf05ca 0x188c30281690292)))) (q (q (q (w 0x1ddc4b581e1030e 0x17d41b680ad0efa 0x13244e5405b8baa 0x66c10581e18366) (w 0x1df43bb818700b6 0x273a02dc0ad06da 0x125c29f89bb032a 0x69c264821b0d5e)) (q (w 0xc540dd80690462 0x247c0a482670626 0x9ac105838b0eee 0x1dac02d816d13a6) (w 0x8fc329836d0d2e 0x18e431186050be2 0x26e202dc0ad0baa 0x1abc034858b13b6))) (q (q (w 0x247c33082d3062a 0x8fc32985db0eee 0x16a2173c5d50be2 0x1cb41c582ef85da) (w 0x1852179c5d5138a 0x6442c5821303ae 0xa5433082e70d5e 0xdb40b4820905e6)) (q (w 0xa5605685db0baa 0x8b44e589d105cd 0x52414a820b044e 0x2b42ea860506da) (w 0xc544e589ba852b 0x247c03482270292 0x1d44105891b0eee 0xa540b689d304d6))))) (q (q (q (q (w 0x1664056875f00b6 0x12f432985f10c0a 0xf142c7823f0baa 0x18a406780cd018e) (w 0x1b0c2fb85e70c1e 0x1a5c35c87590ed6 0x23ec35f86ab0d6e 0x109c21b82e080b7)) (q (w 0x16e402d83ac852b 0xdb447d86cb0d6e 0x31c31d405b878a 0x276a173c25f0076) (w 0x107c2ea86af0b1a 0xb9c201838d0132 0xadc0cf81a102d2 0x1dac361860f04ca))) (q (q (w 0xf141d6803b0d72 0x23ec35b85b90d96 0xddc1c542b786da 0xec35c876b056e) (w 0x16e41d682890d96 0xdb41e288fb0d6e 0xb9e494838a856f 0x26fc04689ab0419)) (q (w 0x24e448a808d86da 0xbce1448403081a 0x1abc0a3858d03e5 0x175423c8603019a) (w 0xad412f863b0ba6 0xe2c04c80af083e 0x179c15b82f3071a 0x177c360867d0d86)))) (q (q (q (w 0xeb401d86b90ed6 0x1adc2dc86cb078a 0xb9a15bc36d11f6 0x1dac15b840f0b7e) (w 0xeb4360867d0d72 0xf1447d86b70b72 0x1d3433042b786da 0x18f4118821b0d5e)) (q (w 0x83c326864b02d2 0x16e4000826d041a 0x42c788be8003 0x177c36185e70712) (w 0xeb401d86b90ed6 0xf1447d86b70b72 0x100c15b86cb06da 0x182c39e4001881a))) (q (q (w 0x22c0a3847f0e92 0x82c10980690326 0x19bc4f2821d034a 0x198406686af0b0e) (w 0x18a43a7830b062a 0x176c20085f70bce 0x2642ea86050be2 0x22e2dc83ad0076)) (q (w 0x19bc4f2821d131d 0x1d3c04586610d5e 0x2bc48a85db1272 0x1034000838f0132) (w 0x1b0c2f386290806 0x1dac2ef86c10cfa 0x16e41d6803b0d72 0xdb41e288fb0d6e)))))) (q (q (q (q (q (w 0x8f437740018d96 0x22e3a381f70ff6 0x1cf438b81f70e8d 0x66c0fbc1670e92) (w 0x974361860f030e 0x11dc2e182d30eee 0xec05788bf05ca 0xadc35b85b9075a)) (q (w 0xe2c365838d0132 0xf141b686b90ed6 0x447d86c10cfa 0x7dc0ce42e780b6) (w 0x3340c38147010e 0x11dc23c85c305ce 0x181416982e50eee 0x2bc12e85d5117e))) (q (q (w 0x41c6838b0132 0x1b0433e86c30c1e 0xec35c876b0bbe 0x23ec35b85b9075a) (w 0xadc365836d078a 0xb9436b400180b6 0x11dc05789150616 0x103c2df838d0716)) (q (w 0xeb401d82b70002 0x1b043b585b90cfa 0x23ec36586b90d6e 0x602d83c506da) (w 0x15140fd80cd028d 0x6f428585c308fe 0x19e4346830b0626 0x19f420683891272)))) (q (q (q (w 0x245434f85df0d82 0x2bc05485d50c0a 0xeb4365803b0c82 0x1afc35586b70b72) (w 0xf1436185e70ed6 0x23ec35c869106da 0x10bc22182e0810f 0xade37c879303ef)) (q (w 0x1454170842f0f95 0x1d2415b86fd0e12 0x88c1848479027a 0x9ac1058777123e) (w 0x1a5c24a886d019a 0x2942ef86c10cfa 0x2bc05489150ca6 0xeb4365803b0c82))) (q (q (w 0x183c2f386b70b72 0x21c3e1816d0d86 0x23ec35c876b00b6 0xade00083c506da) (w 0x247c2f589b70d25 0xadc2e18477068e 0x19f40b680870f86 0x194c05480af0d82)) (q (w 0x1dac32089150d3e 0x1b0c30785e70d72 0xeb401d805b0002 0xf1447d86b70b72) (w 0x268a043c6cb06da 0x247c4e882d9044e 0x1f0c23b85070616 0x103c2df87510da2))))) (q (q (q (q (w 0x24540548653010e 0xeb401d8641015e 0x179c3b585b90cfa 0x1ae435b86c10c1e) (w 0x5b447d86cb0d86 0x402d83c506da 0x97c148863a8003 0xec406589148077)) (q (w 0xdb412f803b05b2 0xf9c465403b8152 0x115c22a803a80b7 0x21e01b89a68077) (w 0xec401c80350339 0x9c4884087810e 0x1cd215bc4b10197 0x8ac10842e78b96))) (q (q (w 0x31c2e742f382d2 0x108432486710762 0x31c04e430b85d6 0xc5c2608660813b) (w 0x267416c81810d5e 0x277c11f89190cda 0x40c04e80030bb6 0x1a5c31486c1044a)) (q (w 0xfb448e86b70b1e 0xe341c782eb041a 0x1ae43b5836d078a 0x1b0c2f3820f02d2) (w 0x31c1d8410391f6 0x25643db85d5011a 0xbac081830b089e 0x1dac1c6838f07da)))) (q (q (q (w 0x179c2c785b90d72 0x23ec48e86b70d86 0x1dda046c36d078a 0xc2e10b8103830e) (w 0x33422b803b0762 0x14a201dc0a906da 0x61c4b584c103c6 0x220c357841f0cc2)) (q (w 0x1a5c16b82d507de 0x19ba18ac6a706da 0x130432e86af043a 0x1aba1bbc6970426) (w 0x64c32e820b13c6 0x1df415f8377030e 0x1164188830d062e 0x15d425743778cf6))) (q (q (w 0x82c0b387490e7a 0x130429382470992 0x12d40c3896b09ea 0xacc20f848d0cc2) (w 0xc5444186af0a72 0xddc16b82d507de 0x176c48a80ad0d2e 0x97405480030c7e)) (q (w 0x91e2dc836d0076 0xec410b87030205 0x16e41b68377019a 0x2a42ea8915015a) (w 0x91c1c583e9133e 0x1ae43b5860f0c52 0x2b435b86c10caa 0x404689150cea))))))))) (q (q (q (q (q (q (q (q (w 0x247436185e70b1e 0x40e1b683c511f6 0x1cf2123c3ab0615 0x150c43687490116) (w 0x82c10981670322 0x69c10d821d0a56 0x197435785870cde 0x7ec0a3408b8d4e)) (q (w 0x14a42e1851d0a8e 0x61c4b584c103c6 0xb9417682470116 0x24e41c5825d04be) (w 0x1144227844b12b2 0x175435386010206 0x2b405489150b9e 0x1dac3148001011a))) (q (q (w 0x1b0433e86970d72 0x179c2c786bf0d56 0x23ec48e86b70d86 0x17b2045c36d078a) (w 0x6ec03489bb032a 0x18842f785c50692 0x175c29f408d8b9e 0x7ec4f381a08207)) (q (w 0x1d404681030696 0x5b4135818110b6 0x99c2e985f30d2e 0x173c300814904c6) (w 0x7842ee40758182 0x125c03a408d82da 0x91c1f783b10d5e 0x1a9c33285b905b2)))) (q (q (q (w 0x98c04682670db2 0x40c0fe407586da 0x6543578089092e 0x1a411889bb0436) (w 0xc3418c83170376 0x524046818100ea 0x16e413182670076 0x2b4052816d06da)) (q (w 0x18042f789150db2 0x2a42e786370c42 0x215c1f4842080eb 0x22403a838a8113) (w 0x19d4056816d06da 0x24e44d24075922a 0x175403a844f12b2 0x83c10580a9122a))) (q (q (w 0x163c48e808b02da 0x1adc00083c506da 0x17dc2f3860f0c52 0x1ae4348876b0d86) (w 0x1d647d86bf0d56 0x1162044c9990a11 0x185c11f8677018a 0x64c15f408b85b2)) (q (w 0x193432e826d0982 0x1b0432a86b70d2e 0xa4402982bc811b 0xc5c11f808c818b) (w 0xec404580c7061a 0x10642ce84910d5e 0x83c1f6820d081e 0x1f4c2dc838d071e))))) (q (q (q (q (w 0x179c2c786b90ed6 0x23ec48e86b70d86 0x1302045c36d078a 0x75c4dc408d830e) (w 0x1a448c81810426 0x1a62e785ef02d2 0x162c034859d0415 0x524046865d0d5e)) (q (w 0xc6418b84570576 0x10644e28311061a 0x183c314840f0712 0x1b0432a86970bee) (w 0x1adc35c876b0fa6 0x173c30085d5122a 0xf1448e808b0152 0x1b0c2f3858f06da))) (q (q (w 0x8242cb406991f6 0x16f432e89a3030e 0x18a41f783150d5e 0x17542ed876b0c1e) (w 0x1b0c2f3858f0152 0xf1448e808b122a 0x23ec35c836d0d6e 0x7cc35d86188207)) (q (w 0x16a40a38209044e 0xbb42df84811236 0x1d6416c845905ca 0x8cc12d41498cf6) (w 0x16f437e887b0eca 0x2242d441a78b76 0x7940e98241034e 0x5a40cb81931232)))) (q (q (q (w 0xb4c2f386290416 0x22618b8319089e 0x69e10981d70335 0x82411686190302) (w 0x1974357858b0112 0x9b415f808d00b2 0xb4c188830d062e 0xe2c01d81030292)) (q (w 0x193434f860100d2 0x24542e785db0baa 0x18a4000808b0152 0x1a5c2dc87590c1e) (w 0x1aac360867d0caa 0x1dac03a87d30d7e 0x1b0c2f3858f0d72 0xf1447d891d0d6e))) (q (q (w 0x21842ee400186da 0x8b42ed86190302 0x83c10580a9044e 0x163c48e800102da) (w 0x18a430785e700ea 0xf141b688fb0d86 0xee27584a88003 0x672034c0c70429)) (q (w 0x8fc00d80138026 0x146c0bb407590a2 0xee249803a8113 0x14fc29581f50a8d) (w 0x40e2c586ae8117 0x52636186290ec1 0x12720ddc1530ee5 0x88409c41d3891e)))))) (q (q (q (q (q (w 0x1b6a0f0c0d70106 0x1b720f2c14b02a2 0x5660f286ed02b2 0x6ba0f2c4fb0941) (w 0x47408d806d01ea 0x3cc0f7406d846e 0x7be20886fc835f 0x6ba0f9c5270a89)) (q (w 0x9944ae41af81a6 0xec401a82bc83fb 0x195435b85b90522 0x118c170421b8d82) (w 0x886449825a843b 0xb82118c48d098d 0x14c42a8423786c2 0x99e2ea8958848f))) (q (q (w 0xbe424581550905 0x1ac42d782db05ba 0x9b6280896e82ab 0xb56214843905c1) (w 0x12b2025c04b1329 0xb8216bc51104e6 0xa1c1d6430b8542 0xc560ed8846861b)) (q (w 0x181c30c4317842e 0x268423b4319828e 0xd2e1af848a8693 0x24921bbc0f70231) (w 0x6dc0d4438f82fe 0xf9e05686fc875b 0x19e21f7c69704d5 0x203220cc5b509f2)))) (q (q (q (w 0x183c1f7441f8686 0x5b424e86950d1e 0x20dc0e243ef891e 0x1e1c0ff82030b26) (w 0x14b4262442184b6 0x110e2968552885f 0x244c140823b05f9 0x13ac25484ab005e)) (q (w 0x116624985750a1e 0x15d42548089095d 0xb841a785548113 0x12a42c8889304e6) (w 0x123622c86888907 0x1fec446856f0905 0x1cf2241c50f0aea 0x125e241849189c2))) (q (q (w 0x1d1a246c4cd091a 0x123624684a189ca 0x13842a6850f0e79 0x1334449881b0a5e) (w 0x123425084b7846a 0x123600087430706 0x125e26684970e2d 0x1cfa25ec5c90941)) (q (w 0x12f4000450789ca 0x1354000448d891a 0x13c4241448d891a 0x88612482208907) (w 0x12f639e84830e2d 0x142e2a6852f1035 0x10ba297c88d1125 0x9cc3de442f853e))))) (q (q (q (q (w 0x110e1a784428a7f 0x74a2a1c52d05c1 0x9ac3a141d389a2 0x13ac460454d82da) (w 0xcde19b847e8aa7 0x1ac22c7c7a90dc9 0x82a2cbc5af05f2 0xac257459982d2)) (q (w 0x12be030827901d6 0x10a2d7c0291071 0x15ec437404387b6 0x4ee1ea813a8b8b) (w 0x10ba16bc4f105ad 0xbac435442f89de 0x177e268893a8baf 0x7822f6c4d512e1))) (q (q (w 0x62c43040098012 0x78626883ee8317 0x272135c16d04d5 0x8bc4ad409d86ea) (w 0x2616f800887df 0x137a0d7c0b3035d 0x15c3d844df84c6 0x135c39f45ef8676)) (q (w 0x9044b544d789ce 0x164421381548be7 0x1a5c2e8826a82ab 0x17d60de854084d7) (w 0x139c15d85ef0579 0x17de3f6852a8bdf 0x110a302c0f70269 0x110e277842f0f7e)))) (q (q (q (w 0x1bba303c3410df1 0x2b437a460b815a 0x188e3aa811c8c43 0xe2a31bc4d50e85) (w 0x71c4bb46398f2a 0x190231dc4930aa6 0x1644358463d8f1a 0x22401581c28c7f)) (q (w 0x13b413a87af07c2 0xac1cc46498926 0x96c0ff81c48c97 0xd241b98816838b) (w 0x2fc08e41ff88ee 0x1f409c406b80d6 0x124c27687ae8693 0x227418e84ca8ca7))) (q (q (w 0x89411586188ccb 0x18c605b86308cdb 0x33c10b803d0f3d 0x19be13d82e0807b) (w 0x19c64a283410ff9 0x11042c8837b0d9d 0x19de0b489188ceb 0x2c233dc373075d)) (q (w 0x82a058c5cf0bf6 0x2c22fdc0b1002e 0xdd44bd4693801e 0x1b60a6806c8d63) (w 0x23a048c0770121 0x16bc1b3807980f2 0x2434324881b04a2 0xdec0aa85b30fae))))))) (q (q (q (q (q (q (w 0x210c47f82e10b22 0x39400585cb0916 0x10cc2bb83a301ce 0x2ec05e80b507c6) (w 0x1acc421866e81cb 0xdec0e184330b96 0x3940b283e31032 0x12cc45940e58e6a)) (q (w 0x10cc3bd848b1086 0x9462e383e30387 0x39607285c782ca 0x882324c0a50d59) (w 0x16cc2da85930a2e 0x29c05585da8443 0x39607287348d5b 0x19b2359c2831219))) (q (q (w 0x15d42a946ad8d5a 0x123407287228d77 0x5ce055817281cb 0x15dc215837b072d) (w 0x1b3e2e187468d97 0x17a236bc22b108d 0xc7c2a845e9830e 0x16b446284788db3)) (q (w 0xfe407d46e58802 0x2c04081390262 0x206016839b016a 0x3ee28784eb0c75) (w 0x15dc220814f0441 0xc7400489668263 0x15442b3856f063e 0x92412585170b62)))) (q (q (q (w 0xfe6296815304b6 0x17a20a4c1490b05 0x24f437245e9819a 0x212231dc42b087a) (w 0x1b961d7820d06d6 0x18dc2c185e90d6d 0x17a638483c90e86 0x1cf4377c68d0d71)) (q (w 0x12de25b80fb0b06 0xf242bb85bb0446 0x150c0f446f58bd2 0x1004215843d08f2) (w 0x1c0e274849683d3 0x127415a855b12a9 0x1c5c39e816d0cf2 0x154427784eb09f2))) (q (q (w 0x10ac2a185bb03d2 0x100423c832f087a 0x5fc21741e98792 0xd0c39e87170bba) (w 0x7a40f8887b0a5e 0x10ac21e847905c2 0x14e41e485bb0802 0xe6c052863c83d3)) (q (w 0x16cc3bf85710e7a 0x1bf215ac5770b76 0x11e622081e90282 0x1a442dc867d056a) (w 0x1ae435b86c10c1e 0x1bd438185830d86 0xe8c44287090bd2 0x1cf22f4c3c90b76))))) (q (q (q (q (w 0x15c445786f58d06 0x1b9406081530102 0x88c2dd83c90aee 0x8ec124823d046a) (w 0x1b0c2f3881b0bd2 0x1542040c6b70b72 0x51429886eb06ae 0x10f42d6863b05c2)) (q (w 0xf242dd80810856 0x224c11e86fd1036 0x206360867d046a 0x1bac38b828f1315) (w 0x14c42a88357069e 0x10ac21e85ad05c2 0x1cf428783a08a63 0x14c41068683014a))) (q (q (w 0x179c32a808108e6 0x18dc2c186c30d82 0x88c2dd83c90e86 0x12dc40d82351126) (w 0x16ec1e485770446 0x96c0f885dc8103 0x25ac3ee8241097a 0x18a43078153030e)) (q (w 0x18dc2c186c30d6e 0x21ec1fc43a18e86 0x10f40f482e1028a 0xad42dc867d0856) (w 0x1adc360860f0d22 0x1c0c2c186c30d72 0xf2429c85770742 0x17a404081310dfa)))) (q (q (q (w 0x14bc39e41e98b76 0x9041d5825b01be 0x54c0c3896b042e 0x1b0c35b86290d2e) (w 0x37e3a186370b06 0x110c39e89750e2d 0x240f8887b0a5e 0x10f4170815307f2)) (q (w 0x1ae430782b50856 0x37c38185830d86 0x20409881e90892 0xf242bb85bb0bd2) (w 0x160a040c6cf0a72 0x1a9a0f4c0cd0fe2 0x113c15d852900ea 0x6343ee81e308e6))) (q (q (w 0xa3c0c3808d12d6 0x14e41e483e50e2e 0x183c32a86970b72 0x1b0c35b86c10c52) (w 0xf243a186370b06 0x1bd203ac6cf0102 0x15dc046c22301f6 0xe8c4428478831b)) (q (w 0x192433c42b58e12 0x1cf42b883a18c7a 0x16d43bf85b309f2 0x16e433e818d056a) (w 0x1b0430785e70d22 0x23cc36186b90d6e 0x16ec1f2871709d2 0x1b3c04083c90aee)))))) (q (q (q (q (q (w 0x25a439e418d80ea 0x7c443d852f00b2 0x10ac21e82e107f2 0x179c04681310442) (w 0x13a447986c30c1e 0x16ec0a983e50e2e 0x1d40c685390aee 0x1d636780810792)) (q (w 0x2061b5855b0fe9 0x183c2f388710c81 0x5b40f081d30d2a 0x236a046c18709a2) (w 0x1cd20c6c5770882 0x5940e141d387c6 0x1d42dd81d30e6a 0x74e12e86788387))) (q (q (w 0xe7a0f0c3cb0e19 0x91a15ac4b112fe 0x91e11a881b1126 0x1d0a03ac0750e69) (w 0xb435943f9851e 0x20fa239c4330aee 0x23fc170447987ca 0xf8c0b2848b02aa)) (q (w 0xe8c0aac4330aee 0x12de03a81c30b76 0x1e6005805d00f1 0x206c1b380b50f0e) (w 0xb41cd85af046a 0x16cc0c687d71192 0xb842c8837b0d96 0x59424588ff0aee)))) (q (q (q (w 0x16ec016c3e30866 0x63603a81c3096e 0x70e1f181651085 0x63403a84330b76) (w 0x63621981c280eb 0x55621981c302a9 0x16cc1cd822311dd 0x15c423944b78aee)) (q (w 0x10cc2bb859711fe 0x1c4c269871088e7 0x1d439144bd89ae 0x61c4c94075891a) (w 0xf240f044d38c1e 0x133e26784d283c3 0x135e35b86970d86 0x1bf2294c1e10b02))) (q (q (w 0x1fcc35680810882 0x15dc0a480cd048a 0x1c24040c0a500ea 0x13840b6887d0d06) (w 0x18a41d18885007a 0x1ae434886c30bce 0x1d42c086b70b72 0x165e11e81308a63)) (q (w 0x175423d833912b1 0x29c05581050d8e 0x4c411086fd0802 0x15dc03a871702a6) (w 0x21f434188410446 0x179c314853109c2 0x1604360867d0d86 0x394397413180ea))))) (q (q (q (q (w 0x78403a85290262 0x105424040e58e7a 0x4520f0c3390263 0xdf61cd80eb06fa) (w 0x11ec42e84010831 0x105603a848d128e 0x20437e85970e11 0xacc3588415020a)) (q (w 0x1adc2dc86b90d22 0x13842be86c10cfa 0x88c03a887d02da 0xb8400484428103) (w 0x54c110842b087a 0x11243a188850b2e 0x1a0c42082230102 0x18a42bb83a309a6))) (q (q (w 0x1adc34b86c30bce 0x39403a84e10afa 0xf944b0837c8013 0x1cf2040c9610ec6) (w 0x202004c7350012 0xf2439a40e58176 0xcbc3d940098012 0x1c5c12386c1051e)) (q (w 0x97413a866f0b02 0x3ec15a87430c6e 0x15bc2b885910476 0x15dc03a88af0efe) (w 0x13ac06f42b58a1e 0x2214123852f0aaa 0x10ac28783a305c2 0xcbc1e482b5087a)))) (q (q (q (w 0x100403a847b0902 0x1b0433e83c9056a 0x96c2f9874281bf 0xd5c2a882470a86) (w 0xb840a286eb10f6 0x110428785390dfa 0x18a415a843d0856 0x161406f813d0d86)) (q (w 0x125a06fc0750792 0x1354274874301f6 0x22aa06fc57701be 0x2207dc093039a) (w 0x1bd2004c73501be 0x161436185e70446 0x2403a87390792 0x1e1c03f88aa81bf))) (q (q (w 0x1fe11d82351036 0x18c15ac24d0129 0xe821abc42100fa 0x15f435c86910aee) (w 0x16cc39e84f90ae2 0xf242bb80750b6a 0x1c5c1ab870886fb 0xd1c1a081410dd6)) (q (w 0xcbc3a386fd05c2 0x15dc23d8477027a 0x2194053860686af 0xb640438647047e) (w 0x5bc172855b12b2 0x5b431e8679093a 0x112c22786910792 0x108402782b4810f)))))))) (q (q (q (q (q (q (q (w 0x14f403e81570342 0x5b41a380870dd6 0x1cf43a382e1110a 0x183c24683a3065e) (w 0x1ae435b85b90d86 0x1ce403a83c90afa 0x21f4082868282df 0x5bc363873d0dfa)) (q (w 0xf242be86c30bce 0x19f41ab80750e72 0x15dc03a857d0d82 0x10ac22084010792) (w 0x5be39c837d087a 0x41423d80870901 0x179c30786830c7a 0x1adc2dc86b90d86))) (q (q (w 0xf242be86c10cfa 0x2406f816e810f 0xdac18682c881bf 0x5be23c83e500c6) (w 0x8fa15ac0090e8d 0x1ac436288410156 0x1adc2dc86c30c52 0x13941e488170b0a)) (q (w 0x8f437e8407061b 0x19f4111847b08fe 0x13941e485850d82 0x55c07d435780ea) (w 0x78416c40fb8f0e 0x29c040823f0e2e 0x1b1442080a50156 0x1b0433e86c30c52)))) (q (q (q (w 0x2060a983c90b0a 0x15dc03a83a3110a 0x112c22784e50446 0x78615a835713d6) (w 0x1bac11a807d01f5 0xcbc1a3888505c2 0x1b0433e847b0902 0xf2403a83a30b0a)) (q (w 0x1104215843d09ca 0x3ee15a81e10802 0x16344b582990c31 0xdcc32b81ff0aae) (w 0x41c23b8341061a 0x1b0433e86970202 0x8fc2ed81690d8a 0x16e435885d30c9e))) (q (q (w 0x179c105816b0d6e 0x161436186291082 0x2c2080c4e50792 0xff425b41e18d62) (w 0x4dc06980e30142 0x92408084490272 0x504375870900f6 0x8ec40d86fd028a)) (q (w 0x4f4111823d046a 0xf242c286c30bce 0x1f3a050c07509ca 0x1ec03f824b063e) (w 0x5140a086eb0e12 0x1bf417082351036 0x284220842b087a 0x1fe15a80fb027a))))) (q (q (q (q (w 0x15c4050c3e5072d 0x1c5c20082750b66 0x1d4228867108f6 0x1baa069c3c90aee) (w 0x38e3a3880f1172 0x92407181570389 0x3ee2da84f90a36 0xdd425f81890ba9)) (q (w 0xec43a1800d0ab6 0xa1c14f82a10016 0x13e42a08523065a 0x30404f85930b62) (w 0x4e409b81f10f0e 0x55c03a824910a6 0x40638486eb00fa 0x24c2b781c90961))) (q (q (w 0x40428d82030b62 0x1bac13a815700fa 0xd1c22489590e2e 0xb84197833d0682) (w 0x10ac21e86c708f6 0x34c38480fb0802 0x16e434b867d0d56 0x160435b86c10d7e)) (q (w 0x12841e4857700ea 0x9043b040d38e8e 0x13e438480e3038a 0x3ee03a85b501f6) (w 0xb24143860d08d1 0x1c5c13a83e500c6 0x151c19784750682 0x1e1c2c985b109f2)))) (q (q (q (w 0xe8c124885303e2 0x16e409e857700ea 0x1f435f86ab0d6e 0x10f417081450dd6) (w 0x1bf40a087090856 0xd0440041018882 0x3a40738717073a 0x199404a804f00c6)) (q (w 0x25ac109874302fe 0x159c2b785710482 0x146c10185b104b6 0x1c2403e81010356) (w 0xb840a281410dd6 0x1104215843d0dfa 0x4f43a3857701f6 0x1b0432a86c30c52))) (q (q (w 0x34c2c086bf0d56 0x2403a807f0942 0xb4203ec0df0792 0x28203fc3e500c6) (w 0xf9446e40a184ea 0x1f603e873481a7 0x1f241cf83e51095 0xc1408e88df0ae2)) (q (w 0x11042bb80bb02b6 0xcf409840df847a 0x3a630e842281cf 0x3ee23785c900f9) (w 0x1ae4346810b10f9 0x95c04a41018b0a 0x1ce4080409580ee 0x19f423d873d00ea)))))) (q (q (q (q (q (w 0x3ec39c85850d82 0x1902080c0750792 0x1b0c2f38683020a 0x1ce403a83c90b0a) (w 0x40639e810101f6 0x29c05588410ba9 0x1b0c314865b10fa 0x113c03a83c90b0a)) (q (w 0x19f407381058896 0x1d41e485850d82 0x21a085c59510da 0x1d4246810509fa) (w 0x11c42ca886d01fe 0x1ce4237807d0216 0x21e39e810101f6 0x21c07d80df0df9))) (q (q (w 0x18a401e823e810f 0x16e41e486b10d86 0x258404440df8d6e 0xc2c164408984ea) (w 0x5bc365800b01f7 0xf944b088fd00c6 0xd1c38b86eb04ea 0x100419788690ce2)) (q (w 0x1adc2dc847b08fe 0xf242c286c10cfa 0x15c137410180ea 0x4161a086350576) (w 0x22c29581a31061 0x1a84082828f0217 0x250c30986170c8a 0x19b404041058682)))) (q (q (q (w 0x1d42bb83a3110a 0x1004293844b089e 0x21b433e84811286 0x161436086bf0d56) (w 0x165403a83c9092a 0x404227844b0c3e 0xca412b88a08103 0x254164800b0562)) (q (w 0x9d41f288fd00c6 0x221438b86eb02a6 0x20419783470263 0x21b408283a3096a) (w 0x1b0432a86bf0d56 0x1d41e484950b0a 0x113c2258595091a 0x42c4a140818202))) (q (q (w 0x13b413a807e8217 0x1fe09887170dd6 0x42c098c32f068e 0xe8c30b86a10102) (w 0x113c225886d020a 0x195435f86ab0202 0xf2424a85850d82 0x2062ca848d00ea)) (q (w 0x1aac36086550209 0x4161e485850d7e 0x11bc03e8101010d 0x3a409884808203) (w 0x113c03a848d0746 0x4142ca886d0896 0x404227844b10da 0x1f424685950102))))) (q (q (q (q (w 0x19f4043849508de 0x1d41e485850d82 0x1a8442885d28103 0x15c0ca828f0116) (w 0xb4c4c082bb018a 0x1204178854705d6 0x1d42ca886d067a 0x22140728716818b)) (q (w 0x2ec1cc40e58dfa 0xe8c0ac80e481d3 0x7ec06284510aee 0x120420082f10a8e) (w 0x251c436833d01ce 0x195433e86ab0102 0x1b0c36086bf0c52 0xf2403a85950b0a))) (q (q (w 0x222040c46f00fa 0x9d424984a90b56 0x13342bb88210a0e 0x204272886c8113) (w 0x206237807d0b2a 0x179c08481070419 0x19f41a084770d86 0x3161e485850d82)) (q (w 0x22c02b86c90d45 0x41412e82f10e1e 0xdac1b983a9073e 0x1aac32a86b70b72) (w 0x14ec14782890d7e 0x19f41a084770802 0x3961e485850d82 0x51c33186430c05)))) (q (q (q (w 0x682073c085019a 0x16440684f90fb2 0x38e40786eb01c6 0x1c3c353805701bd) (w 0x41427c82eb0116 0x39c2c383eb0b6e 0x124c07283af01c6 0x14ec144828f0e86)) (q (w 0x31437e823d0176 0x12542bb848d0b2a 0x16e4361860f0d72 0x1afc35586550d6e) (w 0x19f41a084770802 0x1d41e485850d82 0x12b424984f4818b 0x97427c81670962))) (q (q (w 0x16440685470342 0x21a206fc2b303f6 0x17240408087018a 0x22a062c46f00fa) (w 0x151c3508195097e 0x15c02982ed0ba6 0xdd41d386350576 0x272071c44f0ab6)) (q (w 0x17e42e980f1014e 0x22c4de81f90d42 0x1c3c17682610a8e 0x82a04ec65500ea) (w 0x85c0c081930dae 0x2742f38629042a 0x1aac361860f0d82 0x1d41e485850d7e))))))) (q (q (q (q (q (w 0x16e436683b10522 0x1d41e485850d6e 0x2704264820a813b 0x6542a380c70baa) (w 0x14c1768547032e 0xeac31a82bb00ae 0x1b0c2f38629013a 0x112c08280e308a2)) (q (w 0x16542468495089e 0x1b0432a86bf0d56 0xf242c286b70d2e 0x124026409d80ea) (w 0x1ec02e80d712fa 0x1b407a800b0496 0x46c0358675035e 0x1bf4220823d0176))) (q (q (w 0x21b406f86eb013a 0x3142248475110a 0x15dc1d185950b92 0x4f4043846f00fa) (w 0x1954361860f0102 0x161435f86ab0d82 0xb82024c0750792 0x1ae1ae804d86a2)) (q (w 0xecc05e80c104b1 0xb2404a82870016 0x23f403186cb00d6 0x1bac384827507ca) (w 0x16e4024813d0e2e 0x1d41e485850d6e 0x514237807d010e 0x1aa031c0810282)))) (q (q (q (w 0x1bac13a83e50d96 0x514031807f0e2e 0x12404080870746 0x3a2031c46f00fa) (w 0x1bf413a83e50882 0x12404380630e2e 0x172426a80888093 0x21c024846f00fa)) (q (w 0x18e13a895e8093 0x1ae37e81410e11 0x263203fc5fb0d89 0x171c0044081818e) (w 0xf9407440098b92 0x124173807c810f 0x22605e88d680fb 0x1f41d185cb02a9))) (q (q (w 0x63401640958012 0x2403e80950b96 0xb604c80b08013 0x1f632086ad0d05) (w 0x2363a1808d0e79 0x254204ac565076d 0x6ac16d835b0a6e 0x2760c089828133)) (q (w 0x196c4e2840b0161 0x19dc10540c58baa 0xe5a071c6290bce 0x254a044c3990112) (w 0x1e3c3e940e589ce 0x109c47a40e7815a 0x3c62af83ba81d3 0x25da07ac29d076d))))) (q (q (w 0x3d2080c4ab0392 0x1ffa07ac45f07b6 0x2a082c2870a46 0x11643fb4107859e) (w 0x22b2084c5cb1042 0xb84085c3db08be 0x4c6246872a8237 0x210c17041378e46)) (q (w 0xedc2b984ca82ab 0x233410941578af6 0x5be1e8871682b3 0xb820c4c0db0015) (w 0x195863a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,220453289377796),(3,117658348609669),(4,16980287575),(9,10920940903933002678277),(14,66498889919009148548333701),(17,8117540287059636330629),(18,66800826099900788803485832),(22,3099179117818564100100),(29,9003096605238333579460),(30,12618969115634441052167),(31,999917878961578119),(32,9076843046387410083975),(33,1040455223679312073),(36,139102515896407),(37,8191250673024489439367),(38,981899631423725713),(45,9445818456959444656288),(49,1031445275242733716),(52,170430141284371),(53,86871888371745),(54,76472675441731484377055377),(58,16979599447),(60,53199193144125696490176644),(62,1387164213654560774),(63,762609753663323020158965006342),(64,218258896773124),(67,990909029500354717),(68,73753035317187856333185220),(69,7464832944942367292648547787866190),(70,15436906604),(72,62870046294216368882516103),(74,9076901588234093125830),(76,72846340956972236735357093),(78,261232970260692996),(80,9003042553245503996105),(88,3099179116718851145732),(98,309513120224685469469543284740),(101,1351821),(105,1031441426750709908),(110,8191327264457543114887),(111,33618195383758194897487863789219591262706726412305),(113,130869429977000300190515204),(114,111225898279995991260733488),(115,4612082381929344106525),(116,1139534415682822360),(120,9039904513996642467990),(122,9076811512392852299977),(125,539807146797449369332682391687),(128,9003074085041039229069),(129,1860055372158091323),(130,609139043474784634827592032327),(131,70125667467947571359662214),(132,9335083949320987803753),(133,9445746393866841956512),(138,110510717608068),(141,77379554472072366438031520),(152,16980295765),(155,16980295892),(157,1139534415213011077),(164,468422745597132831),(170,77379554481081215765545120),(171,71939609662750368669941926),(172,25300549670),(174,9445746397716005191837),(183,13422501973),(185,169331568910341),(189,15302172813),(193,3800290512154428325892),(196,118207634620548),(197,170431214919727),(198,1153060607929000143),(202,119860794851527),(211,11438314448367382741028),(212,4575067281746162974748),(218,111225898279995991730552877),(221,10804772892),(225,1153045214430666959),(231,8744747577974843482260),(233,1603389776487841893),(236,1612345298225938476),(238,20804132879),(240,6936816843775835079790071551934468),(242,107599010140684363212816420),(243,1153024870445277344),(244,3837346154080910229535),(247,85768417288277),(249,911162558709700142109169156143),(251,139103053660317),(254,27203967239142594794635270),(269,933438224939505522857820585991),(270,1013432526336262303),(271,93694924139354109862002692),(272,633901773675301922483006079135),(276,14020102025497213886493),(280,9076843046385531273315),(281,12685000861),(283,1013429776953229457),(287,224851335888900),(291,77380587593334830743019709),(292,12819202207),(296,1139543211977121952),(307,29319956398883712532529156),(309,1914256897696636932),(310,37783101318059662709833774),(330,139103322218702),(339,70126220906298579530875015),(343,1035941177416278159),(347,9003074083391570215053),(355,72846304040972138493558980),(359,8560262142083443769477),(362,123709890871453),(363,1085493418036633764),(364,224306412503116),(375,114852675792873177366437948),(377,169327810813972),(382,1153060606586691772),(394,283760314582097950),(395,11437265086014504026134),(396,17531121683043431871643664),(397,124825649582289029129879566),(411,871548476862227118711013376017),(415,871548477895258297637496160273),(420,67103020796430335752716433),(421,77380144799410672119685280),(422,123709689569481),(439,995412079304810661),(443,66499000473372251483439244),(448,127008023060627),(455,5534662808035803062311),(460,990910679573102740),(470,4575067281746162917404),(476,999917878962077846),(479,1013428127551529110),(486,102762421346446116274118676),(499,10469679125),(502,12544213862120780636180),(503,229256563695645),(504,126035018123768025208995866),(508,126449676263495),(509,29017651170518961356374044),(527,99135754568064471178706961),(535,1085494517682479270),(545,9445818460256972906630),(546,5192923329947888899567644306800796),(566,8892362086054467592393),(569,5192923328738667936553635034046664),(577,9445872508951535886524),(578,68010268698602297154412704),(582,16979255381),(584,1867881),(589,7708197101385844351988185782845500),(591,3837377684774584614932),(592,1966185),(594,4949484888639168088682494141178004),(598,1062977070777794724),(599,4949482416688578074037550645952645),(601,77380587593325485431103688),(606,131956832010345),(609,9076843046387410583686),(610,1071984270166769830),(612,170428396429350),(615,238068293230693),(619,25300885605),(621,812122821652252239999162458182),(622,576529479364288572),(623,77380586962749510795280457),(643,131956831232102),(645,633901773564598946642567602352),(650,139104395829405),(654,871548477452536439869004161056),(656,633901471333153050184327495884),(663,9445872508951535780017),(671,76473561146694288360972489),(673,1085498917339742412),(678,1612451409755414532),(681,9003096605238333579428),(686,16913399937),(693,9445872512251077689564),(711,564565947324699867774731452432),(716,20670021677),(721,1711438235534458939),(732,3383639),(738,1071983720276877513),(739,139104395993301),(743,213856219611140),(744,3481897),(746,218254266122244),(747,3431418694817707868166),(748,1085491219550249117),(749,222652312633348),(750,1333122671084699686),(751,195719982784580),(752,27984887828),(753,38690238328066110912954388),(754,114852675792889671047553093),(755,3547445),(757,2656412220204165152772),(758,162734633517064),(759,54500639962322569745234843593533964294),(762,911162558709727164255414124589),(763,4095636594410358423596),(765,93090387433562201871499270),(767,3514653),(770,67103463518288104782012566),(772,130879428310471376873226249),(773,900805693085909013),(775,3547433),(776,128452426897000134244352014),(778,217707194990636),(780,222105241501740),(781,224854020571180),(783,222657145061452),(784,1026906483659022357),(785,544753163818933820264635596944),(787,8449599696438547349637),(788,3547447),(791,113945981302061416657322016),(792,66498779238544706425299091),(794,99136086609457797950652424),(795,1884265),(796,13909259411126936551492),(798,27985223700),(799,633901773675297423283573186764),(800,20670357524),(805,8117540287062857785477),(808,3252551),(809,1040457422299799716),(810,3514697),(812,218259904036963),(813,217709342736460),(814,224307217989731),(815,7708078289670807681101137487831100),(816,222108194734179),(817,229256362475602),(819,1032480683002357733374919475260),(820,812122821762973238486863757380),(821,316941969902780279295687516189),(823,1031444175731146949),(824,38689795628729638756884512),(825,3763586205431351590988),(827,93694961014836656139812868),(828,1603340847951945796),(829,12617996334815991488534),(830,3514721),(831,316950433490362762367823241245),(832,1040449725517078678),(833,20670357564),(834,1085494518890438791),(835,959377234770149510),(836,15302459497),(837,8892362091552025682056),(838,27985223740),(840,3416421),(841,3099179116718851170310),(843,3383655),(844,3088743),(846,277331515718200808123054522372),(850,1085493419378811013),(852,38689795678265935116238865),(853,3481969),(854,274744867983368198),(855,227057339220050),(856,1540282755513507859),(858,25300533268),(861,9335137998565105508516),(862,77379554481080115515695264),(866,70375723991060),(867,38689463587335212473384992),(868,983027757818553239522601254916),(869,1139531116745236676),(870,103366958002694580072947734),(871,16107184225),(872,1032480683002407281767987511332),(873,7708157487304587219812791068827668),(875,283760314716241949),(876,77380144857966263838302384),(887,25300869180),(903,812122821762973238486863740936),(908,123159665344601),(909,31131979884579026288918532),(914,6383316631413488566420),(923,15436906601),(924,16107995241),(933,116561655111769),(935,103366958043227526810714191),(937,13490077833),(939,3383607),(940,3416445),(941,2596457951153457591200931113533520),(942,2596457951153457591200931113533472),(944,170430141284383),(945,10671546500),(947,11400664367032471093308),(948,107598235323379625314820132),(949,3416405),(950,73752777004220180550230217),(951,14563409992),(952,283758665448914974),(954,8117540287063462060180),(956,27984691220),(957,9445818456959310438560),(959,9445872508951536042172),(960,3320765255823988736044),(961,3088693),(962,70374650052628),(963,12483698833),(964,7969709598504874213511),(965,8560262140434176327816),(966,3416373),(968,3514709),(971,1013431426489106636),(972,123709890928846),(973,8302007728899599098006),(974,14429642884),(976,4722929499899450556476),(977,7969952819276588228756),(978,117107988676740),(979,14295408774),(980,7969898750788869718161),(981,9003042551046480740485),(982,468407349816885256),(983,8560320698775009566884),(986,623995533130310267332200071364),(988,63145550654552837115972674720157368356),(989,1139531116677685405),(991,11879637126),(992,105016045330589),(994,463926291520061448),(995,106393699950458326626271264),(997,66499000599473590939918484),(998,114852675792889672457035868),(1000,9002984003701568995476),(1002,74357239914028594649227462),(1005,66497856833789775383339156),(1007,77380587521266241387438240),(1009,77380144799411771631329440),(1010,77380144799408473029337248),(1011,77380144799408473028952221),(1012,138554572284001),(1013,38690238382111505666170940),(1015,316944085707450060581500092433),(1019,15436677225),(1020,11678310551),(1021,9445872513900143747260),(1025,812122821762932697843544236040),(1026,77380587521266241387331744),(1027,8302021240249378193558),(1028,8338896686503584120904),(1029,8892371100950437871782),(1030,99135754527527676485861393),(1031,16107307057),(1032,13208337187768711176199),(1033,70126220906302428157116551),(1034,1080980468465827889),(1035,1837530776884428881),(1036,9335065929974743187604),(1037,16980091054),(1038,103366958029716727928602697),(1039,309519165997544756919897989124),(1040,16107765865),(1042,9261364533069014925476),(1043,77380587570812985120686244),(1044,16912490609),(1045,9261373529272213880982),(1046,940937193274485733610467500109),(1047,871548476862213607912533917727),(1048,37480722248671019093557292),(1049,102762716471831098466869268),(1050,468422742979690504),(1053,1612345848116297798),(1054,65289669037080275546341511),(1056,20804460551),(1057,9445746396616225054880),(1058,88521222373392),(1059,283760314716356638),(1062,7969961827575153287318),(1063,14020102025497213894715),(1064,170430141087763),(1066,4132331908230449299472),(1067,13134550210374026240036),(1068,8523395679932775022793),(1071,9076798001594171465878),(1073,14020102025497213804589),(1078,17247993968),(1080,1333122666856620037),(1081,1040449725718405270),(1082,1697914237344841736),(1083,3088713),(1084,38689463546796217750552584),(1086,70375522893844),(1087,33853944789827131569438764),(1088,14020102025497214148668),(1090,117658348167263),(1091,1040453574143418569),(1092,72846304000439192561197192),(1093,132505782591689),(1095,61151911484967872861376903478065365038),(1096,1139532216391082190),(1098,981902929958609095),(1099,574473094970082798742581878982),(1100,65289669010057028514799751),(1101,8523395679932774531204),(1103,170431214698503),(1105,871548476862200092715202641951),(1106,981886983952621719),(1107,139103053717710),(1108,113945981302062516437450784),(1112,187475323322456),(1114,38689463587336311985012768),(1115,57430433512784046031290513),(1117,4990042280206309504225034221305990),(1118,1540282755446382623),(1119,30225949719762040749342724),(1121,9076770979996407218326),(1123,1031445275377049801),(1124,8449622216635707965641),(1127,8117540287063193264261),(1128,169330495422493),(1129,8523368657784919343254),(1130,27918336104),(1132,63142975006437219882966466386415558716),(1134,8449581680390569533588),(1136,77379554490087314904318097),(1137,16912490593),(1138,9076770979996205965462),(1139,9002984002601856114836),(1140,8302007727800557535380),(1141,9076798002144061571207),(1142,999917878962151559),(1144,139102651064477),(1145,25233653833),(1147,25233760344),(1148,9003002018649833898131),(1150,125908377215123),(1151,9445872495206566863053),(1152,7969930299079227113605),(1153,8781695141207319584934),(1154,65289927291497307614773383),(1155,20804984870),(1156,9076798003793396162710),(1157,72846340934460285912645768),(1159,1008928925903593630),(1162,224855832305670),(1163,871548476862227118711080476689),(1165,1878071421747036205),(1168,107598235323386772274618404),(1169,933445479859576859776057573412),(1171,1031442526463664276),(1173,19931643926),(1174,25233956977),(1175,206716575424599),(1176,77380144848956866029813934),(1177,711654512695975969),(1178,1153025970829394077),(1179,4462664967283387205360403575185556),(1180,1837521980522930254),(1183,11364527472072410316836),(1184,111225898279992691584786471),(1186,1693423836219506761),(1187,106390194929471083827011616),(1188,240187571441019956135555612716),(1189,70125667490465569496432773),(1190,1008928926910234782),(1191,9298059812248247607377),(1195,1153045214430683344),(1200,120960574890117),(1201,29058433044),(1202,25300336660),(1205,20804591678),(1206,316944085707450060581969829905),(1209,468429890610659336),(1212,81922207055932),(1218,14020102025498287923291),(1219,103913849094248),(1220,7969709598504874287239),(1224,911162558709700129463510368301),(1227,1787975782719700998),(1237,1860040527677202491),(1238,1333122667527708677),(1239,111225898279994892218916935),(1240,111229919737759704090796103),(1247,30226798351064124178899015),(1254,169333179768868),(1259,812120101089506725772176711717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505831,get4 s2505831 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505831 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc0cbc16f0b05 0x12f40c382170eae 0x30414a87e50e86 0x172c24481950772) (w 0xf7421b842702ca 0x205449585ec8343 0x1c7c3f28059030e 0x68414a870b0dbe)) (q (w 0x12240ca83b90182 0x10dc1ee81650b96 0x117c14a41a1884e 0x182a0d0c1a10347) (w 0x1adc106858307a2 0x85c31987570f1a 0x13340f387230446 0x55c261817f0ff2))) (q (q (w 0xc842b980c101b6 0xaa424483b70772 0x6842bd829508be 0xf740b285cb0876) (w 0x209c0b387ac82af 0x205427389730e3a 0xbd402c82230e42 0x1b7c402835f05f2)) (q (w 0x210c4ab870b05c2 0x5941ee848708b6 0x209c31041a18b96 0xb8434182f905ea) (w 0x8f4106820b02ce 0x201417041ab8446 0x65c36185e70356 0x1a220cbc5cb1086)))) (q (q (q (w 0x116c4ab81970212 0x172c0b283dd090e 0xd84084c1570342 0x116c421895705c2) (w 0x172c0b283dd090e 0xd5414a41578706 0x68e0d18488832f 0x55c1c181970211)) (q (w 0x5942e581570346 0x2384084415787ba 0x172c219829508be 0xd9a084c3dd02ca) (w 0x8dc0d0825111fe 0x255c243884308b6 0x5942e581570212 0x201c170410987ba))) (q (q (w 0x65e2af856a82af 0x252074c45b01d1 0x1f7c08d40958abe 0x5941ee80e90212) (w 0x159c41540e98b96 0xef41fb846a8213 0x10c41cb411b8772 0x16620d0c2e10cde)) (q (w 0xd1406f41a3845a 0x6be2c4826c8357 0x71620b82290b4a 0x1aea0d7c58b035d) (w 0x10042d441c98a1e 0x10d408e41e78732 0x97424c81e683ff 0x80e21c848483cf))))) (q (q (q (q (w 0x87e05480af043d 0xe3211bc0a9132d 0x13542c1423b86e2 0x11dc09586c684b3) (w 0xa6621886bc84c3 0x11da15ac7eb0719 0x1d6436942d388a6 0xb9e2c086b90ed6)) (q (w 0x9ae312826b0c55 0x121a178c4350731 0xc1622d82f5884a 0xc2e1ee80d90f35) (w 0x82a186c4090b49 0x1f6a0b8c22d02e2 0x73e0e784b1038e 0xbc219ec44b08ed))) (q (q (w 0x117c47542f187c6 0xd5e22d88ea86ab 0xbe40bb80210595 0xbe63da84a90396) (w 0x2a1aec0bd0739 0xeec47580d50f56 0x15cc2b1856907b2 0xd863c6820a86bf)) (q (w 0x1d22073c22f01cd 0x195402486c1125e 0x13a400082bf0e46 0x15643354049878e) (w 0x16fc38488850cfe 0x54c20b83c90746 0x11dc10d826686fb 0x12841a0825d0a02)))) (q (q (q (w 0x154c38b84b10e8e 0x16fc1e486530926 0x15e427c86c10cfa 0x1c5c1f288d88437) (w 0x18dc0c184bf051e 0x5b439e821b0e86 0x15642ab86b70d2e 0x16a40dc81670b4a)) (q (w 0x29c2df86b90eb2 0xd8410680a50156 0xfbc11782290e46 0x1b0c2f385bf082e) (w 0x60e49786b90eb2 0x1dac34887690715 0x86e144861e8373 0x99e19c84130901))) (q (q (w 0x85a1cfc4a50739 0xbc32543a1830e 0x25c191808e874f 0x1194484408f82be) (w 0x1a244858738812f 0x57e1f1857f099a 0x1d1c1e586a50e2d 0xde4395892d0b02)) (q (w 0x1ae40af8579073a 0x84017802b06c2 0x15fa0afc3e302ce 0x17c15282cd099a) (w 0x9d41eb88fd0016 0x6821f5c9270056 0x15e41bc845f08b6 0xfde27487168343)))))) (q (q (q (q (q (w 0xfae391857f07d6 0x249c0528167041d 0xfac36185e70e46 0x11b4365889087fb) (w 0xf5c2df86cf0e92 0xefa203c8c704ea 0x1db421282e10f3a 0xff21ebc3d706f2)) (q (w 0xac1eb8735080e 0x1c8c2bc8927118e 0x1094218819487af 0xee40b284870912) (w 0x16ec1e987350342 0x1e3435c83eb0b06 0xf643ce83f7041e 0x59c39180a50056))) (q (q (w 0x24a1f5c3d70e2e 0x122403282570202 0xaac194816501d6 0x10941dc866f032a) (w 0xe7c473839b0342 0x1e7425384a307ae 0xde41ec839d005e 0x24e391857907d6)) (q (w 0xa1c3a3880b0e85 0xaf4387817f030e 0x1b043078655033a 0x13c27488f30d86) (w 0x160a080c3d301d6 0xd0c274880d10ee 0x59c08081630dd6 0xe74017879d04ba)))) (q (q (q (w 0xf4c2bc837907b2 0x1c8c1eb83eb0e2e 0x1d0a049c0930e6a 0x10b4170410192d6) (w 0x229408b41a1887e 0x8bc37e842d02b6 0x16fc2bf86b906c2 0x15dc0d681c70e92)) (q (w 0xbc015839d02f2 0xf6406c879d074e 0x12440bd837902ce 0x15ec15487d482f7) (w 0xaae3cc83a684af 0x1cd41ea82570f3a 0x13720bdc37902f6 0x72c2a787470aba))) (q (q (w 0xc7419384f30382 0x25407a8179045e 0x10d422f855f0dfa 0xe9c155839d0e92) (w 0x1e74017802b0276 0x5ec39e837907aa 0x183c34b854c8277 0x16fc2bf86c30d6e)) (q (w 0x15dc1ec839c82f3 0x1cf41bc81790e92 0x4ec39a817b0922 0x1e74015802f001a) (w 0x5e6049817c8277 0xfcc192815308d5 0xe742af83bd0776 0xde41ec80eb074e))))) (q (q (q (q (w 0x5e4015802f0042 0x1c8c049813b08de 0xe7422f80f082f3 0xf541bc802b0556) (w 0xbc0be40f182fa 0x4ec0bc873501e2 0x2a017c0930e46 0xeec152856d0146)) (q (w 0x24e1f983f50772 0xd2a051c48f093d 0xc1417040f18862 0xb8209dc7e501e2) (w 0x116c0b2817981e2 0x16ec2df855d0e6a 0x2720bdc74907b2 0x9d401d4325844e))) (q (q (w 0x18dc27484a10e2e 0x1fba193c4910af2 0x294108434b882e 0x454345421182ce) (w 0x15fa1cfc8fd0d4a 0xc5c10a43d790ea 0x1c5c1a08854862f 0x11dc47e82270286)) (q (w 0x3f40ea836108f6 0xfd41eb819d0802 0x71c3928327023a 0x1bf40d681b10396) (w 0x60c065817d02ee 0x1c241e485bf02ce 0x19f4361860f0d72 0x243a4892f0d82)))) (q (q (q (w 0x2c20d6c04f01fb 0x1e14358884100ae 0xf9438b818301fa 0x1adc07586290b72) (w 0x221449781ad0d86 0x243a485bf02ce 0xbc39583c90e46 0x1241c7819c835b)) (q (w 0x23c375834300b2 0x10fc00582e10106 0x45c08e80f301ee 0x7040e3860f0dfa) (w 0x5dc27486c30306 0xf9438b892f0196 0x243a4816701d6 0x12401d83f88107))) (q (q (w 0x203c20f834304ba 0x17c02e87170dd6 0xc9c07983d70016 0x1bf42bc81cb0e4a) (w 0x59c0c1817d02ee 0x195402783c90b7e 0x243a4892f0d82 0x16fc0a2834a8093)) (q (w 0x1cd40248082811f 0x1cac39a8723035a 0x114418a4049805e 0x2c4358885100d2) (w 0x16e410581a31082 0x60c3c286290bce 0x3449786c30d6e 0x1d242df81670092))))))) (q (q (q (q (q (q (w 0x1cd41e487230012 0x1bf2024c02f0e56 0x243a480bb0306 0x20e391802f0e56) (w 0x3f435888410d25 0x59c3b188850f0a 0x18a404183c90b7e 0x24bc35b85b90d86)) (q (w 0x1cac00487490306 0xc5207ec723005e 0x68c10a8217023e 0x3f4060820b000e) (w 0x1b0c2f3862902ce 0x1cac0048749125e 0x20c0248723005e 0xdf437e40498e6a))) (q (q (w 0x1d2439a804902b6 0x1c8c017872b0012 0xf2c1cf87168093 0x1d2449685830e8e) (w 0x7fc37e40838012 0x1b0c2f3820b045e 0x72c0e383270106 0x1d240b3817d02ee)) (q (w 0x3f606581650012 0x57c2dd87e30ab9 0x1bf4003822f08c6 0xaac1d380eb086a) (w 0x243a480fd0042 0x1e0b283e30e56 0xc9c10887830105 0x5dc37e81cb045e)))) (q (q (q (w 0x1c01580bb02fa 0x1cac00487490092 0x2202003c723005e 0x3aa010c65b018a) (w 0xae0278193120e 0x15fa017c2e504dd 0x12639e84910dde 0x2422041c16d0145)) (q (w 0x119433740a388b6 0x3f615182c6818b 0xd7a0afc27706b9 0xb5c23682e107e6) (w 0x13c43d78573072e 0x15e413a83c1000e 0x1caa0bec3cf0e46 0x1bf20bec17d0792))) (q (q (w 0x3844a541838176 0xa8c27786810f3a 0x1a640ec40e186f2 0x1d242df82270afe) (w 0xe741058577037a 0x5b4006827704d6 0x8bc21f86fc835b 0x1d240bd88950092)) (q (w 0x24c42f83bd11ca 0xe741cc855f0aee 0x1822024c79d06f2 0x1f1434a868f0d2e) (w 0x6b4024825d0bbe 0x2340b683790922 0x1cac0708743091e 0xf041e787230792))))) (q (q (q (q (w 0x4a024c17d0e7a 0x20c315826b0ba2 0x12426880a50c82 0xf040708743030e) (w 0xf2439583cf0e46 0x4e0be873d02da 0x4e00983d30e2d 0x111a024c0bb05e1)) (q (w 0x23a2046c2db05be 0xd4c3cb409384f6 0x5ee05c80ea81c3 0xaf209dc3d50275) (w 0x80429b417d8526 0x151a0d6c5550a96 0x14ba0d8c4e703f2 0x188a0dec2011036))) (q (q (w 0x8cc02484350176 0x23e1e9808e8383 0xeda0e3c5790505 0x85a0e5c37907b2) (w 0x72a0eac371013a 0x1dc09941cb8af6 0x4ce45882b480ef 0x6f20ecc811113d)) (q (w 0x7b426341bd8b92 0x15ec151849309da 0xb220f6c5330a6a 0xb6c48741ff80be) (w 0x17602e80908423 0x234a039c1cd00e5 0x2f40114091855a 0x73622687808047)))) (q (q (q (w 0xb82137c57b0775 0x1734078427b8862 0xaae21683768527 0x126a156c3311145) (w 0xa0215ac6910eb2 0x1602140c02905fe 0xc1a163c5bf1152 0xf2c43c42b7856e)) (q (w 0xb961c1800685bf 0xc1a178c30105c1 0xd6c16843278196 0xec1b781c88697) (w 0x10144a4403b8a1e 0xd4e4a3847b08fe 0xcb402281eb031d 0x13542834045898a))) (q (q (w 0x7ae2ba853e831f 0x1db2050c5790141 0xdfc1ab432d87c2 0x3f61ed80fc86af) (w 0x19c21adc5c90905 0x1724123435d8b86 0x6e613181b8848f 0x222041c4d10105)) (q (w 0x5840e040898af2 0x7061e884de82c3 0x37a0e2c5c10389 0x128400040df89ce) (w 0x144419382d686bf 0x17340b2805a864f 0x118c14f804480b7 0x110a1b7c3630a5a)))))) (q (q (q (q (q (w 0x1adc2c085bb0d0a 0x112438488bd0b72 0xb8414f804506de 0x426683c50a86) (w 0x1bf2022c35f06c6 0xc9c21c874901ce 0xdb4246804504e6 0x1161af8363078a)) (q (w 0x59402d83f30ef5 0x1161af80450b9a 0x11602286370001 0x2193c48d0e91) (w 0x198a022c0450922 0x13a4000435f8ce6 0x1e82022c0450e2e 0x8521b7c40f079e))) (q (q (w 0x20943fd42198432 0xdde2ba85c90a1e 0x23e20aec42902b9 0x114445a437d816e) (w 0xe3e1e483470286 0xe7e0ed81e30981 0xe9e15f802f0579 0xbd20a5c14b0c09)) (q (w 0xbdc24442f588ba 0x1840bd43b7890e 0x80e101889482f7 0x3de07b842907fd) (w 0xeee1bd84251191 0x83a134c26904d5 0xbe2135c20b0d5a 0x15e4249865304ea)))) (q (q (q (w 0x9f613e839885f3 0x16a21dec33108fd 0xba42d043c1883a 0x6c21e2c41308ee) (w 0x13b417c41b18a06 0xfae31c858085f3 0xaba101c3db0405 0x183c0d342af8652)) (q (w 0x16c20d3c1810c52 0x8bc1064247848e 0x160a1fcc0ad0653 0xbac2f243fd82b2) (w 0x121c070848885d7 0xd5417040e181e2 0xf54182435586ae 0xd5e21687ca860b))) (q (q (w 0x53408988b70465 0x5361e5857c8227 0x9f2119c4fb0cf1 0x36c04844078862) (w 0x190413480828123 0x9a6207838c8107 0x92412585131261 0x117407b424b849a)) (q (w 0x89c2c587a081ef 0x8640ed83ac849b 0x1a72204c217042a 0xd842d4849905da) (w 0x2bc1f587591236 0x16042f185590d72 0xfae1e7840f06de 0x10042cf81d30731))))) (q (q (q (q (w 0x126401988be83a7 0x2c1b882ed0036 0x1e1413482e70722 0x103c05280b30172) (w 0xf3c2c086b90ed6 0x6c24c869c8067 0x1dac3c282e70722 0x2a059c5810d72)) (q (w 0xf7c1c082a303fe 0x85c0ed871a8173 0x45407541db842a 0x106c3b341ff82f6) (w 0x1dd2176c3f9045e 0x114445e43f98862 0x13bc15182ce8817 0x12241f9848a882b))) (q (q (w 0x1cac02287228833 0xfe61f083f8808b 0x1caa099c22f0265 0x7c005441d80ea) (w 0x18f405281d2803f 0x74e0b686910da2 0x107e2c4844b0eb9 0x1ee21fdc85707f5)) (q (w 0x108627d86910eb2 0x1d241b683c304d1 0x112c33d4269891a 0xb840d0827c8847) (w 0x33c14883b284fb 0x84c01c821e8523 0x11cc245421f842a 0x62444d43b38866)))) (q (q (q (w 0x69c420807c884f 0x1f60b686290bce 0x226a192c22d0649 0x2132213c42701aa) (w 0x79c210442981b2 0x79e3ac84fb056a 0x204a02ec15100b9 0xd3416740418082)) (q (w 0x10142c4875a856b 0x10d41be42cf8896 0xf0c207838a86fb 0x19bc1cb436d86da) (w 0x12e02582b08717 0xac621582dd0c7d 0xcd619a844f08ed 0x105c0a08451058d))) (q (q (w 0xa2c18d43c38792 0xc6e05d87a28517 0x108613081290429 0x240a216c29d0851) (w 0x8e4038443789de 0xb740a783570556 0x8e614e890480e3 0x22214ec0430569)) (q (w 0xef2044c3e504ea 0x158441242ab889e 0xf8c05e8406856b 0xbac19d82c085bb) (w 0xd5e06d887285d7 0xf5a0eec1dd0c21 0x4ca1dec4e503f6 0x91430c41338836)))))))) (q (q (q (q (q (q (q (w 0x176c2fe80d10486 0x5ac3c240038006 0x2bc2f040d1815e 0x41425640af8d72) (w 0x151415f856302fe 0x67c12e816709f2 0xef435483450356 0x14e40fd80591006)) (q (w 0x1b0c30784e30566 0x1afc35586c10caa 0x25e41cd4105928a 0x5521a2c3e306f6) (w 0xe2a0aac5cb100a 0xf5e1ea83790af2 0x2e615189010171 0x230a203c0bd0c4d))) (q (q (w 0x1e9221dc2a51132 0x157c21d83f912c2 0xd641388379065a 0xefc0ab427187b6) (w 0x2c06d82a507b6 0x55e1388961016a 0x157c1aa86870731 0x9c41bc81570736)) (q (w 0x27c1ff432d87b6 0xcb4170845b1212 0xe6c2af856101ea 0xde41ed827102ae) (w 0xb8406a83be813f 0x35604f8431084a 0xe54164803f003d 0xe7413b8188803f)))) (q (q (q (w 0xefc22f8095003e 0xf6c170834d112a 0x27c218842506f2 0xd8435c401f81aa) (w 0xb9c41980b2807f 0x51419f40958ed6 0x84c0ec8002813f 0x562059c371042e)) (q (w 0x4b410940d5830e 0x54077809d03aa 0x2b4088810d037e 0xdc4468862d0bfe) (w 0x4840918214802b 0x614064821681df 0x19c2ea85f081eb 0x3bc08780f5037e))) (q (q (w 0x54132825f027e 0x15641b885a70722 0x2b42f0863301ce 0x18b43c885ff0836) (w 0x5646885e70daa 0x17c1ef80db01d5 0x1ec0fb806c80cf 0x1ee2ad80b280db)) (q (w 0x2ce0ef81e307f9 0x39e27281f50a8a 0xc2069c0bb01a5 0xc60ba84b103a2) (w 0x147c077c0070961 0x15e42b980310706 0x43e004872a821b 0x1e9c0058379021a))))) (q (q (q (q (w 0x13c416d82c90542 0x23f43a983e505a2 0xb94258410d84ea 0xb842bc82750602) (w 0x4462b9837b021a 0x486428839f0ced 0x1bec0c380d5044a 0x1b0c31487290e82)) (q (w 0x4b60b586b70d2e 0x1bdc0c3812101a9 0x4b43958227045e 0xde4052820f02d6) (w 0x1a5c36185e70c52 0x2942bf86c50d6e 0xadc04385190aba 0x434170811100c6))) (q (q (w 0x133427884ed050e 0x9d42bc82d10592 0x1d4c1bd857307ca 0x13e407740d591fa) (w 0x43617b844681df 0x9b41f8844b0e55 0x151c07689410b36 0x56c0fd81170336)) (q (w 0x3b61b087470446 0x7fc37380c10741 0x1aac4e6815b01da 0x1afc314860f0bce) (w 0x16fc2bf86c30d72 0x32c0b384cd07ca 0x12e42cd86628197 0x1aac0cd85470a8a)))) (q (q (q (w 0x1ae435f860f06c2 0x7ec2de892d0d86 0x32c39787310dc6 0x12c43a48167099a) (w 0x1d4c1b580310a3e 0x4341c98401065e 0x1ed41a88309069a 0xbe42bc82750ae6)) (q (w 0xbdc170834f063a 0xde406a88fd06f6 0x1c1c3f4838e8063 0x1ca43a286e90e66) (w 0xf2444284768197 0x1e040b389cc81db 0x1404293844d0962 0x151423e84f90a06))) (q (q (w 0x1c040fd81430a8e 0x1b0c2f380ed0e4e 0x1afc35586c10cfa 0x3b63a385bf0afe) (w 0x1b741e4845108ed 0x1b0433e80ed0dc2 0x151a076c5bf0afe 0x24b435f86ab01de)) (q (w 0x1cc437181fb0b7a 0x2c3c480cb01da 0x1ed417c84cd0062 0xc241a78351063a) (w 0xe4c17b810d05c2 0x9d42bc83830802 0x1d4c1bc857307ca 0xdec06a834d065e)))))) (q (q (q (q (q (w 0x8bc35a403191fa 0x32e39886f3125a 0x9b2076c1f503e5 0x132077c59f067a) (w 0x7ec3c086db05c6 0x3b40778547059e 0x8b437883c90e9e 0xdac106822f044e)) (q (w 0x16e436185e7065e 0x1aac360867d0d6e 0x1362df857f0d7e 0x1be2088c22f0bc1) (w 0x1ae408886f7009a 0x1d2406585bf0afe 0x29426684f109da 0xc40318089010e))) (q (q (w 0x3541a6837904ea 0xc61bc810f06f6 0xbdc1b4810f0119 0x1bc40888728809b) (w 0x3b4077854680c7 0x1b6c19a834703f6 0x44411386f70df2 0xd1c4b640878bc2)) (q (w 0x21c3a286e90df6 0x1b0433e86b90792 0x21e2bf86bf0d56 0x21c044c0cb0e65) (w 0xb2415088a700c6 0x15fc35c8401009a 0x10c41a680fa809b 0x17c05082750776)))) (q (q (q (w 0xc40af88fd0016 0x20f2043c57907ca 0x444376408d86a2 0x54423d84510e0e) (w 0x11c01240cb827a 0x3b418c40258592 0x89c11686f70df2 0x1da023c5e10222)) (q (w 0x1144023870701ae 0x1b1c23b83f307ea 0x32c012832f021a 0x229c03180890792) (w 0x1afc33e86ab011a 0x15fc04286b90d82 0x100405283e5009a 0x13b4153402580be))) (q (q (w 0x229c1f9810c808f 0xa9411c83b90592 0x13602f83e501b6 0x1cac00487e90111) (w 0x134052818f004a 0x21c02f804711ba 0xf940af88fd0016 0xc406980a10af2)) (q (w 0x454168400984ea 0x1363178580804b 0x12e09e804b1265 0x1c9c03184d511a9) (w 0x12c471804d0792 0xfd421582a50e6a 0xb8402382cd07e6 0x237405280d300be))))) (q (q (q (q (w 0x28417b832f0802 0x941a7836506c6 0x23f42bc815f09e2 0x9d41f280310012) (w 0xf94018815f0016 0x1cd2004c57911fa 0xdec170402591c6 0xde01b823e8063)) (q (w 0x11e16283071129 0xe610980390429 0xb82025c9650b05 0x240e182510562) (w 0x123439184330aee 0x3a40b2872b0fbe 0xacc2e5846f0ede 0x17e2e5818c809b))) (q (q (w 0x17c031c0e90089 0x1de2e3806280bf 0xf8c2d9859102a9 0x1c8c0b285cb0aee) (w 0x17c0748131052a 0x206405a8078810b 0xd9c03980310f0e 0xecc245840711fe)) (q (w 0x8f440d806307c6 0x59414a8085046a 0x1342e5805f00ee 0x13612187608063) (w 0x17e06f855f0209 0x732031c5890619 0xda039c353055a 0xde16082bb001e)))) (q (q (q (w 0xd2203bc0d90269 0x248c496407982a2 0x1c8a042c4fb0b7a 0x23c37e4087881e) (w 0x56c0b187170dd6 0x2361c0800a8113 0x1c8a043c0870e91 0xdb4193408f83de)) (q (w 0x2d600087228143 0x105c2d483350389 0x5611780148197 0x16a2069c55b1075) (w 0x17ba06ac22f082e 0x85c199802f0752 0x173c19280e70c8a 0x19540b5816d0cee))) (q (q (w 0x210435f86ab0d82 0x16f447986c30c52 0xbe113837306ea 0x64175821b0579) (w 0x69c058861900ae 0x1fc113802f041e 0x13a42ac837506e6 0x1b0432a86b90eb2)) (q (w 0x179c0d186291082 0xbe2de88f30d86 0xcec33185890c3d 0xb040f2865d0512) (w 0x21c400c8187057a 0x22a02bc69100ae 0x16242cd861f0676 0x1f344c283fa80ff))))))) (q (q (q (q (q (q (w 0x1fc331865d09f6 0x1ac41d886cd0622 0x1a9c02b85d50102 0x273430a86190c36) (w 0x13a410781a70416 0x1ae43ac86910c1e 0x1b0432a86b70b72 0x18a442086bf0d56)) (q (w 0x23cc36185e70346 0x6bc44740578b7a 0x196435381910cc6 0x19dc30a861b10a2) (w 0x26fa03fc16d02d6 0x1e840f0850107d2 0x162c2d18103041a 0x1ae43ac85e7044e))) (q (q (w 0x18a442086b70b72 0x22e2de88f30d86 0x6040fa82b91069 0xa3c045807f01ce) (w 0x1aac31486b909d2 0x1b0c2f381a30d7e 0x5ac01785bd11e6 0x5c016408b82da)) (q (w 0x35e15a85b6805b 0x9f206fc3df0859 0xf8414c40bf817e 0x3be1ef823881db) (w 0xea07dc3d306b9 0xf1c155403b8aea 0x2e61ef80b8820b 0x44a086c5bf06dd)))) (q (q (q (w 0x16fc1f541138f82 0x45e202841e822b 0x11a090c5c9048d 0x136404240478586) (w 0x4b60b58676810b 0x6aa098c1d30d19 0x14e402f413d8a72 0xd601a800280bf)) (q (w 0x15144d781f90a19 0x9c0bb413f8626 0x90c12280e2804f 0x1b140a480ab014e) (w 0x15fc11783cb0d86 0x20843a487170e12 0x16ec2e685cb0e56 0x61c0d1807e81c7))) (q (q (w 0xe6c170836b0612 0x1cf42bc8093068a 0x17343a381e70416 0x10d41f185cb0e92) (w 0x179c31486b90176 0x15fc35f86ab0d86 0x22c02b407f8b76 0xdec17083b10612)) (q (w 0x47449b82ff06d6 0x91410b807f0446 0x52431485b90486 0x10d405d86c30d6e) (w 0xf8c1e580cd0092 0x1c2437e80010afe 0x1d1c3a4872b0e2e 0x5942378821008a))))) (q (q (q (q (w 0x38c2dd85cd0b96 0x1abc24a86588003 0xbfc014836b0506 0x89c08e89370c2a) (w 0x2ec21a83e30446 0x13ec09840298092 0xc84020810680af 0x1714276849303da)) (q (w 0x233a020c2a30af6 0x1ae4496407f8342 0x24e27085bd00ae 0x1a5c10b83a51075) (w 0x1a0c31281870eae 0x230a071c4d1091e 0x9fc3e841079176 0xe6401181c6828b))) (q (q (w 0x8e108894d0736 0x5461dc82af0271 0x23ac47688a7032d 0xcac36c415586f2) (w 0x143c0de815508d6 0x26604c817682ab 0x55e13984f10695 0x41a020c3810081)) (q (w 0x64107410786f2 0x168c3b840198036 0x4b200dc4fb02e2 0x18a43c2820d044e) (w 0x5662c086c30bce 0x57e1d88311075d 0x17740ce805110a9 0x89413580a7013a)))) (q (q (q (w 0x5b432081a70456 0x179c0b9860f0d06 0x5ac438804a80a3 0x61c4b581a30006) (w 0x1b0c2f3860f0c52 0x58e06180c90b06 0x12a0b8c6b504b1 0xf3c0b684e1015a)) (q (w 0xfe01f858282e7 0xee3bf835b0075 0xdda0bac50f0a16 0xe44111873d04ba) (w 0x1ae43b585e1079a 0x1c5c025858302ce 0x1b0a0c2c0130fee 0x62627088f700a2))) (q (q (w 0x1fec0aa8567020d 0x24259825302a6 0x9740be410787b2 0x5a401587d10006) (w 0xfc05280a7002e 0x41c12d8223041a 0x195412083a10182 0x1b041fe86290bce)) (q (w 0x1c5c12c81870d86 0x72400487430fee 0x1bf40c4873d037a 0x1c8c2bb83d911e2) (w 0x234437e4007800e 0xf9a083c223047a 0x25ac0c28241126a 0xd6c3bf87430802)))))) (q (q (q (q (q (w 0x18a41c181bd0076 0x70201dc5e7020e 0x1a020aac16d0ed2 0x5fc06088090ae6) (w 0x1b0c31483fd042a 0x5f638b87430b06 0x96c3df8549086d 0x19c0be88970482)) (q (w 0x1c5c1ef84ef0546 0x29428a815b02aa 0x135c32086fd0e86 0x41c01d873d02e6) (w 0x1b0c35c85e70d22 0x1d400383830b06 0x170c0098025083a 0x5d2033c5bb0e6a))) (q (q (w 0x13843a1873d037a 0xe0c03384cd09aa 0x107403a8013000e 0x16ec39a85c3004a) (w 0x6f42758174800f 0x111417e8376804b 0x5c44b2822302ce 0x15d4012874304b2)) (q (w 0x5cc056873d0a1e 0x1d1a012c0130706 0x1e39a85c3000e 0x1d62ae80678062) (w 0x59e00383dd0089 0x1c8c37e80150e11 0x1dc38b80670e92 0x1a00ac00702ca)))) (q (q (q (w 0xfd400a4077808a 0x121c1db82e102ba 0x16ec0b281670fca 0xf4403b8075000e) (w 0xe8200ac7170e46 0x1d243a1870902c6 0x118447986c30c52 0x1fdc0338007002a)) (q (w 0x1c8c1e880770746 0x18a408040158e2e 0x5412088f30d86 0x5638b872307a2) (w 0xf5422f845b02f1 0xf8c0b280e08203 0x1d400385bb01c3 0x34c40e415d802a))) (q (q (w 0x16e434b8743051e 0x1c5c1e585830d6e 0x59408040d38fee 0x1c2dd80d30e56) (w 0x574224801500ea 0x34e0338748802b 0x1f9a080c2f50439 0x1ae42c1415d82ca)) (q (w 0x1bf41f3822f0bc2 0x59c1e884e902ba 0x1d42dd80770e46 0x58e06980070e2e) (w 0xfc13580290df9 0xebc122812d0ab2 0x13414886b10346 0x18a427480cd0292))))) (q (q (q (q (w 0x1adc2dc86c30bce 0x40438483cb11e6 0x4ec07884490e56 0x34c0b183e301c2) (w 0x1d400385bb02ca 0x5600a84b50e2e 0x122424384250699 0xbc4245402987c2)) (q (w 0x1d61ed810b0832 0xf9c39e80830e85 0xbec07e81ad09e2 0x106424582e10872) (w 0x1c8c1ed810b00ea 0x15741b185bb00ee 0x1de00a800700ce 0x1d0c11780e30311))) (q (q (w 0x13bc3a486fd0e7a 0x1064170832b0a42 0xa42ec80090e56 0x1dc00f83e101da) (w 0x16ec2ae882906c6 0x59400a8067000e 0xe2401b4007800e 0x4438740158152)) (q (w 0x30c014c23f03fa 0x1b143c284090192 0xab42088939002a 0x18a400386c7105e) (w 0x1b0433e86550d86 0xb6201bc3410b06 0x103400a81b50a4a 0x90c13081db0806)))) (q (q (q (w 0x19543148007024e 0x1afc35586c10cfa 0x83405480af0682 0x19e2c186c30bce) (w 0x24e403bc5250515 0x494094891508ee 0x83403382150072 0x179c31486b7000e)) (q (w 0x160c360867d0d86 0x6cc4c840678682 0x90c12281a88107 0x100c0148938815f) (w 0xa400a87788053 0x30c23b80771272 0x85401c81250252 0x5040338083015e))) (q (q (w 0x1adc35c8007006e 0x19f432a86c30c52 0x160c35f86ab0d82 0x18a421040298682) (w 0x160c360867d0d86 0xb4a033c0070d8e 0x19c23b40778662 0x2be14b84ba80cf)) (q (w 0x32600380ad0265 0x1c3c008800f0095 0x246c04a40118032 0x25600385810d72) (w 0x19a069c3710cc5 0x14940574067800e 0x140440f8557117e 0x199c03185a90b4a))))))))) (q (q (q (q (q (q (q (q (w 0xda031c759081e 0x18a410b83fd024e 0xde00385810d86 0x2be093812f058d) (w 0x66a054c0a90475 0x38e18a884703ea 0xafa076c2370419 0x14e1998053051a)) (q (w 0x834105838913ad 0x1b0432a86c30bce 0x22fa07ec0070b0a 0x19c28e816b0682) (w 0x5cc3c283910152 0x1dac05684110282 0x3d4360867d0d72 0x13942c286c30c52))) (q (q (w 0x1b5c1fe40ad800e 0x1aac1a0809d01ce 0x1c27285850d7e 0x1c068410b844a) (w 0x89c2c5810c81a3 0x185432e8102821b 0x8340768915070e 0x196406985d481db)) (q (w 0x3b4113859d0c2a 0x7d412281dc81a7 0x18a435f81810166 0x1c27285850d86) (w 0x175412686148167 0x792076c0070152 0x34c43e816d0712 0x1adc07a80b301da)))) (q (q (q (w 0x1ae43b586910c52 0x1b0c2f381a301a2 0x34e00384e50b0a 0x4fc4d583850575) (w 0xa1c11840ed8cc2 0x5b426d84f71242 0x1a6c32d80ed092a 0x30c2e785d50bb6)) (q (w 0x100c04181a90432 0xdc033817f01fa 0x1adc25a82b30682 0x1b0433e86550d22) (w 0x34435c86bf0d56 0x1614361862901ea 0x2cc056800709ca 0x90c1228614806f))) (q (q (w 0x99c03940ed842a 0x179c0d3826a80e7 0x3f6003857f0d86 0xc0b58871041d) (w 0x25ac1d081870186 0x18a407a85e70c1e 0x19c2cf89ae8007 0x194440b803f0536)) (q (w 0x185430d812d005e 0xe840f486b1075e 0x2cc02683c30846 0x16e427280cd08a2) (w 0x1aac360867d0d6e 0x68c31488410d7e 0x1c2c086c30bce 0x210405881588187))))) (q (q (q (q (w 0x1c2c086c30c52 0x40e0b585ea8163 0x562092c5eb1069 0x88c01f4129935a) (w 0x90410b825b0322 0xfe0f88149019a 0x11542fb826d0a81 0x2a406880348267)) (q (w 0x179c0d186b90ed6 0xd600385810d86 0x13a408a82090129 0x85c01a819f0332) (w 0x43405481a3013a 0x179c307862901a2 0x1ae4207876b0d86 0x27201ac0070b02))) (q (q (w 0x1dac1fe810d0152 0x1c2be86b9081e 0x4ee113884e812b 0x75c10b80af0ee1) (w 0x4340548095013a 0x1dac361862901a2 0x1ae43ac840f10c6 0x211a086c0070b02)) (q (w 0x84c10b81d7015e 0x1c2c086c30c52 0x69443f85a2815f 0x5062bc8144827f) (w 0x29c30c80530bb5 0x44406a8229038a 0x14e3ac822f082e 0x1c22088c1a30005)))) (q (q (q (w 0xa639187430052 0x1c02583ad0d89 0x73c01380d6828b 0x16dc08e856f0502) (w 0x5b40dc40278aea 0x1d244368024823b 0x14e423786fd0192 0xa42bd8036804b)) (q (w 0xa63a3874b023e 0x3942a383131061 0x13240c981910c6a 0x1b1402581450106) (w 0x1b0432a86c30c52 0x1afc355834101ce 0x24e201bc0070b0a 0x5401386691362))) (q (q (w 0x1cf401b80a50712 0x1afc35586c10caa 0x1034201840101fe 0x1b0c2f381070682) (w 0x1d243a580070b0a 0x13fc0714015881e 0x21f433c8683043e 0x183c314816d04c6)) (q (w 0x1ae434886c30bce 0x52013c0070b0a 0xa43848027029e 0x103420783a30e8e) (w 0x1dfc39e40158e96 0x1d244368155020e 0x100420780150a72 0x1ae434886c30bce)))))) (q (q (q (q (q (w 0x563a580070b0a 0xe441f6825f006d 0x11dc35c811d0ed6 0x1614360867d0682) (w 0x1e40364027800e 0x87c12080d90272 0xe8c3a48027014a 0x1bac42280ff0c52)) (q (w 0x1ae408e873d00be 0x1b0c30786bf0d56 0x112403387090caa 0x19f43a3834108ee) (w 0x9e00385850d82 0x4ec0d187710129 0xd0403380e7004e 0x1d6436185e70e8e))) (q (q (w 0x1aac360867d0d72 0x34400385850d7e 0x1d24436803a804f 0xd404a40298a72) (w 0x14e401481a3021a 0x179c1d1873d004e 0x1ae408e80d10d86 0x1d2c00a80070b0a)) (q (w 0x9e04780158e2e 0x23443a380ad0215 0x1bf41f3802505e6 0x1c2c286c30bce) (w 0x1dac01380a901a2 0x1d2c00385850d72 0x31200ac717002a 0x159c07b402588ce)))) (q (q (q (w 0x462013c37f0146 0x2dc07986310226 0x117c1eb4029829e 0x17340ae403588b6) (w 0x95400e403787ba 0x118406c8427090e 0x185200ec16507ba 0xb8201dc227045a)) (q (w 0xa8c14e404b812e 0x25c453838a80bf 0xe5a033c37911ca 0x10a41dc88a7004a) (w 0x502036c0d906f2 0x18404c4079817a 0x256278815705ae 0x26634284150015))) (q (q (w 0xd622f827b0069 0x6a205bc29f0595 0x1f8c17040838106 0x2f607882f50202) (w 0x31638b80090e79 0x1cd2064c5fb0419 0x6cc2fa40e587a6 0x3ce00a872281e3)) (q (w 0xec418b808b0415 0x2c401780c702be 0x30c00880e700a6 0x1b0c2f386290d72) (w 0x1b0432a86b70b72 0x1afc35583410362 0x1caa008c007029a 0x563918735002a))))) (q (q (q (q (w 0x25ac2f6818b0ee1 0x1b0c0db8962805f 0x14e003857f0d8a 0xce420982ef0575) (w 0x1d2401887348117 0x1cd400f87228063 0x1c48d40b18e2e 0x2c6058872a81ef)) (q (w 0x197a013c0270405 0x173405e40ff800e 0xb410640bd82ca 0xde4137402d8416) (w 0x33c016410187b2 0x18a401e81e0819f 0x82c00b86b70b72 0x160436185e7041a))) (q (q (w 0xb7a00bc0070792 0xf6003834300aa 0xf7c06c80df0095 0xb2418f894c8097) (w 0xa8c443827712c2 0x186030808c80ab 0x1baa02fc05f0119 0x1c0098709122e)) (q (w 0x61c0b4893e8027 0x183c1d187090006 0x1c2bf86c30bce 0x1714142408d8e86) (w 0x46c108832b01de 0x1406d83571136 0x16151857b07be 0x4c1bf844910b1)))) (q (q (q (w 0x222419783651116 0x3c4187852a8027 0x30410c80ed0106 0x56c11b817b0d46) (w 0x1cf437e86830c82 0x10405980ad01a6 0xf3c07a80130e8e 0x15439187350e12)) (q (w 0xe0400280610016 0x18a41ef808d096a 0x1b0433e86c30bce 0x1c2bf86bf0d56) (w 0x1c2408887428027 0x1b0c2f383a30e92 0x4c07480070afe 0xe041ef809880ab))) (q (q (w 0x8ca041c043069a 0x10405c873d04ba 0xd3401880830e8e 0x4c23780550086) (w 0x1c2bf86b90d22 0x10631b801387be 0x18416682790e79 0xe0415180050016)) (q (w 0x138426683df0082 0x1a1402f40058026 0xd8c22f8075035a 0xf7c0b2805b0b9a) (w 0x13342728747000a 0x1ea403840058026 0xc6c03f80bb05c2 0x1d04267873a8027))))))) (q (q (q (q (q (q (w 0x10635b86970d86 0x3e409a824f0495 0x119425780dd0016 0x12c170855f0ad2) (w 0x3641ef809509e2 0x10e00280df02a6 0x5dc0f5806f008d 0x16dc06b856f0212)) (q (w 0x7dc170851904e6 0xf7c11e817b0f76 0x1406f815301b2 0x1ec1c640478aea) (w 0xe8c1f3808f00a6 0x1ae43b586c30c52 0x1c2bf86b70d2e 0x1c8c1e780d1030e))) (q (q (w 0xbc01580e280a7 0x3dc09d80630066 0x11c04387490152 0x1d1c1e780d100a6) (w 0x1cf400480430e46 0x1cd43a1896b099e 0x54c08f83df0566 0x1b0c3078629000a)) (q (w 0x1a5c35c87590ed6 0xbe003857f0d6e 0x1b0c2f386410e79 0x13b40a980eb014a) (w 0xe0406c87530f16 0x15ec02582a307be 0x1c2bf802f000a 0x9e2308026805f)))) (q (q (q (w 0x1d0438f83ef0ded 0x2c417686fc8067 0xe8c41d85570062 0x15fc35b86970566) (w 0xa8c0138033000e 0x3a4185801f050e 0x15fc35c802f08de 0x54c06c83df000e)) (q (w 0x10c39b401f800a 0x1e2a013c4e50e8e 0xe04151804b0ea6 0xf7c26680270af6) (w 0x253a002c01f000a 0xbdc3d3847700ba 0xe5c3e884010606 0x9439980e505c2))) (q (q (w 0x1124230846708ca 0x25ac2bc824102a2 0x1c38a87410082 0x19f43618629000a) (w 0xde40a980d90d82 0xe6c4c38220803f 0x15dc2e48153000e 0x92428b8120804b)) (q (w 0x23940ca81510ace 0x10f4453842908ce 0x17242bb84b3004a 0x3640028379003e) (w 0x5a4135401f82a6 0x1c2407a8003048a 0x23c41ec86fd003e 0x1d0c3a480f312d6))))) (q (q (q (q (w 0x18a400283a30062 0x1c2bf86c30bce 0x1f441178182803f 0x54337857901fe) (w 0x544230846708ca 0x1b0c2f380050746 0x960a986b90eb2 0x941ee83d90029)) (q (w 0x304120873d002b 0xe844b584cf0e12 0x7c0d187430006 0x179c31480050746) (w 0x15fc35b86970d86 0x3ec018401f800e 0xc09781270346 0x1438b85e70746))) (q (q (w 0x19a001c62912d6 0xf640368151076a 0xc43a480f30aea 0x1c2400a8153000a) (w 0x304120873d0006 0x1d1c1d0896b099e 0x141d1801f0e86 0x1adc34b86c30c52)) (q (w 0x3aa001c0070afe 0x15ec47281010046 0xf641bc80910f4e 0x72c03587c6802b) (w 0x100445382a90852 0xf4c47885770736 0x19f400287170e92 0x1e9c003857f0d82)))) (q (q (q (w 0xf6400183790122 0x8e0028088803f 0x14141f880770f01 0x48c04d859b0b3e) (w 0x1a0c32081310256 0x90c04e873d00e6 0x85c0068079048a 0x54060879d042a)) (q (w 0x1c5c38483d30046 0x19f435c8629000a 0x11bc1ec80030d82 0x1b0c2f3801f0346) (w 0x192006c0070afe 0x2fc0d0800b0052 0x1cf41178682802b 0x239c2bc80150dfa))) (q (q (w 0x25c47280eb05c2 0x7c00680d902a6 0x15fc36185e7000a 0x2443d3857b000e) (w 0x361ec800306f2 0x24c3a340158062 0xd4170873d0526 0x5942bd81010146)) (q (w 0x7e1ec837904ae 0x24c18285cd0e8d 0x1e416e873d05c2 0x59412b801f0f3a) (w 0xf6400180150e6a 0x10a2006c00d06f2 0x1407940158552 0xb5400e401f801a)))))) (q (q (q (q (q (w 0x8e00f8030803b 0xfbc3a380370df9 0x1c2bf86b90e46 0x3400f80230e6a) (w 0x9e0068722804b 0xa6013800502dd 0x9c01480d30e11 0x8c00184b5004a)) (q (w 0x7e00f8734804b 0xf7400a801d0df9 0x9439183ef003e 0x15fc35c800d0046) (w 0x141fb8003000e 0xc08787488007 0x361f180bc800b 0xb200ac0030e55))) (q (q (w 0x179c31482150072 0x1e040a18336803b 0x5644d683c510aa 0xebc358809d0ab2) (w 0x30c12282170846 0x1d84066804d08a2 0x1ae43ac860f0c52 0x1b0433e86b70b72)) (q (w 0x15fc36185e70346 0x4a00fc3c9000e 0x1bf43a183e5085e 0xff40bf87090e2e) (w 0x69c18b88470182 0x3140b684cf0d06 0x68c35b86970c52 0x1c2bf86c30bce)))) (q (q (q (w 0xe0c00a801f0792 0x75c04f81248027 0x27434f83fd0a12 0x2ac09d812d047e) (w 0x105c06a80fd014e 0x1d1c009807d0652 0x1b0433e86b90eb2 0x21041e485e70346)) (q (w 0x15fc3618629002a 0xf442a4013800e 0x2040ac8019135a 0x89c01d8317018e) (w 0x179c0d1860f0c52 0xf24003857f0d86 0x4ec209813e8033 0x5c2118771089e))) (q (q (w 0x1d6400c80cf003a 0x68c35b85b90d72 0x1c2bf86c30bce 0xb62011c01f0792) (w 0x99c0828509022e 0x180441a8059028e 0x8fc2e781d70d3e 0x69c42883fd02d6)) (q (w 0x1b0433e80230302 0x21041e485e70346 0x1c2bf86c30c52 0x69c00c4023803e) (w 0x1b0c2f3816d0d06 0x11da00cc0070afe 0x1424174808b0756 0x8fc04e869f042e))))) (q (q (q (q (w 0x35405380ab0276 0x8c1948417045e 0x1ae43ac80130032 0x68c360867d0caa) (w 0x18a442083c90bce 0x7c003857f0d86 0x1c12009c383002a 0x163a00cc6ff0012)) (q (w 0xef438b83e50012 0x5ac0ac80a5001e 0xc5c04080c1018e 0x179c0d186290076) (w 0x64003857f0d86 0x7c1e480130022 0xd7a004c383002a 0x113c2c5813b0826))) (q (q (w 0xe84211877106ea 0x33c00e80c9002e 0x16e435c87590012 0xf242f381a30d6e) (w 0x15fc36186291082 0xe0c00a801f000e 0xd1c42881028013 0x39c0c081a7106a)) (q (w 0xf2435f86ab03ea 0x15fc36186291082 0x8bc065400f800e 0x19f435c8759000e) (w 0x175a00bc3c90d82 0x794042801b00d2 0x5c004816d0c82 0x7c0098011001e)))) (q (q (q (w 0x1ae43ac86910bce 0x1b0c31488410792 0xe0c00a80070afe 0x1ac409486c88013) (w 0x33435b85b90c1e 0x1d84122804d0c2a 0x1b0c2f381a30c52 0x3e1e580070afe)) (q (w 0x3c22480e10e8d 0xacc1e58001007e 0x47c004873502ca 0x1b0c3148005002a) (w 0x4600180070afe 0x81410081610df9 0x144111825b040e 0x1d1c06285cd0d06))) (q (q (w 0x18a43b082410022 0x1c2bf86c30bce 0x54004873502ca 0x343844011800a) (w 0x2439a80110e8e 0x115c099400d800a 0xf2c000803f001e 0x9141d080c50566)) (q (w 0x47c3b080cd009a 0x68c35f86ab0c52 0x540b286c30bce 0x15fc35c800d00ae) (w 0x2439a83e3000e 0x2a000c0050006 0xdf4375827f1312 0x1c242bc813d0092)))))))) (q (q (q (q (w 0x1c39e86fd0306 0x1b0432a86c30c1e 0x3141f186bf0d56 0x175400380208017) (w 0x3c28083c0801f 0x8fc32683a70512 0x29405380ab0056 0x2c194822f01fa)) (q (w 0x179c00080c50796 0xe0c36086550eb2 0x18a400a884102ca 0x1ae400680570d86) (w 0x1cd41f180070afe 0x1d22000c0050012 0x2d400a4005826e 0x13a406240018002))) (q (q (w 0x14004c00109c2 0x18dc00040058006 0xb8419180b68017 0x13c224814b0272) (w 0x20b4120819908ee 0x30410980af05c6 0xc9412e88bf0412 0x210438481bb062e)) (q (w 0x9a41f380f70152 0xfbc08a80d10142 0x5439180870816 0x1d642dc867d0016) (w 0x1b04314860f0ed6 0x160436186b90d6e 0x1334003846f0e32 0x427084e509d2)))) (w 0x142ca80030012 0x140228734800b 0x2001c0090006 0x307ee))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h32 h63 h92 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u76 := (R (R (R Z3939 u12 12) u63 63) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u96 := (R (R (R Z4078 u32 32) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u20 := (R (R (R Z4033 u63 63) u84 84) u127 127)
  have u26 := (R (R (R Z4049 u63 63) u90 90) u127 127)
  have u27 := (R (R (R Z4064 u63 63) u91 91) u127 127)
  have u60 := (R (R (R Z4166 u63 63) u124 124) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u60 (R u57 (R u26 Z2950 26) 57) 60)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s2505831 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z1217 96),Z2329,Z3469⟩,⟨Z343,(R Z1760 u97 97),Z2461,Z3762⟩,⟨Z672,(R u101 Z1939 101),Z2767,Z3971⟩,⟨(R u27 (R u20 Z941 20) 27),(R u121 Z2106 121),(R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60),(R u27 (R u20 Z941 20) 27)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1487 85),Z2353,Z3545⟩,⟨(R u65 Z450 65),Z1798,(R Z2567 u58 58),Z3820⟩,⟨Z725,(R u101 Z1987 101),(R Z2804 u117 117),Z4120⟩,⟨(R (R u20 Z1015 20) u28 28),Z2169,(R Z3179 u58 58),(R (R u20 Z1015 20) u28 28)⟩⟩,⟨⟨(R u65 Z117 65),Z1553,Z2374,Z3613⟩,⟨Z512,Z1844,(R Z2619 u59 59),Z3863⟩,⟨Z781,Z2028,Z2881,Z4152⟩,⟨(R u85 Z1103 85),Z2223,Z3278,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1725,Z2415,Z3670⟩,⟨(R u92 (R u76 Z599 76) 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u60 (R u20 Z2662 20) 60),Z3908⟩,⟨(R u96 Z819 96),Z2052,(R u121 Z2931 121),(R u96 Z819 96)⟩,⟨(R u21 Z1143 21),Z2260,Z3331,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u26 Z1305 26),Z2335,Z3508⟩,⟨Z375,Z1770,Z2486,Z3769⟩,⟨Z687,Z1958,(R Z2776 u53 53),(R (R Z3980 u63 63) u127 127)⟩,⟨(R u20 Z946 20),Z2135,(R u57 Z3111 57),(R u20 Z946 20)⟩⟩,⟨⟨(R u65 Z68 65),Z1510,Z2359,Z3566⟩,⟨(R u26 Z469 26),Z1808,Z2588,Z3828⟩,⟨Z731,(R u101 Z1997 101),(R (R Z2830 u53 53) u63 63),Z4131⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2185,(R Z3184 u58 58),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1582 96),Z2382,Z3637⟩,⟨(R u27 Z529 27),Z1866,Z2645,Z3870⟩,⟨(R (R Z800 u12 12) u32 32),Z2032,Z2895,(R (R Z4167 u63 63) u127 127)⟩,⟨(R u85 Z1108 85),(R u60 Z2229 60),(R u96 Z3305 96),(R u85 Z1108 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1732,(R Z2429 u127 127),Z3713⟩,⟨(R u92 (R u76 Z611 76) 92),(R u37 Z1908 37),(R u60 (R u20 Z2667 20) 60),Z3916⟩,⟨(R u26 (R u20 Z894 20) 26),Z2061,(R u121 Z2936 121),(R u26 (R u20 Z894 20) 26)⟩,⟨(R u85 Z1166 85),(R u37 Z2278 37),Z3341,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u26 Z1314 26) u28 28) u58 58),Z2342,Z3517⟩,⟨Z401,Z1774,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3776⟩,⟨Z697,(R u37 Z1969 37),Z2791,Z4107⟩,⟨(R u20 Z990 20),(R Z2143 u58 58),(R u121 Z3137 121),(R u20 Z990 20)⟩⟩,⟨⟨Z87,(R Z1524 u32 32),Z2366,Z3572⟩,⟨(R Z481 u12 12),(R Z1817 u97 97),Z2592,Z3835⟩,⟨Z771,Z2016,Z2842,Z4137⟩,⟨Z1076,(R Z2194 u59 59),Z3206,Z1076⟩⟩,⟨⟨(R u20 Z147 20),(R u96 (R u92 Z1643 92) 96),Z2389,Z3645⟩,⟨(R Z534 u12 12),Z1870,(R u20 Z2651 20),Z3875⟩,⟨(R u76 Z808 76),Z2044,Z2909,(R u76 Z808 76)⟩,⟨(R u85 Z1112 85),(R u60 Z2237 60),Z3318,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1749,Z2439,Z3742⟩,⟨Z624,(R u37 Z1913 37),Z2685,Z3951⟩,⟨(R u26 Z901 26),(R u57 Z2074 57),(R u121 Z2940 121),(R u26 Z901 26)⟩,⟨Z1182,Z2299,Z3375,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1449 21),Z2346,Z3524⟩,⟨(R u1 Z408 1),Z1785,Z2560,Z3789⟩,⟨Z719,(R u37 Z1973 37),Z2796,Z4114⟩,⟨(R (R u20 Z1010 20) u28 28),Z2165,Z3162,(R (R u20 Z1010 20) u28 28)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1540 96),Z2370,Z3601⟩,⟨(R u76 Z496 76),Z1825,Z2607,Z3859⟩,⟨Z775,Z2022,Z2859,Z4144⟩,⟨(R u21 Z1083 21),Z2218,Z3210,(R u21 Z1083 21)⟩⟩,⟨⟨(R u20 Z160 20),(R u96 (R u92 Z1651 92) 96),(R Z2406 u63 63),Z3663⟩,⟨(R u76 Z545 76),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u60 Z2658 60),Z3892⟩,⟨(R u76 Z814 76),Z2048,(R u57 Z2924 57),(R u76 Z814 76)⟩,⟨(R u21 Z1133 21),(R u76 Z2253 76),Z3323,(R u21 Z1133 21)⟩⟩,⟨⟨Z332,Z1754,Z2457,Z3756⟩,⟨Z657,(R u101 Z1934 101),Z2753,Z3957⟩,⟨(R (R (R Z931 u81 81) u84 84) u90 90),(R u121 Z2093 121),(R u121 Z2980 121),(R (R (R Z931 u81 81) u84 84) u90 90)⟩,⟨(R u20 Z1195 20),(R u101 Z2317 101),Z3408,(R u20 Z1195 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 Z1222 96),Z2330,Z3470⟩,⟨Z344,(R Z1761 u97 97),Z2482,Z3763⟩,⟨Z681,(R u101 Z1940 101),Z2768,Z3972⟩,⟨(R u20 Z943 20),Z2117,(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60),(R u20 Z943 20)⟩⟩,⟨⟨(R u65 Z65 65),Z1500,Z2354,Z3547⟩,⟨Z455,Z1799,Z2577,Z3821⟩,⟨Z727,(R u101 Z1988 101),Z2806,(R (R Z4123 u63 63) u127 127)⟩,⟨(R u21 Z1044 21),Z2170,(R Z3180 u58 58),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1565 27),Z2375,Z3620⟩,⟨(R u27 Z524 27),Z1847,Z2641,Z3864⟩,⟨Z786,Z2029,Z2882,(R (R Z4153 u63 63) u127 127)⟩,⟨(R u85 Z1105 85),Z2224,(R u60 Z3281 60),(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z185 76),Z1726,Z2417,Z3680⟩,⟨(R u92 (R u76 Z601 76) 92),Z1905,(R u60 Z2664 60),Z3909⟩,⟨(R u96 (R u76 Z820 76) 96),Z2054,(R u121 Z2932 121),(R u96 (R u76 Z820 76) 96)⟩,⟨(R u21 Z1144 21),(R u76 Z2262 76),Z3333,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z2339,Z3509⟩,⟨Z376,Z1771,Z2487,Z3773⟩,⟨Z690,(R u37 Z1959 37),(R Z2777 u53 53),Z4103⟩,⟨(R u27 Z954 27),(R Z2138 u58 58),(R u57 Z3112 57),(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z69 65),(R u26 Z1517 26),Z2361,Z3568⟩,⟨(R u26 Z476 26),Z1809,Z2589,Z3829⟩,⟨Z734,(R u101 Z1998 101),(R (R Z2832 u53 53) u63 63),(R (R Z4132 u63 63) u127 127)⟩,⟨(R u85 Z1060 85),Z2188,Z3198,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1587 96),Z2383,Z3639⟩,⟨Z530,Z1867,Z2646,Z3871⟩,⟨(R u76 Z804 76),Z2033,Z2906,(R u76 Z804 76)⟩,⟨(R u85 Z1109 85),(R u60 Z2231 60),(R u96 Z3306 96),(R u85 Z1109 85)⟩⟩,⟨⟨Z284,(R Z1734 u33 33),(R Z2432 u127 127),Z3716⟩,⟨(R u76 Z613 76),(R u37 Z1910 37),Z2674,(R (R Z3917 u63 63) u127 127)⟩,⟨(R u26 (R u20 Z897 20) 26),Z2064,(R u121 Z2937 121),(R u26 (R u20 Z897 20) 26)⟩,⟨(R u85 Z1167 85),(R u37 Z2284 37),Z3351,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2343,Z3519⟩,⟨Z403,Z1775,(R u121 Z2516 121),Z3780⟩,⟨Z705,(R u37 Z1970 37),Z2792,Z4110⟩,⟨(R u20 Z992 20),Z2150,(R u121 Z3138 121),(R u20 Z992 20)⟩⟩,⟨⟨Z88,(R u96 Z1529 96),Z2367,Z3574⟩,⟨(R u76 Z486 76),Z1818,Z2593,Z3841⟩,⟨Z772,Z2017,(R (R Z2853 u117 117) u127 127),Z4139⟩,⟨(R u21 Z1078 21),(R Z2195 u59 59),Z3207,(R u21 Z1078 21)⟩⟩,⟨⟨(R u20 Z151 20),(R u96 (R u92 Z1644 92) 96),Z2391,Z3651⟩,⟨(R u76 Z539 76),(R u37 Z1873 37),(R u20 Z2654 20),Z3876⟩,⟨(R u96 (R u76 Z809 76) 96),Z2045,Z2910,(R u96 (R u76 Z809 76) 96)⟩,⟨Z1129,(R u60 Z2240 60),Z3319,Z1129⟩⟩,⟨⟨(R Z298 u69 69),Z1750,Z2443,Z3746⟩,⟨Z645,(R u37 Z1914 37),(R (R Z2697 u84 84) u124 124),Z3952⟩,⟨(R u26 Z903 26),(R u57 Z2076 57),(R u121 Z2942 121),(R u26 Z903 26)⟩,⟨(R u20 Z1188 20),(R u101 Z2304 101),Z3384,(R u20 Z1188 20)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1456 21),Z2348,Z3525⟩,⟨(R u1 Z415 1),(R Z1788 u33 33),(R Z2562 u58 58),Z3810⟩,⟨Z720,Z1983,Z2797,Z4115⟩,⟨(R (R u20 Z1011 20) u28 28),Z2166,Z3167,(R (R u20 Z1011 20) u28 28)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1541 96),Z2371,Z3602⟩,⟨(R u76 Z498 76),Z1839,(R Z2615 u59 59),Z3860⟩,⟨Z776,Z2023,Z2863,Z4146⟩,⟨(R u21 Z1084 21),Z2219,Z3264,(R u21 Z1084 21)⟩⟩,⟨⟨(R Z163 u12 12),(R u96 Z1656 96),Z2409,Z3665⟩,⟨(R u76 Z547 76),(R u101 Z1889 101),Z2659,Z3896⟩,⟨(R u96 (R u76 Z815 76) 96),Z2049,(R u57 Z2926 57),(R u96 (R u76 Z815 76) 96)⟩,⟨(R u21 Z1140 21),Z2254,Z3325,(R u21 Z1140 21)⟩⟩,⟨⟨Z334,Z1755,Z2458,Z3757⟩,⟨(R Z669 u69 69),(R u101 Z1936 101),Z2764,Z3959⟩,⟨(R (R Z932 u81 81) u84 84),(R u121 Z2096 121),(R u121 Z3039 121),(R (R Z932 u81 81) u84 84)⟩,⟨(R u20 Z1201 20),(R u101 Z2320 101),Z3412,(R u20 Z1201 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1223 96),Z2332,Z3471⟩,⟨Z353,(R Z1763 u97 97),Z2483,Z3765⟩,⟨Z683,(R u101 Z1941 101),Z2770,Z3973⟩,⟨(R u27 (R u20 Z944 20) 27),Z2122,(R u60 (R (R Z3077 u28 28) u59 59) 60),(R u27 (R u20 Z944 20) 27)⟩⟩,⟨⟨(R u65 Z66 65),(R u26 Z1506 26),Z2356,Z3563⟩,⟨Z459,Z1800,Z2583,Z3823⟩,⟨Z729,(R u101 Z1995 101),Z2812,Z4124⟩,⟨(R u21 Z1046 21),Z2179,(R Z3181 u58 58),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u27 Z1570 27),Z2377,Z3632⟩,⟨Z525,Z1850,Z2643,Z3866⟩,⟨Z792,Z2030,Z2884,Z4163⟩,⟨(R u85 Z1106 85),(R u60 Z2226 60),(R (R Z3288 u32 32) u63 63),(R u85 Z1106 85)⟩⟩,⟨⟨(R Z190 u84 84),Z1727,Z2421,Z3696⟩,⟨(R u92 (R u76 Z603 76) 92),(R u37 Z1906 37),(R u60 (R u20 Z2665 20) 60),Z3910⟩,⟨(R u96 (R u76 Z822 76) 96),Z2056,(R u121 Z2933 121),(R u96 (R u76 Z822 76) 96)⟩,⟨Z1154,(R u76 Z2264 76),Z3337,Z1154⟩⟩⟩,⟨⟨⟨Z35,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),Z2340,Z3512⟩,⟨Z377,Z1772,Z2488,Z3774⟩,⟨Z694,(R u37 Z1960 37),(R Z2778 u53 53),Z4105⟩,⟨(R u27 Z956 27),(R Z2140 u58 58),(R u57 Z3124 57),(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z70 65),(R u26 Z1518 26),Z2362,Z3569⟩,⟨(R u26 Z478 26),Z1811,Z2590,Z3830⟩,⟨Z736,Z2009,Z2838,Z4133⟩,⟨(R u85 Z1062 85),(R Z2191 u59 59),Z3204,(R u85 Z1062 85)⟩⟩,⟨⟨Z139,(R u96 (R u92 Z1637 92) 96),Z2386,Z3641⟩,⟨(R u27 Z531 27),Z1868,Z2647,Z3872⟩,⟨Z805,Z2042,Z2907,Z805⟩,⟨(R u85 Z1110 85),Z2234,(R u96 Z3310 96),(R u85 Z1110 85)⟩⟩,⟨⟨Z287,(R Z1735 u33 33),(R Z2434 u127 127),Z3733⟩,⟨Z618,(R u37 Z1911 37),Z2676,Z3940⟩,⟨(R u26 (R u20 Z898 20) 26),(R u57 Z2067 57),(R u121 Z2938 121),(R u26 (R u20 Z898 20) 26)⟩,⟨(R u85 Z1168 85),(R u37 Z2287 37),Z3352,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2344,Z3521⟩,⟨Z404,Z1782,Z2541,Z3783⟩,⟨Z715,(R u37 Z1971 37),Z2793,Z4112⟩,⟨(R u20 Z995 20),Z2161,Z3158,(R u20 Z995 20)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1530 96),Z2368,Z3579⟩,⟨(R u76 Z489 76),Z1819,Z2594,Z3854⟩,⟨Z773,Z2019,(R (R Z2856 u117 117) u127 127),(R (R Z4140 u63 63) u127 127)⟩,⟨(R u21 Z1080 21),Z2213,Z3208,(R u21 Z1080 21)⟩⟩,⟨⟨Z154,(R u96 (R u92 Z1645 92) 96),Z2395,Z3658⟩,⟨(R u76 Z542 76),(R u37 Z1875 37),(R u60 (R u20 Z2656 20) 60),Z3879⟩,⟨(R u76 Z810 76),Z2046,Z2911,(R u76 Z810 76)⟩,⟨(R u21 Z1130 21),Z2250,Z3321,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z326 u5 5),Z1752,Z2444,Z3749⟩,⟨Z647,(R u101 Z1932 101),(R (R Z2698 u84 84) u124 124),Z3953⟩,⟨Z928,(R u57 Z2080 57),(R u121 Z2977 121),Z928⟩,⟨(R u20 Z1189 20),(R u101 Z2311 101),Z3385,(R u20 Z1189 20)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1462 21),Z2349,Z3540⟩,⟨(R Z429 u25 25),Z1796,(R Z2563 u58 58),Z3816⟩,⟨Z723,(R u101 Z1985 101),(R Z2802 u117 117),Z4116⟩,⟨(R (R u20 Z1013 20) u28 28),Z2167,Z3168,(R (R u20 Z1013 20) u28 28)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1542 96),Z2372,Z3604⟩,⟨(R u76 Z500 76),Z1842,(R Z2616 u59 59),Z3861⟩,⟨Z777,Z2025,Z2875,(R (R Z4147 u63 63) u127 127)⟩,⟨(R u21 Z1085 21),Z2220,(R u60 Z3275 60),(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z172 76),Z1712,Z2412,Z3666⟩,⟨Z556,(R u101 Z1891 101),(R u20 Z2660 20),Z3897⟩,⟨(R u76 Z816 76),Z2050,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R u76 Z816 76)⟩,⟨(R u21 Z1141 21),(R u76 Z2256 76),Z3327,(R u21 Z1141 21)⟩⟩,⟨⟨Z335,Z1756,Z2459,Z3758⟩,⟨(R Z670 u69 69),(R u101 Z1937 101),Z2765,(R (R Z3960 u63 63) u127 127)⟩,⟨(R (R (R Z933 u81 81) u84 84) u90 90),(R u121 Z2100 121),(R u60 (R (R Z3073 u58 58) u59 59) 60),(R (R (R Z933 u81 81) u84 84) u90 90)⟩,⟨(R Z1206 u32 32),(R u101 Z2322 101),Z3427,(R Z1206 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1228 96),Z2333,Z3473⟩,⟨Z370,Z1765,Z2484,Z3767⟩,⟨Z684,Z1957,Z2771,Z3979⟩,⟨(R u27 (R u20 Z945 20) 27),Z2124,Z3105,(R u27 (R u20 Z945 20) 27)⟩⟩,⟨⟨(R u65 Z67 65),(R u26 Z1507 26),Z2358,Z3564⟩,⟨(R u26 Z465 26),Z1801,Z2586,Z3825⟩,⟨Z730,(R u101 Z1996 101),Z2813,Z4126⟩,⟨(R u21 Z1050 21),Z2181,(R Z3183 u58 58),(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1577 u32 32) u63 63),Z2379,Z3635⟩,⟨(R u27 Z528 27),Z1865,Z2644,Z3868⟩,⟨(R (R Z798 u12 12) u32 32),Z2031,Z2885,(R (R Z4164 u63 63) u127 127)⟩,⟨(R u85 Z1107 85),Z2228,Z3304,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1729,Z2426,Z3708⟩,⟨(R u92 (R u76 Z605 76) 92),(R u37 Z1907 37),(R u20 Z2666 20),Z3911⟩,⟨Z883,Z2060,(R u121 Z2935 121),Z883⟩,⟨(R u85 Z1156 85),(R u76 Z2267 76),Z3339,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2341,Z3515⟩,⟨Z400,Z1773,(R u57 Z2490 57),Z3775⟩,⟨Z696,(R u37 Z1961 37),Z2790,Z4106⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),(R Z2141 u58 58),(R (R Z3129 u53 53) u63 63),(R (R (R Z983 u81 81) u84 84) u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u26 Z1519 26),Z2365,Z3570⟩,⟨(R u26 Z479 26),(R Z1814 u97 97),Z2591,Z3833⟩,⟨Z743,Z2011,Z2839,Z4134⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2193 u59 59),Z3205,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z141,(R u96 (R u92 Z1639 92) 96),Z2387,Z3644⟩,⟨(R u27 Z532 27),Z1869,(R u60 Z2649 60),Z3874⟩,⟨(R u96 Z806 96),Z2043,Z2908,(R u96 Z806 96)⟩,⟨(R u85 Z1111 85),(R u60 Z2235 60),Z3317,(R u85 Z1111 85)⟩⟩,⟨⟨Z293,(R Z1737 u33 33),Z2435,Z3735⟩,⟨Z621,(R u37 Z1912 37),Z2679,Z3949⟩,⟨(R u20 Z899 20),(R u57 Z2070 57),(R u121 Z2939 121),(R u20 Z899 20)⟩,⟨(R u85 Z1169 85),(R u37 Z2290 37),Z3372,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2345,Z3522⟩,⟨Z405,Z1784,Z2547,Z3784⟩,⟨Z718,(R u37 Z1972 37),Z2794,(R (R Z4113 u63 63) u127 127)⟩,⟨(R u20 Z1001 20),Z2164,Z3161,(R u20 Z1001 20)⟩⟩,⟨⟨(R u1 Z92 1),Z1536,Z2369,Z3598⟩,⟨Z492,Z1822,Z2606,Z3858⟩,⟨Z774,Z2020,(R (R Z2858 u117 117) u127 127),Z4141⟩,⟨(R u21 Z1081 21),Z2217,Z3209,(R u21 Z1081 21)⟩⟩,⟨⟨(R u20 Z157 20),(R u96 (R u92 Z1650 92) 96),Z2400,Z3661⟩,⟨(R u76 Z543 76),(R u37 Z1879 37),(R u20 Z2657 20),Z3881⟩,⟨(R u96 Z811 96),Z2047,(R u57 Z2923 57),(R u96 Z811 96)⟩,⟨(R u21 Z1131 21),Z2251,Z3322,(R u21 Z1131 21)⟩⟩,⟨⟨Z331,Z1753,Z2456,Z3752⟩,⟨Z648,(R u101 Z1933 101),(R (R Z2699 u84 84) u124 124),Z3954⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),(R u57 Z2083 57),(R u121 Z2978 121),(R (R (R Z930 u81 81) u84 84) u90 90)⟩,⟨(R u20 Z1194 20),(R u101 Z2313 101),Z3399,(R u20 Z1194 20)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1475 85),Z2351,Z3543⟩,⟨(R u65 Z443 65),Z1797,(R Z2565 u58 58),Z3817⟩,⟨Z724,(R u101 Z1986 101),(R Z2803 u117 117),Z4117⟩,⟨(R (R u20 Z1014 20) u28 28),Z2168,Z3178,(R (R u20 Z1014 20) u28 28)⟩⟩,⟨⟨(R u65 Z116 65),Z1546,Z2373,Z3610⟩,⟨Z503,Z1843,(R Z2618 u59 59),Z3862⟩,⟨Z779,Z2026,Z2880,Z4150⟩,⟨(R u21 Z1086 21),Z2221,(R u60 Z3276 60),(R u21 Z1086 21)⟩⟩,⟨⟨(R u76 Z176 76),Z1723,Z2413,Z3668⟩,⟨(R Z564 u91 91),(R u101 Z1895 101),(R u60 Z2661 60),Z3907⟩,⟨(R u96 Z817 96),Z2051,(R u121 Z2930 121),(R u96 Z817 96)⟩,⟨(R u21 Z1142 21),(R u76 Z2258 76),Z3328,(R u21 Z1142 21)⟩⟩,⟨⟨Z336,Z1758,Z2460,Z3759⟩,⟨Z671,(R u101 Z1938 101),Z2766,Z3969⟩,⟨Z936,(R u121 Z2102 121),(R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60),Z936⟩,⟨(R u96 Z1216 96),Z2325,Z3456,(R u96 Z1216 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
