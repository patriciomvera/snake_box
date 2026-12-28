import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s2570120 : Store4 := (node (node (node (node (node (lf 155653) (lf 7449485359) (lf 53332689936415) (lf 3211631)) (node (lf 7674638256168252833928) (lf 8254873627) (lf 68726792429613) (lf 10469269532)) (node (lf 10404369013426501156891) (lf 56630687883271) (lf 3162371) (lf 123156577386536)) (node (lf 55528894275589) (lf 132506252353737) (lf 3359031) (lf 1015892))) (node (node (lf 2483134469) (lf 62125695639569) (lf 70925010329681) (lf 3219847)) (node (lf 46732801187861) (lf 1564735) (lf 1974385) (lf 10469998620)) (node (lf 52228882882575) (lf 13490512009) (lf 3178765) (lf 876596)) (node (lf 127005875314855) (lf 1761367) (lf 3424585) (lf 1925220))) (node (node (lf 13356032135) (lf 3557187603) (lf 1892455) (lf 100065222246416)) (node (lf 47832446984211) (lf 12819292319) (lf 974947) (lf 10604216350)) (node (lf 18143888220177) (lf 7315497029) (lf 3277083) (lf 13422362691)) (node (lf 89464347826474012186542088) (lf 1843401) (lf 3539285) (lf 89464347826474012186542088))) (node (node (lf 110512261111943) (lf 93694038668630720082395158) (lf 62129454227529) (lf 92369177608216)) (node (lf 31337759301641) (lf 55531042054213) (lf 68727732019293) (lf 1335396)) (node (lf 15100813457) (lf 14966972615) (lf 3424553) (lf 13422461000)) (node (lf 1053944579064430754) (lf 53332555767885) (lf 3514795) (lf 1053944579064430754)))) (node (node (node (lf 1204357) (lf 11879702695) (lf 15101321431) (lf 3441009)) (node (lf 10403111059) (lf 104466222637210) (lf 1957999) (lf 100066027552796)) (node (lf 51129237069845) (lf 8486466157489704943750) (lf 3252619) (lf 15771959336)) (node (lf 30239724216359) (lf 6107603027) (lf 3522871) (lf 14362173526))) (node (node (lf 11074084997) (lf 16174686383) (lf 12987084341976450596896) (lf 3441021)) (node (lf 85772108734610) (lf 12819325111) (lf 62129722499121) (lf 100066161770526)) (node (lf 88521357615255) (lf 876635) (lf 3522833) (lf 12214362166)) (node (lf 8486285992611741450374) (lf 12618104422856248672326) (lf 3162443) (lf 15772467302))) (node (node (lf 40134925950983) (lf 33538930286629) (lf 108203214782563847118569510) (lf 9664364560)) (node (lf 100615985504407) (lf 12752224416) (lf 1007699) (lf 1335348)) (node (lf 10625756950164884652048) (lf 15906513101) (lf 3522845) (lf 14362001475)) (node (lf 792726454291169416) (lf 1794139) (lf 3473751) (lf 792726454291169416))) (node (node (lf 110512261177481) (lf 93696104730989123407757334) (lf 893035) (lf 13087473688)) (node (lf 84626873552489231146975240) (lf 55531042021381) (lf 70926889361469) (lf 1335403)) (node (lf 319523) (lf 1712209) (lf 3162411) (lf 126457259802696)) (node (lf 7315267629) (lf 68725987057693) (lf 3375461) (lf 7315267629)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 14967070879) (lf 3539313)) (node (lf 29139004465171) (lf 33538661785629) (lf 13503516619794991923246) (lf 10469670940)) (node (lf 85837127663781805736230924) (lf 44535120437257) (lf 3350935) (lf 548916)) (node (lf 56627600613383) (lf 6107586579) (lf 3547567) (lf 15033204832))) (node (node (lf 4764803079) (lf 132503030833297) (lf 6913040483) (lf 3383707)) (node (lf 30238247673875) (lf 12819292319) (lf 111225898279995991998988336) (lf 10603888670)) (node (lf 8191210140627843072142) (lf 1695939) (lf 3178773) (lf 117659958689846)) (node (lf 22542605918217) (lf 12618104422856248573974) (lf 3293515) (lf 16108052592))) (node (node (lf 40134925950981) (lf 11363464596172608782372) (lf 15503769766) (lf 126453501706256)) (node (lf 118209782210711) (lf 565315) (lf 679987) (lf 13423108168)) (node (lf 10805829785) (lf 6376005711) (lf 3178789) (lf 819267)) (node (lf 96768365985928) (lf 8255135771) (lf 3244381) (lf 96768365985928))) (node (node (lf 95118293082253) (lf 12282282134) (lf 1941739) (lf 123155503644696)) (node (lf 10330428900450345598984) (lf 1630279) (lf 14020102025499227422780) (lf 1335420)) (node (lf 1368227) (lf 62128917192781) (lf 3309867) (lf 13422788680)) (node (lf 7315234829) (lf 105180088500219139439820828) (lf 3506533) (lf 7315234829)))) (node (node (node (lf 1089541) (lf 26941189333009) (lf 8265145767599913156766) (lf 3539315)) (node (lf 46731190542357) (lf 11658900734477227884572) (lf 16175194287) (lf 126454307012636)) (node (lf 18144022454295) (lf 99135754491495030974873608) (lf 3514795) (lf 14362001460)) (node (lf 88859811120685952352403462) (lf 1531274456545771540) (lf 3227975) (lf 131956428636256))) (node (node (lf 11208302727) (lf 16174686353) (lf 13134568226422340206628) (lf 9663963152)) (node (lf 47830836387863) (lf 1564831) (lf 132507124990128) (lf 126454441230366)) (node (lf 53328528793629) (lf 1053962173398220994) (lf 3473689) (lf 12214689846)) (node (lf 31339370061861) (lf 122060220711062) (lf 3391829) (lf 31339370061861))) (node (node (lf 40134926082057) (lf 11363464596172608667668) (lf 57731273498665) (lf 85772107743256)) (node (lf 1253401) (lf 1630403) (lf 7986667575) (lf 14362632278)) (node (lf 10805813393) (lf 7449731143) (lf 3227943) (lf 16107044931)) (node (lf 1433773) (lf 68725987057755) (lf 3408225) (lf 1433773))) (node (node (lf 927837190414786694) (lf 31339772715033) (lf 62129722662989) (lf 15771828248)) (node (lf 720660063086346376) (lf 47833655336967) (lf 1949886) (lf 13087604776)) (node (lf 29139809902597) (lf 62128917192721) (lf 3424565) (lf 15435874388)) (node (lf 15906218149) (lf 53332690034775) (lf 3457383) (lf 15906218149))))) (node (node (node (node (lf 155655) (lf 4228243495) (lf 52232909938719) (lf 3285391)) (node (lf 1543675923) (lf 12819341499) (lf 110016824881924623630434348) (lf 10940022812)) (node (lf 10404369013426501148690) (lf 98531217785703672605851654) (lf 3187075) (lf 11275108392)) (node (lf 88255274378863047984037892) (lf 132505178546321) (lf 3408183) (lf 123159664394326))) (node (node (lf 2483200005) (lf 11216124826914795126800) (lf 12987084341976450695248) (lf 3375485)) (node (lf 46732801122309) (lf 34638576148511) (lf 70926084202605) (lf 10940039198)) (node (lf 52231030431767) (lf 14027399305) (lf 3244301) (lf 1925172)) (node (lf 127004935774343) (lf 52232641470535) (lf 3457353) (lf 16107044964))) (node (node (lf 1122313) (lf 3959873587) (lf 108203214782563847118798918) (lf 9664225296)) (node (lf 47832447049751) (lf 12819341489) (lf 974931) (lf 11274616867)) (node (lf 53328528777241) (lf 5167947789) (lf 3293467) (lf 13423370312)) (node (lf 89464347826477860678582280) (lf 1843353) (lf 3359063) (lf 89464347826477860678582280))) (node (node (lf 92918464454789) (lf 93696104730989123407855654) (lf 62129454227497) (lf 10200973336)) (node (lf 31338296188949) (lf 46734143692805) (lf 68727732019261) (lf 15435874339)) (node (lf 8264866511433774596240) (lf 16040714439) (lf 3457321) (lf 117661166649416)) (node (lf 1417261) (lf 68725987057749) (lf 3539297) (lf 1417261)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 15101321423) (lf 3457393)) (node (lf 1220629) (lf 1548349) (lf 62129856897103) (lf 10469531676)) (node (lf 33537050976269) (lf 1646665) (lf 3260675) (lf 131952670539816)) (node (lf 56628003282983) (lf 5704933395) (lf 3277117) (lf 15772336214))) (node (node (lf 7231862348606289805445) (lf 11879686313) (lf 12987084341976316379168) (lf 3473789)) (node (lf 85772108734596) (lf 12819325087) (lf 111225898279995991999184976) (lf 10603749406)) (node (lf 122606352326807) (lf 12175328519692063703106) (lf 3358995) (lf 13087719478)) (node (lf 8486322024707295297670) (lf 12617996332616565440534) (lf 3195211) (lf 131956831289446))) (node (node (lf 13745036271621) (lf 33538930286613) (lf 131407143297191) (lf 117657408552976)) (node (lf 100615582834823) (lf 104466222547104) (lf 1007667) (lf 12214255651)) (node (lf 88521357631641) (lf 14027432077) (lf 3440927) (lf 14362894422)) (node (lf 96768366002340) (lf 6376104027) (lf 3490135) (lf 96768366002340))) (node (node (lf 110512261243017) (lf 93696104730988573316399126) (lf 909419) (lf 109961363914776)) (node (lf 10330320810210796666888) (lf 97926090784102505085681668) (lf 68726792364093) (lf 16107044899)) (node (lf 417827) (lf 53331750412361) (lf 3195179) (lf 13422649416)) (node (lf 4094009381) (lf 68725718556749) (lf 3391845) (lf 4094009381)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 14967038159) (lf 3359091)) (node (lf 46732801122323) (lf 68723570810925) (lf 16175194343) (lf 117658213859356)) (node (lf 8117414157133615939732) (lf 57729259970569) (lf 3416479) (lf 1597492)) (node (lf 56628540203047) (lf 51132995624981) (lf 3178821) (lf 126458870415456))) (node (node (lf 2617434119) (lf 11879653521) (lf 106993846205060452603936802) (lf 83572547584016)) (node (lf 47830433718291) (lf 1564855) (lf 111225898279995991730552880) (lf 117658348077086)) (node (lf 1318945) (lf 1925327) (lf 3375385) (lf 123157516910646)) (node (lf 26940786663433) (lf 14967038151) (lf 3342667) (lf 1015915))) (node (node (lf 22541666230281) (lf 11363464596172608782356) (lf 130857387475110) (lf 15771762704)) (node (lf 118209782145159) (lf 581699) (lf 13651140118577370775602) (lf 688163)) (node (lf 10805829777) (lf 7449747535) (lf 3227941) (lf 1597540)) (node (lf 483375) (lf 14967070875) (lf 3211615) (lf 483375))) (node (node (lf 17043571204103) (lf 104465886920854) (lf 1958123) (lf 10201366552)) (node (lf 10330428900450345582600) (lf 47834058006599) (lf 14020088513050138345532) (lf 11274715176)) (node (lf 1351717) (lf 62128917192777) (lf 3178801) (lf 14362001492)) (node (lf 11879686309) (lf 123709890977949) (lf 3539301) (lf 11879686309)))) (node (node (node (lf 872488965) (lf 62125695688745) (lf 1843297) (lf 3252619)) (node (lf 29138736029701) (lf 12685107357) (lf 16040911055) (lf 10469859356)) (node (lf 34636831121435) (lf 12101532526851584983048) (lf 3547567) (lf 15033172020)) (node (lf 100617059377319) (lf 1531270608053633044) (lf 3342663) (lf 15033401440))) (node (node (lf 13355786375) (lf 8855234388183685070992) (lf 13134550210374361710628) (lf 10939924496)) (node (lf 30238247673863) (lf 12819325111) (lf 132507124760752) (lf 10604077086)) (node (lf 18144022437905) (lf 1679437) (lf 3490073) (lf 15772074038)) (node (lf 26940786647049) (lf 1843415) (lf 3424597) (lf 26940786647049))) (node (node (lf 79791760533807327459983364) (lf 1499191) (lf 62129454243913) (lf 86871619387416)) (node (lf 18143619768341) (lf 1613893) (lf 8389615707) (lf 15033172003)) (node (lf 15100813469) (lf 7449862223) (lf 3309863) (lf 16107724912)) (node (lf 1532077) (lf 68725718605909) (lf 3440993) (lf 1532077))) (node (node (lf 1187857) (lf 31339638497305) (lf 68727060930637) (lf 131951596797976)) (node (lf 17044376608787) (lf 56629748359175) (lf 1818814) (lf 109962437656616)) (node (lf 55528894308389) (lf 132505178595529) (lf 3473717) (lf 876628)) (node (lf 15906349229) (lf 53332690034719) (lf 3506535) (lf 15906349229))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449468967) (lf 52232641437727) (lf 3375473)) (node (lf 5570224147) (lf 12685107355) (lf 132507057627309) (lf 92369446043676)) (node (lf 102815008792731) (lf 127008023060679) (lf 3195139) (lf 126455112319016)) (node (lf 94569074278532) (lf 8265082710607389065360) (lf 3473719) (lf 14362116182))) (node (node (lf 4630683653) (lf 11879702697) (lf 12986944728738600452128) (lf 3391869)) (node (lf 83417800140907063963435012) (lf 34638307647519) (lf 62129856946225) (lf 92369580261406)) (node (lf 86441664369572614550798358) (lf 936859236700815496) (lf 3326221) (lf 16107044916)) (node (lf 127005875364007) (lf 65427317907527) (lf 3490121) (lf 1015908))) (node (node (lf 22541666164743) (lf 3691405331) (lf 108203214782563847118798886) (lf 13087408144)) (node (lf 47832446984199) (lf 104466222547104) (lf 974899) (lf 11275624488)) (node (lf 53328528777233) (lf 7315628109) (lf 3326235) (lf 688195)) (node (lf 89464347826477860678565896) (lf 1646745) (lf 3408215) (lf 89464347826477860678565896))) (node (node (lf 92919001325701) (lf 93696104730989123407855638) (lf 57731139051561) (lf 100065759117336)) (node (lf 31337759285257) (lf 55530236715013) (lf 70926889492573) (lf 15436374118)) (node (lf 1335331) (lf 16040845519) (lf 3506473) (lf 123158724870216)) (node (lf 3288703013) (lf 53332555767837) (lf 3309923) (lf 3288703013)))) (node (node (node (lf 1597573) (lf 16040468655) (lf 15101321375) (lf 3482023)) (node (lf 29138736029715) (lf 68723570860085) (lf 62129856897071) (lf 13087506460)) (node (lf 85837127663781805736280084) (lf 44535120453701) (lf 3293443) (lf 11275305000)) (node (lf 30239321546759) (lf 6107619411) (lf 3277119) (lf 131955757547606))) (node (node (lf 1543577607) (lf 11879686289) (lf 15101321377) (lf 3506557)) (node (lf 1237015) (lf 1564859) (lf 111225898279995991999184944) (lf 13087522846)) (node (lf 7010483411371519295630) (lf 1679555) (lf 3391763) (lf 109963377180726)) (node (lf 1384489) (lf 12618104422856248672278) (lf 3244363) (lf 15436054630))) (node (node (lf 22541666164741) (lf 31339638464533) (lf 15973802182) (lf 123154966773776)) (node (lf 118209782161559) (lf 12752126112) (lf 811091) (lf 12215148598)) (node (lf 10805829789) (lf 15906480325) (lf 3522847) (lf 15033172035)) (node (lf 92919873962120) (lf 6376087635) (lf 3539287) (lf 92919873962120))) (node (node (lf 1155085) (lf 12752183462) (lf 876643) (lf 10201235480)) (node (lf 10330428900450345598996) (lf 97926681079912863791333380) (lf 14020102025499227553884) (lf 16107462768)) (node (lf 811043) (lf 62127843434569) (lf 3244331) (lf 15772221512)) (node (lf 3020201997) (lf 51132995575837) (lf 3424613) (lf 3020201997)))) (node (node (node (lf 1597587) (lf 16040452239) (lf 14967038111) (lf 3391859)) (node (lf 15944596496389) (lf 68723570810909) (lf 132507192058063) (lf 123155772080156)) (node (lf 8117414157133615890572) (lf 12101532530700077023300) (lf 3449251) (lf 13422362676)) (node (lf 56628540137479) (lf 1531274456545771588) (lf 3227973) (lf 15033262176))) (node (node (lf 4764917767) (lf 16174686377) (lf 59930430971973) (lf 85771570872336)) (node (lf 17044108140551) (lf 12819226783) (lf 111225898279994892218925104) (lf 123155906297886)) (node (lf 18144022470681) (lf 1794243) (lf 3408153) (lf 12214632502)) (node (lf 31338833174537) (lf 14967038103) (lf 3359055) (lf 1925244))) (node (node (lf 40133852274697) (lf 11363446580124630417428) (lf 62129454243941) (lf 131951059927056)) (node (lf 6715326495144419672198) (lf 680003) (lf 7986798679) (lf 1335380)) (node (lf 15100813471) (lf 5436465167) (lf 3309861) (lf 15435874371)) (node (lf 876591) (lf 1810525) (lf 3318163) (lf 876591))) (node (node (lf 25840603766799) (lf 31339772813353) (lf 1941613) (lf 126454038577176)) (node (lf 10805780631) (lf 56630151028807) (lf 14020102025498287898684) (lf 100066832859176)) (node (lf 29140078370853) (lf 53331750363153) (lf 3375413) (lf 15033172052)) (node (lf 12685025453) (lf 123709890863261) (lf 3359079) (lf 12685025453)))) (node (node (node (lf 1409359877) (lf 26941055115281) (lf 53332690051153) (lf 3449251)) (node (lf 46730922074117) (lf 12684992669) (lf 16040911023) (lf 15771861020)) (node (lf 52231030448159) (lf 12101532530700077023240) (lf 3383707) (lf 819252)) (node (lf 127005338443943) (lf 12544200348022960848916) (lf 3375433) (lf 15435874404))) (node (node (lf 11208417415) (lf 3691421747) (lf 13134568224772871192612) (lf 92368640737296)) (node (lf 47830433718279) (lf 12819325087) (lf 132506990543024) (lf 15771877406)) (node (lf 53328528793625) (lf 5436448837) (lf 3522841) (lf 131953610063926)) (node (lf 89464347826477860678582308) (lf 1761481) (lf 3473749) (lf 89464347826477860678582308))) (node (node (lf 92918464454791) (lf 31339772698647) (lf 62129454243881) (lf 10200834072)) (node (lf 13745439023113) (lf 46734412161093) (lf 8389615675) (lf 15033720928)) (node (lf 10805780625) (lf 100949364644900102929432590) (lf 3375401) (lf 1015875)) (node (lf 1532079) (lf 51133398294557) (lf 3473761) (lf 1532079))) (node (node (lf 82209907429036952849072136) (lf 4228358203) (lf 68727060930605) (lf 10201563160)) (node (lf 50029859676187) (lf 56630687948871) (lf 15973728446) (lf 11274977320)) (node (lf 55528088969221) (lf 123709085573265) (lf 3506485) (lf 1925204)) (node (lf 3288719399) (lf 53332690001999) (lf 3539303) (lf 3288719399))))) (node (node (node (node (lf 1106053) (lf 7449600047) (lf 12913153249393756454942) (lf 3408241)) (node (lf 82814444134824463330082835) (lf 12819325083) (lf 130307833036972) (lf 10469408796)) (node (lf 1286173) (lf 7896134315035445444742) (lf 3227907) (lf 11275165736)) (node (lf 1368103) (lf 5839167571) (lf 3506487) (lf 126458199326806))) (node (node (lf 4630814725) (lf 11879702673) (lf 12987084341976450695200) (lf 3416479)) (node (lf 83418980732527781374738436) (lf 1432179320012783646) (lf 70926084186161) (lf 10603626526)) (node (lf 86441664369572614550765582) (lf 876621) (lf 3490065) (lf 1015860)) (node (lf 6715398561535624495238) (lf 52232641372183) (lf 3539273) (lf 15435915366))) (node (node (lf 40133852209159) (lf 29140480991253) (lf 108203214755541699262988326) (lf 109960827043856)) (node (lf 100615582834835) (lf 12752224432) (lf 1007715) (lf 426019)) (node (lf 53328528744465) (lf 7315496973) (lf 3490077) (lf 1597524)) (node (lf 97318121824393) (lf 123159665246360) (lf 3424599) (lf 97318121824393))) (node (node (lf 92919001391241) (lf 93696104703966975552176150) (lf 62129453998121) (lf 10201096216)) (node (lf 31338296188937) (lf 55531042086981) (lf 70926889492541) (lf 1925155)) (node (lf 303139) (lf 16040714383) (lf 3522857) (lf 13422592072)) (node (lf 4094042157) (lf 68725987057741) (lf 3342691) (lf 4094042157)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 14967070935) (lf 3506545)) (node (lf 46730922074131) (lf 68723570860061) (lf 13503521126143666798638) (lf 109961632350236)) (node (lf 85837127663780156267462668) (lf 40136939708425) (lf 3326211) (lf 12214255668)) (node (lf 56628540153895) (lf 5839151123) (lf 3350935) (lf 14362312790))) (node (node (lf 2617319431) (lf 16174686381) (lf 1013431976714698912) (lf 3539325)) (node (lf 17044108140563) (lf 12819292335) (lf 111225344864161882050265136) (lf 109961766567966)) (node (lf 8191210140627843104918) (lf 1925325) (lf 3522835) (lf 12214501430)) (node (lf 26940786663461) (lf 12618104419007622332438) (lf 3260747) (lf 16107044971))) (node (node (lf 40133852209157) (lf 33538661720085) (lf 15973802150) (lf 9664495632)) (node (lf 118209782145171) (lf 12617908384) (lf 811059) (lf 13422362659)) (node (lf 88521357598865) (lf 5436465223) (lf 3211553) (lf 15033983072)) (node (lf 96768366002312) (lf 6376087579) (lf 3178845) (lf 96768366002312))) (node (node (lf 9887797121270329483268) (lf 12752183446) (lf 1007723) (lf 117657945423896)) (node (lf 10330428896601853558792) (lf 97926681115943859833552900) (lf 14020102025499227553852) (lf 1015843)) (node (lf 1351843) (lf 62128917192783) (lf 3260715) (lf 131954818023496)) (node (lf 7315365933) (lf 68725718556701) (lf 3457381) (lf 7315365933)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 14966972575) (lf 3506547)) (node (lf 29139004497941) (lf 68723570745373) (lf 16175194319) (lf 10469802012)) (node (lf 1302559) (lf 12101424440460528091144) (lf 3482023) (lf 688180)) (node (lf 88859811084653856798556166) (lf 12544200348022960848916) (lf 3293509) (lf 15772418144))) (node (node (lf 4765048839) (lf 132503030800529) (lf 13134568226422340206660) (lf 86871082516496)) (node (lf 30238650343447) (lf 1564847) (lf 132507192107217) (lf 10604019742)) (node (lf 18144022470673) (lf 1925339) (lf 3424537) (lf 126456051843126)) (node (lf 57727112241161) (lf 14430036119) (lf 3375445) (lf 16107143280))) (node (node (lf 40134926016521) (lf 11363464594523139899412) (lf 57731273498697) (lf 9664692240)) (node (lf 7895918115861830975622) (lf 811075) (lf 7986798647) (lf 14362001443)) (node (lf 10805813401) (lf 6375989319) (lf 3211559) (lf 15436636262)) (node (lf 10994736881380318609442) (lf 53332555817045) (lf 3375457) (lf 10994736881380318609442))) (node (node (lf 43432789811215) (lf 31339772813337) (lf 68727060930661) (lf 10201423896)) (node (lf 10805780617) (lf 56630687899719) (lf 1949918) (lf 11274838056)) (node (lf 55528357437477) (lf 62127843385361) (lf 3391797) (lf 819284)) (node (lf 12684992677) (lf 1826911) (lf 3408231) (lf 12684992677)))) (node (node (node (lf 4630585349) (lf 62125695672361) (lf 53332690051105) (lf 3187075)) (node (lf 46732801155093) (lf 103916332482716) (lf 8855513644349823500462) (lf 131951865233436)) (node (lf 52231030431771) (lf 12101532530700077006856) (lf 3178761) (lf 15435874356)) (node (lf 100616656707719) (lf 1531274456545656852) (lf 3408201) (lf 876644))) (node (node (lf 13355901063) (lf 3959857203) (lf 13134568226422339960868) (lf 9664102416)) (node (lf 47832447000599) (lf 12819292335) (lf 1007735) (lf 131951999451166)) (node (lf 53328528793617) (lf 6241755205) (lf 3244315) (lf 12214829110)) (node (lf 89464347790445215167578120) (lf 1761433) (lf 3490133) (lf 89464347790445215167578120))) (node (node (lf 92919001325703) (lf 34638307581975) (lf 57731273269289) (lf 10939990040)) (node (lf 18143619768329) (lf 55530505183301) (lf 8255135803) (lf 819235)) (node (lf 15100813465) (lf 14027448519) (lf 3408169) (lf 1597564)) (node (lf 1532067) (lf 68725718605853) (lf 3490145) (lf 1532067))) (node (node (lf 82209907429036952849055752) (lf 4228341787) (lf 68726792429645) (lf 86871887822876)) (node (lf 50031738740763) (lf 56630151012359) (lf 70926889525345) (lf 117659019165736)) (node (lf 55528894341157) (lf 132505178579145) (lf 3522869) (lf 16107044948)) (node (lf 4228259887) (lf 53332690001951) (lf 3178861) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xea23dcc2f70751 0x176a3ddc2fd07fa 0x109c29bc5370c3a 0x1ef604f83e301da) (w 0xe523dfc3870759 0x18a42de84ed0992 0x17b42f785150a2e 0x11dc1708461087e)) (q (w 0xab415b81e08a2f 0x1f0e31385ea8f83 0xeae1d884c30755 0x27c12943b187fe) (w 0x170a3e3c23d0f8b 0x1f2e2ce87c98c62 0x18c42c047cd8756 0x9943e8c5330f9f))) (q (q (w 0x27c3e9c23d01da 0x1f5e31386248fab 0x109c27687d98bb2 0x1f7605f80ec8fb7) (w 0xeb23efc7c90a65 0x9923f0c4c509a2 0xe623f1c0c3047a 0x1f5c30347e5870e)) (q (w 0x1fa625584ed0fcf 0xec23f5c09704a5 0xad40f043b18172 0x10c422142ab8556) (w 0x1fbe1e287608fdb 0xf0c3b247f18cda 0xf0433847f3878a 0x16da3fac7f30cd6)))) (q (q (q (w 0x4b23fbc5c30c62 0x18c42eb412d8572 0x1fee3fb839a8ff3 0x184e28e861309a5) (w 0x13ea3fec61d0af1 0x200620a87ff8572 0x200e2fc860d0b91 0x9ca402c7cf0ae9)) (q (w 0x133421d48078582 0x202e160826e9013 0x1764406c6270b71 0xe1c2128397101f) (w 0x1fe63fc85c2872f 0x40a2efc5e10bbd 0x952140c3d10502 0x16ea1e8c5130aee))) (q (q (w 0x54409648118c3a 0x204e0ab867e825b 0x1c5240ac22b03c1 0x1df43e04817878a) (w 0x160413148198daa 0x151e28c85469037 0xcac2b885d50b61 0xae4166481d83ae)) (q (w 0xae4098481f82a2 0x208e267843a9043 0x15da412c1f303c1 0x17842be48278c4e) (w 0xe6c12a88298b7e 0xf141df87629057 0x17bc30685bc905b 0x20c621d839b105f))))) (q (q (q (q (w 0x782419c80f0855 0x13441ce42bb8576 0x20cc1cf483584ae 0x20e62f085be906f) (w 0x74241dc3e30cf9 0x5c40e6483d846a 0x18c42fa483f82de 0x111c421c5e91083)) (q (w 0x211e268839a908b 0xb322b8c57103ad 0x10344104849846a 0x1ab400b482182aa) (w 0xfa408846a38d46 0x5c413886cc8d5b 0x7440fc84b89097 0x213e11a81ce909b))) (q (q (w 0x94c3fec7fd0c51 0x25c1f4829509e2 0x214e30e862890a3 0x21562bb86270abd) (w 0x13441294857837a 0x168630e85a090b3 0x216e18e85db8bb6 0x141a42ec0570c65)) (q (w 0x142b6885f8c36 0x182430e856090c3 0x1442f85ac8ac3 0x1f64278485f8656) (w 0x16b2432c42b10c7 0x131c21c48678c36 0x16e4313859e90d3 0x21b611e826290d7)))) (q (q (q (w 0x16a2287c5110a1d 0x144619585210c3e 0xe54437c4cd086d 0x21c628985b90bd6) (w 0x161c439c5e10b95 0x21de0bd81bc90eb 0x21e61f280a10731 0x10ea3ecc7d90855)) (q (w 0xb2243dc17b08ca 0xecc27b487d8552 0xe1c440c66f10ff 0x30c15c865a9107) (w 0x172c28c858704d6 0x8f415084d90752 0xbc40d086651102 0x198c3368883030e))) (q (q (w 0x112c27b84f907ee 0x220415981a69103 0x1040b884f9041e 0x8ac42648818896) (w 0x13fc3e08725109b 0x9a407184270642 0x16dc2eb85870732 0x170c2e5851d0a32)) (q (w 0xe1c26c80bf0752 0xbc416c83070e32 0xa841b083f707c6 0x61c38783b30e46) (w 0x5c410781a70896 0x203c21348838082 0x2dc15c86b2910b 0x8f4131826109b2)))))) (q (q (q (q (q (w 0x14742c082a104ee 0xae435448878b6e 0x221c39883b11113 0x221e2db851d0b86) (w 0x1f04115832103a1 0x14742ba825502e6 0x1cc413b82630b02 0x130c26883870f16)) (q (w 0xb6418388870732 0xa841b083e305e2 0x69c44183b3013e 0x1040c38171041e) (w 0x220e26c83a88767 0x221e39a84770e79 0x13e2441c3871105 0xece440844b0766))) (q (q (w 0x13da445c3730855 0x109a1d9c44b0766 0xacc27c486390c6 0xece22583b3111b) (w 0x13e2447c87f0ee5 0x1f8a448c44b0572 0x224e13b87e389b2 0x161c44982b30e5d)) (q (w 0xa841d885cb0a32 0x224427c87170d62 0xecc22582f1111e 0x21d413343b19102) (w 0x2fc11e83ab0767 0x16962f085a4911f 0xaaa29ec51b0a79 0x53416782cd053a)))) (q (q (q (w 0x224e1bc84289123 0x1a1a44ac2e10729 0x204431448978132 0x13c426483989133) (w 0x146431485bf1137 0x15e62bc857d0a2a 0x1244ec14d0591 0x206a283c5090a0e)) (q (w 0x16ec1cc45098a3a 0x94c31484d10a2a 0xb1a28ac57909e2 0x121a40dc20f0412) (w 0x227e25c84bb0692 0x1dba082c105025d 0x3c2097c76708ee 0xb8438e48a180a6))) (q (q (w 0xb8439648a38e2a 0xd0427648a58e6a 0x22a61ba863e914f 0x16222b3c51b0acd) (w 0x8f412a45898a36 0x15fa455c09f04ee 0xb8c3b3451b8a36 0x21840eb48ad85d2)) (q (w 0x22be2ed842a90c3 0x75a458c57904a5 0x22641cc456d8ada 0x130c45ac4ed1167) (w 0x132427648b7897e 0x22e62db86230732 0x22ee26584d11169 0xc6a45ec4c7086d))))) (q (q (q (q (w 0x11943d148bf80b2 0x16b62d6832a9183 0xe54461c4c909e1 0x16e628985b90c4a) (w 0x1774305c60d0c15 0x231e21584b5118b 0x232617084610629 0x14d2465c44b10fd)) (q (w 0x3cc466c5770c4e 0x23463e1859e919f 0x157a469c0990d1d 0x27c12a48d58f86) (w 0x236630685a291af 0x27c44b48db8a72 0xdcc1bc8646912f 0x16402a863c91bb))) (q (q (w 0x3cc29b842a91bf 0x238e406853491c3 0x12472c3e10729 0x1c32280c5030a02) (w 0x9dc13d873f0342 0x1c9c0bd87a48a07 0x23a63e4857491cf 0x14e4475c60d0ac5)) (q (w 0x23be3ef83ae91db 0xe1c26c80bf0fba 0x23ce1d983ae91e3 0x23d626c80bf047a) (w 0x1cfa47bc2c10d81 0x1c9c28188f5111a 0x61c178878f070e 0x140e46588810896)))) (q (q (q (w 0x3b2440c51b11ad 0xe62465c39911c6 0x5ac46b48f591c6 0xec428148f982ce) (w 0x9a426282608a07 0x9a605c86a884c3 0x99a262c8cd04a9 0x136444748fb847a)) (q (w 0x146628c862c911f 0x3ca1d8c3b10f01 0x11940e048fd8136 0x160413348ff82f6) (w 0x140c1d8451d8a3a 0x94c26584f08763 0x140e28985770c4a 0x144e1d587f90851))) (q (q (w 0x1aba2bbc8db01e1 0x16447f45818172 0x240615c86c08c4b 0x240e2f085f1087d) (w 0xefc183836109ed 0xec4225804105b2 0x24141e283b0920b 0x2416318855c8763)) (q (w 0x21e2479c4d911e5 0x20ce1c383e51066 0x241e14a80a11161 0x242614a813910c5) (w 0x13ba485c47709d9 0x108a486c47d0526 0x21d41d7490f8ff2 0x1ac243ac4d904d6))))))) (q (q (q (q (q (q (w 0x201412949118186 0x223e13b888e9227 0x1e0c38d82b30e66 0xc1c18583c10fea) (w 0x13e427b83f706c2 0xb64178818710fe 0x112e1d8844b0082 0x241a43fc5610385)) (q (w 0x18c42f4490787de 0x245e2678438922b 0x15fc2f6891984aa 0x18bc31485910c3a) (w 0x1f9444c84f08aff 0x246e14a80a107de 0xd2625d83490971 0x247623380590385))) (q (q (w 0x35a48fc2b304d9 0x110a490c013001e 0x1f92491c3af099a 0x1f02492c09907de) (w 0x249e16482cf045a 0x9e413d891f0e1d 0x24ae1f783989253 0x1c3a496c8e301d5)) (q (w 0x7d4164492f8566 0x7d411d4931859a 0x8ee16682c9041a 0xe6a499c86b063d) (w 0x24b609a8099125a 0x782429c8530bd9 0xb3416481f50536 0x9ec1dd8718926b)))) (q (q (q (w 0x1efc3fb8398926f 0x16402986469273 0x18c42db83989277 0x24f644b85c307de) (w 0xf449fc2b304dd 0xe1c49e87be9283 0x78249ec6870e2e 0x13ea4a1c29b053a)) (q (w 0x124c392494587ee 0x18a427984f908ee 0x16ec49e861d097e 0x225c1f78399128a) (w 0x1c9c38e8717070e 0x1a1c0d681a90516 0x2b40b887231286 0x251e20684fa8b77))) (q (q (w 0x250415985bb04dd 0x14f407545bb84f6 0xb340ad829e9283 0x7640ee8209041e) (w 0x23d407545bb8b76 0xfbc1c3889711eb 0x2e402987270e2e 0x58434386a70c7e)) (q (w 0xb24099815b02aa 0x16ee13d85bb0566 0x24da459c8b309e1 0xb3a2ddc9290b76) (w 0x16ec387492982b6 0x3aa2ddc27904f6 0x9c249bc31d11b6 0xc6a020c03f0082))))) (q (q (q (q (w 0x1334223494991a2 0x1f2e3e5831a9297 0xeba4a6c1870889 0x135417b87e50fee) (w 0x17ec223494f870e 0x172e2e584cf0bc2 0x17dc18d81b5088d 0x21ec2f586270b3e)) (q (w 0x19cc331843105c2 0x19b422f82f709aa 0xf0c1dd87f50cde 0xfbc41a41b58836) (w 0x250a2fdc0a1052a 0x20d616682cf055e 0x8a40f0894310f9 0x21d243ec835045e))) (q (q (w 0x172e26a83af0b96 0xe7443ac89909e5 0x17b630e85ec92a3 0x10da4a9c5e10be1) (w 0x8bc1554955905e 0x17e24abc2c9059e 0x24142fa45f98c1a 0x6d62dd81b48beb)) (q (w 0x19d2482c47709dd 0x6d62dd81b50786 0x61c24482f108a5 0xddc0df84af0632) (w 0xc4421f431980ae 0x11dc48185be92b3 0x16f42bd85fa9207 0x256e30685ee8bf7)))) (q (q (q (w 0xaaa4aec2090599 0x257e16482cf045a 0xb24105828703c1 0x56c41a8113045a) (w 0x196431983d50116 0x17ec18c83950736 0x157c2cf86070b7a 0x17ac2f786270c1a)) (q (w 0x19e432f8477087e 0x44e170846502f6 0xaa4157822f03c1 0x1142143c2c9059e) (w 0xc6c18cc18705e2 0x18342b185a3037e 0x196431985fb00ae 0x19ec143815b02c2))) (q (q (w 0x119417083870226 0x5ec1dd87f50cde 0x106c33e86730cda 0x9d433286790cbe) (w 0x15f412b41138cc6 0x16fc43d85e1099e 0x28430683950bde 0x5ec17085fb07de)) (q (w 0xb0c0d2826c8ac7 0x19640ad88351286 0x1fd433783870ac6 0x19f4339866d0776) (w 0x199433c865f0836 0x44c145866304ea 0x44e2dd81b50786 0x6d63bc83870f0d)))))) (q (q (q (q (q (w 0x10ec161c9150b85 0x10c417b82e1075e 0x17ae10588248b47 0x12d201dc03b08a1) (w 0xc7a2f7c4ed0fce 0x143c002460d86ee 0x1f9e02b831e8a1f 0x209614582a10591)) (q (w 0x2456157895d04d9 0x258639e80c30d7d 0x9b424c84930351 0xafc15d496389f2) (w 0xe540848124857f 0x18742db854b0736 0xeb42e185c70c62 0x9b2084c38705c2))) (q (q (w 0x10c4222454b8422 0x171e10482728b87 0x135417b8431088d 0x18cc110867a8c3b) (w 0x195c11087b692cb 0x1924110877e92cf 0x254e4a9853a92d3 0x25ae0aa82ab0599)) (q (w 0x24aa481c9030735 0x77414f496d8142 0x171c16641dd83b2 0xe1c49c429f855e) (w 0x16fc28c84f48b8f 0x158e14a85628a33 0xb322a6c5910a99 0x16ec33145bf8566)))) (q (q (q (w 0x158c33945bb8786 0x19641e0866b0cfa 0x9ec336838702b6 0x85c2df83c30b76) (w 0x9ec13a86650226 0x19ba089c5bb0786 0x16ec13d81130776 0xa8427d41138786)) (q (w 0x16522ddc4cb04ca 0x219e176832b10ce 0x1cfa49cc47708f6 0x1e924b7c6c10186) (w 0x13ea4b8c77105c2 0xb641844973856e 0x127e239849e8613 0x69a183c2d9060d))) (q (q (w 0x5c40d541a782e2 0x6a60b881a88357 0x612243c471090d 0x5bc2f5418582de) (w 0x120e23484828bd7 0x65a0ccc1690331 0xb44177419782d2 0xbb616882ec85df)) (q (w 0x123a181c2d30605 0xb44175448f88d6 0x1246235849085d7 0x60a219c46d0865) (w 0x9dc3e3418382ce 0x187622b861c8f8f 0x1eea3dcc4d50f71 0x54c4af47bb89aa))))) (q (q (q (q (w 0x1f5613b87d492bf 0x24e2484c3e91211 0x12fc2dd493988d2 0x168e26a85a28b77) (w 0x12286c50d0009 0x142c00245058a0a 0x142e2958086800b 0x21a295c52d010d)) (q (w 0x15a40eb40878a5e 0x14be2b581d68a5b 0xcaa0ebc56f03ad 0x16ac19545698b52) (w 0x15be2d7832a8ad7 0xcaa2d4c5b10655 0x16d41ae432b8b66 0x16ae2f3843286bb))) (q (q (w 0x134a219c5e50865 0x186426945af8c2a 0x134e30b84d28b63 0xd72285c6310a15) (w 0x189c295435d8c62 0x16be31385ae8a57 0x14ea293c5e10a4d 0x16442a4453b8bc2)) (q (w 0x14a62c885288a93 0x14b2043c591010d 0x187c2b4452d8c3e 0x141631085048ad3) (w 0x15aa297c6210a5d 0x186c2a9456b8c42 0x156630d85588aa7 0x16622c8c61b0b29)))) (q (q (q (w 0x180c00245958c36 0x75e30181d6800b 0x150a2b7c6030add 0x17542cb45438baa) (w 0x14362ea850c8b2f 0x15122ccc5d50b51 0x163c29245458b1e 0xcc619880168a4b)) (q (w 0x5a16cc2d9002d 0xcd400b432d865a 0x163e37c8016866b 0x5a2d4c753002d) (w 0x1d1c00b45b38e86 0x17563af80168b6b 0x5a2f0c75b002d 0x1cac00b45e58e96))) (q (q (w 0x180e3ab80168bcf 0x5a30ac669002d 0x1c4c00b46178e9e 0x186e32280168c33) (w 0xce200bc68d002d 0x3419c4015802a 0x460088338801b 0x10ca19cc16d0b55)) (q (w 0x1b142c7443382da 0x16ae37085a88b1f 0x16d22d9c6d10b65 0x1bc42ea45b58daa) (w 0x178637685e08bab 0x179a2f2c6d90bc9 0x1b9430145e78d9a 0x185632f86148c07)))))))) (q (q (q (q (q (q (q (w 0x186230bc6dd0c2d 0x18ec30d46198d92 0x5e34180168c37 0x1c9a30fc2d11271) (w 0x115c2d14621927a 0x189e0bd89188b47 0x942318c17b087d 0x218231dc17b1046)) (q (w 0x94c0bc8241047e 0x1f0c31d464584b2 0x1f0c21c463b904e 0x17b448b82508cd3) (w 0x13bc31786290a36 0x1a0e0bd846308ee 0x612346c1a108a1 0x9ba37cc1cd03e6))) (q (q (w 0x2072389c9630196 0x10ec23481e90682 0xbdc38f472b8872 0xbe428347438e2a) (w 0x1d1e1d683ab071e 0x3ee12080fb0a15 0xde40e285610969 0x10e23a5c22100a6)) (q (w 0x131c2bd874f92b6 0x118c34182510ea7 0xb323abc47702f6 0x8b415d475b856e) (w 0xaee16782c9044e 0x1a0e34184cb0ead 0x13b23abc59305d5 0x1f0c3eb8439098e)))) (q (q (q (w 0xe2c1c4885e8ebf 0x217e04c839e9047 0xe7a48cc373063d 0x24f6079893991c6) (w 0xc7a4bac3e50132 0xfdc1dc48af915e 0x2034423825292ef 0x132c4584847904e)) (q (w 0x64443045158a2a 0x89c0f048b18316 0x2c4283422d845a 0xdbc1b8832a92f3) (w 0x25604a80f292f7 0x13da4bec18f0b85 0x18424bfc48907ee 0x91413249818a7a))) (q (q (w 0x2616068880a9307 0x3b2444c2b31111 0x9924c3c08f015e 0x1f3c1cc84d10986) (w 0x3b429a8533101a 0x63c2234989816e 0x26364c084ae9317 0xb2a4c7c18d04cd)) (q (w 0x10e436f49918572 0x25e24c9c16702da 0x16407849798176 0x5640a68636932b) (w 0x266605b8264932f 0x1d744cdc477086d 0x267616882d70ea2 0x1eca4cfc3e30855))))) (q (q (q (q (w 0x2686234846f09de 0x268e23b83e30ebd 0x9f415381d70b19 0x163623784ec854f) (w 0xa3e14784dd09e1 0x269616a82d10729 0x120a4c8c14d1321 0x269e23485690bfe)) (q (w 0x88e111852d0ae5 0x10e2241c1e90905 0x7fc131457388da 0x1636234858c84c7) (w 0x26a60b481670381 0x26ae23f82e710e1 0x170a4d6c035088d 0x208a4d7c20103fa))) (q (q (w 0x26941cc839f05ce 0x26ce1ad84429363 0x1b024d6c0331359 0x124c25d49b5882a) (w 0x26e62188436936f 0x10da4ddc2b3058d 0x10543544345868a 0x26fe02c831c937b)) (q (w 0x13ba2b9c4690ae5 0xdac18e49c1917a 0x27161ba831e9387 0xe62011c0230381) (w 0x16aa042c08f010a 0x271e00680150022 0x3cc4e4c8ed0389 0x1b044da87fe9397)))) (q (q (q (w 0x1cf411c8640939b 0x11a42368436939f 0x274e05b826693a3 0x5400680110bc9) (w 0x216c21549d58f16 0x275e1c4839490b7 0x15da4ecc53d01e1 0x25f24edc31f016e)) (q (w 0x1f0427d49dd89ae 0x14e446c831e93bf 0x10e426384f293c3 0x7a40f281e713c7) (w 0x13e20f2c7d70f86 0x10da4f2c22f0f82 0xd6422349e790a6 0x135c218845912fa))) (q (q (w 0x14ec0784359831e 0x254e4a980f292fb 0x17f24f4c49309ed 0x1f4413049eb8b12) (w 0x14242ae49ed81e2 0x27be26b85c28a13 0x5b44d488d50875 0x176c21248d582ce)) (q (w 0x26a620a86b08bb7 0x3a24f8c4150d55 0x2302074c5870a76 0x23b407848c188ce) (w 0x109a4f9c1c311db 0x8a40f049f587c6 0x11cc27b49f7845e 0x27ee0ac82ce93f3)))))) (q (q (q (q (q (w 0x27f607985370851 0x10924ffc3e30e7d 0x11dc4384a018bb2 0x1f0c21b4a0387c6) (w 0x281e11c82ce940b 0x1782504c4d71315 0x282e3d880150022 0x69a506c4db09d9)) (q (w 0x69e228844d0422 0xe62507c28b09e9 0x127a508c427101e 0x12242e14a138426) (w 0x170c0d784ac942b 0x13e20d7c60b0872 0x2dc3594a178932 0x286e1f185169433))) (q (q (w 0x26ca4e2c0551389 0x11fc21b49b385ea 0x6541334a1d85be 0x15b42868979143f) (w 0xd3c2214a218ae2 0x1804247434f86a6 0x123e26b8a2086a7 0x112e226844b089d)) (q (w 0x2542184c3610611 0x13ca1b0c4c7099a 0x20e4315839d0992 0x254621b85f112b6) (w 0x13242f888390739 0xe761b084f3086e 0x24d6159829f1269 0x13ca510c49313c9)))) (q (q (q (w 0xe401d4a2388fe 0x5cc28d82568077 0x109c3fc83ac944b 0xa542648862944f) (w 0x109c2ec880d12da 0x13fc4d1486387c6 0x1496292806e9347 0x110a514c3ff144d)) (q (w 0x10aa515c48b05ea 0x289a462c4b3118a 0x164c1764a2d8992 0x1f6427a42ed8a02) (w 0x17644a284228fb3 0xe1c1f4896d101a 0x1bf41df86ff0de6 0xf1437d83730566))) (q (q (w 0xf0c380870d09fe 0xe541708702945f 0xf8c21185d9101a 0x8244a14a31870e) (w 0x20d416480c9100e 0x28c41ff82b30d4a 0x55c1df86ff0dfa 0x1c3427f8a2f0d0a)) (q (w 0x1c04362870906e6 0x28be1e286fb0786 0x1c4e36282b30e25 0x1c2a4a5c94b0f71) (w 0x1a92389ca2f0e26 0x1bfc517c3ff0ffe 0xefc1fb83c30e02 0x1f040fd84bc9467))))) (q (q (q (q (w 0x18f43858239059a 0x1c241b4837506e6 0x30c2e34a358d8a 0x1a1435280a1146f) (w 0x1364117829d103e 0x1ee43fb88789473 0x288414d87050d0a 0x28e43e082cd13ee)) (q (w 0x28d451884ff0e16 0xe1c362870907c6 0xefc37f86fd0e1a 0x1bec1e187010de6) (w 0x28cc38986f5078a 0xf9405085c6946b 0xefc37f86fd0186 0x1c4c37a83c30e02))) (q (q (w 0x1a940ab86851466 0xefc37f4a3982a2 0x28e43794a3b89b2 0x1c4c37a8a3b146a) (w 0x1bfc51886fc946b 0xae41644a31877e 0x18f409f86a4947b 0x1c2416489270572)) (q (w 0x281a51fc1330d8a 0xdcc31e870b02ba 0x13fc3854a4186ea 0xb3c51882ad13ee) (w 0x1b143848a410592 0xf1437d83c30e02 0x28ec51c8a351466 0x1c3438986f50de6)))) (q (q (q (w 0x11341d8844e8e27 0x1ee43fb88948763 0x152e109854a9463 0x127a519c4d50f7d) (w 0xf41374a3586ca 0x1c2c4b1c963123e 0xacc362870d09fe 0x217e170885e9473)) (q (w 0x28ee37a82770de5 0x28e638986611472 0x1bf20d2c1a5123d 0xf40d44a4187c6) (w 0x247c137854b1487 0x291e1598a45911a 0x17644a18a3f13e9 0xe64446880d0a96))) (q (q (w 0x9dc04f83870dea 0x1bf41de86f30dfe 0x1c4c33086c50e12 0x9ba51fca411472) (w 0x290615984fb076a 0x1bcc1e382770dea 0x106c51f87130cc2 0x1bcc43186fc947f)) (q (w 0x198451f86850286 0x224251cca390e26 0x1c3251fc29b045a 0x200c2214a399472) (w 0x8b41674a498756 0x10c44cd4a4b82b2 0x293640184469337 0x250a51fca3f12bd))))))) (q (q (q (q (q (q (w 0xae416484fd041a 0x28ea527c891029a 0x28ee38986610566 0x28e651c83f709f6) (w 0x20da528c2e11061 0x13ea457c8af01ca 0x1543064a538566 0x1f24420892294ab)) (q (w 0xc6c07083ae9247 0x28ec362896281c3 0x198437982770dea 0xfdc3df49638e26) (w 0x256c21b84fb0982 0xe6c2db85bd0f92 0x2b4170847708c2 0x28ec04f826f0e06))) (q (q (w 0x1bfc1c383c10df6 0x9dc37a86fd0776 0x19843798a390e02 0x13064b1870b0e26) (w 0x16f43e488d901c1 0x3861c3839b0b6e 0xe72260c4c10e19 0x1c4e1f7892b1132)) (q (w 0x10e24b1c2e1073d 0x289a51cc43108aa 0x28ee1ec83f9071a 0xf361e583cd0731) (w 0x25d252bc0bf075d 0x24e407649758286 0x26961f189a49273 0x73252cc09701d9)))) (q (q (q (w 0xf941cf4a5b830e 0x1ffc3554a5d8132 0xb541698a5694bf 0x20a41294a6189b2) (w 0x289a532c87914c7 0x30c533c3ff0272 0xae405b86aa94d3 0x13f22ddc4fb0b76)) (q (w 0x2841294a6b8816 0xb5c169898a94db 0x29be20684fc9317 0x17ca538c5530305) (w 0x9dc1324a738a36 0x29de11e80b714eb 0x262e26b845f1315 0x1d4253cc4ff1115))) (q (q (w 0x21cc2694a7b88ae 0x10be0ad842e89a7 0x1d7444187f71349 0xe6a53ec2d30e8a) (w 0x29fe16882d5013e 0x16f4230895b1339 0x1d4424989a50eb2 0xe52540c44b0eba)) (q (w 0x20e44418315083a 0x17a42f887c90b4a 0xb54169887b08ca 0x267220ec2d705a2) (w 0x1d44230831511a2 0x13ea4cec2d105a6 0x1ffa509c4f71426 0x8dc25d4a8387ee))))) (q (q (q (q (w 0xdcc24486430eb2 0xc54221836906ea 0x2a1616b82d105a6 0x16ba543c13d084d) (w 0x83c1664a89847a 0x29fc3884a8b8396 0x295c2e2880d151b 0x1d243a2866709b2)) (q (w 0xb5416983bb0786 0x2a1c4f84a8f8e52 0x1f3c2ec85bb07ee 0xe7c45c88b5101a) (w 0xb4416a8277013e 0x2a3c3a683e30e52 0x16ec1df86668b77 0x1d4423b84ff0e22))) (q (q (w 0x1d14547874d0eba 0xfdc1ff8a5e8b77 0x1ca42dd874914fa 0x29822ddca8f0e9a) (w 0x1d1433389a50fee 0x2a3c3a68729078a 0x297e3ae83bd0e92 0x1ca4388841d0ea1)) (q (w 0x297c3a08a8f0e9a 0x10763a283bf0e92 0x23643aa8a7b1509 0x16dc2de8a811082) (w 0x107437b875d134a 0x13643a28a5f0e82 0x2a3c3a683bf0e92 0xe841e3441d8e52)))) (q (q (q (w 0x10745478a5f14f7 0x29fc47180ee94fb 0x27a43aa4a85813e 0x2dc42089f11316) (w 0x1c4453f8a850b6e 0x1d242dd87590e8a 0x297c3a0805914fa 0x1ca420e866704f2)) (q (w 0x27c609982ce9317 0x1f1c04f828b01e6 0x146c29e872904ee 0xdd432182370b82) (w 0x2a342de88d9062e 0xb4420e86670e8a 0x1d3452f874105a6 0x1bdc2dd8759151e))) (q (q (w 0x74218bc7111316 0x8dc38888ab02e6 0xc5c02180550c86 0x1d1454685c10a36) (w 0x1074333898b0dee 0x16ec3ac8a5f0e82 0xdec25d43178e52 0x16ee0c381ca883b)) (q (w 0x732321c3ff084d 0xf143a047298342 0x61c40386aa9317 0x1d72355c3ff015a) (w 0x201e2db8745134a 0x111a123c2470b5d 0x21041d483af0d56 0xb5416988070f92)))))) (q (q (q (q (q (w 0x16be26a831705ae 0x16be2d784571315 0x1d141e28a810e81 0x16be3a885af0eaa) (w 0x16be2d783bf0e91 0x16be2d783c30e99 0x13da355c1a104e1 0x15640cc44098812)) (q (w 0x1f7604f87dc900f 0x20524c5c7e104cd 0x4e44424815844a 0xc6a442c3e510f2) (w 0x269630e82f70362 0x143a515c45b1455 0x16e252fc0930146 0x5430a45b987c6))) (q (q (w 0x29f633c800d0022 0x282e3d8800d1415 0x60a53fc13514b1 0x14342a980c5131e) (w 0x127a540c5710ada 0x1efa10ac21506ce 0x1f8c061858710e6 0xe1c2d1436789b2)) (q (w 0x187440183aa8b47 0x11dc21c4a8585ee 0x2a36170843a950f 0x2260cf808901ad) (w 0x99a0cfc05301e5 0x5441644a8f817e 0x2a4e10b82c69523 0x2a5624483f709f9)))) (q (q (q (w 0x1f9250dc4ff1435 0x11dc4c94a9787c6 0x50407949938dbe 0x18e602986389533) (w 0xc1a54dc2b31091 0x12aa1b1c44f06c6 0x190a54ec60b0912 0x125c20e4643827a)) (q (w 0x5a413b8a8e883b 0x1b3a547c6c702d6 0x13fc1e286df0a2e 0x59c1e186db07c6) (w 0x124c22545178da6 0x210430e86e3153f 0x1b7c36788950b6e 0xf8c1c38169078a))) (q (q (w 0x145e28b86eb0da6 0x145e28b83c30db5 0x59c4558805151d 0x145c32e86d30d8e) (w 0x1b6c1e086ce900b 0xe641cd83e305c2 0x9ec47c857d1072 0x23e636f86c7013e)) (q (w 0x256c12b84e30879 0x16dc2de851b0c26 0x59c0b5839b0b82 0x1b8a547c6c702da) (w 0x68405683f71466 0xacc48f826f09f6 0x197447c86c30f92 0x1b2c36983870a2e))))) (q (q (q (q (w 0xf8c1cc85b7100a 0xb8436783c10db6 0x27c1c386df151e 0x1b4c28b865d0d8e) (w 0x201614582568a2f 0x23e610b828b058d 0x197228bc5170ddd 0x3d40ac81bf0c72)) (q (w 0x250c16382c9042e 0x159c41c896d0d02 0x118c4c985f30be2 0x1b4c36f81a10d86) (w 0x5940b4826f04da 0x130c36381670dce 0x136436582b3034a 0x1bbc28b84d50dc6))) (q (q (w 0x5a6249888c82cb 0x136436581650dd6 0x59628b84d50dc6 0x12f40998369106d) (w 0xa2c23a84e7059e 0x146c4ad8257087a 0x27c4b185c10b7a 0x197436783e305c2)) (q (w 0xef437786df0db6 0x8d436983bb077e 0x1b1c0b6816702d6 0x23520b5c1650dae) (w 0xb84232827b00b2 0xef436f865d0d9e 0x1b0c0b286d7077e 0x5ae36986c702d6)))) (q (q (q (w 0x1b3a0b6c3e30a29 0xeec1de86db1436 0x1b5c0b386df0dde 0x1b4c0b586eb02ca) (w 0x59e2d7866682cb 0xce20b5c2d70865 0x29840b341bf85ae 0x24604880fa85af)) (q (w 0x1f7207dc4d914ad 0x894545433984ee 0x145e26a89228867 0x262a2d7c15b1269) (w 0x24055463989b2 0x11644ee40a98152 0x19761f589aa8157 0x199e1eb83e10655))) (q (q (w 0x1a06218817b0875 0x1b0e49d885d0cd5 0xbdc221897f0751 0x2182363c5f70b8a) (w 0x7fc13e8083135a 0x99c0de825504a2 0x16242b3851b10da 0x5940c784d7047a)) (q (w 0x6f40f3825083ff 0x8f42b3851b03fe 0x14240de41ff831e 0x135c22c89af040e) (w 0x1432103c0ab031e 0x99c01289ad0106 0x1f0c3e782550876 0x8f42af855d104e))))))))) (q (q (q (q (q (q (q (q (w 0x135c218825b062e 0x5940c7845902f6 0x7fc00e8254804b 0x96c18b823d0a36) (w 0x136c1c585b08107 0x1294241850d05d6 0x1cac00f830f0682 0x20c2f9843b0872)) (q (w 0x940e081bd0062 0x15c429685970bfe 0x111c1ac825b062e 0x10c426b818f08b2) (w 0x11ac0bd823d040e 0x16c2012c1650156 0x16c20ffc4df0722 0x164426e82eb1046))) (q (q (w 0x5941a085ad134e 0x14041c48756840f 0x81c26f81ff0b62 0xd0425281e9004a) (w 0x17cc21d8439061e 0xd6412d83170106 0xc40de80ab08d6 0x63c22c84470382)) (q (w 0x7a60b2843109ae 0xe520ffc18104a9 0x81e1c382e11266 0x962176c16505d9) (w 0x269421d43599052 0x16f442088d912b6 0x10c41c388950b6e 0x1f3c3e486388723)))) (q (q (q (w 0xe3c05983ae8907 0x954539843a894b 0x3b43ef87be89bf 0x165e05f894e8a13) (w 0x134427888991255 0x11dc3ec45ff8996 0xbdc221463986e6 0x2fc07746cb8862)) (q (w 0x1b4e3d089c68d9f 0x11dc445875f0bb1 0x15ac2e984068daf 0x135417b83ae880f) (w 0x1b6e23c84368ba7 0x99a36fc4cd05be 0x1b8e26c861d13d6 0x916060824504cd))) (q (q (w 0x59428085310149 0x1b9e4348904814b 0x1bae31b81450cfd 0x1bac09c813f0c69) (w 0xde41ba876e8dd7 0xe7c17188228ddf 0x594275847b0732 0x1d5e15c89468e57)) (q (w 0x189a3eec1a1123d 0x166c18148298f86 0x1f1611f87c48b37 0x22c2322c1650c89) (w 0x594280485d82ca 0x160b280048a03 0x208a282c1650a09 0x594287482382ca))))) (q (q (q (q (w 0x141e0b285068a1f 0x15c2286c1650a19 0x5942b6457182ca 0x14b60b2852c8adb) (w 0x75a297c1650a5d 0x5943a341d782ca 0x21860b289b08e8f 0x88a40ec1651039)) (q (w 0x594153422382ca 0x21a60b28978854f 0x297a247c165091d 0x59454048b182ca) (w 0x23561df866c82cb 0x156c0cb49238ee6 0x14342b849358a1a 0x1e140bd86fe9277))) (q (q (w 0x147e280851e92f3 0x28424bfc3730965 0x29424c5c3f907ae 0x2fc28449938862) (w 0x4430b49a789b2 0x26ae3cb8015001a 0xc524d7c50f0655 0x250c49449b185e6)) (q (w 0x19943f1865a9253 0x271e15082b30572 0x72a4eec17b04a9 0x19fa014c1cf0052) (w 0x1a42528c13b0282 0x241a52bc09f012e 0x10da48dc91b0996 0x173c1f849499292)))) (q (q (q (w 0xfe42d64a5f8ad2 0xb744d74a6187fa 0x2a2e0bd8a1a9503 0x136413b80bf04c9) (w 0xacc39d4a8f847a 0x17042c48a8f1543 0xb843d04aa38542 0x29f404f8aa30736)) (q (w 0xcbc1e083c30eda 0x2a961c383370666 0x1e2a553c4730761 0x2a9c3cb83bb154a) (w 0x1c22552c7230efa 0x712553c7b1046a 0x16541814aa982f6 0xae420c4aab8b5a))) (q (q (w 0xf0c19b833313f2 0x11dc4a849f9877e 0x9524a8c29507de 0x8f413a818f10ae) (w 0x2ab60c7886c90af 0x9860c780b704c1 0x189c32982330e11 0x1f5441387c30276)) (q (w 0x29dc3be8583013e 0x2dc150872304ee 0xae435e82b30e76 0xccc19b89f914fa) (w 0x2a82329c477065e 0x215c5504aaf89ae 0x1c8c3be817b013e 0x194c3d882350e12)))))) (q (q (q (q (q (w 0xcdc4fc8a7d042e 0x1ea4557832f0666 0x2a9a197c7b5154a 0x1ea4197845508b2) (w 0x3c2197c7a1154a 0x27c07743338276 0x194e29e80ee866f 0x13e2384c47d1039)) (q (w 0x9ba197c32f08e6 0x29fa42bc26d1486 0xbdc18a4a438a76 0x71442a82509543) (w 0x120a552c17b047a 0x143c2cd4483817e 0x2a9e06083ac8b37 0x16b2557c1130981))) (q (q (w 0x141c05283dd07da 0xf762398408814b 0xfb611f824110b9 0x252a204c2e10d01) (w 0x147c02d494b85ee 0x147e1f187b480b7 0x7124a3c2c1128d 0x21044a54ab180b2)) (q (w 0x123440e494b8f92 0xe4622f83909567 0x2ad643b85f50b85 0x5ec51c88430049) (w 0x11dc3418293051a 0x11cc20684f6804b 0x11cc4fc84f8956f 0xa844cc86bc93f3)))) (q (q (q (w 0x1f3c16782c7029a 0x1a7428a88b90516 0x241c23b809f0a3e 0x1c8c11e87a10efa) (w 0x1ec41d887a909ae 0x11c4239832f0972 0x147e4fc86790f6a 0xe6c0ad8aa30599)) (q (w 0x246c04f82e10d3a 0x1e2c1c387230f42 0xf041dd876d0efa 0x19e43da851f0f2e) (w 0x1df228fc32f13f2 0x1e2c35e872306ce 0xf7455b83f70542 0x13fc3cb84f709f2))) (q (q (w 0x12e43d8851f0f6a 0xcbe2388473065e 0xcbc39d84731119 0xcbc13b8722865f) (w 0xcbc446873a865f 0xcbe23989f90cf2 0x18ac42085ed035d 0x6be21886230c52)) (q (w 0xc52070c2e101c1 0x22521b3c43711a2 0x9421eec4ed1132 0x5ec543447182f6) (w 0x2c407644738862 0x17b604689ae8a3f 0x211a33cc23f04a1 0x275a34ec09f05c2))))) (q (q (q (q (w 0x10ea35ec2e107b6 0x141a391c17d05d2 0x13b239dc56d031a 0x25ea3b6c4db0796) (w 0x109e213842907b2 0x1df605980bd0a1d 0x1e2e26e828d09dd 0x14be0cb852f0aad)) (q (w 0x12d23cbc0c50a0d 0x20c0e041ef83de 0x2022041c17b0862 0x28c28347a185c2) (w 0x11405e80ee8f53 0x143c18083ae8f63 0xd141ca47b58efa 0xb9c1ca434585ce))) (q (q (w 0x662404c6670656 0x6660e081c503fa 0x702423c0530389 0x12ac3d748d1806e) (w 0x5340ad86b493af 0x7c187886693f3 0xf341d780ef06ae 0xe641cd833f0f7e)) (q (w 0x202c353430f870e 0xa640eb858a90cf 0xb8c17989ae83af 0x162e403856c8533) (w 0xaa4157817103c1 0xabe197826f04e2 0x184a011c01d0045 0x662403c46f08da)))) (q (q (q (w 0x8642b641998aae 0x87c10d856c8433 0xfac1ed85ac950f 0x86610e82189547) (w 0x8640fe805b0381 0x8760b385070ada 0x6f233cc28d0cf1 0x8760b3885d043a)) (q (w 0xa6616e82f90531 0x70242ec03111a1 0x21741d78033005a 0x21760b8826c805b) (w 0x962468c0430385 0xeba148c1750522 0x12418d4ab78182 0x3044c14ab985f2))) (q (q (w 0x1f0619787c09307 0xaaa0f0c32f03c1 0xcbc44842ab865e 0x227e197889e9123) (w 0x20d24a1c32f1285 0xcbc4ab4835865e 0x17ae19785ea92af 0xa1a15fc32f057d)) (q (w 0xcbc4af4287865e 0x25ae197896a92bf 0xaea006c32f0019 0xcbc49342bb865e) (w 0x8b6197822c924f 0x52008c32f0021 0xcbc4f24015865e 0x277e19789de93cb))))))) (q (q (q (q (q (q (w 0x16ba4fbc32f13ed 0xcbc51045af865e 0x21f6197887c9443 0x293a51fc32f147d) (w 0xcbc5254a4f865e 0x205619788149497 0x184a197c32f1251 0x1a52121c4dd0486)) (q (w 0x18620afc15702be 0x247c2f34613801a 0x2aee10b82cc9253 0x2af640e82a3080d) (w 0x2afe00680150bcd 0x18d2560c14d0d3d 0x2532561c153029a 0xd4418a494d8912))) (q (q (w 0x1fdc2e9435186ae 0x1a540aa867e8fef 0x4430949f993f2 0x8ac3e04613802a) (w 0x6aa562c2c9059e 0x3244054ac780be 0x101e4d984069593 0x26ce3e088150599)) (q (w 0x2052409c1511025 0xaa616782c90552 0x1992565c4310871 0x222566c70f013e) (w 0x784144826d0252 0x132c128408984de 0x19c404f871a8253 0x2b4617c83ae959f)))) (q (q (q (w 0x4c2569c4310875 0x1c92098c4fd042a 0x198a56ac67b013e 0x2b5e44b86590142) (w 0x73a568c0c515a1 0x11dc21f4237846e 0x5c4490827095b3 0xa6c14e89b29243)) (q (w 0x203436349b3958a 0x2b7605c8a7e95b7 0x1aa24d9c15b1365 0x8ac0444adf82aa) (w 0x22615982c7044a 0x3400a8011002d 0x1c6c36489b295c3 0x2b961b4831e95c7))) (q (q (w 0x2e4056888904dd 0x2afe0088abe95cf 0x65a259c48d0965 0x9144c18ae98406) (w 0x2b7e56f873295d7 0xb3c576c22b0555 0xb8c5404a919522 0x23c04e850e9503)) (q (w 0xe6c170830e95df 0x2034218834495e3 0x28c49d43458f86 0x6140e5493b8126) (w 0x7ac0c14af38052 0x2bde112894295eb 0x55c154c2a9106a 0xfbc14a887495f3))))) (q (q (q (q (w 0x200c30e487592da 0xd8c22848038ba6 0x2b6e56d889486c7 0x2bee38f8a9f0e49) (w 0xeac38f82f10d19 0x2e44334afd9466 0x175c3e48afd015a 0xaa2433c72713ea)) (q (w 0x4e43534afd82b6 0x2bfe05680c9144e 0x198c35383ff10cd 0xaa40998157029a) (w 0x2b2435342a995c6 0x135457f486787fe 0x219c3ee893f0e3e 0x2b5c1e1871b07ca))) (q (q (w 0xe1c36482a90d0e 0xe6c1e088a28553 0x17141f1880d0e36 0xe1c26a8a330b8e) (w 0x21cc51948678e4e 0x2b261f285c69467 0xfdc38f80ad10cd 0xacc27d87dd04de)) (q (w 0x8da154c2a915c7 0xffc3df423780d2 0x293407d4aff8186 0x28a60618a28949b) (w 0x1fde1c387f71129 0x203429d8873061d 0x242a187c5830b0e 0x127422548bd917a)))) (q (q (q (w 0xd4400e80a49603 0x20e4441831b112a 0x17a42f887c90b4a 0x168c21d80c1018a) (w 0xe1c21882f71326 0x136453440a585c2 0xd9e23b836686a3 0x166a4c9caef0655)) (q (w 0x194c2e64a69806e 0xc040ca85ca8ca7 0xdbc17e85128b97 0xf8c4654b0387fa) (w 0x2c1e09e8a26960b 0x2c2624681930889 0x1c6a384c47b0e11 0x25fc3924b0b8786))) (q (q (w 0x6ac1d88a9f0912 0x7340e882170412 0x29450d8afa8413 0x68c30e871e814b) (w 0x8260e68209030e 0x10c03388a9040d 0x2940b982089153 0x16dc2de860b1082)) (q (w 0xc5c3878387112a 0x198c1f188a90552 0x1c7438a86631616 0x25ac0fb82ce814b) (w 0x1c0c2420982aa 0x174a454c1f306c6 0x1c5438f87430f96 0x200c0b98a5a8e87)))))) (q (q (q (q (q (w 0x73a3e5c3870b46 0x1832454c1cd1152 0x18fc30480550b42 0x168610b8233095a) (w 0xcbc0b988971205 0x122423b85a103a2 0x2a7c580844b0e4a 0x2fc36487cb0e3e)) (q (w 0x228c154870f014a 0x1c6c1c387150e3a 0xfcc1fa80148b43 0x1a9c49686868c13) (w 0xd8c0e38757065e 0x10c3a18b010076 0x2fc36483a10b42 0x228c154870f014a))) (q (q (w 0x71e393871b070e 0x71c2d0c41b078d 0x1c9c1d080a501b2 0x71e4aa8394814b) (w 0x205a37cc6f9039d 0x2923e5c0a50616 0x1ffc35340a58782 0x1efc32183f71207)) (q (w 0x16dc40687c90bb2 0x25fe1ff8b0692ab 0x22440a68af70591 0x25541cc8ad70572) (w 0x198c4bf86a70d92 0x29438d83e3070e 0x1c9c3e58663017e 0x296154870f09b2)))) (q (q (q (w 0x5cc0c380430399 0x228c2d188030e86 0x1c7c38a83870e3a 0x168e01789348553) (w 0x2b6a3a1c9e101e1 0x28123e5c431070e 0x10c43e586c709ca 0x71a272c2e1070e)) (q (w 0x15449641c785c2 0x1c7c26a84e48d8f 0xf0438a871d153e 0x2bf444b8ae289cb) (w 0x225c38948038d92 0x1b2414589430d0e 0x1a1c363863e8e27 0x1c4c562815b02c2))) (q (q (w 0xaa43ab8b010d4e 0x198c401870f017e 0x139439284770786 0xf0438e88a30e2a) (w 0x250a154c6c9070e 0x22340448ad70a96 0x1b241d08a9b15c6 0xa7424c889e8113)) (q (w 0xffc48144e59286 0x3fc19546c787ee 0x2bbc28680750ae2 0x49409381e3069e) (w 0x1f04212863f0b96 0x175c09e81590542 0xb1c2a683450bf2 0x17243e486a7158a))))) (q (q (q (q (w 0x224427285cd0b8a 0x18843df808f013a 0x1c3c05f86c710ce 0x1f2c40b86630112) (w 0x1c7c38e84d50862 0x13fc3928235153e 0xe1c154871b07c6 0x29439386c90e22)) (q (w 0x22617c89ae80eb 0x29a2052c1a106c5 0xebc3df826706ae 0x167c46440ff870e) (w 0x78e46680ec824b 0x99a154c3871461 0xf6c40e4345830e 0x80c153471387d6))) (q (q (w 0xdcc48787b88f97 0x51c1bc842a9007 0x41615e8104902f 0xaf61cc880f0845) (w 0x203e1f7805511e9 0x1cda433c37f0979 0x22a2464c4d509b2 0xee0d080a50076)) (q (w 0x99c454c31901f5 0xa4c3e549038f92 0x255657b8890925b 0x2b1244fc213113d) (w 0xd844a849e19286 0x28c61f7865886c3 0x296e0ab8943059d 0x29824f0c15713c1)))) (q (q (q (w 0xa5428c45598ab2 0xb32534c8790a33 0x27864f082b7044a 0x294c446819b1469) (w 0x28d427d4adb923e 0x8ac11287c109f2 0x227e0ec889e946b 0x2b8e0b781710395)) (q (w 0x73a57bc0290309 0x2bf60d0868d0642 0x1d9a56dc7dd15b5 0x19ca583c673078a) (w 0x2c363c88b0b8786 0x2c3e39983c10e59 0x13ea4f0c15713c1 0x24061fb83ff1202))) (q (q (w 0x26be18082fd135d 0x23ca588c8810b81 0x199a589c1950602 0xa2c08a46679162) (w 0x28de1ff8a36822b 0x75e13e81eb03ad 0x12aa0f5c06903a1 0x105c55f427d8c0a)) (q (w 0x2bb416444178822 0x7a2302c14d1122 0xecc1d64abf9082 0x2bb60628b128767) (w 0x2c4e0c682f911e5 0x1f9a306c0570c19 0x159c55f4b1586ea 0x5ec21c85f30bd2)))))))) (q (q (q (q (q (q (q (w 0xaea55fc23d0862 0x20bc3184b178516 0x22860a388a09633 0x1a5a0cfc147033d) (w 0x1b8432786b7147e 0x2c7613d84c09637 0x3ba329c6530f7d 0xb4454049c99392)) (q (w 0x146c4ad86269503 0x215a313c5c10b7a 0x191240dc26d1036 0x189c1cc42918522) (w 0x2c7e46680ee8c8b 0x2c8633083c50df5 0xffc40683791401 0x20fc40a81ce9403))) (q (q (w 0x1b44035883e9647 0x1764211406b8cbe 0x17e439181e8964b 0x160c2c287c311d6) (w 0x2c9e11e817b0862 0x67a594c20d093d 0xa22595c5c10a7a 0x442d9428987a6)) (q (w 0x2b7a1e9c015001a 0x1f1a56fc0bf0172 0x154457ac8ab15ea 0x2cb654487208aa3) (w 0x2bca42ec2b110b9 0x233412c4af38336 0x2cc65938aac965f 0x161a565c4591595)))) (q (q (q (w 0x118c3134a339466 0x157c2e2802c9667 0x2cd602280f0805b 0x40248ec1871239) (w 0x122c55943cf879e 0x2cde0ba82509567 0x2c4a59cc0490385 0x11643404b13818a)) (q (w 0x1b7e23086de8d03 0x260a122c4d90489 0xb54411498389b2 0x1b2e26a86ca9047) (w 0x1022176c2d105d9 0x9e4130440988ca 0x2ab626b8aac84c3 0x166a02dc16700b5))) (q (q (w 0x1154239459b85a6 0x2cee0ad887c88e7 0x2c22568c4d915a1 0x5bc1044b0989ae) (w 0x1836233860c8413 0x252a2ffc3ef0bfd 0x9d4012494b89aa 0x2aae1698aaa804b)) (q (w 0x2a4214cc2d30531 0x11a43844a9182a2 0x26be16989ae8e13 0x172a51ac2351469) (w 0x9d459345cb818a 0x2ace2358ab2964f 0x2542524c4d51491 0xe344c549518142))))) (q (q (q (q (w 0x2ad622c8ab49317 0x2baa573c25b15cd 0x116455f4aeb8006 0xece26c83b2957f) (w 0x7a24d2c4571349 0x13fc31c41e982f6 0x1b5e23086d68c73 0x1ed20d7c45d035d)) (q (w 0x13640b247b589aa 0x3fe16b80fe82cb 0x2ab216bc4570d95 0xb841c846cb84ea) (w 0x2ab622c8b268723 0x25fa575c4d915d5 0x9d40f4497f8172 0x1b5e27f86d683d3))) (q (q (w 0x3fa395c4690e55 0x16436740ff89b2 0x2c9e170839a8d9f 0x2cf6233845f0f55) (w 0x7a259fc2a10d95 0x111a5a0c84111d6 0x14742994b4393d6 0x2d1e0bc8254968b)) (q (w 0x136452684cf11e5 0x234c3354a4d817e 0x1a3c050871491a7 0x1c7405086969693) (w 0x2d3615f826c9697 0x78c12a4b4f8342 0x20a2059c2410166 0x14dc0764241904e)))) (q (q (q (w 0x2d460ac88349053 0x1a325a9c3570b35 0x61201fc0a5007e 0xa60e5802903f2) (w 0x782052c20b03c1 0x1b7c2d6420b83ee 0x2d561d68747071a 0x94a42ec85d1241)) (q (w 0xb7c044423f847e 0x166a044c31f063a 0x14140cc459b8062 0x24862c982ee8333) (w 0x59259ac0bd1669 0x1d9a0b2c17b02ea 0x2306460876f08c6 0x96c18b823d02c9))) (q (q (w 0xebc1fe859a82cb 0x2fc134459b875a 0x2d5e1c683ac84d3 0x59c2808531014d) (w 0x14c61c78aa6814f 0x263a553c0570385 0xa2c31d498f818a 0x2d6611e84708c77)) (q (w 0x94a5adc0210305 0x14cc41387c90fc2 0x161a5aec0ed0a6a 0x30c54782771486) (w 0x19441ba87689487 0x2d8605f88a096bf 0xde4110898d1141 0x2d8e13a84c0931b)))))) (q (q (q (q (q (w 0x2d9606180bf0cb5 0x159c28d802313b9 0x5ec55f8acb0be6 0x8e0c7823d08b2) (w 0x25c53f88cd13b9 0x61c0568a8494ff 0x1f8255fc26d04de 0x2e42998a7f0f92)) (q (w 0x78c4ee4a7f95ba 0x23fa0f1c0970286 0x3ca2fac61d0bea 0x15dc18e4acb965e) (w 0x99c2668b428aef 0xd142284add91e6 0x2cbe54f86e4868b 0x293652684d115b9))) (q (q (w 0x2d725a1c18f0c39 0x2fc5264b5d8172 0x2d9e0c782f7149b 0x1b3a489c913151d) (w 0x85c46844c5898a 0x1dbc22e876891a3 0x13442e94b69967a 0x117c26c8b6696d7)) (q (w 0x159c0c7808296cf 0x2a561508a948107 0x2db634c81430ce9 0xb4e16982d50751) (w 0x2523bec04d0ef9 0xbf43f64095809a 0xd455542fd8916 0xb3201ac3a9075a)))) (q (q (q (w 0xbcc5aa47ed8266 0x1e5e060879696ab 0x2dbe23582d70f4d 0x11ae234846b13ad) (w 0x18742b5820506a5 0xd12102cb6f05ae 0x296216bc2f1074e 0x2342874345817e)) (q (w 0xbdc45f43538136 0xdec1bf800c874f 0x15ae19d832a86f7 0x210428b825f0891) (w 0x2e409a80f084bf 0x145e11088468893 0x198a423cb550755 0x22fe260827916c6))) (q (q (w 0x275e23082e11405 0x11aa501c943058d 0x1dea235c7af06e6 0xefc33b4a59813e) (w 0x29663c4872114b2 0xb8426f84d11061 0x1e525aac17b08ca 0x20e41cf83e30776)) (q (w 0x1ecc17089d10be2 0x2a7c3d784610ef6 0x29643cf83bd0ed6 0x26e252cc7a70f12) (w 0xb844b18b6f905e 0x27c23483e30f3e 0x1dec1de876b0f66 0x1dac22b879e88d3))))) (q (q (q (q (w 0x2dbc5934b71877a 0x2dc42344b6f85c2 0x1e241dd87950e42 0x1e241df867714b2) (w 0x274617089d088d3 0x47608e812301d9 0x15ca091c2e112a1 0x21641cc4a598f86)) (q (w 0x2dce04f80ec96e3 0x280e0cd82351405 0x29a39dc1890e75 0x141c2d68aa307be) (w 0xd1c03740a782ce 0x11dc23184ac80df 0xedc0208306868f 0x113c2288271092a))) (q (q (w 0x1cec43482668083 0x9dc11e808d0136 0x94c3fe84f284e3 0xc1e14a80a107de) (w 0x14ec41c887315e1 0x298c4b643df870e 0x1034527444f8142 0x5e4171882a892b)) (q (w 0x2576107895c92db 0x1d82531c463087d 0x2d72578c64900aa 0x7f40e24b75812e) (w 0x2dde0bd805911fe 0x26e24a4c2e11291 0x1b0c37d4b7985c2 0x14c1994b7b91be)))) (q (q (q (w 0x2a8622d8aa08667 0x3b25bec1331589 0x29325bfc0f1003a 0x293626c81950602) (w 0x2061c182310101 0xe1c5bc82c30f71 0xb0e1498b368463 0xea59bc80b0d61)) (q (w 0x1a425c0c3c5077e 0xb241f48b839286 0x24fc159875f01ea 0x5ec23b84ab0c0e) (w 0x112c3bb84890a96 0x1c5c36a878109fe 0x119c1e1877506e6 0x3643f88b810dfa))) (q (q (w 0x21f25c0ca9f0efe 0x136c3844b8582ae 0x1c261f4828f09e2 0x2e043bc8a850eed) (w 0x1dcc1ff8187015a 0x24fc06486b1019a 0xf0c3ba4b818fde 0x1e025c0cb81170f)) (q (w 0x2e0448f4b8989fe 0x2ace55984aa9703 0x1ddc1598945157d 0x2e2e4a182c8957f) (w 0x29fc3488b8d82b6 0x13ec27c83f7093a 0x1ac4089866d0daa 0x1c5c1598b81128e))))))) (q (q (q (q (q (q (w 0x2afc3bc803b0dfa 0x29fe1d087770616 0x1a4255fcb81078d 0xc2c55f4b8f82b2) (w 0x244a53fca7f0742 0xe1c4654913847a 0x2c9a5c8c3ef157f 0x11425c9cb55099a)) (q (w 0xc1636c830502e2 0x103e209840f0c25 0xd8a209c23515c5 0xc52571c171001e) (w 0xd3e1a78b9585ea 0xe623d4c0930f51 0xefc2f24b978716 0x197c005800f0026))) (q (q (w 0x16cc1c886e09733 0xf0c36e83e3078a 0x197c007800b0026 0x2c009858f0de2) (w 0x2e6e5cc86d5001e 0x1b82035c30b00d5 0xf8c22d8373040e 0x104c36e80430dda)) (q (w 0x77c0b883c31646 0x1ac2d986f10cbe 0x2e6c009800f0016 0x197a035c6d51732) (w 0xf0c32f41df878a 0xf8c4eb8b24840f 0x27c5c946e186e6 0x6ec0e486c49647)))) (q (q (q (w 0x12d418f82170086 0x286c23b859f0c0e 0x5c40b784ff13ae 0x1b54170846106e6) (w 0x2c00985ab0de2 0xf6450641bb801e 0x1d3e263874e941b 0x209c3e1891703fd)) (q (w 0x11dc2d549178302 0x3c00580130de2 0x15d45a0857a964b 0xe1c3224b41847a) (w 0xc1436a83e3013e 0x23d2182c0230dca 0x27c1c380bf028e 0x1b5436c861b07c6))) (q (q (w 0x7341de804300d2 0x2c00983050d8a 0x18640b8816f001e 0x4c3788b250b56) (w 0x6ec368800f0016 0x3c00580131252 0x2c7436441cd82e2 0x9dc42e85e6860b)) (q (w 0x1b6436a830500ea 0x3c0058013077a 0x77c0e680d90dd2 0x20fa0e6c1bb0da2) (w 0x1b9436284510642 0x7342d5845508c6 0x2c00981bb0da2 0x3ea0ddc171001e))))) (q (q (q (q (w 0xf0436e41cd91d2 0xbdc4a441df8376 0x1641dd86d90daa 0x16ac2d9806b0862) (w 0xc16007800b0026 0xc1437283bb15c5 0x11dc0ef85b308c2 0x16ac0dd86dd0de2)) (q (w 0xc16007800b0026 0xd8c04f8b6f0c05 0x5c41d0838700ea 0x3c00585b30dd2) (w 0xeec2f241718026 0x1bc423b846102e2 0x16cc0dd86dd0daa 0x4c007800b03be))) (q (q (w 0x1b7418286c5040e 0x2c00985ab0376 0xf6c2784171801e 0x23c04e850c8377) (w 0x77e02c8336811f 0x2dca103c23d14e9 0xf8c2114305827a 0x2464073842a866f)) (q (w 0xf8c4eb859f0bb2 0x1754170846106e6 0x11462d583bf0c2a 0x16d422883bd07a5) (w 0x5c419683350662 0x114427f85d488a3 0xcd419883bb1356 0x1ef2228c171065a)))) (q (q (q (w 0x1054351813d016e 0x4cc3de464587ee 0x9bc16483f7015a 0x145414582b314a6) (w 0x352374c3e3013e 0x19141dc84fb0572 0x175427f86e90bce 0x16d422882d90c32)) (q (w 0x29f206ac17101b2 0xeec4d580d5077e 0x5c419683350662 0x35e3ab80d681ab) (w 0x5c30d8099101d 0x1146099815b02c2 0x26cc30c8a43002d 0x1a8c2f382d9034e))) (q (q (w 0x13ec50982a10eae 0x175427f89ab0942 0xcb419880d513aa 0x35c49f8171066a) (w 0x3542ea84ff1356 0x5c419a832d0662 0xf044d540d78c2a 0xcb419885d509fe)) (q (w 0x94a0d3c171066a 0x1f241cc87e109d2 0x14d42998827101a 0xe1c089805901de) (w 0xfbc1b0461b813e 0xd8623b846105c2 0x2b142d580170516 0x27c30d858f1366)))))) (q (q (q (q (q (w 0x16cc1c3845107ee 0x1a8c05c85b5034e 0x26ac30a80d7081a 0x3544ea85d509fe) (w 0x5c419a832d0662 0x13fc4d583c30c32 0xcd419683310baa 0x11dc59940d782e2)) (q (w 0x9ec1f185ab0732 0x18541c3809f0baa 0x3544ea83c50b6a 0xcb419883c11356) (w 0x16f20d3c171066a 0x11461cc88b50e9e 0xcc419a81a707a5 0x4a20d3c171065a))) (q (q (w 0x4a6486829302fe 0xce22d4c1710b51 0x13d42f3828b16fa 0x20e429e862d15b6) (w 0xf8c04f83990b82 0xf041e289ab0c2a 0x35c25085a908ee 0xe1c0d3858f07a6)) (q (w 0x3542ea85b513aa 0x5c4198832d066a 0x202c35141a78c32 0x1b4a1e9c0ad0172) (w 0xf0c53e45a988ee 0x3544ea80bf0b67 0xcd419683311356 0x254400b461b82e2)))) (q (q (q (w 0x16ac4d982e10862 0x116c0b885d50c32 0x5c42d74017834e 0x5c557891b15c2) (w 0x35c4d5861b0bce 0x3544ea85d50c32 0x5c419a832d0662 0x10c41b34017815a)) (q (w 0x5c1b985ab05c2 0x17540d382f708b6 0xcb419880d513aa 0x49200bc171066a) (w 0x2702092c37313ae 0x1f5c593843f049e 0xd9e170880d0f86 0x2c9a21fc09f0b65))) (q (q (w 0x26ac2f8843f1072 0xb842308a8b0c62 0x16be10b881e887f 0x122453e86a3095a) (w 0x179c22680bf0186 0x181c21f858f0076 0x35c16c846106ce 0x69c1c386190616)) (q (w 0x175400b86030b52 0xcc419680d513aa 0xcc43698171066a 0x5e0b88335065a) (w 0x26aa0efc27b03bd 0x5c54581df0b66 0x11dc23083670a6a 0x27541c385d50b56))))) (q (q (q (q (w 0xcd4196833101aa 0x35c0d3861902e2 0xeb4150894485b3 0x61c26c823d04d6) (w 0x163c01d83630bce 0x17142e9860305b2 0x118423b83670b06 0xe1c2ea80170b56)) (q (w 0xcb419880d513aa 0xc2c06b8171066a 0x5e2da8619034e 0xee25f84c9075d) (w 0xe1c1ca886b1541 0x35e1c6824281ab 0x69e26484c7038d 0x13b20e3c0b71141))) (q (q (w 0x32c2f242d9834e 0x23428240c7818e 0x282c00680168197 0xe1c0e687c6801b) (w 0xcb604f8b5c839b 0x95c26584d11165 0xa5422743318af2 0x2bac2ac8530866b)) (q (w 0x2c740bd80b2887f 0x1e841ca444d811a 0x712227c80d0f86 0xf9c21541c591da) (w 0x14c60c788fa895b 0x250a262c23d0989 0xbdc56e4227844e 0x144a2acc4d9031e)))) (q (q (q (w 0x3c2289c3fd06d6 0x6560238195168a 0x8cc16681f70555 0x24122bcc15312be) (w 0x146c31582510996 0x11dc51c85f312b6 0x11c01980f08b1f 0x16447688fe8067)) (q (w 0x16ce21884de8b53 0x96604b829504b1 0x2aaa30cc28d0e75 0x11f427a461b86ae) (w 0xcf41774297852e 0x16ce0bd85b28c8b 0x10c4340818f1089 0xb945a046a388b2))) (q (q (w 0x135c11e84710d46 0x132c26888748d47 0x1641a182ec8997 0x4441cf8085008a) (w 0x20e4076809501e6 0x21604c853b0a8e 0x265204ac48510cd 0xeaa1a1c4290a6e)) (q (w 0x2fc3e484830632 0x1c741c8871e8633 0x12162448a6e8757 0x13e2369c0750e2d) (w 0x131c502423b8476 0x11dc25587e90c0e 0x1d3e02c89748dd3 0x281a0f0c21303c1)))))))))) (q (q (q (q (q (w 0x2744e5421382b2 0x115c38a409d82fa 0x1c5c39083c100ea 0x7ec0f0417d8e3a) (w 0x78614184bd0976 0x1c841dd86d30e31 0x1b4e230871c83f7 0x1c6454f817d0e3d)) (q (w 0x7ec36987250776 0x2de20fdcaaf02fb 0xda44ad84bd08ea 0x29740a188af0b7a) (w 0x1d438c83bf0cc6 0x1c7438b845705c2 0x1e8639383e90e42 0x1c6c27f86e10e2d))) (q (q (w 0x1ef6393871d03f6 0x4f431f8375115d 0x224427286a70426 0x8d436487a10d0e) (w 0x1c9c0fd871b07c6 0xefc331830b1146 0x1c8438b80750e32 0x1c7454f871f08ae)) (q (w 0x111426188948f43 0x61c2f885f71072 0x11d40148b7910e2 0x115c25d84bd0912) (w 0x39c21244458862 0x203e2cf85d9063e 0x39407185db063d 0xda4407880d12c6)))) (q (q (q (w 0x1c641df8663088a 0x115c1f180751146 0x8d454f871f0e2e 0xc2c39087bd0e4a) (w 0x1c9c38e81fb0e36 0xe44dd81aa81c7 0x20f40e584e512e6 0x1c940b98687046a)) (q (w 0x20344eb844f10be 0x1c7422b84410d92 0xc2c451872707c6 0x176e0b98a8c888b) (w 0x20fe41e87bd92b6 0x29e44b187250b7a 0xc7c02180e701ca 0xfdc222859f0bb2))) (q (q (w 0x1c74218845701c6 0x7ec38d872707c6 0x198a072c30b1146 0x1c6407280e7877e) (w 0x1c7422b872100ea 0x111624486e881cb 0x1c9427f86d309ee 0x1c74072871f153e)) (q (w 0x228c39383e307ee 0x7ec38d80e30e2e 0x1e8439240e58616 0x38c07283730842) (w 0x215a071c1fb0e36 0x2d4416380e583ba 0x10861598a9f0472 0x1b244a184991119))))) (w 0xacc54f82c701ca 0x394114885681cb 0x22fc072c70f0566 0x7a1953e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,8855419053362740609158),(8,119860593524871),(10,119860593524883),(11,80273342496881),(17,32644797613768524266119209),(18,316950433158348394484891820073),(20,130303940436134),(22,8437774580403647658882075254358023),(25,84627500849881825581146119),(26,465525886210969631695190643370592223985736),(29,1540298698364862486),(31,8523359642337515217047),(32,1085494517212569766),(45,21761550277852453192908804),(53,10939588632),(55,9887945740058032709636),(58,6235476935654773530676),(64,72845197002109745213046920),(65,71951726636971403119225102427339792425),(66,71281879742733137967547342750478475289),(67,130869245464505973024653331),(68,29961965646353279914391515904291907012083186728964),(71,14942245541958624911366),(72,124824616379946375282081811),(74,1085480223628460205),(78,17282012679040608577523658252024348677),(82,860289795288826018),(83,20771337599837721755763337266649415684),(84,10470228117),(85,13208364209366676987945),(89,215418493752647791634555240467),(99,7896030706402270937174),(101,118779396986059571631013892),(106,279805582112943788293202976836),(107,1022576255735460068420940685367),(112,19608222558516474107553972157595983892),(113,92913631961140),(114,1085493965308215348),(115,14428831768),(116,93996048654502607250948104),(125,12617964804669589348377),(127,3813849396033140247262066893537280421779357700),(130,8191196629828961018006),(132,160630060596891669320068071977207424327702),(137,15099961385),(138,8117288054694178029629),(142,84628312538155611974737940),(145,2535581006341135292618279110483997),(146,37783101282034714451451974),(148,7708078259142072977998141316309037),(150,716157013416132750),(151,1080973870121197640),(152,72544035679055238495723670),(175,88520954478620),(178,3456759799952352037430425803351889702669139972),(179,548888),(180,16175128759),(181,222108194734179),(182,316950432567971496792972238868),(184,1335409),(190,123706400120884),(193,10773348923201055662084),(194,11544076420),(202,19608202206772857973891991333018714119),(203,10847144907794660253702),(204,3300651863796167059305211869282711465090924548),(207,84628386293598462681448465),(210,15503646895),(211,37178453918299661143810121),(212,1035923583082487942),(213,1035927981531652230),(215,7727915007308824627121835479965737),(218,126458199326803),(221,114852675792889670980509756),(223,224307217989731),(226,2109509262572796317218077564649480),(227,693275740517221665478040297489),(230,26297272838395678129823769),(235,37480611401557445557133340),(238,12685009052),(239,84627943648308485461057558),(240,8892267497266542411938),(241,2048763547263357131271147771600918),(242,126035128849273411609174061),(244,7261835529744121302002566739337220),(245,905320293467455633),(247,911162558709700129463510368301),(253,123699957538868),(255,93091014604860055328292869),(258,487322567007547617796676049172704518545474),(259,93696104730988573517619222),(260,123706870636703),(261,851282595832701090),(265,132503768899729),(266,131957436235919),(268,14610298719827592028177),(270,221503179748899274914430253670477879878238814957780996),(273,33853833920188962826453008),(275,851277647225004177),(278,102266460979345),(280,267426484357436314166170918985),(283,1085478022457639057),(285,1080968375449157776),(287,11363464597822077575188),(288,1032474637598514405937420509204),(289,124826203092707527279206455),(290,11437373169657520111635),(291,1032478869355378394698168442901),(300,93091900048575592447320089),(303,8376927353406708660923319938703415),(304,93695551328666361425813529),(305,767558489734897463724165423142),(308,819741999438700567),(312,4427119891651573693960647503465179189317148693),(318,124524082295756912920952912),(320,1270082716897075218),(323,1085470876571549856),(324,1004423126179086523),(327,14020102025497213886493),(328,419245489656327940694835022077740082954246),(331,114852675792884723244965917),(332,262470492369558262365773406226),(335,100617059303574),(339,3910993503941141299230),(340,31133566520768538924982345),(341,105014904504479),(343,12282331286),(349,846777346132541585),(350,316941969976585268889523978260),(351,105015642783906),(353,93091900048575593386975273),(361,1540295950055694403),(363,6288118941096984628968420765261874),(364,7707632599820608646557305395650633),(373,11953868503918762827780),(374,30225949719762040749342724),(375,11953940565911115702276),(382,886400735609443500039659511887),(385,12027736546106405347334),(386,693275741587137331949891428374),(387,309521886043722871594081992733),(388,1035950524204638342),(391,423330872712768308349770304171725834862612),(395,1491011),(396,124830113694358713588441113),(405,15053020595190753755202),(406,1906761930001980204349307515822105),(407,1013406684859875485),(408,316950432383504056055675256852),(409,84626873593024926529536017),(410,37782068178775651660480541),(411,106390195055573523063545936),(412,84628017489329076144701465),(417,21269615559047116774012678995253075990),(418,693272718202672635502240440345),(419,911162559152462536124544712745),(420,132507124736176),(423,7261914762440218286556985017573444),(424,316941969902775772945469136925),(425,15089733919008555704326),(428,12580949705037439074324),(430,124825649582289029129879566),(432,2535581005433850519493212601819156),(433,1040449175089889414),(435,69288605738235661944777549606474555445),(445,1085487370991116421),(456,31133566511758590756855849),(459,1967626492090101650069814245589012),(462,63140865368410444705342629295335899156),(467,812120101642940573180854870041),(469,69516629220610641827889193),(472,15973802081),(473,232759024547746369773009944598),(486,1531276106215890964),(487,10404391531424638009371),(488,15384836788193312669716),(489,55313743300193731605635095),(494,2596457951153457609214229641576521),(495,583944149899419076058556067327289436848148),(502,2150190453584401461496005454520324),(515,32702415023542671729326765595770447552288632881182),(516,107598198429891477224464425),(519,122609976574004),(521,16174620835),(523,1004414879304769590),(526,132505044328624),(528,1085468126785847441),(531,67797767510161628064445292594118279200),(535,1013431976714698909),(537,96218610172064),(543,31243054274084713649863772462704126194226181767187),(546,4847812845705907584221480059797572),(548,84628017358711491200753672),(549,1949927),(550,415978381786805223900615745555),(551,1032473428561973810413603160100),(552,21270183501185594708872706897444372500),(564,876630),(565,111230030418220847813369929),(568,93091014622876103306788905),(569,107599010140683813456879657),(577,124825059254940277282226201),(578,123707810111599),(579,15906472108),(583,28317776302989068642133190450579977017154502541316),(584,1648378493358686254),(586,123705931063453),(591,1080995317645164718),(594,12618104419006816657427),(598,106390195055573522123956256),(601,911162558709700142109169156143),(608,11274756136),(610,1764750391690421847569785285713940),(613,4612172453919945285661),(617,12655015938597054988338),(623,2109620692288900960889202582781972),(626,1085471425857601693),(640,1751936540138848260),(641,1032480683002335199981673553940),(642,1769950938648330244),(643,1787965337157812228),(644,2393557092255555536847344857432084),(645,124824616366432827151122451),(646,1823994134176776196),(647,1842008532686258180),(648,9924825742699498405954),(649,316941969718272298464558972950),(650,316950432383504056055876722708),(651,732894659248524227467590967313),(652,103065649051639340012576797),(653,3547445),(654,124825944559043676800860182),(655,84626873656075871068520467),(658,15089778950056423038980),(659,3514641),(660,3547409),(661,126033542186047456325828627),(662,1751958533056086060),(663,262474118076930293647676858374),(664,767558491468895913001538101270),(667,2892057),(669,3514649),(670,3547417),(673,3318043),(674,3350811),(675,3514653),(676,3547421),(677,16040517807),(678,3547423),(680,7870337527507329603326250598998020),(681,3252517),(684,2109625640724696565911908556021782),(688,3023145),(689,309515538334606165947242061853),(691,3547433),(692,14352044320389790793794),(693,15053466460350761779266),(694,1783483730447679532),(695,14794766178158820032578),(696,1819512527466643500),(697,1603340298196131876),(699,2109568691251538389290972765929480),(700,761199057607843985),(703,943342954769967026144683524116),(704,7379409246058533036055),(708,3547447),(709,262474118076966323544475885574),(710,1711438235534450780),(711,2596457948433190047622982770532388),(712,3252549),(714,3252551),(715,255043456596755788029891911700),(716,14942340130748496445506),(717,465525886129827611764275708054290032566276),(720,117661167190113),(721,252559716987521837668862337028),(722,3514697),(724,2048704126141471392483906901188630),(725,80273342496868),(726,14610298737421724516418),(727,10671562801),(728,15938536383717355175986),(729,2109625644955752467121274060349460),(730,80273342496852),(732,126035239624311246548402236),(733,96768365985831),(735,12282364064),(737,108203214782563847118823462),(739,35666780080896418227863572),(741,31435871731117794429165575),(745,12618036865013211799574),(746,80273342496892),(749,107600485839676213861982281),(751,3514721),(752,1080944183911415920),(754,963850593599782998),(755,819735405523927094),(757,105015844151461),(758,17614096554156082120614521895129235460),(759,2596457951153642108186761668198448),(762,2089338279360887753965761592606728),(764,3481959),(765,128150748948012475185659933),(767,38690238296525518076616724),(769,1035908187637710950),(770,846769649551138973),(772,1013431426018943123),(773,3481969),(774,12101573059248096878609),(777,119860593524788),(778,684627416702812184),(779,1008886589873487968),(780,170158797070203461017491916287379673071620),(781,262474119442187531080121769990),(782,13208332683068834390054),(783,309519165997544756919897989124),(784,47152460819958130486222870),(786,732891031327367257607480066073),(787,844307751627136604152753627156),(792,107598382910851808959569961),(796,309519165702428384634585186336),(797,1032499118346361608775479500841),(801,106390194929469984247898137),(802,11953940565911451246596),(809,2393557092255555536843496365391880),(814,15385147564608570695757),(819,2150175606465360032561456377667590),(820,15385071003414905503780),(828,11363757331797856657444),(832,13134545706772720951337),(833,316950433158339364745715818537),(838,127006882062505),(846,1032472521277227706945060118553),(849,2089338275129536722866165940396073),(853,127005875314838),(854,703187724824897537175839735820),(862,12544348975607361216585),(865,900803498021822473),(867,53332690001972),(869,11437445230550093045801),(871,693272718829866438708108140564),(873,62129453998132),(875,309519165702428384634584989728),(877,107598567378292548068548676),(879,13134590742770001485897),(880,316950433158339385089231331401),(881,2089338279360887753966861708214294),(883,63145550654552837115972674720157368356),(884,2596457948433448315573355990876228),(885,711654512695975969),(887,1080973868241920017),(892,92919873732740),(900,517250467903340030970440767310789289033757),(905,2535563671855448907461402672087084),(913,107598235323386772274356229),(916,1040432130579267720),(917,462804790492092631454458246583918480490502),(925,2150098843603716459575852614696964),(929,2109568691251464602314677927723016),(931,8052963399303364416785811996065796),(933,21269940112270350741091513161824280593),(935,240186059988561494525725614105),(937,11400641839687277518884),(939,1843359),(941,11812593824),(943,1032480683002407281767987511332),(950,14020102025498287923291),(958,123615875086324775648419849),(965,14020102025498287628341),(971,14647106643980540108804),(976,1085459879374037044),(980,14647097636781151133702),(984,84628017358716988490416135),(986,8296352310013454361379438493581316),(988,12618036868861838114889),(989,12618036870511105556559),(990,128454456228028567125663817),(991,12618104422856248696854),(992,12819202210),(993,3416421),(994,93090424327067394069930009),(995,11363577188362450542617),(996,3383639),(997,3910993503941007040542),(998,1481735960290443286),(999,3383607),(1000,2547993),(1001,2393477854722759352341153754300436),(1002,292179541232660548004851425302),(1003,3416445),(1004,316950432973853927203907534880),(1005,316950433490412303613394911264),(1006,15503646889),(1007,2810137),(1008,1540282755446104086),(1009,93694961032856553415680031),(1010,1531274456680013844),(1011,99135754491495030840434705),(1012,2596457951153642117196160751599696),(1013,93089501971846011145134105),(1014,12752125985),(1015,10268344392),(1016,5637734424),(1017,10268442696),(1018,6443040792),(1019,31133566511758590756855830),(1020,2892119),(1021,1544781406935744532),(1022,3121461),(1023,1818783),(1024,1761439),(1025,2596428234849711257023324615229513),(1026,11364045558875070693396),(1027,1860051524471373874),(1028,67797524066769768370557910805874589762),(1029,12282224790),(1030,3416405),(1031,69121965391603185937408012434232778777),(1032,3449173),(1033,88520953937948),(1034,102266461036706),(1035,106390195001530327400390673),(1036,12819202132),(1037,1035932380517818536),(1038,262470492037476332793191841836),(1039,11812462745),(1040,123705729663118),(1041,32039670540121858879045636),(1042,10737934397),(1043,3416373),(1044,13023653535211940134932),(1045,210474592166826171374978236436),(1046,10268360776),(1047,2924885),(1048,257522057164249056065618214932),(1049,316941969718299323909473042461),(1050,824255499704991901),(1051,316941969902766764647575191572),(1052,3514709),(1053,684600475916083224),(1054,132502493888648),(1055,8620620819733029345006107964907593),(1056,3383655),(1057,2941285),(1059,3969998171224803875597914686909062012364570628),(1060,132503903215776),(1061,10939973686),(1062,1085498363691212936),(1063,132502493905032),(1064,2596457951153051578161181973782553),(1065,3121509),(1066,2531625),(1067,1035932380182200488),(1068,11363568181163262910484),(1069,2596405950115430860254854288506888),(1070,117660026429592),(1071,102762421323924269040902169),(1072,6896281739058667973788143892611076),(1073,316950432568012042933312421917),(1074,316950433490362761267774980128),(1076,14647012062339038109700),(1077,2793801),(1078,93696104730989123407880230),(1079,13134568226422340083780),(1081,3514711),(1082,37783433354946641343717405),(1083,732891939054749636707565772838),(1084,12544222866021097578525),(1085,107598124629397786098835497),(1086,1085468126383177885),(1087,111527244034444843116969992),(1088,130869356172006858332340249),(1089,12617996332616766767159),(1090,316941969976553742040918384669),(1091,1080963974516547638),(1092,12818235422),(1093,106390195001530327400783904),(1094,1949879),(1095,28412966809694825110355993),(1096,96767896182941),(1097,106390195001530327534665745),(1098,12544240884268099321929),(1099,85767611424789),(1100,3121493),(1101,940937193274485735809490583572),(1102,104466222407837),(1103,132503970381999),(1104,84628386293598462681464849),(1105,109956867596340),(1106,900819986737045558),(1107,114852675792889671047553093),(1108,103371680364671099499503641),(1109,11363577185613537116185),(1110,109956867596293),(1112,15089819494550180372486),(1114,316950433490412300864011780116),(1115,38690238449674296438202388),(1116,124524082349799007863873556),(1117,38690238400125903974064148),(1118,63145550654552837115972674720157630532),(1119,92369177747511),(1120,131954817966121),(1121,14020102025497214083132),(1122,2596428236965589709276756016758816),(1123,2596428236361126799469441429405728),(1124,126456051982423),(1125,227806659927695028712764522516),(1126,2531609),(1127,11400340056725499576328),(1128,89467041415934979422363686),(1129,7379400274594278998037),(1130,14429093912),(1131,93090424309049696622772249),(1132,3481929),(1133,2695449),(1134,900799097895395409),(1135,756683907134595081),(1136,2596388617443280760446016137887752),(1137,2793753),(1138,12544222866021097775172),(1139,8321835045),(1141,3481897),(1143,10367601642015057035286),(1144,215427259092119380839597547540),(1145,215426352397754669868924583958),(1147,105015642390558),(1148,12751183921),(1150,84626873647068671813681157),(1151,732891031327367257607480066056),(1152,68176231260247),(1153,562197982423755805721539186555650163548182),(1154,114852675792889672457035836),(1155,38690238296523319187750941),(1156,316950433490362762365474431005),(1157,114852675792889672457035868),(1158,114852675792889672456642605),(1159,12655042948649678766160),(1160,711616575517941783),(1161,215420307399721715249061240852),(1162,12282355872),(1163,1032474637598514405937420337157),(1164,99136086640987943144554504),(1166,732910980079206987729029373977),(1167,1499302),(1168,14315123807345938309124),(1169,5772050456),(1170,12544348967910376710169),(1171,103364965957777),(1173,12544348966810663755796),(1174,37782842856461103320588318),(1175,12818235444),(1176,12752101536),(1177,12581147876616525348872),(1178,252559716987521837668862312452),(1179,2109568691251538281200733216997384),(1180,227806659411186194648897077268),(1181,2150145887743171664255145149112326),(1182,227806659411186194648897060872),(1183,1499286),(1184,15975024496765919461384),(1185,103915527094429),(1186,1556575),(1187,15100993695),(1189,124825428261900238379884582),(1190,108207679151342560238952546),(1191,31133234447846165530722324),(1192,2535581006341135292618278774939677),(1193,13171227487801616531464),(1194,851273249178509469),(1195,1085470875162247327),(1196,881445952805698026144964837385),(1197,3481957),(1198,11745419424),(1199,103364965949585),(1200,8855256897381701705751),(1201,12544240884268099248148),(1202,8855121781692070961176),(1203,1080943083728019497),(1204,1080943081043664937),(1205,1013406684725657759),(1206,1724207860541797270422108516810757),(1207,819742001922236439),(1208,109959484973125),(1210,29319587378422851043532808),(1211,118210788769887),(1212,963862685005815845),(1213,123314603042287727034376258),(1214,15827558634415791980552),(1215,316948316947818711234459721753),(1216,3023129),(1217,11437373172956122243091),(1218,14429905055),(1219,84627943571735746252578835),(1220,1866192152083048680728461419159572),(1221,38689205305893833794650132),(1222,18777576772944822524385603081306554385),(1223,767558490878600102642631122951),(1224,103365905473693),(1225,2150158272886700134584116373004294),(1226,84627500849882925092773910),(1227,88521222373392),(1228,767558489956262898957153460249),(1229,107599010140684363347304516),(1230,62127776276547),(1231,106390195055573522459525152),(1232,208915800088636),(1233,1032479775865302696979031826468),(1234,7261914757906635710466344683380773),(1235,232759024658426834214059188244),(1236,122609975590942),(1238,108203214755541699262603271),(1239,262474421489161483201370275844),(1240,99135754523024077261185092),(1241,123706400850077),(1242,122609975918622),(1243,132506654998704),(1244,13134568226422474448964),(1245,12617965744),(1246,1004420926617862174),(1247,99135754491495030974652441),(1248,7708197101385844351988185782845500),(1249,99135754568059523376398344),(1250,99135754568056224505602065),(1251,93698798360964893963100184),(1252,2109509262572796317214229072609288),(1253,2109509262572796317218077564633096),(1254,14429421598),(1255,819752446477123600),(1256,13134563722822712729673),(1257,767558489734897463723427094553),(1259,126035128889805808591347785),(1260,15975132587005468393480),(1261,17281586718731998022265428224231284744),(1262,93091014604860055328464916),(1263,14899576994),(1264,92919605469337),(1265,7708197100478522779962659396091940),(1266,132507124506786),(1267,14056905430107817787460),(1268,16175128798),(1269,2941239),(1270,153521491862174761383691993096),(1271,108202919607636520111366182),(1272,12617908257),(1273,2109509262572796326225276819390472),(1274,106390195055573523063545888),(1275,132503634845858),(1276,88517128732700),(1277,103365905457297),(1278,2596388618047743670253330725240840),(1279,819708464737198134),(1280,844309262526116190051662815249),(1281,72844791218781069155516573),(1284,108202698242201285109932073),(1286,14020102025498287939675),(1287,14020376746725965922396),(1288,316941969976585268889523585044),(1290,108207678930658481849278502),(1291,16174792879),(1292,7895918079571503816727),(1293,37783101282034714451451940),(1294,107599010100150317097787465),(1295,767558491468895913001336619015),(1296,132506654744738),(1297,114852565098902885036040252),(1298,15975623494759893843988),(1299,2596440612436604691929739217338390),(1300,2596440612436530882432695651270687),(1301,108203214796074095909396553),(1302,2596452998183968788183682002452502),(1303,8191111026797129162792),(1304,5756068766866458976280),(1305,11474338736291845939222),(1306,126455716847778),(1307,292183169117068169096754094100),(1309,316950433342788808128812285974),(1310,12617777311),(1311,89071113445521),(1312,1761463),(1314,126456589377704),(1315,15436538024),(1316,272378244514564324466885181462),(1317,846778995399958673),(1318,31435871731103500307996679),(1319,122056663621789),(1320,711654505246302225),(1321,1818807),(1322,99136086640974748669124625),(1323,85765463941141),(1324,1878059875465732132),(1325,792729202801746073),(1327,2150173130585465956269840052797468),(1328,119687567288493311217205314),(1329,107598567396306944564469796),(1330,1967604206146083709389079000096788),(1331,2596440612436530882432694040633366),(1332,2596457946921811371657160781373469),(1333,130856984895678),(1334,93090424327065744601137181),(1335,130856984756383),(1336,14647165178680061501444),(1337,2924853),(1339,93696104730988573517668377),(1340,106390084321065885143474208),(1341,123158725328983),(1343,100611153100873),(1344,262470492295739760873408970758),(1345,1302623),(1346,31133566520765789206003734),(1347,14610330271413866733609),(1348,126035018231857714196570165),(1349,309519165702428380786294431785),(1350,107598235323386772274618404),(1351,11437373172956055117849),(1352,846769649551138969),(1353,12752224305),(1354,7449862207),(1355,12544348973408069525524),(1356,84626873538978432130621448),(1357,132503433453728),(1358,128457186454244464937205840),(1359,1974503),(1361,119688268305299409180672066),(1362,2109620680803662948188856632287240),(1363,732891938021731965830582026257),(1364,732891939054749636707565772808),(1365,262474119257666047147497807878),(1366,93997782959226897801060393),(1367,15100870713),(1368,732891938021731965830582009881),(1369,4103511359879034376757657827126801516070387756),(1370,2393596711173106243296563449634854),(1371,103367511400510442147602451),(1372,99135754523020228232028167),(1373,12751994929),(1374,144295676237479092629783422816950273032236),(1375,227807264501285300469609185300),(1376,1080952431926181916),(1377,88521356574736),(1378,103365435736224),(1379,69519950026403262925840521),(1380,292183169190855145389847396372),(1381,148569731631237256790002532360),(1382,819738700769837077),(1383,1008889885857849365),(1384,12617964804669790674951),(1385,13134550211474074664996),(1386,1080947480969519125),(1387,85772108210197),(1388,107599010140684363212816420),(1389,16107626665),(1390,19608222563468233711216601605433770006),(1391,6715339975152680247319),(1394,12102005421855090442248),(1395,100611152617495),(1396,10847144917140509089798),(1398,31133049957871486172020743),(1399,15089819494548301324294),(1400,900799095948648457),(1401,824255500577505449),(1402,6247705145133938837241673724141572),(1403,792728103759954085),(1404,824251651414270105),(1405,7517028404),(1406,1040442027123540137),(1407,103367511445549188207009823),(1408,1892527),(1409,316946806011927639830441492502),(1410,2535541386516779351824868166516756),(1411,6711476248),(1412,108203030288100962167349295),(1413,15100313624),(1414,6711672856),(1415,100062001168438),(1416,103064062320870387314098201),(1417,215426352508435134311181918215),(1418,99135754568056224505733137),(1419,824247802989256765),(1420,103064911087296949554421801),(1421,54977594884112),(1422,92362802372633),(1423,11400340052877007552520),(1424,92363808899096),(1425,841829755227279142411370307609),(1427,12544240880419607224340),(1428,1080995317645164721),(1429,103064505042721557595717649),(1430,126035018231862663072858167),(1431,16174571622),(1432,19608222563472465505014597166687494185),(1434,84628017358716988960219143),(1435,100615380959262),(1436,732891938021731965830582026247),(1437,1085491217536663709),(1438,1080990361453142057),(1439,11437841569857290018857),(1440,93393320049403090404974596),(1441,108202661339699891323461673),(1443,93089354384380972715114501),(1444,900805693085909013),(1445,85768618549269),(1446,100616858026146),(1447,1040432130780635298),(1449,30831113605845255811284996),(1450,250093509754502660037707898900),(1451,12618104422856517148694),(1452,93091014622876103441031209),(1453,10773348923201055662093),(1455,8486403073003550941265),(1456,693275741660924309344912351249),(1457,92362802389045),(1458,711652309847171095),(1459,31133049917339089525612569),(1460,1080990367828746281),(1461,12618036865012607639574),(1462,8486204919017993150497),(1464,841892317396752661897848201236),(1465,84627943571747291191779350),(1466,1906761922446046244282941676167193),(1467,6003850764737136226720432999702553),(1468,107598382910852910686052425),(1469,7379454317793766481929),(1471,10330428900450345598981),(1472,12282175572),(1473,851275997956964380),(1474,1085468126383153305),(1475,10268442708),(1476,70926084087892),(1477,855779597584957597),(1478,1013414381441269917),(1479,88520417509404),(1480,2535516627715034305439496963014676),(1481,841829755227279142411370307604),(1482,99135754595081671299113028),(1483,1531274456545263635)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570120,get4 s2570120 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570120 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8c1c883bf0e31 0x1c7438f87a10e2e 0x7ec38d8727153e 0xfdc37047a18de6) (w 0x13fc27b871d0e2e 0x6e42f748458e4e 0x119c1f18a1b034e 0x1c5c23b84ff06e6)) (q (w 0x1c9c3d087250e3a 0x38c37981fb0e36 0xf8c1c38a1081c7 0x13e459482c68373) (w 0x17be1de871483f7 0x4fc14e89270c7d 0xd4451386870266 0xacc353870f0186))) (q (q (w 0x1e8636482b90f82 0xd940d78a0f03f5 0x1e8427c84fb0912 0xf8c1c380750de6) (w 0x1c7438b847708aa 0x13fc25087210d8e 0x6be38f84d50e4e 0x1c6438a83c10e36)) (q (w 0x6e20fdc0e30bde 0x198c3438ad70286 0x1a9c25f897e90cf 0x12fe099814d0fb6) (w 0x2b1416488bf125d 0x11dc4338943097e 0x1b1c225871d093a 0xf8c1c383c50cc6)))) (q (q (q (w 0x17bc38c81fb0e2e 0x1c6c39386c909fe 0x7ee07187150782 0x25fc3d0889d0d4d) (w 0xe1c1f1866310ce 0x27dc1448418897f 0xb241638497029a 0x264a144c4f909f6)) (q (w 0x10941aa807305ce 0x20342eb8127072a 0x17342e287c90a9a 0x184c2e387bf0792) (w 0x1a9c04a8269083a 0xae43e082b313ee 0x51c14482a1055a 0x1c8438882130c7e))) (q (q (w 0x1c641c3871b0d92 0x2fc573870e80e7 0x250c11484e4812b 0x2543108073024f) (w 0xf8c38c86c709aa 0x1c5c38e871f077a 0x1c941e28a9f0cc6 0x1c541e0871b03f6)) (q (w 0x38e39386c901c6 0xb340d7815b0e35 0x127424c820d0e4a 0x228a0d7c2b709f2) (w 0xe5427f8ad500e6 0x1c6c1f184bf0b8e 0x250c1c3871d0e4e 0x171440686c9035e))))) (q (q (q (q (w 0x198c04a87170f7e 0xccc31f40738e32 0x125437989270d4e 0x14f403989b302b6) (w 0x1c5c07187bf0b9a 0x25436481af1286 0x18fa039c7190cc6 0x56c0ac871b131a)) (q (w 0x1bcc244847708c6 0x1f7444687250592 0x1c7c3878a9f0566 0x38c39384d509b2) (w 0x1b240d789430e3a 0x260c28741fb812a 0x19743e7818d0656 0x14d429989ed013a))) (q (q (w 0x4ec199805308c6 0x1bcc10b863f0e4a 0x292c4fb84050806 0xab435389b3065e) (w 0x293c38d870f0542 0xfdc3638a5309f6 0x198c04a81fb00e6 0x38c39387210e22)) (q (w 0x6bc4a187170e3a 0x289a039c6c90e32 0x4fc06184d909fe 0x27dc353870f0e4a) (w 0x18fc15682b90566 0x249c16486c707c6 0xf0c0ab8a5b0e36 0xe1c0d7894300e6)))) (q (q (q (w 0x1c6439386c90e2e 0x1c7c055871c80e7 0x210427c84890926 0x22844f685330542) (w 0x1a9c31f80b700a6 0x38c099814d02b2 0x27603983bb0e36 0xa8427c84991715)) (q (w 0x4f4071805913da 0x1a9c05b83bb0e36 0x27436480731002 0x103a04ec0730bde) (w 0x124c4f48a210692 0x63c04e40ab8d92 0x39403980ab0e3e 0x27603980ab035a))) (q (q (w 0x1c3c02a837513b5 0x84c4dd84570c7e 0x1c7438b87151146 0x1bcc11a83bd09ca) (w 0x1c6c071813d013a 0x1b2440086a70776 0x27603980ab0e3e 0x39a072c75b14b5)) (q (w 0x39204ec073013a 0xefc03940e582ae 0x12c423b871c835f 0x13e20fdc72709fe) (w 0x177430581fb0912 0x56431f8379102e 0x13fc36489430592 0xf8c10b809d0e4a)))))) (q (q (q (q (q (w 0x6bc33187170e4e 0x7ee03983bb0e36 0x7ee0fd820d09f1 0xf8c40b8537038d) (w 0x1c3c38b86f30c7e 0xacc40a822d0d4e 0x1b240fd82ad0572 0x27439284ff01c6)) (q (w 0x1c9c03983bb0e36 0x29e20e3c1af0cc6 0x1c540fdc9d70bb2 0x1a9c1f1813d077a) (w 0x71c448871d0e2e 0x27439281af0cc6 0x1b2403983bb0e36 0x122442240738e4e))) (q (q (w 0x13fc1b986d30dd2 0x1c5438e872707d2 0x20fa04ec3bd1146 0x217c4ba85bd0086) (w 0xefc21884570cc6 0x27439280ab0e3e 0xef438e87151146 0xeec38d83e901c6)) (q (w 0x1c9c38b80730d0e 0x228c3a780e6813b 0x1bcc039868701c6 0x1c6c38b830b013a) (w 0x228c222409d8776 0x13fc18588450e3a 0x17ba055c3730e4e 0x251c353409d813a)))) (q (q (q (w 0x16436784490e1e 0x1c64039868701c6 0x5f437940e7813a 0xf1c2e0853d01ce) (w 0x1c9c06c8897124a 0x27438c80730d0e 0x2bea073c7150e2e 0x1d438e86d308ae)) (q (w 0x2a7c1d5417d8e42 0x71e0d383dc835f 0x6bc39284670155 0xf0c38d817d0de6) (w 0xfbc38a80e70cc6 0x1c5c03986870e4e 0x2e42055c09d0e32 0x198c56b8143012a))) (q (q (w 0x2ac1e083c50e36 0x1a1c07187270e2e 0x1ce04e871900e6 0x250a04ac3730955) (w 0x22440a689570452 0x119c10f84b4813b 0x38e26689e68157 0x39e41a82270575)) (q (w 0x5f636788e30fc9 0x141a0d7c0d10771 0x99a106c04f008e 0x89e268838b0e76) (w 0xa2617d82f51501 0x287a0f9c1f3169d 0xb744724349935a 0xf8c1c3897e86ab))))) (q (q (q (q (w 0x28442c88788757 0x176440685e30a36 0x1f0c3eb89c08773 0x1184255860707bb) (w 0x21bc593440388ee 0x1f0c40682e108ee 0x32e04d80ca881f 0x29614181f50149)) (q (w 0x1a4a0facb7b01dd 0x106638c866f012e 0x1be2102c4410409 0xefc1b1800700be) (w 0x7c175405f878a 0x2bc05a850686c7 0xe6419f82ec815f 0x133426f439b8736))) (q (q (w 0x127600b85e0888b 0x17fa0b8c1710dd9 0x1a3a25fc9070142 0x137e3b08771120e) (w 0x1a7c3c683870669 0x2a622a6c77f0f6e 0x9e45b045e1812e 0x99457482668bdf)) (q (w 0x188659781708c27 0x5c2037c1f100dd 0x33406341f18826 0x8e13a8022818f) (w 0x263a209c27916cd 0x135417e463f89b2 0x197627f86e085fb 0x15e2331c27b1645)))) (q (q (q (w 0x117c1d3416f82de 0x29605281e0874f 0x7a20f0c295097d 0x76457941e9847a) (w 0x15e613c86ce897f 0xd12343c2751549 0x9dc489434584ee 0x1b1e13d8b768d4f)) (q (w 0x144a351c2750d45 0xb84227451385e6 0x16ce22c85b2889f 0x2cc2364c2d30e8d) (w 0x9ec0f146cf89ae 0x2ce04680b283c7 0x156212fc4d704bd 0x135c1a4455988be))) (q (q (w 0x7d606c81f48693 0x20a369c4d515b9 0x28c4b6408388b2 0x1bb604c8b908dc3) (w 0x5920cac0bb0329 0xe9416b416584ea 0xe9627f870885af 0x89a169c2d3108d)) (q (w 0x2cb439c422785aa 0x1c9a16ac46f08da 0x99a236c67d013e 0xcd2379c23d061e) (w 0x28844db46f98996 0x136c1e584f08e13 0x3c405d8aee8e1f 0x2bbc28f471181e6))))))) (q (q (q (q (q (q (w 0x1c4402780470a1e 0x8f413b82528a3f 0x98e13181bc8e23 0x2afa38bc2950fd5) (w 0x19ac08383ef11a6 0xd5c1018abc8e37 0x3ec5478267075a 0x136411e87cf0f92)) (q (w 0x63c30d471d817e 0x3ec1d683eb07b6 0x1f241cc863f04ce 0x14d4299880d0f9e) (w 0x8f405f84d9070e 0x2a8c430471f813e 0x15f42ca87671072 0x6c41ab88ab0606))) (q (q (w 0x99c07d83ad031e 0xe1c3a087cf0f92 0x1343d8823d09b2 0x1dac3b8871f01de) (w 0x912181c09f017e 0x27741cd81b1061e 0xc0c2ba85b71156 0x1c7c3d880ef009a)) (q (w 0x1d043b5823d013e 0x1dc405f84d9070e 0x3ec30d83ac8607 0x1c521abc0bf09b2) (w 0x36453d45958606 0x1a3c19a87148c37 0x1dc41c386d11366 0x165437d861b0e43)))) (q (q (q (w 0x186c11e87148c37 0x1c560aa86ae8c37 0x1c6a392c5950ec1 0x10843478647026e) (w 0x2e4392872d1676 0x2abc37d86d101b2 0x4de3b887610d5e 0x2abc37d85950e59)) (q (w 0x16544a381368b2b 0x2e409a871a826f 0x7aa2cac0d90ee2 0x191418d41eb8466) (w 0x2094129431b863a 0x3ba322c23d04ca 0x15452a871b91b6 0xe1c3fd85d28e4b))) (q (q (w 0x1d3e40586c08e8f 0x1d6e3c083c308d9 0x1dc43a383bb0f1d 0x1d6c1e0878112e2) (w 0x1f761e1867c8f43 0x1f2418c82d701f5 0x9dc2e085b70b12 0xe1c39f8b27047a)) (q (w 0x1dc41dd878f007e 0x1e043d287270782 0x1fae1c38b268fcb 0x1e843d687e50fb9) (w 0x16da3adc70d0eb6 0xf7c3f585871206 0xf0c33e846d04ee 0x1e943ae87b30ee2))))) (q (q (q (q (w 0x1c9c11e8781070e 0x1cfc1e0878f09b2 0xeec3d087ad0d56 0x1cfa3adc70d0eb6) (w 0x2e405f86c11016 0xeec3c783c30cfa 0x2c9a3adc75b015a 0x119455447a1813e)) (q (w 0x2d54267882a8fbb 0x277404d81e88fcb 0x17e44758583104e 0x77a0f4c2670b0a) (w 0x1f7e1c385d30fbe 0x1e944b8817b0fc9 0x1e041c38727013e 0x1d6c08983bb0f1e))) (q (q (w 0x1d6e3b883c30cfa 0x2d542e084cf1101 0x198e04f817b0cc6 0x20c23adc3c10eb5) (w 0x1d3a3f2c82b099e 0x195a3a7c0ad0172 0x135c55a47fb828e 0x2bf40204825831e)) (q (w 0x2b2435040418342 0xacc27d8a0307ee 0x1e3c26a874f123e 0xf141de867d08da) (w 0x1e043d684570ee2 0x2b6c11a87a50082 0x6863ad879b0de2 0xfdc1ff88f709f5)))) (q (q (q (w 0x1c603880809063 0x20635088910d81 0x118c41fca9f0f6d 0x1bca422c70d0f4a) (w 0x1bce26a80bf031e 0x21143d684590f49 0x6c445548458e1a 0x173429e851b01de)) (q (w 0x2fc04f87bf0766 0x6c611e84d9070e 0x1b02423c8e70e19 0xb2415082b90fc6) (w 0x21e414586a102ae 0x162428d880d04a2 0x8f41c385cd0b8a 0x1c345b181b10cfa))) (q (q (w 0x1f8e423875b0f36 0x1a1a42cc28b1479 0x39407c82170086 0x52c05686f110b2) (w 0x1a1e04580a10d42 0x1a1c41583c512e1 0x1efc4b787a5047a 0x6c433e88470fc6)) (q (w 0x96c422870d070e 0x21623f1cb6309b2 0x19f405086a10296 0x2d8c455847113ba) (w 0x1e6c1ff86c1047a 0x1f8c3d2817b0eb6 0x199c5c9414b8e1a 0x2aac55b4667912a)))))) (q (q (q (q (q (w 0x20ac17482e70a1e 0x8f426c83871162 0x20e401686671012 0x15d42be88270f92) (w 0xfe43d2817b0296 0x1d743d987e307fa 0x1c343ad879b070e 0x1c9c5b184d9108a)) (q (w 0x2ab434382668297 0x199e33e823d031e 0x954343c2e91681 0x2fc4b786671056) (w 0x96c4228aad04ce 0x2d8c386818f09b2 0xe6a333c387047a 0x20e412281c1003e))) (q (q (w 0x15ec2be87cf11d6 0x63c41582550aea 0x9161c3823d15da 0x7040de822100b5) (w 0x9141e2846c80b7 0x1c3442287710cce 0x9163938b630296 0x20344a5835514c1)) (q (w 0xd561c3855f0aba 0x141c1aa85af0379 0x1b8433e80c112de 0x1ecc12284130ab2) (w 0x63c12d88450eba 0x2d8c0a58aed0e1a 0x1d6c3cd8727047a 0xa2c53241bd870e)))) (q (q (q (w 0x28fc164808b0d42 0x53c37882b901f2 0x70c02180570cae 0x25bc3cb83550b5e) (w 0x104c2ac867d015a 0x96c422875d0f66 0x8f45b1870d031e 0x53e1c3875b0f36)) (q (w 0x5e40a783c50ee1 0x11b4379414f8e1a 0x6f40bd814f0cfa 0x1c343ae87b30296) (w 0x18420a5c72716c6 0x280443c414f93b2 0x1a84360865707ca 0x4cc0ab815102ba))) (q (q (w 0x6f63ad879b070e 0x1f82122c2b30475 0x1f2447382571062 0x17042db80ad0a36) (w 0x1a8443c80a1127e 0xb24145824501ce 0xe1c3788727037a 0x1edc386875b0f36)) (q (w 0x6f60a5873f0566 0x1d3c12bc27b1195 0x2b5c39383e50286 0x1bc412280e70d42) (w 0x1c343ad879b070e 0x6f433e814b0e7e 0x26412b872686ab 0x1b0435080b907ca))))) (q (q (q (q (w 0x1e6c1c3815302b2 0x4cc33e870d0eb6 0x27c47389ca8133 0x259c029872704f6) (w 0xd5409980990cae 0x211438681bd0cfa 0x57440282ba8133 0x21ec0508657099e)) (q (w 0x256c39388e7162a 0x17042de851b11b2 0x25c435083e5112a 0x1bc41e28b850ee2) (w 0x1c343ad879b070e 0x1cfc04c87a5108a 0x5ec1ac41bd8296 0xa2c1f2839904f6))) (q (q (w 0xa1c3508ad70e4e 0x19f43d286f110fa 0x1b041ff87e08577 0x209c3e4814d13ba) (w 0xf9429a85330d42 0x27c3a7825701da 0x4cc33e87a504f6 0x1cfc04c81bd0576)) (q (w 0x1d6c3cd870d0296 0xec204cc727070e 0x104427d414b8926 0x27c05c8508837b) (w 0x28448083968577 0x25c44f086a107ca 0xf143b883730de2 0x1d6c3cd80990cfa)))) (q (q (q (w 0x25bc1ff810886ab 0x207c15086a10d82 0x8d454d884913c2 0x2a7c3d287ad09aa) (w 0x1e6c37883c50ee2 0x1edc04c867d0eb6 0x2844a7410986aa 0x24fc350896f07ca)) (q (w 0x3d43d6815702a2 0x1e6c1e28a9f0ee2 0xd543db867d0eb6 0x5bc0e841098212) (w 0x1b0432b80670466 0x19f40848139028a 0x5be3ad879b0132 0x8cc0e7895d14b5))) (q (q (w 0x2a421aac0990de2 0xd6604c86f112aa 0x4fc32b806706a9 0x26409983590d82) (w 0x42433e875b0f36 0x1912033c16f0d42 0x4cc2e685750b12 0x27c4d387bf0632)) (q (w 0x42613b80bf09b2 0x5be3ad89010f35 0x50c09e8a350101 0x9dc0b789a70212) (w 0x1e6c3788adb0e7e 0x19c04f80990eb6 0x3ac021884c8103 0x170c09982bf0912)))))))) (q (q (q (q (q (q (q (w 0x14f42fc887d1406 0xf942e685c90d42 0x1e6c37885c70f7e 0x61c3a787a50342) (w 0x2bf43d684d5123e 0x27c04083c7046a 0x3641d0875b0132 0x195a084c16f00ce)) (q (w 0xecc0a38187046e 0x2fc13b816f134e 0xf1c084873f047a 0x19c06c809f0102) (w 0x1d6c3cd83870742 0x20639380678132 0x2a0204cc75b0f35 0xe7c1cc83890716))) (q (q (w 0x5be39188228213 0x6860d68b1d0cc5 0x28740b742378e32 0x22520b7c465099a) (w 0x1df40794355899a 0x25ec256435981da 0x109c1fe83f90656 0xde409f842a8737)) (q (w 0xd626d80348823 0x2de2213c2f31385 0x912236c2d910a6 0x12b64d9849381ce) (w 0xc7a01cc0390355 0x159c1314509809e 0x1aca131c1890b12 0x98615082b904c2)))) (q (q (q (w 0x9821c0c3810e11 0xacc398805301d2 0x98619f88a681d3 0x1e0211bc2370ee5) (w 0x2fc18745af87ca 0x250a187c277151e 0x110452242b5856a 0xed452945c38566)) (q (w 0xacc06c826f078e 0x12ba333c41b0616 0x1c0c386837308ee 0x132453344af8e16) (w 0xfa448484d90186 0x2e0434883ff0e5e 0x1b863bf8b890d62 0xcd427f8a291025))) (q (q (w 0x8f45b184d90a9a 0xf8c0ab83a10266 0x2a2c3c246f1870e 0x2192384c78d0dfe) (w 0x203414a88790992 0x1c661f1842b0bb2 0x1aba384c3bf0e11 0x2d243f74723878a)) (q (w 0x1c9e1e286d1170a 0x1efc3a7c0ad127d 0x16dc3e482b3128a 0x1dbc1c387270732) (w 0x20b404083e3078a 0x2092393c7ef0fe6 0x1da410b89e50912 0x1d9c3688a9f01ca))))) (q (q (q (q (w 0x2c845b183350d1e 0x20b41c3808101b2 0x8f41e2876f0fde 0x2d2451b87228ebb) (w 0x1d7411a80e5103e 0xf143b786d100e6 0x1fbc3f9808107c6 0x1da2391c82d09b2)) (q (w 0x1c9c26a875d953e 0x20b43b787230e5a 0x202c35f4723878a 0x1e02393c0ad0172) (w 0x15323bec78f0102 0x1dba3f1c3a1047a 0x1a1c2d948058782 0x19122d9c23d13ba))) (q (q (w 0x1a1e13b84d9017e 0x20263438adb0e79 0x1a7c0a187270dd9 0x5c4343873d01ce) (w 0xe642e0851b0b12 0xe1c3cc808107c6 0x19543bf809f0f1a 0x20243858b1d033e)) (q (w 0x17042c4853d0a36 0x2041c383e30732 0xef43c6877f013e 0xe62393c7990cf6) (w 0x8cc0e8480987c6 0x1dbc40287269063 0x82a393c0730e46 0xc8c427883d041e)))) (q (q (q (w 0xb341678283014a 0x1ac2105c23503e2 0x23241ff88890faa 0x3a2107c2a104d2) (w 0x1cc43c38419016e 0x83c32586ff0d66 0x1bac58e8a9f0566 0xf8c1dc842481d3)) (q (w 0x2222141c7730d26 0xa8404f832d0d4e 0x1ac45ba8690865b 0x1bac0748283065a) (w 0x1f0414e877d0572 0xa2c05283690706 0x82c58e82cd059e 0x27c0b640a5877a))) (q (q (w 0x1224412872e81d3 0x13e43bb88570ef2 0x1e120b6c6fd153e 0x2a5c0da86ff0b66) (w 0x1c442be88390732 0x6d61f1809f163a 0x273c37a8b2b152d 0x2a7c42b81b50e62)) (q (w 0x5b404f8229163a 0xab4164828b0efa 0x29410b822913ee 0x2961de820b163a) (w 0x146c343885d0d99 0x20454b85c10b12 0x29436a86d9013e 0x4743e540a5877a)))))) (q (q (q (q (q (w 0xa4c13383ad100e 0x1c4405f84d9151e 0x14f42c48387047a 0x16dc3e485c10a36) (w 0x7a20b6c09f152e 0x15fc27641b5831e 0xa0e04f85b283d3 0x123a156c4d11011)) (q (w 0x209c3e787c70526 0xe2c17485350a66 0x24e45b982a50546 0x4f405b89891196) (w 0xcb61f1809f047a 0x1c9c03987230149 0xee640086ae814b 0x1dac3a08277065a))) (q (q (w 0xf1c54d872d0eba 0x1d843b887670836 0x27c2d9875c8833 0x1a1e1598856891f) (w 0x1cb4366c915153e 0x106437d8b1d091e 0x1a1a20cc7610ece 0x23342f041dd83ba)) (q (w 0x1c8c20c448f8e2e 0x29603980a50e4e 0x16c220cc7230ce6 0x11c415384e304c6) (w 0x28c1338b410186 0x16cc55686cf0902 0x63c21884590046 0x136411e838702f6)))) (q (q (q (w 0xa9c54f8674854f 0x116610586610cee 0xa1c0eec16903b9 0x2d8c22c44e390fa) (w 0x82c32f84e30cca 0x138e145833088b3 0xef433784590ef9 0x29433584190cda)) (q (w 0x29639380730e46 0x4ec02180710c99 0x277c19c80ef0d6a 0xfdc38f86950ffe) (w 0xe1c0d8879b066a 0x1c043c1809f017e 0xef436e87950eea 0x8f413b820b0782))) (q (q (w 0x1d8c390813680e3 0x1c43b087650776 0x29411e87f504ee 0x772038c0730e4e) (w 0x1cb443e82871536 0x82c36641378da2 0x1c9c0388137161e 0x5ec12c4071814a)) (q (w 0x294a052c6fb163a 0x29041e34137885a 0xa54388872d026e 0xee20eec771012e) (w 0xd140768763016e 0x15f429d809704ee 0x10d450a84b88417 0x130c26484f308ea))))) (q (q (q (q (w 0xfbc1cf892b030e 0x1043b08769123e 0x1dc414a820b0e5a 0x146c42088390c5e) (w 0x4cc0ee85750afa 0x1063b38097046a 0x1d0413b832d0eb9 0x250c4dd41dd8ed6)) (q (w 0x1d9c0ee872d097e 0x1d9411a86d10ec2 0x56c0a686af0ee2 0x1c52020c0410d1e) (w 0x1d843b183c70b2a 0x2294210864683bb 0x1da4340819f0b66 0x15f454f895b0a76))) (q (q (w 0x1d943b380a50af6 0x1bec36881dd0776 0x1d8404f8041163a 0x203415689dc814b) (w 0x67c29a8767104e 0x56c0ac87650c8e 0x1d8404f80a50d1e 0x1c40208b1d0df6)) (q (w 0x1bf2020c7710e46 0x1c0437f86f502da 0x54c32040a5963a 0x95c29e8269033e) (w 0xf8c54b83870b82 0x776099809f02da 0x27c2d98a9f0f0d 0x2c7439887850ee6)))) (q (q (q (w 0xce4403871e8417 0xa1e26c823d070e 0x1de41c0814b0ee9 0xa1c29942ad8daa) (w 0x17bc32442878672 0x1a440ad81590eea 0x8f429985750e2e 0x99c0c782ac8673)) (q (w 0x136414383390f9e 0x2c74099823d017e 0x1c4020877d0416 0x56c1f78688850f) (w 0x77456f873304ae 0xa1c397809f070e 0x2c74099877d0416 0x77602083bd00e2))) (q (q (w 0x29419a815b0d09 0x1bf458e86ff070e 0x1c341de86f5047a 0x296038804103ba) (w 0x2b405c880b0d49 0x1bfc04f8387160a 0x77658e86fd0e02 0x82e1c38ae71609)) (q (w 0x27e440580ad0dd9 0x294a143c1330d6a 0x1f244ee87e107ee 0x3b429a8533104e) (w 0x1e4414380b9055b 0x82e04f81330416 0x2c1429a84d107a1 0x1d3c143c09f16e6))))))) (q (q (q (q (q (q (w 0x4cc10589790f06 0x2e459b420b963a 0x4cc1564339815a 0xacc0b4881a855b) (w 0x1f243f084710516 0x228429a8533104e 0x564358864907fe 0xab404b8691029a)) (q (w 0x1ddc3b987750672 0xef43be81dd0416 0x2c7409980a50782 0x121a052c0710082) (w 0xdfc19184b7109a 0x1840c2883c82d3 0x4ac0b14007800e 0xacc529894304de))) (q (q (w 0x1a403081ab1376 0xd3419240618782 0x277c24380070612 0x844030883d03f2) (w 0x8d40b480290976 0x1e54f83bd03e2 0xdec4a181bd02c5 0xe0c3e08185058e)) (q (w 0xf8c10785c680c3 0xa8404f87d5161e 0x1092095c2691192 0x175c02589af07ce) (w 0x120c4f6888f0166 0x1cbc32483ff04ee 0x1ac43bd87750ef2 0x12e15082690256)))) (q (q (q (w 0x1e0c3c382770659 0x1cc43c487850ee6 0x441e4804b0d66 0xb1c18b81ab0572) (w 0x5cc03081f71376 0x1264427883d030e 0xda41c1837f0646 0x107400384bd0972)) (q (w 0x7c41de877d153e 0x10405283c1046a 0x10603881330e46 0x30c1ff8a3304d5) (w 0xa8415c823d0cb6 0x7dc4dd82c70cca 0x213c41e818700c2 0x12e426a83230932))) (q (q (w 0x2a7c0038675097a 0xf0433882350cbe 0x1e1de866f0cda 0x1992025cb63054d) (w 0x19cc33a804b148e 0xef43378081153e 0x198433586770cda 0x1c8c020866b000e)) (q (w 0x1afa003c07300e2 0x67c05c865502a6 0x2b6c3858b1d04ae 0xf8c54b85c10a7a) (w 0x4cc04f83870f6e 0x1c33d80710efe 0x1e62020c0730e46 0x1c3b780410782))))) (q (q (q (q (w 0x12e1de878c8083 0x106003876f0082 0x19ec13b815b0fc5 0x209c38b87b680c3) (w 0x8f413b83450a6a 0x1dfa052c67b00e6 0x2b0435f83ff0576 0x13640308799014a)) (q (w 0x10439e82770266 0x1c4391867b00e6 0x135c0da4041800e 0x12a030c23d04ee) (w 0x106003876f0082 0x12e06980cf0939 0x18d2038ca5700e5 0x2e422480f114a2))) (q (q (w 0x2ce3c5881c814b 0x33e1f183e90d21 0x197415e83870f09 0x2c62069c3e306e6) (w 0x1fac23b82e108c2 0x1d943c187910e02 0x58e04d85ec8257 0x19b20b4c86b073d)) (q (w 0x27c54b41859702 0x192c0a382868357 0x7cc39441b58ee6 0x5c43468afd0642) (w 0x1aac1db803e837b 0x29fc3b0403f8d1a 0xfe0de803e83bb 0x11844b1889905b1)))) (q (q (q (w 0xef41df872d159a 0x71a0dec4ff08ee 0x1aa20e3c47708c2 0x22dc1d585c71506) (w 0x1cb41e28665159a 0x6f43988387038e 0x1cd439784ff08ee 0x6f41f1872e837b)) (q (w 0xfc39e87330e7e 0x245c2cf8918837b 0x118402782e50136 0xf8c1c381c683e7) (w 0xefc397872d0e62 0x29ec0fbc4ff078a 0x1cf439a830b0e7e 0x25da107c03f0e66))) (q (q (w 0x846092865d05e2 0x1cd410787310e5e 0xfc39e87330e7e 0xd2107c1bd015a) (w 0x22d419d87c906de 0x105c45b88b9057a 0x9a454187ff159a 0x1cbc39883e3070e)) (q (w 0x1994107872d077a 0x11dc27f81bd03ee 0x1cd439c84410e7e 0xd601f87330e7a) (w 0x10cc43a832f0d11 0x5cc26381610466 0x295456c84370c82 0x103c2de859f12b6)))))) (q (q (q (q (q (w 0x20456684770fd6 0x1184170838700ea 0x2c3c39786650e62 0xd420d83c30776) (w 0x1cf439a873902e2 0x6840394035807e 0xf8c0e3403f8e6a 0x167c52a41bd89fe)) (q (w 0xfe01f86f483ef 0x2b340d58b1d0c4d 0x1cc406c86f500e6 0x1cb41e08733077a) (w 0x118c39f8477007e 0x1cd439e80350dea 0x71c1e2872c807f 0x2041c384ff07c6))) (q (q (w 0xf0c399420f8e6a 0x199439e820f04d7 0xefc398420f807e 0xfe01f8665041e) (w 0xfdc1ff87ff0d51 0xfe01f872e841f 0x1ca153c95b0bf5 0x11dc01a8aaf0df2)) (q (w 0xeec33783870ce6 0xab601f81850786 0x159c36189650fb9 0x18c42f9815b01ce) (w 0x118c557817100e6 0x196417084770cc2 0xf0c0c28673055a 0xfc01a83c10fea)))) (q (q (q (w 0x56c25642ad8836 0xc8601f830982e2 0x13ca191c3c10d1d 0x58455d43258ea6) (w 0x192415980590fba 0x133c26383070ec2 0x15ec28b895b0872 0x5ec12082590abe)) (q (w 0x251c35b416188ee 0x2472042c085026a 0x94c265891f094e 0x78404285650afa) (w 0x5843b3877707de 0x1bea042c2951182 0x21438186fd06c2 0x21614a8aaf0782))) (q (q (w 0x1a1434881a10645 0x1cc03880850d2e 0xfc01a82ad0642 0xf0c33d40858eb6) (w 0x1e8c039876f0342 0x2143bf83c10e16 0x39c32a4085806a 0xffc3ff86be82c3)) (q (w 0x2c540b042ad87ee 0x19ec34f859f02ae 0x6841708563089e 0x5ec0b8804108ca) (w 0x1edc3bf83e3070e 0x1cc38587990f46 0x58601a803f010a 0x256c1f183551519))))) (q (q (q (q (w 0xc862be88390af6 0x68433d87090f6d 0x1e640b080410efe 0x1c2c3d1808500e6) (w 0x109c0444161806a 0x83428985ac8647 0x1e9206ec08d01ba 0x132422843398342)) (q (w 0xf8c0fd41e983d2 0xbc40d786a483f7 0x7ec09283f7027a 0x1c0c1de86fb0cba) (w 0x1982092c70d0dfa 0xfc01a8125077e 0x84433e412582c2 0xefc49186730cd6))) (q (q (w 0x6be1d08161077a 0xb640de82e101c5 0x13fc1f183bd0cd6 0x614071c67308ee) (w 0x49433e867308c6 0xfc0d780cd02c2 0x6be46789dc819b 0x2652108c93f007d)) (q (w 0xbc63b886c1027a 0x1e943b881a10f01 0x7f401b858a8677 0x1642bb85a9038a) (w 0xa1c3b0817b06e6 0x2b41d084690882 0x1a0c146829302f6 0xd458e833b09fe)))) (q (q (q (w 0x49406683bd1182 0x716108807302c2 0x4f435781a10d61 0x3441de8073038a) (w 0x494066803f0422 0x4943338766824b 0x33601f80cd077a 0xf1a092c15901cd)) (q (w 0x71606680d9010a 0x11445a481570925 0x1df427f847707c6 0x19ac0b88185070e) (w 0x23043b3817b0ec6 0x2d5426687e483fb 0x614545877c8423 0xd40b080cd03fa))) (q (q (w 0x1a5a19dc03f038a 0xe1c1ff80e7110a 0x3d453f86b7048a 0x1e9427f893f0192) (w 0x7f419d86730f0a 0xfc01a8171038a 0x2dca064c0cd02c2 0x14f416480ad0266)) (q (w 0x170414582b3127e 0x19cc58e81ab01d2 0x1ddc3d284ff078a 0x82c58b40e78f0a) (w 0x19bc58e80e9036a 0x24fc27f80ad078a 0x2140b887730efa 0x33406480e702f6))))))))) (q (q (q (q (q (q (q (q (w 0x3d601a803f02c2 0x19641a389431525 0x6941d883c50912 0xfc0b884ff0566) (w 0x181c04f80a102c2 0xe1c1f189a308a2 0x13fc07a817b08c6 0x33406480e708ee)) (q (w 0x3d601a803f02c2 0xa2c14a8b8f0591 0x1d2c15986830c92 0x11dc07a8185163a) (w 0x39c0bd846309fe 0xfc0b080cd0192 0x326066877d006a 0x205c352895f0c79))) (q (q (w 0x22dc14585d90756 0x6ac04f80e9101a 0x2c841f184ff0982 0x11dc37e8387037a) (w 0x32438186ff0e1a 0x3340b0803502e2 0x1f5c37340c980e6 0x26c2066c4770f86)) (q (w 0x22c41f5832b06da 0xe1c55c83950d7a 0x20e41df87830256 0xb8456c85f10b4a) (w 0x118c3ca874d0616 0x1fcc3c8870102f6 0xfbc19240e780e6 0x1a5207ac29504b2)))) (q (q (q (w 0x145c32680f5024a 0x2c74120857f0abe 0x11dc0738671159e 0x1cc0bd846302e2) (w 0x1dd43cd87010f22 0x3240b08035007e 0x7743b94035810a 0x1d8c0d0866e807f)) (q (w 0x68432d40858f0a 0x1aba064c6b70d5e 0x2a7c01a40e78342 0x39e07386a4806b) (w 0xc2c02040f58d6e 0xc7c024816e8257 0xb8423288d912b6 0x11940bd821082c3))) (q (q (w 0xf6c38e416f85c2 0x5f4299817507d6 0x96c18b81df098a 0x27c05f8081070e) (w 0x6d654b8080834b 0x170416182630ad9 0x5ec44a83210cf2 0x2d5a0e2c23d08ca)) (q (w 0xfa43ec41dd87f2 0x67411281ca83fb 0x27745398ad88417 0x1f5c45e421182f6) (w 0x278a122c4770f86 0x22212cc477052a 0x1f3c3e488d9087e 0x1d0c299853905be))))) (q (q (q (q (w 0xc5c2898a3b01e2 0xc8605f84d904b6 0x1ca192c03106ad 0x12aa19dc03504ee) (w 0x181c5478423152a 0xd1e01a85830bb2 0x14ac106871b0645 0x298419585450202)) (q (w 0x4060a1813d07fa 0x1324080890f0759 0x242c27a824f05be 0x1d7c122878b141a) (w 0x11840f983470fae 0xc5c1b984ff08ee 0x8f405f84d904b6 0x122413e4101806a))) (q (q (w 0x9f601a83b10632 0x156c07687d10c25 0x96c18b859901ba 0x2fc289823d09b2) (w 0x24b412940dd808e 0x161c2be8a8f04ce 0xc8e11e80bf09b2 0x25c1a286430a76)) (q (w 0xffc449434787d2 0x18140ac86b10c92 0xd1c3488943158a 0xd1e0b68b890ef6) (w 0x4cc0a18b831589 0x129410185a2869b 0xb5c13380f116fe 0x14f43e48319151e)))) (q (q (q (w 0xd1c2f185d70b12 0xc2c0b68041069a 0xf1c580877d047a 0x36405f833b00e6) (w 0x1104310825b062e 0x13641d0841b035a 0x118404a433b806a 0x13fc3bb87f108ee)) (q (w 0xf1c4f08b4a812b 0xd1e20d830b13ae 0x204c10b89c7058d 0xa2c4bd8ac50962) (w 0x31450684f51162 0x2c1c07f84770186 0xb5404980a3068e 0xe1c0f083e3152e))) (q (q (w 0x1f5c3e4860b012a 0x175c2ee8589101a 0x96c18b85e30bb2 0x13641d084410c42) (w 0x122401a8073047a 0x27d2062c4ff0762 0x2b1432d813307fe 0x3fe32c89430c0a)) (q (w 0x137c1a3c1c70d2d 0xf8c07f83c513c2 0xd5627f838703c2 0x33c3708a830845) (w 0x19b43f889e106e6 0x110431080c506aa 0x1cc11e8b01153e 0x13d2062c4ff006a)))))) (q (q (q (q (q (w 0x1a4406787d7052a 0x2544f084770c0e 0x25627f866d0eee 0x11dc0698a830d6d) (w 0x20e431684f5025e 0x28414a887906a2 0x2a7c03983a1006a 0x34e1f1838709fe)) (q (w 0x278406983470d1d 0x13fc2208621078a 0x13d2069c3e3070e 0x20343eb8a970496) (w 0x29a407f434787c6 0x19cc23b83470bb2 0x2541c383e301a6 0x110431084ff018a))) (q (q (w 0xec42448b0100e6 0x1e4142812c812b 0x2a4440f8233102a 0x2842e380ad12c2) (w 0x27841f181a30d3e 0x19ec156877f00be 0xec4580849b012a 0x188412d8073153e)) (q (w 0x17e01a84d90882 0x1dca03cc90d0165 0xf0c3ba878100be 0x25633683bf0cda) (w 0x2ce3be805f0cdd 0xb841b982950805 0x1e1441686930912 0x17c4f080730896)))) (q (q (q (w 0x7c404a877d09fe 0x2a7c3c640b38166 0x2cc3be805f018b 0x19bc1e1878280bf) (w 0xfbc0d388748167 0x1a52069c46108ee 0x196207fc67113c2 0x7c407f83c31366)) (q (w 0x19ec1e1879881ff 0x2c343fa80ff01a6 0x2cc1c38a9f00e6 0x17e04a877d00be) (w 0x254339846101c5 0x19ac1dd86710cfa 0x2a7c33d805f077a 0x103c1c98366812b))) (q (q (w 0x2ce2308477048a 0x17e02f83bf0129 0x21dc02487a9150d 0xb0c33c873b11fe) (w 0x28c2f985670a36 0x11dc1088a630126 0xb8411e825b062e 0x2d8c024c46502f6)) (q (w 0xd43ca870100e6 0x1fd402f8a9f0f32 0x19e449d40958f22 0x146c131863f0586) (w 0x18c410885f30b12 0x8f423b825b062e 0x1ca071c4d902f6 0x198454f867b0092))))) (q (q (q (q (w 0xd41e187f50cee 0x3fe02f8095155e 0x25607f8b0b0129 0x3fe3ba83c30cd9) (w 0x29aa04ac099012a 0xd7c229412d8936 0x1cec02d41a38936 0x157c01682e90126)) (q (w 0x38c2288293051a 0x11dc0bd86831346 0x13fc12d831708c6 0xb61c383e309b2) (w 0x96c18b82930c31 0x712071c25100b7 0xc5c0b78b130f52 0xe1c26c823d04b6))) (q (q (w 0x113c2cf41a787c6 0xefc3be41c5962a 0xd6c0b0862a8423 0x19740de86e905b2) (w 0x13fc1f1847705c2 0x3120b0c37308ce 0x1cc5b187850092 0xd437f87890ee6)) (q (w 0x69a024c3bf00be 0x1e8c03980c596c6 0xd43bf87af0e16 0x2a7c024809500be) (w 0x12d42b087dc834f 0x249c324896900ae 0x5c437e86830516 0x2d8c04a837309fe)))) (q (q (q (w 0x84423b803500be 0xe1c0de428588c2 0x5440ab86e0855b 0x12404a82ad050a) (w 0x1cc10881a7153e 0x108c3fc87be850b 0xb6626c83ff0186 0x1adc15c8a3f0475)) (q (w 0x784378869705b2 0x2d8c142877707c6 0x69c27f837300e6 0x17c01a8a9f02e2) (w 0x1261088049012a 0x54415c895f0475 0x4fc493864682a3 0xffc0618a270266))) (q (q (w 0x13d414581510d5e 0x136427f84a10da2 0x54626c8afe827f 0x12d446e8a3f1691) (w 0x544357881f042e 0x1f24408860b152e 0x4fc31186290c56 0x128427f812f1182)) (q (w 0x2c8441683e3070e 0x12436887ef0082 0x25402f8035078a 0x5843c240498422) (w 0x4fe37f87890f1a 0x25433b81610cd9 0x17c02486610cf6 0x12433980490cfa))))))) (q (q (q (q (q (q (w 0xb43394161953e 0x1cc45f83bd0cde 0x198433b80350cda 0x10433e866b00be) (w 0xb604a804902c2 0x12637d82e10df9 0x3202fc0bf1431 0x18241f9800d8022)) (q (w 0x8dc3c2401187ea 0x3600a800c812b 0x230438584610e05 0x87c0bb8ab0802b) (w 0x161c099897c82c3 0xa842f58265059e 0x69e377865482ef 0x119c0b085610155))) (q (q (w 0xbcc3e684268157 0x2dc178416187fa 0x1df41de8770846f 0x1bec1de86fe8477) (w 0x1d841de8772850b 0xd1e331870085b3 0x13c47e88cd03fd 0x7fe222882a809f)) (q (w 0x14ec07743518302 0x1640d743558b0e 0x13e04d804e835f 0x1f3c4ee80db04cd) (w 0x23fc2af855d104e 0x36e02c8277047a 0x1f4a1adcb1f13b9 0x1f440ef435f84ee)))) (q (q (q (w 0x15b439d886904ce 0x9dc11e825b062e 0x1e441a3876486c3 0x80c017852e868f) (w 0x146c10380ef13ba 0xa342e685890a7a 0x7341d788f30526 0x136405f809f070e)) (q (w 0x1e0c3ca87910eea 0x7a21bdc277047a 0x118c0e041e988c6 0x1f3c16b83188383) (w 0x8f40e687c70aea 0x73437f42d784ee 0xcfc1ab43198dfa 0xf343ca882b0732))) (q (q (w 0x6c40b683870c7e 0x1f3c04f8277047a 0x15f441c85750f92 0x13fc48541b19156) (w 0xf8c40484c90082 0x20e431781b10f06 0x27c455857d0a36 0xf0401680350882)) (q (w 0x5ec185823b077a 0x11fc1b141b180e6 0x164c0db843b0872 0x1f3c4ad850104ce) (w 0x15d42bd8045009a 0x96c18b89dd06b6 0x1160bd8277047a 0x10219fc3e71445))))) (q (q (q (q (w 0xbac21e836388ee 0x140402d8593067e 0x256c317863f04ce 0x15d42bd851b0f9e) (w 0x9dc11e825b062e 0x1dec1e0877502f6 0xe3c022809b0992 0xb6426c80bf099a)) (q (w 0xd4185823b0362 0x19a2175c02d00e6 0x1042c1847708c6 0xbac128805b04ce) (w 0x13341c780450136 0x5ec11d8277047a 0x2fc26c877b00e6 0xb418581b105b2))) (q (q (w 0x166c0e04045806a 0x27a4046809b0efe 0x209c475887304aa 0x160c2c2858707ee) (w 0x8f422082670766 0x1dd4039817b04ee 0xb6405f84d90782 0xd4016830b0362)) (q (w 0x2d4c1d641c1808a 0x2d642ba87c9075e 0x9460c684d900b6 0x13604d804d06b5) (w 0x11dc318833d0969 0x182c27f81dd06ae 0x6cc02087c912b6 0xd6c2ba857b036e)))) (q (q (q (w 0x134128808d13ba 0x2fc02281c1031a 0xb643ba877b09b2 0x9dc11e84410362) (w 0x8ec1e0802d006a 0xb2022c0730616 0x14ba0d8c0351152 0x954388817f051a)) (q (w 0x184c10185570196 0x17342c4851b151e 0x96c18b84410362 0xc2c11d8277047a) (w 0x2fc26c804500e6 0x1bf20d9c035005a 0xdec0b681b78676 0xf0401682770882))) (q (q (w 0x1cc185823b077a 0x17120e0c035008a 0xdc0d881b305aa 0xd412d84d90382) (w 0x5cc0f5864a8363 0x13fc0d9c8ab102e 0x2034020851b0bb2 0xf8c04f88090b82)) (q (w 0xd43c187730dfe 0x8ec1de83c1005a 0xc920f5c0730616 0xf3416a80ef07d6) (w 0x9dc12d809f0732 0x94640680bf09b2 0x9440dbc1b70ee9 0x160c2c3853b10e6)))))) (q (q (q (q (q (w 0x7040d882670766 0x11040f584d9017e 0xd40398277047a 0xc2c11d83c1005a) (w 0x177c0d941b1808a 0x242c317862d0a36 0x1bfc1f1804109fe 0xb401a87830ee6)) (q (w 0x8ec1de83c100e6 0x6c426480450616 0x6cc1c381b68367 0xf0401680450362) (w 0x6c60b68790808b 0x6ce1de80450f09 0xd403982770361 0xc2c11d83c1005a))) (q (q (w 0x99a0d8c1b3008a 0x8f42c4851b01c6 0x1140d8877681c7 0x1bc02a8040808b) (w 0xa0442884f309fe 0x1428085410a42 0x2dc05880bb0036 0x3cc07686ad021a)) (q (w 0x146c29d85470c5e 0x1c5c14a83e90afa 0x9dc11e825b062e 0x50c0398097006a) (w 0x258c3d24005805a 0x6e02287711072 0x15438688310cad 0x1dc4016804300b2)))) (q (q (q (w 0x25c44ba41b1808a 0x15f445581730362 0x143c083e50036 0x25c022803504ee) (w 0x1dca002c073005a 0xd1a00dc7750776 0x6b404281b38776 0x74c13f886d032e)) (q (w 0x155c037810f0206 0x21a428285230a7e 0x13241c48307115a 0xfbc19a839f0986) (w 0x2dc05880bb0036 0xc5c220848f01de 0x25c02280d904b6 0x14ec2ba87cf052a))) (q (q (w 0x1c5c2be88390a8e 0x9dc11e80050132 0x216016803500e6 0x9fc029893510d9) (w 0x14fc081806f03a6 0x21a408681110a46 0xc5c05b80bb01be 0x1f3c14a809704b6)) (q (w 0x1c5c2be85470aea 0x1d9a058c277047a 0x80c49a805906c6 0x2c41338207005e) (w 0xe241c5801f060e 0xcd41cf84c30992 0x96c18b844107de 0x15d43e78097008a))))) (q (q (q (q (w 0x8f438b857d1072 0xb401a807304ee 0x1404c80850036 0x1d0c0b981b0800b) (w 0x118405b813d03fe 0x2a7c3db89cd06e6 0x1143b8809f047a 0xb401a807304ee)) (q (w 0x1e0402287a512e2 0x7e414899e8037 0x7a2017c05906b5 0x1bec04f83e302f6) (w 0x21623b84ff0ec2 0xbc2d4808d00b5 0x9dc11e80b7027a 0x16c4138b5880b7))) (q (q (w 0x5d41b0405b8a6a 0xa8c15284c30716 0x4f44c488cb050e 0xf8c04f8277016e) (w 0xa3426182268163 0x1f3c3e382c31012 0x14d42998827101a 0x27c13b823d03be)) (q (w 0x216042804081bf 0x6741128af70415 0x1c4388419783b2 0x27c20cec28b1286) (w 0x3d435841b18516 0x67c29b881681eb 0x9dc0428766833f 0x114016803500e6)))) (q (q (q (w 0x5e4588839e810b 0x1ada0dbc09f115a 0x8f40db80b11002 0xb401a807304ee) (w 0xf8c3cf80450ece 0x4cc05b801e836f 0x2b1427f83730d6e 0x2a7c4a187a31002)) (q (w 0x27c0db8703032e 0x9dc3b387770d2e 0x11400d803500e6 0x6de2208621005a) (w 0x1544cb8ac30cfd 0x4cc07680f3016e 0x85c24484ae8383 0x2a7c16584fd002a))) (q (q (w 0x2b1402282b9082a 0x24e20f4c4410c42 0x39c0f5c0b7027a 0xa2c0e08ac503d2) (w 0x14f428d860b0e22 0xb844b185c10b7a 0x1cc13b809f07c6 0xb4022801b006a)) (q (w 0x39e0db84410c42 0x2dc2558af1029d 0x11dc358848902b2 0x2b1427f837308c2) (w 0x250c3bf88010896 0x1bf40cb8a9f069a 0x1cc13b80e70d22 0xb4022801b006a)))))))) (q (q (q (q (q (w 0x39e0db84410c42 0x56405b88dd003d 0x200456286af0266 0xf8c27f85150516) (w 0x1a3c37d8041013e 0x1cc13b80e70ec2 0xb4022801b006a 0x265200fc4410c42)) (q (w 0x2dc09e804d00b6 0x3d202dc277047a 0x198c3bd805b1002 0x6dc00f81ad010a) (w 0x6c01a807304ee 0x6e002802d008a 0x7e02283bb0ec9 0x11401a82770365))) (q (q (w 0x27ea042c073005a 0x2cc3cc40e78466 0x14d434e8a9f09d2 0x15409d80ef127a) (w 0x1ad405b80e70c9a 0x1e444a182e10c0a 0xeec0f881970d2a 0x26401a8277010a)) (q (w 0xb4039809f003e 0x1400d83bb0eea 0x17c23087248037 0x8d4302864b0f1a) (w 0x65c19789430466 0x1e1404a82e10dfe 0x1a4c36c803504ee 0x1dcc039809f000a)))) (q (q (q (w 0x11400d8763005a 0x7c0a58782803f 0x1ff438840858036 0xdc28e40b389de) (w 0x11c07885770a66 0x8042b840bb8176 0x4a43c584ab096a 0x161441387d70c16)) (q (w 0x1dca073c4770b06 0x1e343c2878f03f6 0x1d8c00f8783010a 0x192a042c0450036) (w 0x4f40a386b3147e 0x1434986d9010a 0x6c016801f0f06 0x13c06e8320800b))) (q (q (w 0x136451d823d04ee 0xcec383401b817e 0x176200fc005005a 0xf9c16f888b048a) (w 0x7c00d408588c2 0x1403980350882 0xb4042837308c2 0x1cec1d188068037)) (q (w 0x11342bb828d0a66 0x2ac2d489950686 0x6c0d680590d06 0x136412d831706e6) (w 0x13c2308477017e 0xd411e8277000a 0x14d200dc02d00e6 0xa4c146873b14b2))))) (w 0x1a0c2d4844d01e2 0xc5c0d6805902f6 0x13c23080bf04b6 0xfc23d04ee))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1892438),(3,16174153800),(6,131956026753228),(8,1080987620459790493),(10,1080973873006846025),(11,80273342496881),(13,571966988388268335854114119712),(15,174245343343117008001166374692016682696729),(17,3984960646211910934569),(18,316950433158348394484891820073),(20,130303940436134),(22,1892376),(23,2048704126141471433017952345178132),(25,84627500849881825581146119),(26,1892406),(28,1035927981531652233),(29,1540298698364862486),(31,117661167444052),(32,917576),(34,1892553),(36,900812291229392936),(37,1080982120351064196),(38,250080814852701494674316247045),(39,250085952898128837037720281093),(45,20771337619650504671431755893536186393),(47,963857185367072791),(48,31133566345106709893292054),(51,68175560089653),(53,10939588632),(55,1207024624592855044),(56,10469187605),(57,52),(58,6235476935654773530676),(60,34712091304463106746803237062709643074433423155246),(64,8322211925),(65,8783169755489636329807197258555433),(67,130869245464505973024653331),(68,29961965646353279914391515904291907012083186728964),(71,14942245541958624911366),(72,124824616379946375282081811),(74,963817604156563481),(76,1015904),(78,132502024085661),(82,5679465925228301917979820635136008),(83,20771337599837721755763337266649415684),(84,10470228117),(87,14647012049144898576388),(88,170158797699017585292819413457461854806020),(89,2596457951153457424546301806321684),(93,19608222506518760147207117344480632839),(98,228690521908490297952575811903090518827049),(99,824242854582845526),(100,60452120836452627115221022),(101,14499438108649850052614),(102,1032480683002429799766124101668),(103,85770296369245),(105,309519165702374335941498544157),(106,279805582112943788293202976836),(107,1022576255735460068420940685367),(109,2393574419183758345369718553321497),(111,170158797699017585292819413457461452128260),(112,19608222558516474107553972157595983892),(113,4828281496273603391285619981250009828396515332),(114,96767896166553),(115,549947981279030643994673242729971337068597),(116,316950432567971496792972238873),(122,7379454321086194499609),(125,12617964804669589348377),(127,6443139096),(128,21101823839365063213483939520438664612446566883353),(130,8191196629828961018006),(132,841831266642862133021270769670),(137,15099961385),(138,8117288054694178029629),(142,84628312538155611974737940),(145,2535581006341135292618279110483997),(146,100616186863761),(147,132503836049565),(148,7708078259142072977998141316309037),(149,1646704),(150,127008694198462),(151,1080973870121197640),(152,72544035679055238495723670),(155,15100993697),(159,594275902587000926664343068745),(168,12618009843415648755743),(175,88520954478620),(176,31435650370187261385031688),(177,2150158270771006118239077379776518),(178,421967749017621098016838501415330152333316),(179,548888),(180,1481734860644581396),(181,222108194734179),(182,309514329482587029066073153561),(183,30528513220555479965835284),(184,1966243),(187,260006968958434673766584275581978049429512),(190,1866197110795156478848429577150484),(193,10773348923201055662084),(194,12281610264),(202,2393579370943952389391112223268871),(203,15503581353),(204,3300651863796167059305211869282711465090924548),(206,93094261763301707958624281),(207,2596428233036137888995816209809425),(208,3726625148993387438105),(209,127007620456614),(210,17614218270899345079135987768102297625),(211,8855337954478413062225),(212,1035923583082487942),(213,102763306790158905553362969),(215,2048704126141471433017952814964756),(216,11811659809),(218,1531277205459083284),(220,316950432568012044034971533332),(221,114852675792889670980509756),(222,37783101282034714451525705),(223,224307217989731),(224,693295083957529309346967789588),(226,17282012708762051217952512947041632273),(227,316950433158339382339848257609),(230,26297272838395678129823769),(235,37480611401557445557133340),(238,12618104424505784590358),(239,84627943648308485461057558),(240,4722929479556069236765),(241,250093206342352544623625445398),(242,126035128849273411609174061),(245,1967621538213623217330177058218004),(247,911162558709700129463510368301),(249,2292179710790080342458666601095173),(250,693306874489548243302999048212),(251,125732454672496590512660497),(253,37783101282034714451451936),(254,316950432973853920605495361565),(258,59485224696296771090072243376925253698),(260,123706870636703),(262,14647043593583743614985),(263,819708464871432246),(264,1253500),(265,132503768899729),(266,131957436235919),(268,14610298719827592028177),(270,221503179748899274914430253670477879878238814957780996),(273,33853833920188962826453008),(278,102266460979345),(280,267426484357436314166170918985),(283,46527036725619318579226839050715652121),(287,11363464597822077575188),(288,1032474637598514405937420509204),(289,124826203092707527279206455),(291,1032478869355378394698168442901),(299,1866192158127567035286769849516052),(300,63145550647121569770728624058783793181),(303,1022571721747150195295640870967),(304,14020102025499227299909),(305,8782575543664582236356120462827556),(308,819741999438700567),(309,100065826570294),(312,4427119891651573693960647503465179189317148693),(318,314442176975059410590899399942193212227609),(321,255046176605932330365764313113),(322,92364748685352),(323,2535541386515820107624435880763414),(324,262474421489152474352848510994),(327,14020102025497213886493),(328,419245489656327940694835022077740082954246),(331,114852675792884723244965917),(332,262470492369558262365773406226),(335,100617059303574),(339,107901241469467436509331485),(340,31133566520768538924982345),(341,105014904504479),(342,37783101282034714585768009),(343,12282331286),(346,860291443549528221),(349,2393557092255555536858890199359513),(350,316941969976585268889523978260),(351,105015642783906),(353,93091900048575593386975273),(361,484618917385840316845448570179328858570756),(362,1878101108091347026),(363,69818676199052617668010009),(364,5772050504),(374,30225949719762040749342724),(375,11953940565911115702276),(376,5679569912795326975003275311652886),(382,108203030288100962368938063),(385,4056697347989499991146586102374425),(386,693275741587137331949891428374),(388,131956496326813),(391,160630891486083492514140404995917533618196),(395,1491011),(396,529889114281380988619269144601),(397,6653432566578965862610439078215684),(401,71116233338163040190516970968620146708),(405,15053020595190753755202),(406,1393940871747597633541311275476441986647711769),(407,1013406684859875485),(408,316950432383504056055675256852),(409,84626873593024926529536017),(410,37782068178775651660480541),(411,106390195055573523063545936),(412,4575175376384026812441),(413,1040424429165404185),(418,84628017354219986402648089),(420,7261870192367526728186649626689543),(422,52594508882369754513547289),(423,7261914762440218286556985017573444),(424,2109620688359892047141657764855813),(425,15089733919008555704326),(426,11474127029171845758984),(428,8296198800612104815408404765024276),(430,124825649582289029129879566),(431,292172589650934328110566522900),(435,69288605738235661944777549606474555445),(456,31133566511758590756855849),(459,1967626492090101650069814245589012),(461,67797767510161628064445292593648517152),(462,63140865368410444705342629295335899156),(466,63140865380791356107833936900438474781),(467,99135717629532080812924953),(469,316950433342788805929654804505),(476,118210922348574),(487,10404391531424638009371),(489,55313743300193731605635095),(494,1032480683002407281767987314748),(495,583944149899419076058556067327289436848148),(502,2150190453584401461496005454520324),(515,32702415023542671729326765595770447552288632881182),(516,107598198429891477224464425),(519,1032479775865302696978226421780),(520,106390195001530327400439825),(521,3800421132487614603289),(528,1085468126785847441),(535,1013431976714698909),(537,96218610172064),(551,126034354072506568654004260),(564,876630),(565,111230030418220847813369929),(566,2596457946922069675622585380544585),(569,107599010140683813456879657),(578,123707810111599),(583,309501936738399741272404402184),(584,1648378493358686254),(585,8855261406482243256477),(586,123705931063453),(590,131951194325124),(591,1080995317645164718),(598,8855450565912930025629),(601,911162558709700142109169156143),(608,11274756136),(610,1764750391690421847569785285713940),(617,12655015938597054988338),(623,60452046941382794595967026),(625,467980025088201808371366789140),(626,1085471425857601693),(640,1751936540138848260),(641,1032480683002335199981673553940),(643,1787965337157812228),(644,99135754491495030840303621),(645,124824616366432827151122451),(646,1823994134176776196),(647,1842008532686258180),(648,9924825742699498405954),(650,316950432383504056055876722708),(652,103065649051639340012576797),(653,3547445),(655,8296198800007900205062366265868313),(658,15089778950056423038980),(659,3514641),(660,3547409),(662,1751958533056086060),(663,262474118076930293647676858374),(664,767558491468895913001538101270),(667,2892057),(669,3514649),(670,3547417),(673,3318043),(676,3547421),(677,16040517807),(678,72543445085964416449945650),(680,7870337527507329603326250598998020),(681,3252517),(684,255041944922841821394422276118),(689,309515538334606165947242061853),(691,3547433),(692,14352044320389790793794),(693,15053466460350761779266),(694,1783483730447679532),(695,14794766178158820032578),(696,1819512527466643500),(697,1603340298196131876),(699,2109568691251538389290972765929480),(700,84628017435285879810891796),(704,7379409246058533036055),(708,3547447),(710,1711438235534450780),(711,2596457948433190047622982770532388),(712,3252549),(715,255043456596755788029891911700),(720,117661167190113),(722,3514697),(725,80273342496868),(726,14610298737421724516418),(727,68176231243805),(729,255046176605932330365764313108),(730,80273342496852),(732,126035239624311246548402236),(733,96768365985831),(735,12282364064),(737,12282298471),(739,35666780080896418227863572),(741,31435871731117794429165575),(745,12618036865013211799574),(746,80273342496892),(749,107600485839676213861982281),(751,3514721),(754,963850593599782998),(755,819735405523927094),(762,2089338279360887753965761592606728),(764,3481959),(765,128150748948012475185659933),(767,38690238296525518076616724),(769,1035908187637710950),(773,3481969),(774,12101573059248096878609),(777,51513548157273642612160143723340152838),(778,684627416702812184),(779,1008886589873487968),(781,60449501097045838700929049),(782,13208332683068834390054),(783,309519165997544756919897989124),(784,1335398),(786,732891031327367257607480066073),(796,309519165702428384634585186336),(797,1032499118346361608775479500841),(799,93694961005834405560000519),(801,106390194929469984247898137),(802,6288309596557604094091367461077012),(809,2393557092255555536843496365391880),(817,30528513220555479965835289),(828,11363757331797856657444),(832,13134545706772720951337),(833,316950433158339364745715818537),(846,1032472521277227706945060118553),(849,255046176163273525740431646761),(851,26296424243129542303227924),(854,703187724824897537175839735820),(862,12544348975607361216585),(867,732891939054826197901163962393),(868,983027758704023976658423955460),(869,11437445230550093045801),(873,2109625640724585885447466298687510),(875,309519165702428384634584989728),(877,107598567378292548068548676),(879,13134590742770001485897),(880,4868169541082567313574586942652469),(881,2089338279360887753966861708214294),(889,1182079708474409180565062106234448201705005076),(903,14020102025497415475260),(904,11363464595622852763668),(905,2535563671855448907461402672087084),(907,93091900048575593386844185),(908,316950432567971507787887018013),(910,37726193083782838176524747067227447267253280931865),(912,557133470204793211978827366450),(913,10268573768),(917,462804790492092631454458246583918480490502),(925,2150098843603716459575852614696964),(931,31133049971391631775154196),(935,1499159),(939,1843359),(941,1843324),(943,1032480683002407281767987511332),(950,14020102025498287923291),(958,1753212),(965,14020102025498287628341),(971,14647106643980540108804),(976,102762421292397422382063641),(980,14647097636781151133702),(984,84628017358716988490416135),(986,8296352310013454361379438493581316),(988,12618036868861838114889),(989,12618036870511105556559),(990,128454456228028567125663817),(991,12618104422856248696854),(992,12819202210),(993,3416421),(994,93090424327067394069930009),(995,11363577188362450542617),(996,3383639),(999,3383607),(1000,2547993),(1002,292179541232660548004851425302),(1003,3416445),(1004,316950432973853927203907534880),(1005,316950433490412303613394911264),(1006,732891031327367257607949852680),(1007,255041945365640239257001074710),(1011,99135754491495030840434705),(1012,2596457951153642117196160751599696),(1014,12752125985),(1016,5637734424),(1017,10268442696),(1019,31133566511758590756855830),(1021,648586522572103705),(1023,1818783),(1024,1761439),(1025,2596428234849711257023324615229513),(1027,1860051524471373874),(1028,12544348973407935283220),(1030,3416405),(1031,69121965391603185937408012434232778777),(1033,88520953937948),(1035,106390195001530327400390673),(1036,12819202132),(1038,262470492037476332793191841836),(1039,11812462745),(1040,123705729663118),(1041,32039670540121858879045636),(1043,3416373),(1044,13023653535211940134932),(1046,10268360776),(1047,2924885),(1049,316941969718299323909473042461),(1050,824255499704991901),(1051,316941969902766764647575191572),(1052,3514709),(1053,684600475916083224),(1054,132502493888648),(1055,15503163504),(1056,3383655),(1057,2941285),(1060,132503903215776),(1061,10939973686),(1065,3121509),(1066,2531625),(1069,2596405950115430860254854288506888),(1071,102762421323924269040902169),(1073,316950432568012042933312421917),(1076,14647012062339038109700),(1082,37783433354946641343717405),(1086,1085468126383177885),(1087,111527244034444843116969992),(1089,12617996332616766767159),(1091,1080963974516547638),(1092,12818235422),(1093,106390195001530327400783904),(1094,1949879),(1096,96767896182941),(1098,12544240884268099321929),(1101,940937193274485735809490583572),(1102,104466222407837),(1103,132503970381999),(1106,900819986737045558),(1112,15089819494550180372486),(1117,38690238400125903974064148),(1121,14020102025497214083132),(1122,2596428236965589709276756016758816),(1123,2596428236361126799469441429405728),(1124,126456051982423),(1125,227806659927695028712764522516),(1126,2531609),(1128,89467041415934979422363686),(1130,14429093912),(1131,93090424309049696622772249),(1132,3481929),(1134,900799097895395409),(1135,756683907134595081),(1136,2596388617443280760446016137887752),(1141,3481897),(1143,10367601642015057035286),(1144,215427259092119380839597547540),(1145,215426352397754669868924583958),(1147,105015642390558),(1148,12751183921),(1154,114852675792889672457035836),(1160,711616575517941783),(1164,99136086640987943144554504),(1168,14315123807345938309124),(1169,5772050456),(1170,12544348967910376710169),(1171,103364965957777),(1173,12544348966810663755796),(1176,12752101536),(1177,12581147876616525348872),(1178,252559716987521837668862312452),(1179,2109568691251538281200733216997384),(1180,227806659411186194648897077268),(1182,227806659411186194648897060872),(1183,1499286),(1184,15975024496765919461384),(1185,103915527094429),(1186,1556575),(1190,108207679151342560238952546),(1191,31133234447846165530722324),(1192,2535581006341135292618278774939677),(1193,13171227487801616531464),(1196,881445952805698026144964837385),(1197,3481957),(1201,12544240884268099248148),(1202,8855121781692070961176),(1205,1013406684725657759),(1208,109959484973125),(1212,963862685005815845),(1213,123314603042287727034376258),(1216,3023129),(1218,14429905055),(1219,84627943571735746252578835),(1220,1866192152083048680728461419159572),(1221,38689205305893833794650132),(1224,103365905473693),(1226,84627500849882925092773910),(1227,88521222373392),(1228,767558489956262898957153460249),(1229,107599010140684363347304516),(1230,62127776276547),(1232,208915800088636),(1234,7261914757906635710466344683380773),(1236,122609975590942),(1241,123706400850077),(1242,122609975918622),(1244,13134568226422474448964),(1246,1004420926617862174),(1247,99135754491495030974652441),(1250,99135754568056224505602065),(1252,2109509262572796317214229072609288),(1253,2109509262572796317218077564633096),(1256,13134563722822712729673),(1257,767558489734897463723427094553),(1264,92919605469337),(1269,2941239),(1270,153521491862174761383691993096),(1271,108202919607636520111366182),(1273,2109509262572796326225276819390472),(1275,132503634845858),(1276,88517128732700),(1278,2596388618047743670253330725240840),(1279,819708464737198134),(1284,108202698242201285109932073),(1291,16174792879),(1294,107599010100150317097787465),(1298,15975623494759893843988),(1301,108203214796074095909396553),(1302,2596452998183968788183682002452502),(1303,8191111026797129162792),(1304,5756068766866458976280),(1311,89071113445521),(1312,1761463),(1315,15436538024),(1316,272378244514564324466885181462),(1317,846778995399958673),(1318,31435871731103500307996679),(1319,122056663621789),(1321,1818807),(1322,99136086640974748669124625),(1323,85765463941141),(1325,792729202801746073),(1327,2150173130585465956269840052797468),(1329,107598567396306944564469796),(1334,93090424327065744601137181),(1335,130856984756383),(1336,14647165178680061501444),(1339,93696104730988573517668377),(1340,106390084321065885143474208),(1344,262470492295739760873408970758),(1346,31133566520765789206003734),(1347,14610330271413866733609),(1348,126035018231857714196570165),(1349,309519165702428380786294431785),(1350,107598235323386772274618404),(1351,11437373172956055117849),(1357,132503433453728),(1358,128457186454244464937205840),(1359,1974503),(1361,119688268305299409180672066),(1363,732891938021731965830582026257),(1368,732891938021731965830582009881),(1369,4103511359879034376757657827126801516070387756),(1378,103365435736224),(1379,69519950026403262925840521),(1381,148569731631237256790002532360),(1383,1008889885857849365),(1384,12617964804669790674951),(1385,13134550211474074664996),(1387,85772108210197),(1389,16107626665),(1394,12102005421855090442248),(1398,31133049957871486172020743),(1400,900799095948648457),(1402,6247705145133938837241673724141572),(1404,824251651414270105),(1409,316946806011927639830441492502),(1412,108203030288100962167349295),(1415,100062001168438),(1417,215426352508435134311181918215),(1421,54977594884112),(1423,11400340052877007552520),(1424,92363808899096),(1427,12544240880419607224340),(1434,84628017358716988960219143),(1436,732891938021731965830582026247),(1438,1080990361453142057),(1439,11437841569857290018857),(1441,108202661339699891323461673),(1443,93089354384380972715114501),(1444,900805693085909013),(1446,100616858026146),(1452,93091014622876103441031209),(1453,10773348923201055662093),(1455,8486403073003550941265),(1457,92362802389045),(1458,711652309847171095),(1460,1080990367828746281),(1461,12618036865012607639574),(1462,8486204919017993150497),(1464,841892317396752661897848201236),(1468,107598382910852910686052425),(1472,12282175572),(1474,1085468126383153305),(1475,10268442708),(1477,855779597584957597),(1478,1013414381441269917),(1482,99135754595081671299113028),(1483,1531274456545263635)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570120 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5434d815b1589 0x24d2042c0730516 0x162429e82670066 0x2684059862f011a) (w 0x7543ca8707010a 0x96c18b844108de 0x2fc26c8277047a 0xb40028073006a)) (q (w 0x39c18883dc8067 0x14342ab86130b06 0x3c407680470196 0x118423b825b062e) (w 0x2ae11e8277009e 0xb7c26484db0e39 0x1f5c1ee8129120a 0xc5c29a8533104e))) (q (q (w 0x118423b827704b6 0x3b404680aa8167 0x2fc26c82770166 0x80c29740ab803e) (w 0x3b429987cf04ce 0x8f4001808d06be 0xdb403c400384ee 0x2b4405d803b0dbe)) (q (w 0x80c3b6893505f2 0x1f24547826705a6 0x14cc3e187d70f9e 0x136412d83170a6a) (w 0x13c2308477017e 0xee00f823d04ee 0x160c07387c312b1 0x32c28685570c26)))) (q (q (q (w 0x3c40768047049e 0xa4c14680030076 0x6c00f80330156 0xc5c2208461009e) (w 0x136413b823d04b6 0xd40168005017e 0x11dc03984a102e2 0x9dc30d87608007)) (q (w 0x114016803500e6 0xe001801b800a 0x1400fc33b0059 0xee00187030067) (w 0x9dc07688cd0e21 0x1e604f8776809f 0x1405f8073009e 0x1a5a055c035005a))) (q (q (w 0x1e4405582951366 0x12840b8803b0e06 0xf3a01dc00300e6 0x1b241c7850b023e) (w 0x150c262817902ca 0xc5c2b6857104e2 0x62454787c904b6 0x2fc26c87cf04ce)) (q (w 0x1dea055c277047a 0x1cc11e8807070e 0x37601a800509b2 0x5ac1cd80d707e1) (w 0x141c286850f0ba2 0x5e4278847b011a 0x13743e2878b009e 0x374055828d0cf2))))) (q (q (q (q (w 0x178c38b82c30c7e 0x14f441387d70f9e 0x16407885350a66 0x1104001801b0076) (w 0x9dc11e825b062e 0xb400280bf09b2 0x297a001c073006a 0xc6c1c6891905e6)) (q (w 0x5ac2c9824305de 0x11ec046850d0a02 0x1e2c388817909e2 0xa3433c84dd0f8a) (w 0x2364161863f0156 0x14e441387d70f9e 0x96c18b85350a66 0x16426c8277047a))) (q (q (w 0xd04177403b88ce 0x2364305860d096a 0x35e110837708ce 0x1e2c278847b07e1) (w 0xa340a480d70c56 0x11ec3f440d789ba 0x58424885ad07ce 0x90c1c680d706e6)) (q (w 0x18042e8816b0b26 0x141c28685010a9e 0x2a3c31f82a30196 0x8f412d83170f9e) (w 0x119c02c84d904ee 0x26c04680bf03be 0x13740e9803b0af2 0x24642b489208197)))) (q (q (q (w 0x134a06bc16107b2 0x1c3c28683ad02d6 0xc6c1f882f9071a 0x37627885930b9e) (w 0x6344df84a90385 0x35c06e850105f2 0x16743c584f108f6 0x137406586230aba)) (q (w 0x8f412d8317051a 0x119c02c84d904ee 0x26c04680bf03be 0xc6a065c03b0af2) (w 0x2a1c2c8850705f2 0x1cec2ae859d0386 0x9dc12d83170156 0x2ac206bc46700b2))) (q (q (w 0x87c0ba82c310aa 0x2c7c38b40dd88ce 0x23406b40f1812e 0x32c2bc809b03be) (w 0x16407880dd0076 0x1e7c11e8277017e 0x1401680350882 0x2b1201dc00300e6)) (q (w 0xf7c2be87c70516 0xc5c3818777013e 0x2fc26c827704b6 0x4cc0398171006a) (w 0xb4002803b0f3e 0xf1a01dc4a10006 0xe8402280cb81b2 0x191206bc02d000a)))))) (q (q (q (q (q (w 0xd9c1ef85830afa 0x96c18b809f070e 0x47e05f84d904ee 0x2cc57880a50d61) (w 0xa2c4a182330eae 0x2a3c15082c9059a 0x65c250817104ee 0x29623b8461023e)) (q (w 0x160c413819d1589 0xd40398197014a 0x4cc2508171008a 0xec01680050006) (w 0xa4c38e40a581ae 0xb5c2db83eb07b6 0x27c1c38b27038e 0x2ce13b825b062e))) (q (q (w 0x29404282d70ef5 0x12840b88073006a 0xcc06b802d000a 0x106c05986fc8067) (w 0x14039802d006a 0x21601987070076 0xdcc13e841f0201 0xcc38380850e02)) (q (w 0xb401a807304ee 0x118423b8003000a 0xfc42c640338076 0x256c303862b08d6) (w 0xc9c19485730f86 0x234283873b0ba2 0xbc078828d031a 0x1a0c06d80dd009a)))) (q (q (q (w 0xcc02c866302f6 0x96c18b803b08c2 0x2fc26c8277047a 0x128401a802d000a) (w 0xe00d800300e6 0xa4c3e7852f04cd 0x13c29982a3054a 0x4ec0fa80bb06be)) (q (w 0x9dc11e807b06ee 0xce352863d0e0e 0xcc120879f0155 0x1c44149828d09ce) (w 0x7d429a8533104e 0x2fc46f80f109b2 0x1922019c23d04ee 0xcc4f6809f0276))) (q (q (w 0x68c1be818711be 0x5405f82770882 0xae407a82a10942 0x126c27b4033825a) (w 0xbc37e403b8816 0xcd4342407b8eee 0x1c403d838702fa 0x8f41ea803b0022)) (q (w 0x128401a80bf04ee 0xb4002801b00e6 0x198c3cf81a48023 0x4743df403b84ee) (w 0x14d42e28323151e 0x1c1c20783df0b06 0xc5c03d803b0e06 0x136413b823d04b6))))) (q (q (q (q (w 0xd2c08a403b817e 0xf241e5800d09e6 0xda401982f30112 0x131c266842f075e) (w 0x18bc169843907ee 0x38c2d385cd0be6 0x56c23b805902f6 0x1c43bb86fd0ef6)) (q (w 0x22c04f808d0136 0x96c18b80150076 0x128405f84d904ee 0xb401a801109fe) (w 0xc0398005008a 0x70456240038036 0x103c19a828b0a6a 0x9dc11e838705ae))) (q (q (w 0x12840b889b300e2 0xb401a80050006 0x3600d846100e6 0x4614a8135009d) (w 0x5603886910d62 0xe1c00683350d2d 0xc4d98757002a 0x2fc0398277047a)) (q (w 0x142508171006a 0x262001c0d7005a 0x360028003003e 0xb7c2cf87c314c5) (w 0x141c2d6808908f2 0x1f3c3e4863f03ba 0xdcc26c825b062e 0xbc200dc46102c2)))) (q (q (q (w 0x2d6410b828b1322 0x14cc2ae85750fba 0x78c04686a10036 0x164017804d02f6) (w 0x1ecc3d2800d0e1a 0x8f400180990ee2 0x2fc022807304ee 0xe01a802d000a)) (q (w 0xc3bf400d907e 0xd4039827702da 0x2a7c002802d001a 0x6944d9870a801b) (w 0x1ebc3cc877f0a9a 0x9dc11e800d153e 0xd401680050742 0x110431080730006))) (q (q (w 0x102001c0030082 0x1d8a002cadb0942 0x8f43b083bb0e42 0x19ac002872d04ee) (w 0x161e080730786 0x361c383e30729 0x6e1588931055d 0x165c4a786f5015a)) (q (w 0xc523401f813e 0x1bd421088de805b 0x4f404f832d127a 0x1c041f183bf0cc2) (w 0x1c0c35282e10776 0x1bdc40080730dfa 0x1c1436287070982 0x1c3425080070006))))))) (q (q (q (q (q (q (w 0x15f42968550805f 0xf7c0c9804905c6 0xa3414988f30e8e 0xc641c38067013e) (w 0x1c1c26086f70dfa 0x2fc11e84d70616 0x1c14019c6ff05ee 0x1cc25080070006)) (q (w 0xce0198072806b 0xb601a802d0de9 0xff41fc8a1d0409 0x16f4154884112b6) (w 0x1c0400683e30b6e 0xf0c21884570092 0x198438686fd0e06 0x1c1437b86ff005a))) (q (q (w 0x1284003830b0006 0x1b1424a402d805e 0xfbc00f8072805f 0x1984386802f0d0a) (w 0xc38281550786 0xeec37f401f8dfa 0xf0437d401f803e 0xcc37a401f803e)) (q (w 0x2494342815b095a 0xe1c1d785c5101a 0x1bfc05c84d505ee 0x1bec1e183bb0cc2) (w 0xb400187050d8a 0xf0437e801f0d4a 0xfdc517401f8e1a 0x2272017c01f0e02)))) (q (q (q (w 0x78407486850516 0xeac35282b900e6 0xf8c01788031642 0x13541c3870d09fe) (w 0x1c2c00187050982 0x1bf400f8701005a 0x1a9409e8988805f 0xce26082a10572)) (q (w 0x4cc0e0853714f1 0x3a414580330592 0xf8c03981e1013e 0x1bf438584c109fe) (w 0xefc33085c30dea 0x1c0401786ff050a 0xc382802d003e 0x155457a401f8e1a))) (q (q (w 0x27ac4e9402d8a1a 0xbe26b81931612 0x10aa019c4551335 0xff421140359052) (w 0xbd41ae403b86de 0x1704317889a808b 0x1242a481108093 0xc3bc404d87de)) (q (w 0x1c611e8a6c80cf 0x1ee16688d101f1 0x99a042c29f1715 0x26c5a3408986aa) (w 0xfbc42f8784814b 0x8f438b857d1072 0x2ae3b9878f04ee 0x1432059c54b093d))))) (q (q (q (q (w 0x163a05dc73b1672 0xe7206bc29302fe 0x1cba06dc9b910a6 0x295c35882690022) (w 0x1d5c3b9803f0d22 0x1dd407f83bb065e 0x5dc2dd40118daa 0xb1c57882a113da)) (q (w 0x2dc00a829d1496 0x76436a834d04ee 0x37608b823d03b6 0x61c24480290971) (w 0xbdc1ff8a851492 0x10c406e89230186 0x764008877708ae 0xc2c11a80730f02))) (q (q (w 0x19c26b84a1000e 0x207c40083c68023 0x9bc1da803e8053 0xb1a06ec2b314a6) (w 0x4400a881909ca 0x200449186b1016e 0x1e0403982350742 0xc2c06e872f0daa)) (q (w 0x2442071c4a1000e 0x12242168a490052 0x13ec27c82cd07ee 0x1f0400886b08053) (w 0x1dcc17b80290572 0x115c06e872f01c6 0x1b5411a87770862 0x1284003830b00ce)))) (q (q (q (w 0x2dc03080728023 0x1ddc46a80030ef2 0x1ffa014c0110dfa 0x2dc206ec6b11352) (w 0x992071c827101a 0x72a078c1190236 0xb1a07ac1d1158e 0x10c409140f98452)) (q (w 0x11dc23640ff88b6 0x20b2080c3e308b6 0x456001878701fe 0x17ec08cc95b15a5) (w 0x20f4170845702e6 0x1e1c08a878d000e 0x2be434941158006 0x24fc0638065022a))) (q (q (w 0x1b643b9878f0f0a 0x5cc41e406580e6 0x256c019843b0f1a 0xb8422b89630b7a) (w 0xf8c00187870862 0x40627f8100818f 0x55c52d889f1091 0x10cc07a4115846a)) (q (w 0x16f407b895b0bb6 0x1a4c050839f018e 0x1e340398235022a 0xf8c17084570202) (w 0x36436c8923105a 0x1e1421883c30f06 0x1e3c03280030f0e 0x1f0c204807280cb)))))) (q (q (q (q (q (w 0xdd417087e70b3e 0x1284003878508be 0x1caa063c0030f0e 0xe9417d807f0216) (w 0x216c294880d0fae 0x178c2ec848d0916 0x10ac46288c700ae 0xde427f845d105a)) (q (w 0x33c063878d0442 0x574349864b0ee6 0xc3c3874902ae 0x19437f83c30f06) (w 0x20b203fc78f0266 0x1e0c250878f027e 0x31e3b980650786 0x25e420482e1054d))) (q (q (w 0xc3c3878f0f0a 0x31c3c680070dfe 0x31e03280730ee6 0xa842ae87cf0d95) (w 0xa6c02b82c90386 0x85c11c89f70c96 0x3940c7845f0db2 0x2e14398807316c6)) (q (w 0x1e1c36c878d000e 0x1fc03286ff0006 0x1e1207bc0c70d26 0xc3c386ff004a) (w 0x1e3c27f806501ee 0x9607b83c30f06 0x1a4c03f86d90925 0x19407b84a1018e)))) (q (q (q (w 0x1cc4012807280cb 0x2b403d402580ca 0x1fe41187a080cb 0x2ac39881371535) (w 0x1cc1e389b30d26 0x2ae36c830b0cde 0x19bc05580950dfd 0x1e3c68025000e)) (q (w 0x25634482950e7d 0x140a055c21b0965 0x1cc2063c29507d2 0x19f207bc26900be) (w 0x2fc027410b8ff6 0x50c14a8097022b 0x4760c582908237 0x47e1ac8b3506a5))) (q (q (w 0xcda018c0310a1d 0xdb4255412386e6 0x4b6275839e8253 0x1437d82830ed1) (w 0x1600182770ec2 0x4d652b8ad70cd9 0x4de3b589d10f3d 0x96c18b80bb0ae1)) (q (w 0x115c08c85bc8177 0xaf208cc96305c2 0x4fe1c383e307fe 0x2de20a4c4db0375) (w 0x74018414b88ae 0x1cba00ec31f062a 0x16bc350403193fe 0x1284003414f819e))))) (q (q (q (q (w 0x5860e8801e800f 0x16f2035c06b0dc9 0x23740d341658f7a 0x119417081c482d7) (w 0x5de006808082e3 0x5e632884110d71 0x5f63ba83ff0d61 0x5fe1fe84050d69)) (q (w 0x4fc1fb87ff0d71 0xc27f83730246 0x2a6c0ae8b5e827f 0xffc09c8737072e) (w 0x8d440f86b902a2 0x1e741708563003e 0xc2c001813f0f56 0x17642db87c907de))) (q (q (w 0x2841c3892b101a 0xf0c3c9413f80e6 0x1ae209fc003027e 0x5761fb83ff149e) (w 0x220c54484db0531 0x20343e481bf001a 0x17642eb80931162 0x2d8c5898123057a)) (q (w 0xdcc4648737047a 0x1eac24984ff037a 0x1e9c1c3807302ce 0x5741f1801f02ae) (w 0x1a644f083c30f26 0xc06c806b027e 0x1e7406287368247 0xf0c3c9812310fa)))) (q (q (q (w 0x1a640ab89e1003e 0x3640358073027e 0x1da2062c0030f4e 0x31600180c5078a) (w 0x1a3c09785190731 0x1ac1e289e11692 0x128403980d90006 0x5ec3b341238e46)) (q (w 0x2d2434782950662 0xb2209fc01f00e6 0x17041458589167e 0x2aa0aec3990a2a) (w 0x15b40b582630c22 0xa4c146824f124e 0x117427f84a10516 0x52430f4189847a))) (q (q (w 0x18bc00687bb09ea 0xf8c1c385c10b9a 0xa84032400d89fe 0x16242b386cb04ce) (w 0x1ea40518189001a 0x63c576815d0116 0x124c396823d16c6 0x59c3b5813f02ae)) (q (w 0x1cc06c800300d6 0x7c22e84a109aa 0x1fcc1f184ff0246 0xf1439180c5070e) (w 0x16b43cb820e801b 0x2b4305893f08d6 0x59c1cc894f0b7a 0xff41fc838701b2)))))))) (q (q (q (q (q (q (q (w 0x172c35d8a8080cb 0x13ec15082b91112 0xb7417180650126 0xfdc1ff83f907fa) (w 0x13fc1b9880301aa 0xe1c03984a108b6 0x1961f1800d018a 0xa540508a2501e9)) (q (w 0x225433f801f0b82 0x8bc35b80e50722 0xadc3e082b90d7e 0xe1c06c800300d6) (w 0x1941f1800d018a 0x356039823d04b6 0x16dc3e489450f71 0x3141c380a11256))) (q (q (w 0x1e8a072c073001a 0x2b42ac40f59092 0x2d8c22f818f00f6 0x6d404580f5003e) (w 0x17342e28567101a 0x13ec1fb87b90552 0xe1c06a80e51026 0x1941f1800d018a)) (q (w 0x156203dc073047a 0x22e11e801f16c6 0x28404589e10d2d 0xffc06182a9129e) (w 0x364001806b00f6 0xf8c00680c500e6 0x1e8c5c2869680f7 0x364001806b0e6a)))) (q (q (q (w 0x278449f868881ab 0xe443fb801f015a 0x364001806b01aa 0x1ee449f820e81ab) (w 0x253c2db80ad0f92 0x1ec06a80a11256 0xe1c03983e300ca 0x1ada032c00d018a)) (q (w 0x39412e82b90c3a 0x24fc13580c300e2 0x16dc056851b1082 0xfbc495894f0b82) (w 0xe1c03982950142 0x1c6032800d018a 0x1a5406189e10115 0xf0c03dc0730d6a))) (q (q (w 0x1ac27d808b8572 0x22a06ac0d90006 0x1c406c800300d6 0x22e00680c500ca) (w 0x193459e818f154d 0x28fc04e801f16c6 0xf0c34a807b13c2 0x159c04582cd042e)) (q (w 0x3541fb87b90b9a 0x364001806b00e6 0x57c00680c5070e 0x124a006c06500e2) (w 0x1ccc34a8b8515f2 0x57c06c800300d6 0x194038800d0786 0x19623b8022801b))))) (q (q (q (q (w 0x34038c3bf0049 0x1ee0bd8170801b 0x36006808100e1 0x4600680110efd) (w 0x159c13182230175 0x3040288057051a 0x1b8c2fa86a30bfa 0x135c11e82f71686)) (q (w 0x12040bd818f08ae 0x4400f8b630046 0x19c3bd821100e6 0x1c43918b810e5e) (w 0x460068777001a 0x1922028c00d170d 0x207c31c8233028a 0x53c34886e1052a))) (q (q (w 0xc035805113c2 0xf143b084a101b2 0x4423b8023003e 0x1cc5c0872f0422) (w 0x248c00680670eee 0x13d2006c00d01b2 0x1e1a008c29507d2 0x1d1a011c4d70006)) (q (w 0x1cdc44480b9114a 0x1cc4397809f0006 0xeec58783c10cca 0x8a028c41b0786) (w 0x2494040402389b2 0x19e22a82fc80af 0x3e2035c1ab0101 0xadc50b4071856e)))) (q (q (q (w 0x2ee22b82308117 0x202060c4650d8d 0xeac04040c58372 0x39613a85b281ab) (w 0x29207ac27b0c49 0x117405540a584f6 0x20e13a80828157 0xc0a07cc4d70329)) (q (w 0x27c12b412384f2 0x51613a81a4827f 0x47a0abc27b035d 0x13fc1cd411f84f6) (w 0x57e04f830e82bb 0x91a0b8c2750de5 0x13543fb814b09c2 0x269400f80750862))) (q (q (w 0x4dc2e485f911b2 0x1f0c56987470616 0x115c1c385d30b8a 0x7a03ac2e10102) (w 0x89400f41378456 0x636119801e8313 0x7a0cac235003d 0x18c00f406980d2)) (q (w 0x17602e801e80c7 0x7a0cbc19b003d 0x72400f419b8396 0x7e0e7801e833b) (w 0x2a320d1c1ad0351 0x696218861d1086 0x5c0d3c1a10081 0x6a62d5800d0c2a)))))) (q (q (q (q (q (w 0xb840a5812d0d39 0x4b63e1880d013e 0x6ae23a8ae50979 0x58406d88d90086) (w 0x258c0b982490b7a 0xb8430b83e30232 0x65402083bb08ae 0x185404f85d5002e)) (q (w 0x12740d485ab001a 0x52a06dc0030c06 0x5844ad80430356 0x167c0b985bd0357) (w 0xb84096811912c6 0xf8c0ca804108ae 0x185404f85d5002e 0xc301849d001a))) (q (q (w 0x6b41dd8616835b 0x16d40d485ab01b6 0xb140cb894281b7 0x344158884b04e6) (w 0x115c070419784b6 0x18542da809f0b56 0x10417b84d5001a 0x17940018603002e)) (q (w 0xf4c03a40e181b6 0x179400686150b56 0xc30185b501b6 0x7320d4c0170082) (w 0x6a42f388f10362 0x65402082f701c2 0x27c06d85e5002e 0x127400686150b6a)))) (q (q (q (w 0x16aa06dc0030c06 0x5c2da80db034e 0x5e039800d0c2a 0x23e0478b970a19) (w 0x36e001800d0ce9 0x19aa070c48b0251 0x61c00f41298b02 0x16941a780a6803f)) (q (w 0xa3411f40a79082 0xc0447787b0834f 0x68a0d4c4d5017a 0x8bc5a682af007a) (w 0xacc1638071032a 0x1f4408b8236807b 0x1ba038c6c113a6 0x44407e80210a22))) (q (q (w 0xce433e406f821a 0xb0427d40fd8f02 0x1162458044821b 0x110a088c1e703dd) (w 0x121412f41a385fe 0x261436041ad8542 0xf9c2758ab2835f 0xb9c36d41b187b2)) (q (w 0x16b423d84f48367 0x20220dbcaa30292 0xf8c40687d71186 0x1b0409e867c8373) (w 0xbb424581a28377 0x13c423d861f098e 0xf8c2dc814909ea 0x1a40b041a38fae))))) (q (q (q (q (w 0x6245c64069831a 0xc120dec15b059a 0x3433841bf816e 0x47e08f815c8383) (w 0x57635489bd0ffd 0x12720e1c8f70e7d 0x6c202ec05d00c6 0x3c00b40638c16)) (q (w 0x7f2005c0130016 0x1cfc4438689012a 0x4e068826e801f 0x65a00bc04b04dd) (w 0x684327404b831a 0x5ec22740958c66 0x94c0eb8254832f 0x70c00986c08363))) (q (q (w 0xba41a840138e7e 0x83417a85ac8387 0x167c4c380f3062a 0xf8c3bf41c58a6a) (w 0x53404241c78f6e 0x34600582b101a2 0x7263d683e30ef1 0x6ea0e5c83b0cd9)) (q (w 0x12e099810b0096 0x9ec340805912a5 0xc093803c8217 0x372093c00b029e) (w 0xf8c03840dd8052 0x63c26b880101ba 0xc2c0938031047a 0x72413d84a10082)))) (q (q (q (w 0x4f44fe40718006 0x13f2093c3f71352 0xbec0b141cf842a 0x1943bb416385ea) (w 0x3943d241d18f02 0xc40e8809f07c6 0x72403881c71482 0x2dc36040718006)) (q (w 0x135c06e87d507c6 0xb3c01882a10266 0x274272803d058e 0xc0e4814f032a) (w 0x2a7427e40dd8016 0x49e07981270a72 0x58c2bb80ad04dd 0x1d141d08469024e))) (q (q (w 0x178c0568940824f 0x74e1fb842904de 0x122407589810955 0x74c13784fd015a) (w 0xc74066859e83a7 0x74c1258163049a 0x11a43b08af1024e 0xde427f87450742)) (q (w 0x4f422a84770c92 0x1ac43bb83e707b2 0x71c00181c90f02 0x130c5158822819b) (w 0x21040758b27016a 0x167c2ce853d101a 0x115402a8a550b4e 0x1dc40d786570862))))))) (q (q (q (q (q (q (w 0xf8c4b8804b0f4a 0xef406683e1013e 0xacc23480170032 0x53c1d0812501a2) (w 0x3740e380030392 0x293c35840198016 0x14e2025c00b1352 0x13c076828d00c6)) (q (w 0x29da031c4ff04ee 0x143407385710546 0x7cc07c8063011a 0x1dec26b876106e6) (w 0x4f427f80d708ee 0x10c422a802f016e 0x1ddc025823d04ee 0x1b02031c14f0f02))) (q (q (w 0x33600589b5149e 0x7143ea88270361 0x33409e80b7005e 0x1dc4218845506e6) (w 0xf8c4b887b30f4a 0x18c1eb83e1013e 0x8f413b84d7077a 0x71c00c83170062)) (q (w 0x53c0e4810701ba 0x660e5800300e2 0x290439980e50f21 0x19c404f80030f26) (w 0x654272803c805f 0x7da018c00b0006 0x19340188799081e 0xc3c98457024a)))) (q (q (q (w 0xc6005879105c2 0x147c2e080f1010d 0x1fc35a88690a0e 0x2004551832b1046) (w 0x167c2fb8349069e 0x70c09685830a6a 0x1ccc11e827709ae 0x10c422b82e10062)) (q (w 0xbc1de87910eca 0xfbc1ed83eb0d2a 0x1e4c04c8775013e 0x643ca874d0ce2) (w 0xacc00b40198006 0xa34152881c802f 0xcac1a9804f06be 0xa4c027402f816e))) (q (q (w 0x2dc195802f06a6 0xc61718508805f 0x2c41a8137057d 0x18e518866c809f) (w 0x6600683bb0031 0x1c61c583890511 0x15b203fc0ad0111 0xd2043c28d0526)) (q (w 0x187c176836f016a 0xe2405284ed04c2 0xe7c26884c90716 0x209c40687d70732) (w 0xc7201ac13d013e 0x15b41ba8507006e 0x1f7407a81e50446 0x23ac46c86790182))))) (q (q (q (q (w 0x16429a8539104e 0x109201bc46502f6 0x149c2ef807d0242 0x1f61ba87dd0aca) (w 0x109416f83fb02c5 0x177c0cc89c5063a 0x15ec2be88eb11b2 0xdd403e82190cf2)) (q (w 0x5ec046813d00b2 0x2bc05a805b08ca 0x5a4018405b8136 0x2c3e0403185c6) (w 0x29600582aa80fb 0x250a057c00b1121 0x2c41a40c18016 0x346005896a819b))) (q (q (w 0x8b206bc00b124d 0x2c52740dd8016 0x3ae005832e81cf 0x1252076c00b09c9) (w 0x2c09240f18016 0x276005809c8243 0x212092c00b0569 0x2c01e40858016)) (q (w 0x2e00581bc807b 0xb22093c36b1729 0x1dc02240a5814a 0x292022c3730802) (w 0x1de057814d026e 0x2db434c87190f59 0x2d40238936814b 0x50c38c40b585f6)))) (q (q (q (w 0x86c0c5887e829b 0x24cc1cf40ab8156 0xe6403889be829f 0x14d429c880d11b2) (w 0x35a038c059029e 0x1a440b1c28b02b2 0x176457880c70a06 0x13fc1b98a7911c2)) (q (w 0x26a40738690818f 0x31c09e81430d62 0x18e412486d6818f 0x26143588777027a) (w 0x1e0406382770e5e 0x60c46b40c78efe 0x23c08884d10aaa 0x2034071860b0732))) (q (q (w 0x177402383130a36 0xb8417185e30bb2 0x20dc44588e105a2 0xe2c016404786e6) (w 0x24e4465882705c2 0xb60df80b70a6a 0x24fc0c389ef0e7d 0x52c0c684a3033a)) (q (w 0x5cc420895b0cae 0x16f40218055015a 0x24f449c81190b6e 0x116c4b887a5073e) (w 0xc02384ff0f5a 0x6ec08086b8808f 0x51c00188011636 0x11c047c13d0286)))))) (q (q (q (q (q (w 0x422023c019018e 0x203405a864f008a 0x17642eb86b70242 0x53453c89850d2e) (w 0x1e9439a845b09fe 0xe8423483730f3a 0x48403786a0808b 0x52c0d984010492)) (q (w 0x203c21881190cae 0x1cfc02a854912b6 0x16f440687ad0026 0x258c0fd814f0b82) (w 0x2674022846105c2 0x9dc23483730006 0x11c04780190742 0x1cf2009c019018e))) (q (q (w 0x24e40df80ad127e 0x1bc090869e808b 0x11413b82490e7a 0x200435f8127027a) (w 0x27140a58a1d0caa 0x14f42a488d912b6 0x10c408c85c10b7a 0x1e8c170845712c6)) (q (w 0x1eac3ac87af0f6e 0xc00c80c70026 0x1b5c12786388027 0x12a022c09f0eee) (w 0x1dfc3c08045027a 0x640098a57013e 0x19f408086728027 0x248c33d80030cea)))) (q (q (q (w 0x231a009c3a10026 0x484163816b042e 0x1abc196872d0566 0x137c28a828b00ee) (w 0x22ec22a876b0e82 0x27c3b7877109fe 0x17401540458ec2 0xb6c46e806d02e6)) (q (w 0x25440a6804d0662 0x27c054868f052a 0x1dbc27f866b0ec2 0x23e446340098012) (w 0x24090816b0fb2 0x9dc39682b3002e 0x19ac3b884ff008a 0x26218876f08aa))) (q (q (w 0x4bc004813d0771 0x19ac3b487710ece 0x2600180190026 0xb841cf882f0065) (w 0x2b3c3cd87910027 0x1d943ba87930f32 0xeec00180190012 0x1dfc0e8872e8013)) (q (w 0x5e52080030ef2 0x10544c8810501b9 0x19444cb86b9015a 0x29414580b101be) (w 0x13fc28a8031033e 0x1eac3d6873706e6 0xae04f827b0f4e 0xdcc53c87b300e1))))) (q (q (q (q (w 0x2822019c53d0bc6 0x1ebc39e8071061a 0x21041cc84cd0066 0x24f429a8533101a) (w 0x1452019c05901e6 0x1160dd86bb010e 0x11e20a82b90261 0x6ec27f80ab0089)) (q (w 0x2240568869008e 0x9ec11e84d7031e 0x1cd409e8133013e 0x16418b83730062) (w 0xc01580330342 0x290413d8017013e 0x63c03f80468063 0x1cf435f823d09ae))) (q (q (w 0xcc099813d0062 0x16400b809f0056 0x5e520800304f6 0x248c33e8a8b0ce5) (w 0x2da41d080170cf6 0x14d40df40178006 0x39440086af006a 0x1dc427f8a410e5a)) (q (w 0x1da43b7827b013e 0xc00b866b0ec2 0x27e4247864c802f 0x1ad404c804702a6) (w 0x63c04480ad016e 0x2904399823d09ae 0x2b3c13d80030f26 0x19c43b2877500b2)))) (q (q (q (w 0x641dd8009002e 0x1dd456789628013 0x56c027800a802f 0xef400680088057) (w 0xc600187ac8013 0x16f40b988d90355 0x27c17089630232 0x19f43d2878108ae)) (q (w 0x12840208031032a 0xb8404f81ea8063 0x1e743bc86b904ee 0xb2019c00301b6) (w 0x3e41438939004e 0x9dc04f813d016e 0x8f433987770d6e 0x1ac2013c25b062e))) (q (q (w 0xe40b040298052 0x15ac1c2402d8336 0x12e425e801d092e 0x1f431981f906ea) (w 0x49c16382130d7a 0x167c33b80ed1072 0x27c56b80930be2 0x5cc08c8a8d089e)) (q (w 0x115c01482e1005a 0xc5c01980270862 0xc420d800304b6 0x22c2508041032a) (w 0x5cc08c401d9002 0x1cd4397802d013e 0x7452086650e6e 0xc0ca80410116))))))))) (q (q (q (q (q (q (q (w 0x594016401d8942 0x290400b843108ae 0x1e443c987750116 0xc0ca80410776) (w 0x2400c801d0942 0x1e740d08778802f 0x9e00180db003b 0x14e41f688eb01e9)) (q (w 0x3cc0ab82e503ce 0x5ec0858acb1396 0x1dd2018c05904f6 0x1cd2019c7910342) (w 0x4f401840358342 0x200406480288063 0x1e40444029816e 0x63c26b802900c2))) (q (q (w 0x10402c827b047a 0x26140ae40298942 0xd43974039822e 0x1ddc01886b0806b) (w 0x3ca018c45f0e8a 0x38c35b8535027a 0x16413d80310342 0x192402d89948063)) (q (w 0x1ac401b8121027a 0x295c04687450eee 0xa2c018809f0136 0x11a401c8035007a) (w 0x9ec01380fd0052 0x128402080030742 0x5640668664804f 0x25456b80830472)))) (q (q (q (w 0x1ec08c85f30bee 0x19cc0bd8409032e 0x19dc33a866d08be 0x5c0018019004e) (w 0x6600484a10082 0x641dd80330ce1 0x5c00484a10082 0x3400484a10256)) (q (w 0x1dc092800a8013 0x4f4581802e802f 0x1f6a00cc0bf09aa 0x11dc5384027945a) (w 0xcc40db811f0042 0x50c3568011052e 0x152429e8081052a 0x18b440685d90b82))) (q (q (w 0xe1c04f83991072 0x146c08e84468053 0x38c2e084cf0bee 0xa541f78057066a) (w 0xc60408387013e 0xce13b816d0101 0x94a01bc38710e9 0x14cc41387c916d6)) (q (w 0x1b4a01cc0ef0a6a 0x11611e8275031e 0x2bc03b81890181 0x18b401d81b6808f) (w 0x5dc2dc88390bb2 0x3433d403b87c6 0x13e00686648097 0x1560068009078d))))) (q (q (q (q (w 0xb6202dc00d0cb1 0xc2c398827701d2 0x13fc14a80250cde 0x1dca02ec0090f1e) (w 0x17452983f710c6 0x19bc3c7814309fe 0x154004878d004a 0x186006867680bb)) (q (w 0x19ca036c0090ef9 0xc2c3f8406f801a 0x1cbc1b7802880e3 0x46c39c8317001e) (w 0xc2c02084ff07d2 0x840f68524801f 0xcc41bc837112f6 0x284419898b009a))) (q (q (w 0x8627f83e9052a 0x84014c00d0cd9 0xc2c020800f00c2 0x1740368055062e) (w 0x42a08102801f 0x2d6c0c1856f021e 0xa3c2a9847708f6 0x6dc0a48011052e)) (q (w 0x20e42e2862d0f76 0x6d40dc83310a92 0x1c41c380a10092 0x13fc03083e9052a) (w 0x9d4027400181b6 0xe1c05085ff066a 0x10427f80010052 0xc5c00781430272)))) (q (q (q (w 0xa5402e80550616 0xd94059400180da 0xc007c88d14a6 0x1a42000c0010023) (w 0x222427d40218066 0x295c06280d507ee 0xc34c84d50d22 0x1a7c01086a109fe)) (q (w 0x4004869300b6 0x3401086588093 0xb140b984e28043 0x1a4067869114ae) (w 0x1360068659031a 0x1a44074828b01ad 0xac427f804d04f6 0x18d401086890d42))) (q (q (w 0x196409e81470cfe 0x1a7c0248133001a 0x15400480010d26 0x203402b87748003) (w 0x63400f40218a6a 0x15d43e7853104ce 0x10c32680990e2e 0x841a280ef0282)) (q (w 0x25c11e8277017e 0x7e001879309aa 0x9b421884551299 0x21041598791111a) (w 0x13543ba80570b6e 0x7c39980030f26 0x7043cc87830d2a 0x1e12000c0090002)))))) (q (q (q (q (q (w 0x1d8c3c7877301fe 0xc004878d0f0e 0x863ad8000803f 0xbdc22d81ad0029) (w 0x20e402b87610ef2 0x1c4435385750afa 0xa5404b8003017e 0x1cbc07f8734802b)) (q (w 0xc00a872d0e6e 0x14c42bc8768802b 0x15d42be87cf0a76 0x1cba021c0bf0e22) (w 0xbdc01c80bd0062 0x1ce4396873700b2 0x25c0898b690086 0xc00f88c9062e))) (q (q (w 0x63432a4039852a 0xa840998141059a 0x5439e86a7022a 0x25c01082950072) (w 0x253a00ac001003e 0xc069879d0e9e 0x1ed2010c3ef070e 0xcac35781290122)) (q (w 0x6cc0c084db0eae 0x11540338259006e 0x1da43b3812f0862 0x18b401087410ed6) (w 0x20e43e4884112b6 0x15c1f785b70b7a 0xc004803f070e 0x7c3ad809701b2)))) (q (q (q (w 0x1afc0aa801a8043 0xfbc4a780ad0172 0x843d580410efe 0x25c00f80150eb6) (w 0x19ba00ac0010006 0xae40e7401b804a 0x2b45b28821081a 0x19b409a894f003f)) (q (w 0x34335866500c6 0x2400d80db0006 0x8600080150eb6 0x19ac0c280ff00dd) (w 0x8406d800d0cfa 0x1ba00ac0150096 0xf0400a402180ca 0x38440e40158002))) (q (q (w 0xa4c27481930c1e 0xfac1ed84eb051a 0x165c0e688f307be 0x135411e8277017e) (w 0xde22d82f7070e 0xfac1ed85f7080d 0x4c20780bb0172 0x1a5c218847700ea)) (q (w 0x106c1e0868f08b6 0x1a6426a869b0d16 0x4e00686590006 0x4a01cc06502e1) (w 0x343508691026a 0x5434f80090d26 0xadc06040018002 0x1aa409086368027))))) (q (q (q (q (w 0x4c1664015808e 0x10e073865a8027 0x10a024c00d0cd5 0x196a021c3f707fe) (w 0x24065404d801a 0xa4156806e809f 0x13c0e0801b0092 0x1e12027c06d0012)) (q (w 0x11c35940558012 0x413b8055065a 0xc3c387890e92 0x156004806d0ee6) (w 0xc02a800f0e61 0x58c32540558012 0x15413d819f01d2 0x1dcc27f809f07c6))) (q (q (w 0x1b400080090f06 0x4842ec817880ab 0x1ac39b880d008e 0xc0e487790066) (w 0x1ac4526801880af 0xf643bb804708aa 0x1dec27f805707ce 0x9a00cc2770e8a)) (q (w 0x11dc358817d027a 0x15c26a8777008e 0x6600c80bf09fe 0x64008c0110e5d) (w 0x176440b80148033 0x1ac1f180d5101a 0x15c26a80190066 0x15403684ff0002)))) (q (q (q (w 0xc0e88778802b 0x222416440118022 0xa2c2ec8643132e 0xf8c074880d033e) (w 0x44019809f00d6 0x427f801504f6 0xba008c05500da 0xfac13b82bb02fe)) (q (w 0x4c06b401587b6 0x4cc09d864d031a 0x232a009c0470d6a 0x11c35a8013002a) (w 0x8f413b80bf15da 0x36456787950e9a 0xe1c001879309aa 0x4c00787328027))) (q (q (w 0x2b432940138006 0x27e4086808507ee 0x1e4c26a81070d6a 0x4fa00ac2b30006) (w 0x62c41381a70e26 0x27cc29a817f02ea 0xccc09d86531392 0x88400a81170172)) (q (w 0x1ccc090864d00a6 0x4c13d845d0072 0x1dd456784d5070e 0x443c9874d0f2a) (w 0x400180d900aa 0x93c27a401180da 0x171c2e287d70ebe 0xffc1f18b6502a2))))))) (q (q (q (q (q (q (w 0x4c00786648027 0x1bc026847708aa 0x13fc001800d008e 0xa400080db09aa) (w 0x3e03680090036 0xa3412785670439 0xbb40bb803b0b82 0x117427f847d08f6)) (q (w 0x59c3d480a30126 0x1b401080da8027 0xc041258012802b 0x11cc1d481a3096a) (w 0x1f0c3e488410c16 0x28c2ec85d70bba 0x10c15e84230126 0x4844b2863306f2))) (q (q (w 0x400680150cca 0x13541f1838709fe 0x2400d802900c2 0x3c06d845d00da) (w 0x13c18580110382 0xc2c00683c6801f 0x3e00780090082 0x1f415b813701d5)) (q (w 0x3c00080118016 0x104c184872e8027 0x1d8200ac0030ef2 0xa400980150782) (w 0x3c00080090ee6 0x160c09687848027 0x8f401182771332 0x5c15087310d66)))) (q (q (q (w 0x19bc3b1800b0056 0xc00480250f0e 0x4c007806d0002 0x160c230840e802b) (w 0x232439b8a8f02be 0x27c005802b0542 0x1d543d380db0ed2 0xb5401b40198006)) (q (w 0x96c07d83170b8a 0x27c17b84d5070e 0x84028800a8043 0x54000800f0032) (w 0x3c015806d0026 0x5c02640218002 0x30c03a806e802f 0x5c015800d0cca))) (q (q (w 0x3c00980150032 0x5e010800100da 0xa84396800502bd 0x1d04024800b0056) (w 0x6426a80170ed6 0x3c0368001002a 0x1600783c10026 0x63c04480f100bd)) (q (w 0x44c000823d0046 0x1640018787001e 0xc24398400b8012 0x400487630016) (w 0x4c04f8005001e 0x51418487368017 0xc20d87a70ed2 0x208410a8a6e802b))))) (q (q (q (q (w 0x2b405c80f71112 0xc00484130fbe 0x5e0098005001e 0x5400b81230e59) (w 0x3c00980050016 0x3c00083090002 0x199400f80448017 0x36c17b8003001a)) (q (w 0x2c00d80490612 0x4001800916d2 0x3c1e08005001e 0x5c4184873c800b) (w 0x104008811302de 0x1ebc3ac80030f56 0x1dfc0078001013e 0x12c00480050f1a))) (q (q (w 0x240034001800a 0x76401640058002 0xf1a003c20901a2 0x2406c800b8616) (w 0x3e00084a10082 0xa843f640138eb6 0xa5400ac6a7022a 0x1cbc0088a570d22)) (q (w 0x240ca83c1007e 0x4c0078001000a 0x544a78736801f 0x27c040829507de) (w 0x4cc150835e8027 0x5414582cf058e 0x443444015813e 0x1c1348013002a)))) (q (q (q (w 0x16fa008c0031192 0x440ca8a53085a 0x1040ca830b078e 0x406c84a10012) (w 0x1682007c00f000a 0x4618580d90012 0x1e9c39b81450ef1 0x3c00180050022)) (q (w 0x4420980348023 0x1284020800f000a 0xc00e40118002 0x27434b4013801e) (w 0x18ec3a840158d6e 0xe9c22f859f007a 0x400182d10eaa 0x44007827b000a))) (q (q (w 0x24185803e802f 0x425080410022 0xc405c80148023 0x117c17b87df0352) (w 0x5bc009879f09aa 0x3c13d8001002e 0x4404f8005070e 0x1600084a10082)) (q (w 0x106c005400f8052 0x2d92005c00d0012 0x1992003c25b000e 0x1d40568007127e) (w 0x3c00d81950ce6 0x2c0e083c30cea 0x1400180010012 0x17c40c880a68007)))))) (q (q (w 0x24c05181a50bd2 0x5ec204843107d6 0x1bc1c8816f05c2 0x18406d84d508be) (w 0x44c00d800f0102 0x1400581c10006 0x425080410012 0xe6)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h92 h96 h116 h124 h127
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u5 := Z3893
  have u69 := Z3894
  have u122 := (R (R u124 (R (R (R Z3100 u92 92) u116 116) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3103 u92 92) u116 116) u123 123) 124) u128 128)
  have u44 := (R u108 Z2223 108)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have good : Claims4 f s2570120 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1133 21),Z2391,Z3820⟩,⟨Z405,(R u21 Z1467 21),Z2771,Z3941⟩,⟨(R Z642 u5 5),Z1785,Z3317,Z4025⟩,⟨Z903,Z2054,Z3572,(R (R Z4122 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z41 1),Z1201,Z2443,Z3868⟩,⟨Z478,Z1553,Z2859,(R Z3959 u126 126)⟩,⟨Z742,(R u108 Z1853 108),Z3372,(R Z4044 u90 90)⟩,⟨Z971,Z2170,Z3654,(R Z4143 u114 114)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),Z2594,Z3902⟩,⟨Z528,(R u127 Z1598 127),(R u57 Z2920 57),(R Z3979 u126 126)⟩,⟨Z788,(R u37 Z1911 37),Z3446,Z4079⟩,⟨Z1013,(R u124 (R u108 Z2266 108) 124),Z3715,Z1013⟩⟩,⟨⟨Z177,Z1362,Z2659,Z3922⟩,⟨Z573,Z1726,Z3166,(R Z4002 u114 114)⟩,⟨(R u96 Z823 96),(R u101 Z1995 101),Z3510,(R Z4103 u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2340,Z3763,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R u127 Z2414 127),Z3828⟩,⟨(R u65 Z443 65),(R (R Z1496 u89 89) u125 125),Z2806,Z3945⟩,⟨Z678,Z1817,Z3322,Z4029⟩,⟨Z941,(R u57 Z2070 57),Z3579,Z4127⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1217 96),(R Z2460 u44 44),Z3876⟩,⟨(R (R Z508 u90 90) u106 106),(R u96 Z1580 96),Z2875,Z3965⟩,⟨Z751,(R u37 Z1885 37),Z3399,Z4051⟩,⟨Z985,(R Z2191 u44 44),Z3661,Z4149⟩⟩,⟨⟨Z151,Z1299,Z2619,(R Z3907 u106 106)⟩,⟨Z544,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R u57 Z2924 57),(R Z3984 u90 90)⟩,⟨(R Z801 u32 32),(R u101 Z1934 101),Z3458,Z4083⟩,⟨(R Z1036 u92 92),Z2276,Z3721,(R Z1036 u92 92)⟩⟩,⟨⟨Z186,Z1366,(R u37 (R u21 Z2710 21) 37),Z3927⟩,⟨Z586,Z1732,Z3174,Z4007⟩,⟨(R u21 (R u1 Z842 1) 21),Z2011,Z3517,Z4107⟩,⟨(R u21 Z1080 21),Z2345,Z3775,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),(R u127 Z2424 127),Z3832⟩,⟨Z465,Z1517,(R Z2832 u63 63),(R Z3950 u106 106)⟩,⟨Z697,Z1831,Z3328,(R Z4036 u90 90)⟩,⟨Z946,(R u57 Z2083 57),Z3620,(R Z4133 u114 114)⟩⟩,⟨⟨(R u1 Z92 1),Z1224,(R u57 Z2490 57),Z3881⟩,⟨Z515,(R u96 Z1585 96),Z2883,(R Z3970 u106 106)⟩,⟨Z775,(R u101 Z1894 101),Z3412,Z4055⟩,⟨Z992,(R Z2195 u44 44),Z3668,Z4155⟩⟩,⟨⟨Z157,(R Z1310 u58 58),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3911⟩,⟨Z557,(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),Z3994⟩,⟨(R u96 Z809 96),(R u37 Z1960 37),Z3488,(R Z4087 u114 114)⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z2296 37),Z3745,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z287,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u101 (R u85 Z2736 85) 101),Z3931⟩,⟨(R Z590 u44 44),Z1765,(R Z3181 u58 58),(R Z4014 u126 126)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2025,Z3524,(R Z4112 u126 126)⟩,⟨(R u21 Z1086 21),Z2351,Z3782,(R u21 Z1086 21)⟩⟩⟩,⟨⟨⟨Z35,Z1188,Z2430,Z3841⟩,⟨Z472,(R Z1524 u32 32),(R u127 Z2841 127),Z3954⟩,⟨Z725,Z1841,Z3337,(R Z4040 u90 90)⟩,⟨Z962,(R (R Z2140 u44 44) u58 58),Z3645,Z4137⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1228 96),(R Z2563 u58 58),Z3898⟩,⟨Z519,(R u127 (R u96 Z1589 96) 127),(R (R Z2907 u116 116) u128 128),Z3974⟩,⟨Z781,(R u101 (R Z1904 u69 69) 101),Z3436,Z4059⟩,⟨Z1000,(R (R Z2222 u105 105) u123 123),Z3708,Z1000⟩⟩,⟨⟨Z161,(R Z1314 u58 58),Z2651,Z3918⟩,⟨Z565,(R u101 (R u65 Z1698 65) 101),(R u57 Z3015 57),Z3998⟩,⟨(R u96 Z817 96),(R u37 Z1970 37),Z3501,Z4095⟩,⟨(R u85 Z1060 85),Z2332,Z3759,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1402,Z2765,Z3935⟩,⟨(R Z612 u92 92),Z1774,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z4021⟩,⟨Z897,Z2031,Z3566,(R Z4117 u106 106)⟩,⟨(R u85 Z1109 85),Z2383,Z3789,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1140 21),Z2395,Z3823⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2777,Z3942⟩,⟨(R Z644 u5 5),Z1788,Z3318,(R Z4026 u114 114)⟩,⟨Z906,Z2056,Z3574,Z4124⟩⟩,⟨⟨(R u1 Z43 1),(R Z1206 u32 32),(R Z2456 u44 44),Z3873⟩,⟨Z479,Z1565,Z2861,Z3962⟩,⟨Z743,(R u108 Z1862 108),Z3375,(R Z4045 u90 90)⟩,⟨Z972,Z2181,Z3656,(R Z4144 u114 114)⟩⟩,⟨⟨Z141,(R u57 Z1248 57),Z2615,Z3904⟩,⟨Z531,(R u96 Z1634 96),(R u57 Z2921 57),Z3981⟩,⟨Z790,(R u37 Z1912 37),Z3447,Z4080⟩,⟨Z1014,(R u124 (R u108 Z2268 108) 124),Z3716,Z1014⟩⟩,⟨⟨Z179,Z1363,Z2660,(R Z3923 u90 90)⟩,⟨Z577,Z1727,Z3167,Z4003⟩,⟨Z825,(R u101 Z1996 101),Z3512,Z4104⟩,⟨Z1076,Z2341,Z3764,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),(R u127 Z2416 127),Z3829⟩,⟨Z459,Z1500,Z2812,Z3947⟩,⟨Z688,Z1818,Z3323,Z4030⟩,⟨Z943,(R u57 Z2074 57),Z3602,Z4128⟩⟩,⟨⟨Z87,(R u96 Z1219 96),(R Z2461 u44 44),Z3877⟩,⟨(R (R Z511 u90 90) u106 106),(R u96 Z1582 96),Z2880,Z3967⟩,⟨Z757,(R u37 (R Z1888 u5 5) 37),Z3401,Z4052⟩,⟨Z988,(R Z2192 u44 44),Z3663,Z4150⟩⟩,⟨⟨Z152,Z1300,Z2639,Z3908⟩,⟨Z546,(R (R u96 Z1656 96) u128 128),(R u57 Z2925 57),Z3985⟩,⟨Z804,(R u101 Z1935 101),Z3463,Z4084⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z2278 37),Z3722,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨Z187,Z1367,(R u37 (R u21 Z2716 21) 37),Z3928⟩,⟨(R Z587 u44 44),Z1734,Z3178,Z4009⟩,⟨(R u21 (R u1 Z847 1) 21),Z2016,Z3519,Z4108⟩,⟨(R u21 Z1081 21),Z2346,Z3776,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1170 85),(R u127 Z2425 127),Z3833⟩,⟨Z469,Z1518,(R u127 Z2837 127),Z3951⟩,⟨Z720,Z1834,Z3331,(R Z4037 u90 90)⟩,⟨Z954,Z2124,Z3632,Z4134⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1225 96),Z2511,Z3895⟩,⟨Z516,(R u127 (R u96 Z1586 96) 127),Z2884,Z3971⟩,⟨Z777,(R u101 Z1896 101),Z3432,Z4056⟩,⟨Z995,(R u108 Z2201 108),Z3670,(R Z4158 u126 126)⟩⟩,⟨⟨Z158,(R Z1311 u58 58),(R (R Z2646 u113 113) u123 123),Z3913⟩,⟨Z558,(R u37 (R u1 Z1672 1) 37),(R (R u57 Z2929 57) u58 58),(R Z3995 u106 106)⟩,⟨(R u96 Z811 96),(R u37 Z1961 37),Z3491,(R Z4088 u114 114)⟩,⟨(R u21 Z1050 21),(R u101 Z2317 101),Z3752,(R u21 Z1050 21)⟩⟩,⟨⟨Z305,(R (R Z1392 u92 92) u123 123),(R u101 (R u85 Z2742 85) 101),(R Z3932 u114 114)⟩,⟨(R Z591 u44 44),Z1770,(R Z3183 u58 58),(R Z4017 u90 90)⟩,⟨Z883,Z2028,Z3545,(R Z4114 u106 106)⟩,⟨(R u85 Z1103 85),Z2359,Z3783,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1189,Z2435,Z3854⟩,⟨Z473,(R u96 Z1529 96),(R u127 Z2849 127),Z3955⟩,⟨Z727,(R Z1842 u44 44),Z3339,(R Z4041 u90 90)⟩,⟨Z967,(R (R Z2141 u44 44) u58 58),Z3651,(R Z4139 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),Z1231,(R Z2565 u58 58),Z3899⟩,⟨Z520,(R u127 Z1592 127),(R (R Z2910 u116 116) u128 128),Z3975⟩,⟨Z782,Z1905,Z3437,Z4060⟩,⟨Z1001,(R u124 (R u108 Z2255 108) 124),Z3710,Z1001⟩⟩,⟨⟨Z163,Z1341,Z2653,Z3919⟩,⟨Z566,Z1712,(R u57 Z3111 57),Z3999⟩,⟨(R u96 Z819 96),(R u37 Z1972 37),Z3505,Z4096⟩,⟨(R u85 Z1062 85),Z2335,Z3760,(R u85 Z1062 85)⟩⟩,⟨⟨Z353,Z1408,Z2767,Z3936⟩,⟨Z619,Z1775,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z4022⟩,⟨Z898,Z2043,Z3568,(R Z4118 u106 106)⟩,⟨(R u85 Z1111 85),Z2386,Z3791,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1142 21),Z2400,Z3826⟩,⟨(R u1 Z421 1),(R u85 Z1481 85),Z2795,Z3943⟩,⟨Z647,Z1799,Z3319,Z4027⟩,⟨(R (R Z934 u90 90) u114 114),Z2059,Z3577,(R Z4125 u114 114)⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1213 96),(R Z2457 u44 44),Z3874⟩,⟨Z480,Z1570,Z2863,Z3963⟩,⟨Z747,(R Z1867 u116 116),Z3380,(R Z4046 u90 90)⟩,⟨Z980,Z2187,Z3658,(R (R Z4146 u114 114) u126 126)⟩⟩,⟨⟨Z149,(R u57 Z1251 57),Z2616,Z3905⟩,⟨Z532,(R u96 (R Z1653 u92 92) 96),(R u57 Z2922 57),Z3982⟩,⟨Z792,(R u37 Z1913 37),Z3449,(R Z4081 u106 106)⟩,⟨Z1015,(R u124 (R u108 Z2269 108) 124),Z3718,Z1015⟩⟩,⟨⟨Z181,Z1364,Z2663,Z3924⟩,⟨Z579,Z1728,Z3172,Z4004⟩,⟨Z830,(R u101 Z1998 101),Z3514,Z4105⟩,⟨(R u21 Z1077 21),Z2342,Z3773,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1159 85),(R u127 Z2418 127),Z3830⟩,⟨Z462,Z1507,Z2813,Z3948⟩,⟨Z694,Z1819,Z3325,(R Z4032 u126 126)⟩,⟨Z944,(R u57 Z2076 57),Z3610,Z4129⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1222 96),(R u108 Z2468 108),Z3878⟩,⟨Z512,(R u127 (R u96 Z1583 96) 127),Z2881,Z3968⟩,⟨Z771,(R u101 Z1890 101),Z3403,Z4053⟩,⟨Z989,(R Z2193 u44 44),Z3665,(R Z4152 u126 126)⟩⟩,⟨⟨Z155,Z1302,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3909⟩,⟨Z548,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u57 Z2926 57),Z3986⟩,⟨(R u96 Z806 96),(R u101 Z1937 101),Z3467,Z4085⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z2287 37),Z3724,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨Z247,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u37 (R u21 Z2719 21) 37),(R Z3929 u106 106)⟩,⟨(R Z588 u44 44),Z1735,(R Z3179 u58 58),Z4010⟩,⟨(R u21 (R u1 Z849 1) 21),Z2017,Z3521,Z4109⟩,⟨(R u21 Z1082 21),Z2347,Z3778,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1171 85),(R u127 Z2427 127),Z3835⟩,⟨Z470,Z1519,Z2838,Z3952⟩,⟨Z723,(R Z1839 u44 44),Z3333,(R Z4038 u90 90)⟩,⟨Z956,(R (R Z2138 u44 44) u58 58),Z3635,Z4135⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1226 96),Z2553,Z3896⟩,⟨Z517,(R u96 Z1587 96),Z2885,Z3972⟩,⟨Z778,(R u101 Z1898 101),Z3433,(R Z4057 u114 114)⟩,⟨Z997,(R u108 Z2203 108),Z3680,(R Z4159 u126 126)⟩⟩,⟨⟨Z159,(R Z1312 u58 58),Z2648,Z3914⟩,⟨Z559,(R u37 (R u1 Z1677 1) 37),(R u57 Z3013 57),(R Z3996 u106 106)⟩,⟨(R u96 Z813 96),(R u37 Z1962 37),Z3495,Z4089⟩,⟨(R u21 Z1052 21),Z2329,Z3756,(R u21 Z1052 21)⟩⟩,⟨⟨Z308,Z1396,Z2753,Z3933⟩,⟨(R u108 Z598 108),Z1771,(R Z3184 u58 58),Z4018⟩,⟨Z894,Z2029,Z3563,(R Z4115 u106 106)⟩,⟨(R u85 Z1104 85),Z2370,Z3784,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1194,Z2437,Z3861⟩,⟨Z474,(R u96 Z1540 96),(R u127 Z2850 127),Z3956⟩,⟨Z734,(R Z1843 u44 44),Z3341,(R (R Z4042 u90 90) u114 114)⟩,⟨Z969,(R Z2142 u58 58),Z3652,(R Z4141 u114 114)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1239 57),(R Z2566 u58 58),Z3900⟩,⟨Z521,(R u127 Z1595 127),(R (R Z2911 u116 116) u128 128),Z3976⟩,⟨Z784,(R u37 Z1906 37),Z3439,Z4061⟩,⟨Z1011,(R u124 (R u108 Z2257 108) 124),Z3712,Z1011⟩⟩,⟨⟨Z173,Z1349,Z2654,Z3920⟩,⟨Z567,Z1723,(R u57 Z3112 57),Z4000⟩,⟨(R u96 Z820 96),Z1983,Z3508,(R Z4099 u126 126)⟩,⟨(R u85 Z1066 85),Z2336,Z3761,(R u85 Z1066 85)⟩⟩,⟨⟨Z378,(R u21 Z1449 21),Z2768,(R Z3938 u126 126)⟩,⟨Z622,Z1782,(R (R u127 (R Z3262 u123 123) 127) u128 128),(R Z4023 u106 106)⟩,⟨Z899,Z2046,Z3569,(R Z4119 u106 106)⟩,⟨(R u21 Z1130 21),Z2387,Z3792,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),(R Z2406 u63 63),Z3827⟩,⟨Z429,(R u85 Z1487 85),(R (R Z2804 u114 114) u126 126),(R Z3944 u90 90)⟩,⟨Z671,Z1813,Z3321,Z4028⟩,⟨Z936,(R u57 Z2067 57),Z3578,Z4126⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1216 96),(R Z2458 u44 44),Z3875⟩,⟨Z481,(R (R Z1577 u32 32) u63 63),Z2874,(R Z3964 u90 90)⟩,⟨Z749,(R u37 Z1876 37),Z3397,(R (R Z4048 u90 90) u126 126)⟩,⟨Z983,Z2188,Z3660,Z4148⟩⟩,⟨⟨Z150,Z1296,Z2618,Z3906⟩,⟨Z541,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R u57 Z2923 57),(R Z3983 u90 90)⟩,⟨Z795,(R u37 Z1915 37),Z3456,(R Z4082 u106 106)⟩,⟨Z1021,(R u108 (R Z2271 u106 106) 108),Z3719,Z1021⟩⟩,⟨⟨Z184,Z1365,Z2666,Z3926⟩,⟨Z582,Z1729,Z3173,Z4006⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2000 101),Z3515,(R Z4106 u114 114)⟩,⟨(R u21 Z1078 21),Z2343,Z3774,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1166 85),(R u127 Z2420 127),Z3831⟩,⟨Z463,Z1510,(R Z2830 u63 63),Z3949⟩,⟨Z696,Z1822,Z3327,(R Z4034 u90 90)⟩,⟨Z945,(R u57 Z2080 57),Z3613,(R Z4131 u126 126)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1223 96),(R Z2485 u128 128),Z3879⟩,⟨Z513,(R u96 Z1584 96),Z2882,Z3969⟩,⟨Z773,(R u101 Z1892 101),Z3410,(R Z4054 u106 106)⟩,⟨Z990,(R Z2194 u44 44),Z3666,Z4154⟩⟩,⟨⟨Z156,Z1305,(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z3910 u114 114)⟩,⟨Z554,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R u57 Z2927 57),Z3993⟩,⟨Z808,(R u37 Z1959 37),Z3470,Z4086⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z2291 37),Z3742,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 (R u21 Z2720 21) 37),Z3930⟩,⟨(R Z589 u44 44),Z1737,(R Z3180 u58 58),(R Z4013 u126 126)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2019,Z3522,Z4110⟩,⟨(R u21 Z1085 21),Z2348,Z3780,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,(R u127 Z2428 127),Z3840⟩,⟨Z471,Z1520,(R u127 Z2840 127),(R Z3953 u114 114)⟩,⟨Z724,(R Z1840 u44 44),Z3335,(R (R Z4039 u90 90) u106 106)⟩,⟨Z959,(R Z2139 u44 44),Z3639,Z4136⟩⟩,⟨⟨(R u1 Z104 1),Z1227,(R Z2562 u58 58),Z3897⟩,⟨Z518,(R u127 (R u96 Z1588 96) 127),Z2888,(R Z3973 u114 114)⟩,⟨Z779,(R u101 Z1901 101),Z3434,Z4058⟩,⟨Z999,(R u108 Z2205 108),Z3707,(R Z4163 u126 126)⟩⟩,⟨⟨Z160,(R Z1313 u58 58),Z2650,(R Z3916 u126 126)⟩,⟨Z560,(R u37 (R u1 Z1678 1) 37),(R u57 Z3014 57),Z3997⟩,⟨(R u96 Z815 96),(R u37 Z1969 37),Z3500,Z4090⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2330,Z3758,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z309,Z1397,Z2764,Z3934⟩,⟨(R u108 Z609 108),Z1773,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z4020⟩,⟨Z896,Z2030,Z3564,(R (R Z4116 u106 106) u114 114)⟩,⟨(R u85 Z1107 85),Z2382,Z3786,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1195,Z2439,Z3866⟩,⟨Z475,(R (R Z1551 u90 90) u126 126),Z2855,Z3957⟩,⟨Z740,(R Z1844 u44 44),Z3351,(R Z4043 u90 90)⟩,⟨Z970,(R (R Z2143 u44 44) u58 58),Z3653,(R Z4142 u114 114)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),(R Z2567 u58 58),(R Z3901 u90 90)⟩,⟨Z522,(R u127 Z1597 127),(R u57 Z2919 57),Z3977⟩,⟨Z786,(R u37 Z1910 37),Z3445,(R Z4063 u126 126)⟩,⟨Z1012,(R u124 (R u108 Z2259 108) 124),Z3713,Z1012⟩⟩,⟨⟨Z175,Z1358,Z2657,Z3921⟩,⟨Z570,Z1724,(R u57 Z3124 57),(R Z4001 u114 114)⟩,⟨(R u96 Z822 96),(R u101 Z1985 101),Z3509,(R Z4100 u126 126)⟩,⟨(R u85 Z1069 85),Z2339,Z3762,(R u85 Z1069 85)⟩⟩,⟨⟨Z379,(R u21 Z1461 21),Z2770,Z3940⟩,⟨Z634,Z1784,Z3278,Z4024⟩,⟨Z901,Z2049,Z3570,(R Z4120 u106 106)⟩,⟨(R u21 Z1131 21),Z2389,Z3810,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
