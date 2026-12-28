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
private def s2570120 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 62128917192777) (lf 139104396091597)) (node (node (lf 96217938927759) (lf 15033171992) (lf 96217938927759) (lf 96217938927759)) (lf 3691421747) (lf 103367511432038389123694614) (lf 1859763)) (node (node (lf 118208171532435) (lf 16912769148) (lf 118208171532435) (lf 118208171532435)) (lf 565315) (lf 139103322218715) (lf 3326211)) (node (node (lf 8191210140627843104910) (lf 138551887888456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 119310502125765) (lf 1013431976714698912) (lf 3506485))) (node (node (node (lf 2483134469) (lf 3539313) (lf 2483134469) (lf 2483134469)) (lf 3288703013) (lf 123709085524113) (lf 13503516619794991923246)) (node (node (lf 1543675923) (lf 117658213859356) (lf 1543675923) (lf 1543675923)) (lf 11437512784544503578646) (lf 53332287348761) (lf 7986798647)) (node (node (lf 10330573015638421454856) (lf 548916) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 97926090784102505085681668) (lf 8265136760400524181660) (lf 3277079)) (node (node (lf 10805829789) (lf 125359358771296) (lf 10805829789) (lf 10805829789)) (lf 1925325) (lf 1099008066820260004) (lf 3227975))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 14698602707) (lf 62129722499121)) (node (node (lf 15944596496389) (lf 123155906297886) (lf 15944596496389) (lf 15944596496389)) (lf 33539064504349) (lf 1008925627905638600) (lf 70926889361469)) (node (node (lf 981886983952621714) (lf 14362001462) (lf 981886983952621714) (lf 981886983952621714)) (lf 47834058006599) (lf 123710025162959) (lf 3440927)) (node (node (lf 1859747) (lf 16108052592) (lf 1859747) (lf 1859747)) (lf 15906513101) (lf 130857387475110) (lf 3391829))) (node (node (node (lf 40133852209157) (lf 125353990062096) (lf 40133852209157) (lf 40133852209157)) (lf 1450033) (lf 9003002018649834406084) (lf 974947)) (node (node (lf 1237015) (lf 14227767331) (lf 1237015) (lf 1237015)) (lf 1432179320012783646) (lf 9224371956933029675162) (lf 16040845503)) (node (node (lf 1302559) (lf 15301640259) (lf 1302559) (lf 1302559)) (lf 127008023044231) (lf 70925010329633) (lf 3506473)) (node (lf 56628003282983) (lf 14027448519) (lf 1941739) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (lf 10920940892388331913224) (lf 123709085573321) (lf 139104127590573)) (node (node (lf 927837190414786694) (lf 1925144) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691405331) (lf 119311441649815) (lf 8389566549)) (node (node (lf 117657878806662) (lf 1597480) (lf 117657878806662) (lf 117657878806662)) (lf 1614019) (lf 139103053766813) (lf 3482023)) (node (node (lf 18144022470681) (lf 126458065109076) (lf 18144022470681) (lf 18144022470681)) (lf 119310502109321) (lf 6913040483) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3539315) (lf 10000343173) (lf 10000343173)) (lf 3020201997) (lf 8265082710607389065360) (lf 16175194319)) (node (node (lf 10403094675) (lf 10469859356) (lf 10403094675) (lf 10403094675)) (lf 4094124083) (lf 48933972287513) (lf 2056315)) (node (node (lf 50029859676187) (lf 14362001460) (lf 50029859676187) (lf 50029859676187)) (lf 125907840344261) (lf 1826911) (lf 3473689)) (node (node (lf 15100813471) (lf 131956428636256) (lf 15100813471) (lf 15100813471)) (lf 1053962173398220994) (lf 1099008066820014244) (lf 3424585))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 3154436111) (lf 1744981) (lf 111225898279995991730552880)) (node (node (lf 46730922074117) (lf 131951999451166) (lf 46730922074117) (lf 46730922074117)) (lf 68723570810909) (lf 6376087579) (lf 114852675792889672658288700)) (node (node (lf 85837127663780156267462668) (lf 876598) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 47833655336967) (lf 123710025097375) (lf 3244321)) (node (lf 29139809902597) (lf 13758931085) (lf 57731273498665) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 10469212184) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672361) (lf 9003002017000365523092) (lf 1007699)) (node (node (lf 17044108140551) (lf 15033172003) (lf 17044108140551) (lf 17044108140551)) (lf 1564847) (lf 53332555816989) (lf 15973728446)) (node (node (lf 52231030431771) (lf 1925187) (lf 52231030431771) (lf 52231030431771)) (lf 8486466157489704943750) (lf 106390194929471084095537184) (lf 3244331)) (node (lf 56628540203047) (lf 14966972615) (lf 1941613) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 132505178595473) (lf 9298240007368016167084)) (node (node (lf 82209907429036952849072136) (lf 10940022812) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11363716799950764785700) (lf 972895731106496662) (lf 7852433461)) (node (node (lf 18143619768329) (lf 15033172008) (lf 18143619768329) (lf 18143619768329)) (lf 1613893) (lf 139103322218701) (lf 3178761)) (node (node (lf 53328528793617) (lf 138552693194836) (lf 53328528793617) (lf 53328528793617)) (lf 972891882211819656) (lf 1876069) (lf 3277119))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 6107603027) (lf 131407143362735)) (node (node (lf 12013723795) (lf 10603528222) (lf 12013723795) (lf 12013723795)) (lf 12819341499) (lf 14564384981) (lf 2072827)) (node (node (lf 102815008792731) (lf 876596) (lf 102815008792731) (lf 102815008792731)) (lf 125908377247941) (lf 53332690001951) (lf 3277083)) (node (node (lf 15100813457) (lf 15772450916) (lf 15100813457) (lf 15100813457)) (lf 7315529805) (lf 108203214755541699262988326) (lf 3162443))) (node (node (node (lf 11208417415) (lf 9664102416) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 102762974726248130400632900) (lf 132507124990128)) (node (node (lf 46732801122309) (lf 426019) (lf 46732801122309) (lf 46732801122309)) (lf 139100906021021) (lf 14832853203) (lf 139105067180253)) (node (node (lf 103914386186381) (lf 13422362691) (lf 103914386186381) (lf 103914386186381)) (lf 98531217785703672605851654) (lf 14967038159) (lf 3211559)) (node (lf 55528894275589) (lf 8707854109071898083468) (lf 62129454227529) (lf 3473751))) (node (node (node (lf 110510650499205) (lf 327704) (lf 110510650499205) (lf 110510650499205)) (lf 11879702673) (lf 65427317907527) (lf 679987)) (node (node (lf 47830433718279) (lf 15435874339) (lf 47830433718279) (lf 47830433718279)) (lf 1564861) (lf 53332555767837) (lf 211114890592352)) (node (node (lf 86441664369572614550798358) (lf 16913031292) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 44535120453641) (lf 123710025212113) (lf 3178801)) (node (lf 88859811120685952352403462) (lf 14966972559) (lf 68727060930605) (lf 3309923)))) (node (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (lf 1532079) (lf 132506252353741) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 10469531676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11363716799950764670996) (lf 53332287348821) (lf 16980549861)) (node (node (lf 10330320810210796666888) (lf 1925160) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 46734143692805) (lf 121510330736797) (lf 3490065)) (node (node (lf 53328528744465) (lf 14362173526) (lf 53328528744465) (lf 53328528744465)) (lf 12175328519692063703106) (lf 107598678058756990325784612) (lf 3195205))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 6107586579) (lf 70926084202605)) (node (node (lf 15944596496403) (lf 13087522846) (lf 15944596496403) (lf 15944596496403)) (lf 12550824091) (lf 123709622493385) (lf 2056379)) (node (node (lf 837756402579759250) (lf 548918) (lf 837756402579759250) (lf 837756402579759250)) (lf 8412634141899923931268) (lf 12913148743045081579550) (lf 3440925)) (node (node (lf 811043) (lf 15772467302) (lf 811043) (lf 811043)) (lf 7315496973) (lf 131407143297191) (lf 3342667))) (node (node (node (lf 22541666164743) (lf 109960827043856) (lf 22541666164743) (lf 22541666164743)) (lf 16040452263) (lf 102762974726246480931749908) (lf 958563)) (node (node (lf 85771907383428) (lf 1335363) (lf 85771907383428) (lf 85771907383428)) (lf 139100905906333) (lf 16846151899) (lf 1139548161054572732)) (node (node (lf 8117414157133615939732) (lf 14362001475) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 127008023060679) (lf 8265145767599913156766) (lf 3375401)) (node (lf 94569074278532) (lf 6375989319) (lf 893035) (lf 3178845))) (node (node (node (lf 95118293082253) (lf 1597464) (lf 95118293082253) (lf 95118293082253)) (lf 16174686381) (lf 103366625961301253300994070) (lf 2007251)) (node (node (lf 30238650327047) (lf 1925283) (lf 30238650327047) (lf 30238650327047)) (lf 1548449) (lf 68725718556749) (lf 3227907)) (node (node (lf 105014166282391) (lf 125357748158536) (lf 105014166282391) (lf 105014166282391)) (lf 99135754491495030974873608) (lf 123709890961569) (lf 3375413)) (node (lf 22542605918217) (lf 62127843434569) (lf 110016824881924623630434348) (lf 3457381))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929636) (lf 53331750363153) (lf 139104396091565)) (node (node (lf 113810124972175) (lf 15301640216) (lf 113810124972175) (lf 113810124972175)) (lf 3959857203) (lf 122610110882003) (lf 1126034062429536434)) (node (node (lf 118208171532423) (lf 426024) (lf 118208171532423) (lf 118208171532423)) (lf 581699) (lf 123709890977949) (lf 3350935)) (node (node (lf 8191210140627843072142) (lf 117661971955796) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 119311039013063) (lf 1013431976446263456) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 132505178546321) (lf 16175194343)) (node (node (lf 5570224147) (lf 123155772080156) (lf 5570224147) (lf 5570224147)) (lf 11437512780695877238806) (lf 48934106505241) (lf 7986667575)) (node (node (lf 10330573015638421438472) (lf 1597492) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 97926681079912863791333380) (lf 9298167940976811344028) (lf 3375385)) (node (node (lf 123705863954589) (lf 126458870415456) (lf 123705863954589) (lf 123705863954589)) (lf 1695939) (lf 1062975421309026468) (lf 3342663))) (node (node (node (lf 4765048839) (lf 3211649) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 14430134419) (lf 111225898279995991999184976)) (node (node (lf 29139004497941) (lf 125354929586206) (lf 29139004497941) (lf 29139004497941)) (lf 68723570860085) (lf 1794139) (lf 68726792364093)) (node (node (lf 1286173) (lf 15033172022) (lf 1286173) (lf 1286173)) (lf 56630151028807) (lf 15101321431) (lf 3490079)) (node (node (lf 1351717) (lf 16912449643) (lf 1351717) (lf 1351717)) (lf 14027432077) (lf 1071983720075411622) (lf 3424597))) (node (node (node (lf 40134925950981) (lf 126453501706256) (lf 40134925950981) (lf 40134925950981)) (lf 26941189333009) (lf 8117540287063797563540) (lf 974931)) (node (node (lf 17044108140563) (lf 14228414548) (lf 17044108140563) (lf 17044108140563)) (lf 12819325087) (lf 1810525) (lf 16779165918)) (node (node (lf 34636831121431) (lf 15302418532) (lf 34636831121431) (lf 34636831121431)) (lf 7896134315035445444742) (lf 70925010313297) (lf 3522857)) (node (lf 30239321546759) (lf 14966989007) (lf 1958123) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 483375) (lf 132505178595529) (lf 130307497500845)) (node (node (lf 927837191354310790) (lf 16107044888) (lf 927837191354310790) (lf 927837191354310790)) (lf 102266595197074) (lf 122609976533143) (lf 8389566517)) (node (node (lf 117658348609670) (lf 13422362664) (lf 117658348609670) (lf 117658348609670)) (lf 1630403) (lf 123709890928845) (lf 3514795)) (node (node (lf 53328528793629) (lf 14227955796) (lf 53328528793629) (lf 53328528793629)) (lf 972891882211819716) (lf 106993846205060452603936802) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 8855378520966094717072) (lf 16175194287)) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (lf 4228341787) (lf 53332287234073) (lf 8389615707)) (node (node (lf 10404369013426501156891) (lf 15033172020) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 112713432342661) (lf 53332690034775) (lf 3490073)) (node (node (lf 10805813393) (lf 138553498501216) (lf 10805813393) (lf 10805813393)) (lf 1679437) (lf 1892455) (lf 3457353))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (lf 7449468967) (lf 51133264076869) (lf 111225898279994892218925104)) (node (node (lf 46732801155093) (lf 138549069316126) (lf 46732801155093) (lf 46732801155093)) (lf 68723570745373) (lf 8255135771) (lf 114852675792889672121417788)) (node (node (lf 85837127663781805736230924) (lf 1925174) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 56629748359175) (lf 15101321375) (lf 3178789)) (node (lf 55528894308389) (lf 15906611405) (lf 62129454243913) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 10603446296) (lf 40134926082057) (lf 40134926082057)) (lf 62125695639569) (lf 9003002018649834291348) (lf 1007667)) (node (node (lf 30238650343447) (lf 15033720928) (lf 30238650343447) (lf 30238650343447)) (lf 1564831) (lf 68725718605909) (lf 137454927200446)) (node (node (lf 34636696838159) (lf 16107044931) (lf 34636696838159) (lf 34636696838159)) (lf 1646665) (lf 106390194929471083827036192) (lf 3260715)) (node (lf 56628540137479) (lf 16040714439) (lf 68727060930661) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 123709085556937) (lf 8855504637150434525356)) (node (node (lf 97316511015053) (lf 10469310492) (lf 97316511015053) (lf 97316511015053)) (lf 11363716799950764785684) (lf 999917878962077846) (lf 2072821)) (node (node (lf 48929945346057) (lf 15301640232) (lf 48929945346057) (lf 48929945346057)) (lf 46734412161093) (lf 123709890863261) (lf 3178765)) (node (node (lf 18143888220177) (lf 123159664394326) (lf 18143888220177) (lf 18143888220177)) (lf 972891882211803272) (lf 55531981545509) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 5704933395) (lf 16040714415)) (node (node (lf 12013756563) (lf 10603626526) (lf 12013756563) (lf 12013756563)) (lf 12685107355) (lf 123709622509769) (lf 16980599003)) (node (node (lf 120407194837147) (lf 1925172) (lf 120407194837147) (lf 120407194837147)) (lf 125907840311429) (lf 53332689936415) (lf 3293467)) (node (node (lf 303139) (lf 131956697071716) (lf 303139) (lf 303139)) (lf 6241755205) (lf 108203214782563847118569510) (lf 3195211))) (node (node (node (lf 13355901063) (lf 9664118800) (lf 13355901063) (lf 13355901063)) (lf 16040468655) (lf 102762089264516544363790356) (lf 132507124760752)) (node (node (lf 83418980732527781374738436) (lf 1335348) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12684992669) (lf 16846135515) (lf 139104127525053)) (node (node (lf 121508719730843) (lf 13423370312) (lf 121508719730843) (lf 121508719730843)) (lf 98531217821735768159698950) (lf 122609976598687) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 1695823) (lf 62129454227497) (lf 3490135))) (node (node (node (lf 109960357789828) (lf 426008) (lf 109960357789828) (lf 109960357789828)) (lf 16174686383) (lf 52232641372183) (lf 111830139851395718072385586)) (node (node (lf 47832447000599) (lf 15436374118) (lf 47832447000599) (lf 47832447000599)) (lf 1564849) (lf 68725987057741) (lf 3162371)) (node (node (lf 86441664369572614550765582) (lf 116561655005256) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 44535120437257) (lf 123710025212065) (lf 3211569)) (node (lf 127005338427527) (lf 16040714383) (lf 68726792429645) (lf 3375461)))) (node (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 123709085556881) (lf 62129856897103)) (node (node (lf 7674638256168252850316) (lf 13087506460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307581975) (lf 48934106603593) (lf 16980549845)) (node (node (lf 84628054144109948558278664) (lf 16107044904) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 55530236715013) (lf 139103053717661) (lf 3358995)) (node (node (lf 10625473221738958618640) (lf 15772336214) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1695949) (lf 107598678076771388835266596) (lf 3227973))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 14430150867) (lf 62129856946225)) (node (node (lf 29138736029715) (lf 109961766567966) (lf 29138736029715) (lf 29138736029715)) (lf 16845856923) (lf 15101272277) (lf 2072701)) (node (node (lf 981871590655615122) (lf 1597494) (lf 981871590655615122) (lf 981871590655615122)) (lf 8412670170696942895236) (lf 123710025195735) (lf 3490077)) (node (node (lf 1351843) (lf 131956831289446) (lf 1351843) (lf 1351843)) (lf 100344827939109294114897932) (lf 130857387704518) (lf 3391821))) (node (node (node (lf 40133852209159) (lf 116557896908816) (lf 40133852209159) (lf 40133852209159)) (lf 16040583343) (lf 102762974726248130400518164) (lf 958547)) (node (node (lf 116558702747794) (lf 1597603) (lf 116558702747794) (lf 116558702747794)) (lf 1564735) (lf 14967070875) (lf 1139548160517701820)) (node (node (lf 8117414157133615939724) (lf 14362894422) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 118210990497927) (lf 1843297) (lf 3408169)) (node (lf 125355399856260) (lf 7449731143) (lf 909419) (lf 3244381))) (node (node (node (lf 112710479126669) (lf 13422362648) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 103367511432038939215151126) (lf 2056419)) (node (node (lf 47832447049751) (lf 16107044899) (lf 47832447049751) (lf 47832447049751)) (lf 1450145) (lf 68725718556701) (lf 3252619)) (node (node (lf 105014032031895) (lf 126457259802696) (lf 105014032031895) (lf 105014032031895)) (lf 99135754527523827993837576) (lf 123709622460577) (lf 3391797)) (node (lf 57727112241189) (lf 62128917192783) (lf 139104396091621) (lf 3506533))))) (node (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (lf 10920940888539839889416) (lf 62127843385361) (lf 132507057627309)) (node (node (lf 113811198713999) (lf 15435874328) (lf 113811198713999) (lf 113811198713999)) (lf 3557187603) (lf 122610110881991) (lf 2007157)) (node (node (lf 86871553228934) (lf 442408) (lf 86871553228934) (lf 86871553228934)) (lf 680003) (lf 139103053766869) (lf 3416479)) (node (node (lf 8191210140077751713934) (lf 123159530176596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 119310502125705) (lf 1013430876934635680) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 132506252353681) (lf 132507192058063)) (node (node (lf 82814444134824463330082835) (lf 125354795368476) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437512784544503480342) (lf 53332287332425) (lf 2007257)) (node (node (lf 1269787) (lf 13422362676) (lf 1269787) (lf 1269787)) (lf 97926681115943859833552900) (lf 9298154428528259072156) (lf 3408153)) (node (node (lf 10805829777) (lf 15033262176) (lf 10805829777) (lf 10805829777)) (lf 1794255) (lf 1099004218327990436) (lf 3375433))) (node (node (node (lf 10134560903) (lf 3342721) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 14698569875) (lf 111225898279995991999184944)) (node (node (lf 46731190542357) (lf 126454441230366) (lf 46731190542357) (lf 46731190542357)) (lf 33538661785629) (lf 6376104027) (lf 114852675792889672658419804)) (node (node (lf 15944730714125) (lf 15301640246) (lf 15944730714125) (lf 15944730714125)) (lf 43435608825863) (lf 123710025162911) (lf 3522847)) (node (node (lf 29140078370853) (lf 16913358972) (lf 29140078370853) (lf 29140078370853)) (lf 14832738501) (lf 62129454243941) (lf 3473749))) (node (node (node (lf 22541666230281) (lf 131951059927056) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688745) (lf 9003002018649834406036) (lf 974899)) (node (node (lf 30238247673875) (lf 14362001443) (lf 30238247673875) (lf 30238247673875)) (lf 1564859) (lf 53332555817045) (lf 16779165886)) (node (node (lf 52231030448159) (lf 15435874371) (lf 52231030448159) (lf 52231030448159)) (lf 8486430125394151096454) (lf 106390194929471084095537232) (lf 3162411)) (node (lf 56628540153895) (lf 16040730831) (lf 1925347) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 132506252353743) (lf 139104127393965)) (node (node (lf 1187857) (lf 16912449560) (lf 1187857) (lf 1187857)) (lf 33538661720085) (lf 999917878962176198) (lf 7852564565)) (node (node (lf 18143619768341) (lf 14227767336) (lf 18143619768341) (lf 18143619768341)) (lf 1728707) (lf 139103322218709) (lf 3547567)) (node (node (lf 18144022437905) (lf 15772319828) (lf 18144022437905) (lf 18144022437905)) (lf 936859236700815496) (lf 15504023779) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (lf 7315234829) (lf 1728595) (lf 16040911055)) (node (node (lf 14161191059) (lf 138548935098396) (lf 14161191059) (lf 14161191059)) (lf 8254906427) (lf 123709622509781) (lf 8389615675)) (node (node (lf 10404369013426501148690) (lf 15301640244) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 125908377215173) (lf 53332690034719) (lf 3522841)) (node (node (lf 123705863938193) (lf 126459138850916) (lf 123705863938193) (lf 123705863938193)) (lf 5436448837) (lf 108203214782563847118798918) (lf 3490121))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 48933972254741) (lf 132507192107185)) (node (node (lf 29139004465157) (lf 327715) (lf 29139004465157) (lf 29139004465157)) (lf 12685107357) (lf 104576584825608357357961242) (lf 114852565098911132447113276)) (node (node (lf 121506840682651) (lf 16107044918) (lf 121506840682651) (lf 121506840682651)) (lf 56630687948871) (lf 14967070935) (lf 3227941)) (node (lf 55528088969221) (lf 14832738445) (lf 62129454243881) (lf 3408215))) (node (node (node (lf 79791760533807327459983364) (lf 286744) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11215841098488869093392) (lf 1761367) (lf 811091)) (node (node (lf 47830836387863) (lf 15301640227) (lf 47830836387863) (lf 47830836387863)) (lf 12819325087) (lf 53332555767885) (lf 70926889525345)) (node (node (lf 52231030431767) (lf 16107724912) (lf 52231030431767) (lf 52231030431767)) (lf 44535120453701) (lf 106390194929469984315408416) (lf 3309867)) (node (lf 88858040197222780681601030) (lf 13893165199) (lf 62129722662989) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 132505178579145) (lf 9298240007368015970476)) (node (node (lf 6493974569610265067656) (lf 10469408796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11363716796102272647188) (lf 999917328870719638) (lf 2007269)) (node (node (lf 18143619751945) (lf 15435874344) (lf 18143619751945) (lf 18143619751945)) (lf 55530505183301) (lf 139103322218653) (lf 3244301)) (node (node (lf 53328528777241) (lf 125358687682646) (lf 53328528777241) (lf 53328528777241)) (lf 876621) (lf 107598678076773038304280644) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 6107619411) (lf 8855513644349823500462)) (node (node (lf 14161240211) (lf 10603642910) (lf 14161240211) (lf 14161240211)) (lf 12819325107) (lf 15101272279) (lf 16980598971)) (node (node (lf 120407060603027) (lf 16107044916) (lf 120407060603027) (lf 120407060603027)) (lf 125908377182341) (lf 52232909938719) (lf 3326235)) (node (node (lf 319523) (lf 138553766936676) (lf 319523) (lf 319523)) (lf 7315497029) (lf 108203214782563297027211302) (lf 3244363))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (lf 12819226791) (lf 102762974726248130400632852) (lf 132506990543024)) (node (node (lf 117108525670547) (lf 442403) (lf 117108525670547) (lf 117108525670547)) (lf 16980091053) (lf 14832853147) (lf 1139548161054703836)) (node (node (lf 6936696433977169445004) (lf 14227767363) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 118211393167559) (lf 14967038111) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 5436465223) (lf 57731139051561) (lf 3539287))) (node (node (node (lf 9887797121270329483268) (lf 442392) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849681) (lf 65426780905495) (lf 2056437)) (node (node (lf 30238650327059) (lf 1925155) (lf 30238650327059) (lf 30238650327059)) (lf 1564833) (lf 53332555702301) (lf 3187075)) (node (node (lf 88521357615255) (lf 117661166649416) (lf 88521357615255) (lf 88521357615255)) (lf 99135754527527676485877828) (lf 123710025179345) (lf 3244337)) (node (lf 95668720124038) (lf 1712209) (lf 68726792429613) (lf 3391845)))) (node (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 132505178579089) (lf 62129856897071)) (node (node (lf 7674638256168252850312) (lf 109961632350236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11437260579116744491030) (lf 48934106603545) (lf 16443547861)) (node (node (lf 10330573015638421454868) (lf 16912449576) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 55531042086981) (lf 139103053652125) (lf 3391763)) (node (node (lf 10625756950164884652048) (lf 131955757547606) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1679555) (lf 107598678076773038304034852) (lf 3293509))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488437388) (lf 14698586323) (lf 70926084202545)) (node (node (lf 46730922074131) (lf 116558836432926) (lf 46730922074131) (lf 46730922074131)) (lf 9224227824150620029082) (lf 14564368585) (lf 68727732019261)) (node (node (lf 981886983952629915) (lf 13422362678) (lf 981886983952629915) (lf 981886983952629915)) (lf 8412670172895966150788) (lf 15101321435) (lf 3522845)) (node (node (lf 1368227) (lf 138553901154406) (lf 1368227) (lf 1368227)) (lf 14027432133) (lf 130857387704486) (lf 3359055))) (node (node (node (lf 40134925950983) (lf 117657408552976) (lf 40134925950983) (lf 40134925950983)) (lf 16040452239) (lf 121510599237829) (lf 958515)) (node (node (lf 116558232961156) (lf 13422362659) (lf 116558232961156) (lf 116558232961156)) (lf 34638576148511) (lf 14698569883) (lf 1139544861982818492)) (node (node (lf 8117414155484147122316) (lf 15033172035) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 127007083520135) (lf 53332690051153) (lf 3424553)) (node (lf 1368103) (lf 7449862223) (lf 876643) (lf 3211615))) (node (node (node (lf 1171471) (lf 14227767320) (lf 1171471) (lf 1171471)) (lf 16174686353) (lf 103367511405016791359471638) (lf 2056403)) (node (node (lf 47832446984199) (lf 16107462768) (lf 47832446984199) (lf 47832446984199)) (lf 104466222547104) (lf 105180088500219139439820828) (lf 3260675)) (node (node (lf 7010483411371519295630) (lf 13422649416) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 99135754527527676485877768) (lf 1013431976714764496) (lf 3424565)) (node (lf 26940786663433) (lf 53331750395977) (lf 132507057823949) (lf 3539301))))) (node (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 10920940892388331929608) (lf 62128917192721) (lf 139104127590605)) (node (node (lf 113810124955783) (lf 876568) (lf 113810124955783) (lf 113810124955783)) (lf 3959873587) (lf 122610110881943) (lf 8389566565)) (node (node (lf 117658348609682) (lf 548904) (lf 117658348609682) (lf 117658348609682)) (lf 811075) (lf 121510733455517) (lf 3449251)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (lf 119311039013061) (lf 1859683) (lf 3408183))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 8855446076609906966728) (lf 132507192058031)) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (lf 4228358203) (lf 53332287332377) (lf 1999064)) (node (node (lf 32437673631771) (lf 14227767348) (lf 32437673631771) (lf 32437673631771)) (lf 117111747322053) (lf 9298167940976408625308) (lf 3424537)) (node (node (lf 123705863954577) (lf 15772418144) (lf 123705863954577) (lf 123705863954577)) (lf 1794243) (lf 9003074083391570215076) (lf 3408201))) (node (node (node (lf 11208302727) (lf 9663873040) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 8043744303020015894674) (lf 111225344864161882050265136)) (node (node (lf 29138736029701) (lf 10604077086) (lf 29138736029701) (lf 29138736029701)) (lf 68723570810925) (lf 6376087635) (lf 114852675792889672658419772)) (node (node (lf 85837127663781805736280084) (lf 15435874358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 56630687899719) (lf 15101321423) (lf 3211553)) (node (node (lf 55528357437477) (lf 138554572243056) (lf 55528357437477) (lf 55528357437477)) (lf 15906480325) (lf 57731273498697) (lf 3490133))) (node (node (node (lf 40133852274697) (lf 138548129792016) (lf 40133852274697) (lf 40133852274697)) (lf 26941055115281) (lf 9002984002601856041108) (lf 1007715)) (node (node (lf 47830433718291) (lf 14362632278) (lf 47830433718291) (lf 47830433718291)) (lf 12819226783) (lf 68725987057755) (lf 16779034814)) (node (node (lf 34636696870935) (lf 15436636262) (lf 34636696870935) (lf 34636696870935)) (lf 8486466154191170060422) (lf 106389051217826615441096736) (lf 3195179)) (node (lf 56627600613383) (lf 14027448463) (lf 2056427) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 123709085573265) (lf 9298240007368016167116)) (node (node (lf 44531361898505) (lf 86871887822876) (lf 44531361898505) (lf 44531361898505)) (lf 11363464594523139899412) (lf 999917878962176150) (lf 7852564533)) (node (node (lf 13745439023113) (lf 14362001448) (lf 13745439023113) (lf 13745439023113)) (lf 1859779) (lf 123709890928797) (lf 3383707)) (node (node (lf 53328528793625) (lf 131955623329876) (lf 53328528793625) (lf 53328528793625)) (lf 972888033719779464) (lf 8634112179769926238370) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 5839167571) (lf 16040911023)) (node (node (lf 10403111059) (lf 10940039198) (lf 10403111059) (lf 10403111059)) (lf 8254873627) (lf 119311441764553) (lf 8255135803)) (node (node (lf 87421711769747) (lf 15435874356) (lf 87421711769747) (lf 87421711769747)) (lf 117111478853765) (lf 53332690001999) (lf 3244315)) (node (node (lf 15100813469) (lf 15301697636) (lf 15100813469) (lf 15100813469)) (lf 6241787981) (lf 108203214782563847118798886) (lf 3539273))) (node (node (node (lf 13355835527) (lf 9664004112) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 51132995510293) (lf 132507124990160)) (node (node (lf 46732801187861) (lf 1335336) (lf 46732801187861) (lf 46732801187861)) (lf 16980091067) (lf 14967087323) (lf 114852675792886373586534460)) (node (node (lf 103914386186389) (lf 16912449590) (lf 103914386186389) (lf 103914386186389)) (lf 56630687883271) (lf 14967070879) (lf 3309861)) (node (lf 55528894341157) (lf 15906480269) (lf 57731273269289) (lf 3424599))) (node (node (node (lf 110510650499207) (lf 1335320) (lf 110510650499207) (lf 110510650499207)) (lf 11216124826914795126800) (lf 52232641470535) (lf 811059)) (node (node (lf 30238247673863) (lf 15302156388) (lf 30238247673863) (lf 30238247673863)) (lf 12819226783) (lf 68725987057749) (lf 211114890592368)) (node (node (lf 86441664234464075638292494) (lf 16912449603) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 40136939708425) (lf 123710025212121) (lf 3326251)) (node (lf 88859811084653856798556166) (lf 16040845519) (lf 68727060930637) (lf 3162467)))) (node (node (node (node (lf 873787397950718084) (lf 3408241) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 114912724066449) (lf 9298226494919463764140)) (node (node (lf 7674566190327676371080) (lf 10469425180) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 93091568025196665124454420) (lf 1777753) (lf 2007253)) (node (node (lf 48930482233365) (lf 876584) (lf 48930482233365) (lf 48930482233365)) (lf 55531042054213) (lf 139103053717709) (lf 3326221)) (node (node (lf 53328528777233) (lf 126458199326806) (lf 53328528777233) (lf 53328528777233)) (lf 876635) (lf 107598678076773038304280612) (lf 3178821))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 5839151123) (lf 1974385)) (node (node (lf 1220629) (lf 10603749406) (lf 1220629) (lf 1220629)) (lf 12819325083) (lf 14564384969) (lf 2056411)) (node (node (lf 120407194820755) (lf 16912449588) (lf 120407194820755) (lf 120407194820755)) (lf 7822338331541218279556) (lf 12913153249393756454942) (lf 3391773)) (node (node (lf 417827) (lf 15435915366) (lf 417827) (lf 417827)) (lf 5167947789) (lf 127008828350631) (lf 3293515))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 102762974708232082422267924) (lf 1007733)) (node (node (lf 117108525670533) (lf 1335350) (lf 117108525670533) (lf 117108525670533)) (lf 16980091037) (lf 14967070931) (lf 1139548161054703804)) (node (node (lf 8117288054694580748428) (lf 14228676692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 127007486189767) (lf 14966972575) (lf 3326247)) (node (lf 125905692565637) (lf 6376005711) (lf 62129453998121) (lf 3391835))) (node (node (node (lf 86321394720901) (lf 548888) (lf 86321394720901) (lf 86321394720901)) (lf 11879686289) (lf 103367511432038939215151174) (lf 2007267)) (node (node (lf 47832446984211) (lf 1335403) (lf 47832446984211) (lf 47832446984211)) (lf 1548465) (lf 68725987057693) (lf 3195139)) (node (node (lf 105014166282395) (lf 123158724870216) (lf 105014166282395) (lf 105014166282395)) (lf 99135164195684672269221896) (lf 123709890961617) (lf 3309873)) (node (lf 26940786663461) (lf 53331750412361) (lf 110016382146554406048989228) (lf 3424613)))) (node (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 132506252353737) (lf 13503521126143666798638)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11437512784544503578662) (lf 53332287348809) (lf 7986798679)) (node (node (lf 10330573011789929414664) (lf 442420) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 55531042021381) (lf 9298167940976811344076) (lf 3178773)) (node (node (lf 88521357631633) (lf 138552827412566) (lf 88521357631633) (lf 88521357631633)) (lf 1794253) (lf 1099008066820260036) (lf 3342661))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 14295916691) (lf 70926084186161)) (node (node (lf 46732801122323) (lf 117658348077086) (lf 46732801122323) (lf 46732801122323)) (lf 1548349) (lf 15101272265) (lf 70926889492541)) (node (node (lf 981886983818403986) (lf 14227767350) (lf 981886983818403986) (lf 981886983818403986)) (lf 1630279) (lf 123710025195679) (lf 3408159)) (node (node (lf 1466531) (lf 16107044971) (lf 1466531) (lf 1466531)) (lf 14832771277) (lf 127008761233574) (lf 3375445))) (node (node (node (lf 22541666164741) (lf 123154966773776) (lf 22541666164741) (lf 22541666164741)) (lf 8781505959783715618958) (lf 119311307415701) (lf 1007735)) (node (node (lf 116558702747780) (lf 13423108168) (lf 116558702747780) (lf 116558702747780)) (lf 34638307647519) (lf 16846119067) (lf 16846282975)) (node (node (lf 8117414157133615890572) (lf 15033983072) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 127008023109831) (lf 53332690051105) (lf 3457321)) (node (lf 30239724216359) (lf 100949364644900102929432590) (lf 1007723) (lf 3318163))) (node (node (node (lf 87420906365063) (lf 14362001432) (lf 87420906365063) (lf 87420906365063)) (lf 1080961229026328720) (lf 103367511432038939215052822) (lf 1859795)) (node (node (lf 84023517438318590189256710) (lf 16912449571) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1597507) (lf 123709890978005) (lf 3293443)) (node (node (lf 8191210140627843104918) (lf 131954818023496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 99135754527527676485861384) (lf 1013431976714764448) (lf 3473717)) (node (lf 57727112241161) (lf 62128917192781) (lf 132507057823917) (lf 3359079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27261a3849f08ed 0x1c9e393882d0fc9 0x32c277811d0ad2 0x10bc23d49cb894e) (w 0x1b143348450939b 0x1c2441c87c5139f 0x16743fb87f90e0e 0x27462f583170ba2)) (q (w 0x274e17282e90439 0x11e24eac8370fe9 0x1f2c23cc47f0cc6 0x48423fc7230e1e) (w 0x276629884a113af 0x1b6e36e86750db5 0x1b7629884a108f1 0x1a444edc0cb0525))) (q (q (w 0x154424649dd8502 0x278642087ca93bf 0x279623c89e38f4a 0x1e342d8866f0545) (w 0x1f4c384870b100a 0x173c0f284790fa2 0x1e12384c6a3068e 0x27a639189e79082)) (q (w 0x27ae140811d0542 0x20dc41a49ed8196 0x1b144f8c7e313df 0x16a24fac56913e7) (w 0x2222d1c5a30cee 0x127408e408984ba 0x19f437145a981e6 0x17ec019833893ef)))) (q (q (q (w 0x1acc36a846108ca 0x1c8a4fcc43d0d36 0x48423d89fb93c2 0x11ea4fec0670946) (w 0x118a4ffc6650ce2 0x1192231c46b0cf2 0xa04150446b8cfa 0x1b52501c0fb1403)) (q (w 0x281e34d8a058d62 0x2826217849b08a9 0x190c36289ef102d 0x283606182929417) (w 0x281236ec0ed0db9 0x284649b8a0f8d26 0x24d449b85fb1259 0x26ac0d488ca9427))) (q (q (w 0x285e173821c942b 0x12f44934a1985c6 0x12f443e4a1b924a 0x12fc4404a1d90f6) (w 0x20dc39b4a1f90f6 0x288635886d88e6f 0x288e3e588410f7d 0x1ce63be882d0e71)) (q (w 0x1f82512c8310f65 0x288c22b4a279082 0x1c3c41186729453 0x28ae34986a69047) (w 0x15fa516c6970d4d 0x191a517c1a90a96 0x20b43be4a318bd2 0x28d617586e69467))))) (q (q (q (q (w 0x20743e84a378aaa 0x279c3bc4a39900a 0x28f633685989477 0x1f8c51fc8370f81) (w 0x290e196838e9483 0x1fa2522ca270f95 0xabc09647e98fd6 0x1dec14a42af8996)) (q (w 0x20b43e144cb8e0a 0x29262a2848e948f 0x1b5a525c32708c1 0xd6c2494a4d8d62) (w 0x29464208832949f 0x9261268249053d 0xa3a126c785053d 0x24da147c2990cba))) (q (q (w 0x17ec36d42998d26 0x1cee385873a94a7 0x1eda52ac69b124d 0x8341cc876d0fbe) (w 0x29661ad801694af 0x114e229865b08b5 0x1dbe10687030edd 0x87252dc2eb0305)) (q (w 0x1a6c2324a5d8d6a 0xef41c84a5f8a36 0x20dc3bd4a61871e 0x147430086da94c7) (w 0x299e3f5878094cb 0x29ae14a8a698f8e 0x20743e24a6d88ae 0x166422b8a6f8ff2)))) (q (q (q (w 0x29ce520856c94e3 0x116253ac5eb1105 0x116a53bc2970ce2 0x1fac3e3445b94e6) (w 0x29ee3488a6c94f3 0x296253ec4ef1119 0x17a436d4a598616 0x2a0642087fe94ff)) (q (w 0x2a162d88a838fe6 0x832543c67108ad 0xf141d4476d8eda 0x160c2c283e9099e) (w 0x111409a84e09513 0x6a42a58a5a888b 0x22bc45c801694b7 0x2a2e27b814a9173))) (q (q (w 0xa4c546ca331071 0x30c27b82c90d92 0x28b44b94a8f8d16 0xd6451689829523) (w 0x125c25584a71522 0x2a4e24b86a69523 0x2a56548835910fd 0x2a5e49284a5124d)) (q (w 0x2a6643d84a510f9 0x2a4454a86a70d2e 0x20dc3ad4a91892e 0x126443e4a958ef6) (w 0x1692548ca910942 0x28b45484a9b865a 0x19c41494a91892e 0x2a7e25e86a6953b)))))) (q (q (q (q (q (w 0x28944064aa18d2e 0x20b43e74aa38732 0x2a9641687a88f9f 0x2aa61be8aa78fca) (w 0x1ac43714aab8ad6 0x1e264168788955b 0x2abe0fa82550dd1 0x1a44234ab1837a)) (q (w 0x2ad641586f89567 0x29d255bc0030ed2 0x8dc30a4a758b3e 0x1d7255cc59f0b4a) (w 0x1ed23aec819105a 0x2ad61cc8003156a 0x2aee38788330d89 0x1b224f9c9f30ac9))) (q (q (w 0x1b2255ec705106a 0x2b062b68abf93e2 0xa42513ca270f09 0x20ac3da4ac38502) (w 0x2b1e3338596958b 0x12c41b183e91561 0x1541858aa1145a 0x20dc3d34ab18b72)) (q (w 0x181c2cf4ac98f82 0x2b3630385a09597 0x872567c281053d 0x1662168c2d105b2) (w 0x1c0c38042d98396 0x1c0e33685948e03 0x1c143e087f508a2 0x1c143f185688feb)))) (q (q (q (w 0x29d62f48a7495a3 0x1e34569c7eb0fa5 0x2b5e0e5820295ab 0x115256cc6b30d05) (w 0x2b6e34884f1019e 0x166256ec9f10ad9 0x7d256fc1cb0baa 0x2b8e3728ae184aa)) (q (w 0x1540de8ae58cea 0x1a9c2428aae95cf 0x10bc43f8ae795ce 0x2aea574c055037a) (w 0x11dc44587cb14ea 0xe041c186a30ca6 0x1214354836310fe 0x1ba4372852907d2))) (q (q (w 0x21d40fa825504a2 0x1540de833f0616 0x2ba42778a910b6e 0x1a9c2dc8ab110fa) (w 0x12141c1836294eb 0x944374865307d2 0x1bb444581f504aa 0x6f418586a714ea)) (q (w 0x6f457285b900aa 0x2b8a53ac5b900aa 0x15455dc1bd0d62 0x22343448a7495c7) (w 0x16e4558887d15c6 0x2ac617588b494eb 0x2b82572c6950d4d 0x2b42574c055037a))))) (q (q (q (q (w 0x21743bd86ed0332 0x19c42178295133a 0x2b4606584ef0d12 0xa5437682811299) (w 0x1c2c41c87810d8a 0x11543e187c70e0e 0x95c128809915a2 0x17a41e785fd03ea)) (q (w 0x6f42d2859f0386 0x2bae06584ef0d12 0x199414084771281 0x25140e5890495db) (w 0x6842d488a095df 0x7d412882fd030e 0x11da578c0cb037a 0x2bc45774af38d46))) (q (q (w 0xa5414982bf0592 0x1f2c392878115da 0x1f1c38787050e16 0x1a2422a87bf0f82) (w 0x69404e4aed8196 0x9440e5865315a2 0x26540fa890f04ae 0x6f45758aed085e)) (q (w 0xafc17e425789de 0x15a43648ad1830e 0x1f2c38787e11066 0x10bc35186ed08ee) (w 0x1a2448f8929126a 0x17ac4a64aeb89de 0x10bc5794aed928a 0x9443298aea95df)))) (q (q (q (w 0xe0c2ac825703ea 0x121426083850702 0x1aa435b83a90d4e 0x2ba437285e70cea) (w 0xcfc185852907d2 0x16e402a81bd0ab6 0x112453a8a910b6e 0xe0e200856c84af)) (q (w 0x1540de8257155d 0x10bc22a42578b72 0x194c118864e870b 0xd8c1f48aae95d3) (w 0x260c34b86a7097a 0x2abe02a81bd0616 0x1214575c6750d4d 0x2aba578c6e90dca))) (q (q (w 0x2abe02a81bd15ce 0x2bce34b84b10d4d 0x2b9e02a81bd15cd 0xfa457ac2eb0dd1) (w 0x11b402a830b06c6 0x14a457a4af7955e 0x1e3438587d308f2 0x3cc35181dd054a)) (q (w 0xa8c140892695eb 0x11e43e9870b0f1a 0x2bd416d86e90a52 0x77449f86a301e6) (w 0xcfc3538af7097a 0x1f4e2dc8aaf1522 0x1f4c33a82eb0dc9 0x1a8c50147d38b72))))))) (q (q (q (q (q (q (w 0x2bd635b85589407 0x2b8437486e507d2 0x156c557846d0fa6 0x1f4e2dc8055037a) (w 0x193e3278ae90c2d 0x95e53a82570fa5 0xa8a3e9c6b90439 0xa0423c8aaf95aa)) (q (w 0x3b44ec4ad581e6 0x2b864f7872493b3 0x1cb2574c7eb0f59 0x2bde091872d8e1a) (w 0x225257cc31708a1 0x291c41c4afb818a 0xc44362845315fb 0x1a242d085a50bd2))) (q (q (w 0x1b24334845495ff 0x1c2c41c87c71603 0x1c2e3be87810e0e 0x1be637d86f90005) (w 0x1c2a126c70f0499 0x1f0c22a46fb8d12 0xa4c41c86710e0e 0x1c1e34486fb0d92)) (q (w 0xdda385c6950b3d 0x11523bec4531592 0x1f0414a87c38ce2 0x94417e47c78ef6) (w 0xf0430b425184aa 0xdea581c6510ca6 0xfd43294b058baa 0x2c26098817e960f)))) (q (q (q (w 0x25fa585c2bf0d91 0x482586c9790bd6 0x1ac5824b0f80ca 0x249418b892c960b) (w 0x2c4e1da86c49623 0x1e3a3b1c70d0ec5 0x175c1be478f8e1a 0x2c5e0358b158802)) (q (w 0xa5258cc13102b5 0x1e0a58dc0cb0502 0xc644bc470d8e1a 0x2adc1064b1d863e) (w 0x1f1e06587c6956f 0x114c0e183110b49 0x1f1e06587c10f8e 0x1a2458fc6fb0525))) (q (q (w 0x1da63b4820c9643 0x1152591c66f053d 0x2c9e3628b2595fa 0x2ca6344865f0cc6) (w 0x20cc22a86690d89 0x2c9a595c6890f7e 0x2cb6344866b0ce2 0xdea597c6670b29)) (q (w 0x17544d94b3180d6 0x1ed63da83989667 0x20d422886690d91 0x206a41ac7050f82) (w 0x2cd63f3881b903a 0x2cde18b85d106e9 0x1c92573c5b915cd 0x48c3bdc77b106e))))) (q (q (q (q (w 0x1a4406582949673 0x1eae40e87aa9677 0x32c57d4b3d8e52 0x2cfe059828a95f7) (w 0x21625a0cac908ad 0x114a5a1c401080e 0x213a5a2c7050f82 0x15b25a3c06b00ce)) (q (w 0x16825a4c1230e4e 0x20dc3e34b4b8c12 0x2d3651f87248f8f 0x1bce37a86f30005) (w 0x26d237ac12f02fd 0x2d3e34a82990396 0x1c1638287c108a9 0x11f43e0c9e10ef1))) (q (q (w 0x1a8c0798b1b16a3 0x1d7a5a9c691085e 0x2d56394875f903a 0x2a4419f8b53129d) (w 0x16a44fd847c96af 0x2d6621786a301e6 0x157c4da87c70f99 0x2b545ac81cb08fa)) (q (w 0x253c48e86a301e6 0x16dc0ee833f16ae 0x2b9c4cf842f1522 0x29d449b80cb0d22) (w 0x1f1e557847c8b6f 0x2d5e35180f30502 0x10bc2db8299129e 0x2a440ee833f133e)))) (q (q (q (w 0x2cea2dbcae714ea 0x179c3e94ae78e1a 0x11545a6811c8fa7 0x2d765a6845496b7) (w 0x2d7e0d981b71675 0x16da5b0c0ef0241 0x63c4ec45b784ae 0x2d8e35886e493b3)) (q (w 0xa7615286650539 0x3b445a42a585b6 0x15455d85b696cb 0x12f41b145b78b72) (w 0x2d9e3bd82949577 0xa8a5b4c0610245 0x16e45714b6b8502 0x2b563518ad495c7))) (q (q (w 0x11f25b6c3350b49 0x95c4c84b6f8ce2 0x2dce063812296e3 0x2dd60e585d50409) (w 0x1c3e38787850545 0x16dc5b84b7781d6 0x4bc0ac45b795c6 0x2de603c809a96e3)) (q (w 0x2dee149866b0d91 0x299e3958a670525 0x2df623c8a450ad5 0x60a5bfcb3d0241) (w 0x1ac5ba4b8181c2 0x14c417588ca9707 0x7744a78ad50dd2 0xd7c12b8937133e)))))) (q (q (q (q (q (w 0x2a442dc833f07d2 0x2aea12bcae314ea 0x1a5c18586a715e6 0x2a4657b87ec94eb) (w 0x1a2c41e878116f5 0x16dc12b8a749577 0xf0c213425780aa 0x1d622dbc09d012a)) (q (w 0x1e163c28ae39082 0x2b6a3e3c6a30f8d 0x29ce21784f114e6 0x1a2c16480cf163d) (w 0x2c7e2f586c495ef 0x2dee15d82b90d05 0x2e162f882c70d8d 0x1f725c3ca450ac9))) (q (q (w 0x14e629c8399144a 0x250c4c98ad51255 0xd8c24b84bf1102 0x19d429483e90d4e) (w 0x95457886e50dd2 0xcfc0de81dd03ea 0x24a2512c0550616 0x2b564398927093a)) (q (w 0x16e612b85b91449 0x1694512c3c70b41 0x2e263ae820695e3 0x2bda5c5c7630405) (w 0x15542474af789f6 0x2e3e3378596971b 0x1e0c3fb8b91852a 0x20fc41c8795105a)))) (q (q (q (w 0x194c1e086508f07 0x81c5aa81229727 0x13025cac06b0bae 0x2d625cbc35f06ae) (w 0x1ac1034b59893a 0x19b42d64b998bae 0x28225cec47d1737 0x11525cfc0c509f6)) (q (w 0x2d3408d4ba189f6 0x2e8e2c685be8237 0x115a5d2cac906fd 0x46e0c480c50236) (w 0x12325d3c5410919 0x1b9a5d4c4410a76 0x288c22a4bab8a86 0x19442c4bad939a))) (q (q (w 0x1a245cf4baf80d6 0x2ec63f58806973f 0x13ec42087bf08a9 0x10bc4e68afb0f96) (w 0x1a1434b892715aa 0x8723e5c89508da 0x1b9a166c2cd05a6 0x152c3734bb38a52)) (q (w 0x2ede3468456976b 0x1e62528ca510ffd 0x2c9436447999062 0x1eb65d887ac964b) (w 0x20625d8c66d0b61 0x200c3228bb9905a 0x288c23e4bbb8b5e 0x1a7c1a3849b1412))))) (q (q (q (q (w 0x13ec53b4bbd885e 0x1b3253bc0cf0592 0x16125dfc6c90c72 0x2bf43664bc18826) (w 0x1fde41687f69787 0x16525e2c7eb0ff5 0x17a436b4a6f94de 0x201640e8804978f)) (q (w 0x10bc588849b08ad 0x15142c14bc986d6 0x10342a085829797 0x14ec281857e979b) (w 0x1ffe57187fe979f 0x1672571c5eb0d8d 0x1dfc53b4bd186e6 0x29a422c4a778f8a))) (q (q (w 0x1fe640e87f897a7 0x16fa3d4cbb90f51 0xaf240ec1dd067e 0xc442cc4bb98262) (w 0x2f5e098815897ab 0x25fa5ecc5fb0dad 0x16fa5edc99d068e 0x19ec3724bdd8092)) (q (w 0xdfa5f0c5c317bf 0x1c040014be3880a 0x2f962a184928e03 0x1b925f3c06906fd) (w 0x16242d74be98c32 0x2fb62a1848e97d7 0x16c25f7c5750dc5 0x2fc634f83470b12)))) (q (q (q (w 0x2fce423826b1115 0x271a5fac7d30dc9 0x1caa5fbc86704d6 0x13404a4bc5978a) (w 0x9ac42c4bf9808e 0x340834bfb92fe 0x126c4e641078216 0x200e41688028217)) (q (w 0x1192416c405108d 0x14a42bf4bfd8a1a 0xb54167821c97ff 0x1a440678ba09803) (w 0x30162c685ba9807 0x11da5d6c42f1759 0x1e543a24c07868e 0x2ffe2718bfe8e8b))) (q (q (w 0x1ba4373862b0fa5 0xa8416d86e69813 0x303633586a91817 0xc8c1cc8ac50f35) (w 0x303e2f585ef158b 0x169a50bca171811 0xbb43734c118cf6 0x26d2609c7d3043a)) (q (w 0x22260ac981062e 0x6fc145408987e6 0xda618583688517 0xd9231ac5e30c69) (w 0xc3c2c743658616 0xd8e18583628b1f 0xcf2223c30d088d 0xc2419b433d8612)))))))) (q (q (q (q (q (q (q (w 0xce61848338866f 0x7d219dc3090675 0xc2c1b341f5837a 0x183e2f0860e86cf) (w 0x1852309c5e10c25 0x178430846158bc2 0x185e2f086168c23 0x76a0ecc1bb03b1)) (q (w 0x1a4c5a741db8376 0xae615c8b3e969f 0x17da2fcc5d90bf1 0x6d40f645f78bb2) (w 0x7c60da81f083db 0xc920f7c1b503dd 0xc0419143258602 0xd4e18183528647))) (q (q (w 0x187a1a8c30306a1 0xc04190461f8bb6 0x18862ed86208643 0x74a2c5c5dd0b15) (w 0x6cc0ea41d38366 0x2c6e3488b1a83ab 0x2a6a566c6991599 0x1a645a54a9b8d3a)) (q (w 0x2d2e34e8b6c967f 0x27225b6c5c717e1 0x1a3c56f49c98d3e 0x2c5e2558b1695bf) (w 0x29da5d0c6891741 0xc245444a778d12 0x1e0e34787829513 0x27e2539c49914e5)))) (q (q (q (w 0x1a1c4e849f9874e 0x2c9e3448b2693a3 0x30325f8c5d9181d 0x1bfc0014c0d8cbe) (w 0x1bde37b80028dff 0x292001c6fd0005 0x1c7405246fd8e36 0x1c6e3b2820c814b)) (q (w 0x83238ec7670419 0x1ec41cc420d8ed6 0x1d9e3d983988ecb 0xe623b5c7b70731) (w 0x1eec1dd43998f72 0xf7e3de83de8777 0x162a266c7d70999 0x1fbc2c547b18fe2))) (q (q (w 0x1ece41286728b17 0x19ca3dbc8290ce5 0x210437e4673904e 0xf7e42083de8dfb) (w 0xeea052c8370149 0x20dc26643bb906e 0x1ece41b87b2899b 0x1caa38cc7eb0e31)) (q (w 0x1fac3a1472b8fd6 0x1cf63ca873c8e87 0x1d9238dc82f0e35 0x20bc2c54765905e) (w 0x1bde41886f68b17 0x1d9a38ec8310e39 0x20ac3a647679062 0x1d4e41587528e9b))))) (q (q (q (q (w 0x1e823cac82b0f35 0x2044001479b9056 0x836408820c8007 0x1e72399c7df0e65) (w 0x1f7c37f479d8fbe 0x1dae3ef876a8dff 0x1d5a39ac7930e69 0x1e4c38b47578f26)) (q (w 0xe8e1d180168e2f 0x5a186c30d002d 0xbfc00b43098612 0xc2e185801685ff) (w 0x5a187c30f002d 0xe9c00b439d873a 0x1e4e4848016874f 0x5a3d0c963002d))) (q (q (w 0x255c00b47b992a6 0x1ef64b880168f77 0x5a3ebc96d002d 0x24ec00b47df92b6) (w 0x1fbe4b380168fd7 0x5a3f8c879002d 0x248c00b481192be 0x209e42b8016904b)) (q (w 0xea200bc89b002d 0x236c1d44015802a 0x2e00583a89053 0x20a2008c0110751) (w 0x7042c743a991f2 0xae60df82b88b1f 0xc3a17fc8d905fd 0x6e43d8430f8382)))) (q (q (q (w 0x162e0dc858a8f63 0x1e823c9c8cf0f25 0x237c3dc47a191de 0x1eee47187ba8f73) (w 0x1f5a3dec9010f79 0x239c3ef47d791fa 0x1fae46b87ea8fbf 0x1fc23f7c8f30fdd)) (q (w 0x23ac40847f190de 0x209646988249023 0x5a413c84d104d 0xe7c4fc40179122) (w 0x20ae1808bf09053 0x2e423e5c7cb0531 0x72c2ce482f8396 0xa141418ab69063))) (q (q (w 0x20de14782930392 0xa42420c9d50b2d 0x20e438687f7171e 0x174c2f586c7107e) (w 0x2b8a426c68b0396 0x1e3c15048578d0e 0x14f42a3801090f3 0x236e11c86d89137)) (q (w 0xed452b48f98c26 0x165c2cc85d9044a 0x24941a3892e9213 0x10dc1a486f89247) (w 0x1b5249dc47b08f2 0x1d7432548f991f2 0x9ac03284070412 0x255e3fc859692a7)))))) (q (q (q (q (q (w 0x257e333895b8efe 0x1a3c2e9884d0522 0x27a4b1c5eb0396 0x19ac4b14967882e) (w 0x8ec04f484d909a 0xe0e255838292c7 0xc824b6c0e10921 0x199c36249718f2e)) (q (w 0x1a1c4ea89ef0b2e 0x10cc2188ab493f3 0x2b8e200837e956b 0x2e4627880c508b5) (w 0x48c5f8cb4d08a5 0x305e27880c5181f 0x298c51f8a870525 0x1b641188a5c950f))) (q (q (w 0x19ac5904a5d8db6 0x79c55b47078e0e 0x1ac437341e783c2 0x9dc138821c9643) (w 0x306e07286f89833 0x30761fd83ff0731 0x2faa60fc0c10245 0x14b42b44c2183ca)) (q (w 0x48414d82069847 0x309639688208537 0xa6e3b1872d0535 0x309e42981ab112d) (w 0x2c82614c2890541 0x13946114c2b8aaa 0x2f4071811c9847 0x1b5c1e5861281c7)))) (q (q (q (w 0x19c433182a0985b 0x1c8c51f89e708aa 0x30be075811d0e4a 0x2c82618c6710541) (w 0x30d62aa8c3385d6 0x16c261bc0eb0241 0xf2c36c4c3983ca 0x30f61aa89de9877)) (q (w 0x1bfa61fc5171495 0x30943234c418172 0x310e0f182a2984b 0x311603b8071013d) (w 0x252623c2eb05f9 0xffc2b64c4980f2 0x16407481209897 0x6e42cb88ec989b))) (q (q (w 0x3bc60d4c4f8366 0x314603581209837 0x314e0d581a11095 0x293a62ac0eb0541) (w 0x1d140b84a4f8206 0x25bc2f5859498af 0x3166180830712c2 0x27e262dc4ef0ad9)) (q (w 0x1e4262ec5eb09de 0x83615382e1041a 0xbf2170c0b708c9 0x177c362479185b6) (w 0x318635686c898bf 0x318e182830108a1 0x17e2632c1a1188d 0x319e2ec87651016))))) (q (q (q (q (w 0x31a6137871b0ee1 0x17e2635c0250b39 0x1c043cf45f9844a 0x31b618080250642) (w 0x31be21d84af091d 0x31c618183011609 0xa7a639c5dd0b2d 0x176462f4c758486)) (q (w 0x31de0d28c4698bf 0x2faa020c0410b61 0x48a63cc2450482 0x2ad263dc05f0192) (w 0x318c22a8453063a 0x10601f804098fb 0xa7a63fc5551195 0x188c3294c8185b6))) (q (q (w 0x321603582049907 0x31b2635c1cd18d5 0x188c374444f889e 0x32262aa88b4990f) (w 0xdf2645c5870b2d 0x17646394c8d80d6 0x17d411186c698e7 0x324659786c6991f)) (q (w 0xc22649c3f706f9 0x1ac0914c95806a 0x3266201837e992f 0x2b1e2fa8ac7191d) (w 0x8125b0c05916c1 0x28c22a40238046 0x443d040a3817a 0x822647c00b002a)))) (q (q (q (w 0xa8a64dc1cd00be 0x2d541044c9d83f2 0x188c2e04c9f8246 0x328e0d081409943) (w 0x124a64ac1bb1929 0x31fc51a4ca581c2 0x9f44294ca79196 0x3ac1514ca9929a)) (q (w 0x32b63148aac9957 0xc2a657c6031499 0x9e417e4cb1802a 0x32ce17581a11812) (w 0x5400580110fbd 0x2a9c1bf499b9336 0x2aa42b64aa78ad6 0x32d63508c209553))) (q (q (w 0xdfa65bc9d31811 0x1b3265cc7290f56 0x2fd265dc5970cce 0x32f613c827313a6) (w 0xbf265fc1e50409 0x16c2660c27d034a 0x16242e48c2107b6 0x2e4a610c1e50d42)) (q (w 0x330e3118cbd0c46 0x16fc2dd82590439 0x1b64301867b0d6a 0xfd42b34cc58db6) (w 0x119c1e28338998f 0x1ad436b4cc988ca 0x2f165e281229997 0x333624680530209))))))) (q (q (q (q (q (q (w 0x31340718c7b0df1 0x31360088c9481c7 0x16f263dc00b0671 0x325631186e30cf6) (w 0x95c371867b0b75 0x202264acc950c46 0xbbc6044ccf8f1e 0x4844f4829c99a3)) (q (w 0x936126875899a7 0x119266ac5551179 0x25b266bc43b0962 0x155445d496d867e) (w 0x336e2aa88b699b3 0x1e3466ec72b0231 0x2cce2eb8b3299bf 0x15a25aacb550241))) (q (q (w 0x9cc10e4ce189de 0x2ddc3914ce384f2 0x38419f849496ef 0x339e393856a99cb) (w 0x13bc4a74ce98246 0x13bc2f587f499d7 0x27542ca47f58d1a 0xd541ad8cb099db)) (q (w 0x33be3508c389963 0x270400a80110fad 0x33ce60e856c99e3 0xcae20b832b0725) (w 0x55267ac6ab0d89 0xd642494cf78266 0xd542a9848c99f3 0x298419e838e99f7)))) (q (q (q (w 0x16ec12c81f499fb 0x1c419542598b7e 0xcae2f2858e80e3 0x163e1c8802b0715) (w 0x1b3a67fc33d0715 0x290422a4d01857e 0x96c31a4a418ad2 0x34165908aad1a07)) (q (w 0x123a61dcc3b1499 0xafc5e34ccd999a 0x2fac0fb8644978f 0xc32683c81b0b2e) (w 0x157c3624d098886 0x180428b8a069a17 0x9d4040809a9a1b 0x18ac17786e484eb))) (q (q (w 0x344607588be9a1f 0x32624e8c4ef13a1 0x3145d04c9980ce 0xc542f985949a27) (w 0x318c4aa4d158d0e 0x34661e383389a2f 0x306c68dc1eb0545 0x34763b687690dfe)) (q (w 0x254268fc80d0c3d 0x3486181830106ea 0x1232691c5330ad5 0x1a8468e4d258a9a) (w 0x349e30c85ae9a3b 0x16ec2dcc5b90b79 0x34ae1f583649a53 0x14c1f4848b06c5))))) (q (q (q (q (w 0x34b605781408917 0x874374825305f9 0x34be35c85e713a6 0x148e293839f0a45) (w 0x1524293c4090b05 0x34ce31a86e49a63 0x119a1b4c3e906d1 0x17ec36a4d358d2e)) (q (w 0x34e633486cc9a6f 0x32f222cca7908b1 0x17cc3664d3b8c46 0x2f760238bdc9a7b) (w 0x11ea69fc5fd0ca9 0x291423d4d418cd2 0x2040be4a458ad2 0x31763768c5c9a87))) (q (q (w 0xd9238bc71700e9 0x15b26a2c48f07d2 0xc8a6a3c649166a 0x1b3a6a4c6f30f2e) (w 0x14a45904add95ba 0x2ec65d889c89a97 0x95e2dd82570b79 0x168257cc68d15f1)) (q (w 0x16343854d4d8b1a 0x33826a8c5e91a9f 0x10ec2484ce1894e 0x355634f89cc9aa7) (w 0x355e16b851b1441 0x1c026acc58d04ad 0xe6449d80e701e2 0x28e42d64d5b8f6a)))) (q (q (q (w 0x28e42d84d5d88f2 0x358621d84609abf 0x2f8a6b1c32d08c1 0x2a045ce4d6580ce) (w 0x1e941be4b9d93c2 0x35a628686da9acf 0x114a6b5c41f0ca9 0x165a6b6c4a5062e)) (q (w 0x29126b7c5890b8a 0x139c2958d71886a 0xe0c4f886ce9ae7 0x160a4f8c4f30bde) (w 0x35de2598d75883e 0x35e626284c708a9 0x21526bdc0f308f9 0xfd4212837700ce))) (q (q (w 0x1a0a1bbc3010606 0x35fe34a8d7d8b1a 0x25744aa806b182d 0x12dc25a84b112a2) (w 0x22dc2478189092e 0x111409b80af1132 0x136c26e84df0602 0x16344b2413789aa)) (q (w 0xdec63885cf12c2 0x32c22b87c50f56 0x2554341806b0d22 0x12dc25886a512a2) (w 0xc041828303092e 0x6542bf895c8d4b 0x115c3e4872d023a 0x1a440618301060a)))))) (q (q (q (q (q (w 0x36062bf895d094e 0x360e230803308c9 0x36044aa8d858d2e 0x4140ba81331132) (w 0xbfc352848f01c2 0xae443b8907026e 0x135426d84dd09be 0x65460b41379242)) (q (w 0x2fc65f8811c982f 0x3140ca84f1094e 0x361e0ca856c9b03 0x318e277868918c5) (w 0x362615f89dd1241 0x318c4b786930db2 0x226409988b69b17 0x363e061811c9b1b))) (q (q (w 0x136c26f82811815 0x35ec3ea878f01e6 0x302e3518303060a 0x36360c781951b19) (w 0x25442518c0b1241 0x61c2bf4c0b92b2 0x12fc2bf4d91897e 0x2d626c9c4db09aa)) (q (w 0x28b444c8955018a 0x12fc6c88d93035e 0x364626a84db0606 0x114a6c9c4bd1b09) (w 0xbfa6cac0c509e2 0x12f46c984650152 0x364e26a84dd0d2e 0x28fc6c98d8b12a9)))) (q (q (q (w 0x35ec3ea87cd0e1a 0x302c6c8895d0942 0x135426f83050606 0x22da605c9590d46) (w 0x302c43b4d8b946a 0x35ea09bc1371272 0x1a8c1828303093a 0x364653482929817)) (q (w 0x60a6c9c62b0dd1 0x15f26cbc6e904ba 0x118a6ccc41f0966 0x22da6cdc0d7065e) (w 0x1b9c60682eb01d6 0x367e20f89509b3b 0x368631683570b75 0x1f526d1c6230dc5))) (q (q (w 0xc14181848118ae 0x36962a386e898af 0x2c17f4da78c52 0x36ae2068da9802a) (w 0x36b62c183e70305 0x7626d7c0cf0525 0xb5c36d4db1846e 0xc1c1818c389b67)) (q (w 0x36ae20c8daa9873 0x1ba26dac54b0dd1 0x33fa6dbc6290aae 0xb5436b4cff8b1e) (w 0x36e630486990d62 0x36ee05480d705fd 0x1f521bbc3771b3d 0x155c005487990f2))))) (q (q (q (q (w 0x8641598c131876 0x236409f813b0426 0x367e358869312d2 0x315e07d853118ad) (w 0xb66183830105b1 0x28825c5cb8b0ff9 0x36fe16b8dbd8d26 0x25ac25b8b1712a1)) (q (w 0x25644b085fb0d4e 0x1eac59d8c0b0396 0x1f1436b870d13c2 0x115c35887c90f7e) (w 0x255434880cb094e 0x36fc28a851b12ba 0x24841408877120e 0xc04182830305ae))) (q (q (w 0x160a6dfc6931272 0x1c343fe4dc1881e 0x4726e2c2951b87 0x37266bd8dc793f6) (w 0x4dc17f8dbf1b3d 0x25441aa84909b3f 0x125c25084ab12b2 0x123c1f484909b7f)) (q (w 0x123a6e6c4b11b97 0x371c23e4dcf8962 0xc1418181951b7e 0x12745a287cc9b8f) (w 0x257428689551816 0x138c18080c31b8e 0x2d625a2c0f30d46 0x25744aa818f0196)))) (q (q (q (w 0x4bc28a851b116e 0x2d41818b451132 0x1a946e54b45815e 0x24844838b4512b2) (w 0x1b5c1e5801510ee 0x2d434989690db2 0x57a059c0b3015e 0x1ce40a346a5830e)) (q (w 0x1a8c62b47398526 0x292625a8a48968b 0x2ca62bc51719ad 0x2f4c14940b38d62) (w 0xc041828691019e 0x315e3498c5697a7 0x37226cac4a71b29 0xc1418181950942))) (q (q (w 0x2ff26e3c0f30d46 0x1f325fec6930976 0x302c24e8691150e 0x371c4ae8bfd12aa) (w 0x2f4a543c0c30602 0x154c00a4bfd89e2 0x2ff44aa8dcf18ae 0x2a1c4ac8a4912ba)) (q (w 0x226409e89210502 0xafc159887705ae 0x2a405a80af0166 0x4dc49c89691b3e) (w 0xb2406187388167 0x119a39cc2810d16 0x2482543c465078a 0x25bc27b81250e72))))))))) (q (q (q (q (q (q (q (q (w 0x21dc44c895d032a 0x2ff61f786e48e73 0x1e3c15082db0dce 0x24846bd82810faa) (w 0x2c35180f30942 0x19f421d851912b2 0x25a4181846708c6 0xb6262bc697060a)) (q (w 0x2c1449087a713aa 0xc0418189070baa 0x2c1625589610d0e 0x25646cfc35f13bd) (w 0x371e35086a312ca 0xcd41978b0512a1 0xbfc6dd896f18ae 0x4dc059873910ee))) (q (q (w 0x241a197c95d1272 0x35ec3e887ab18e2 0x1a8c43b8303060a 0x2592582c95112b2) (w 0x241c1b181e51746 0x1aa437386e507de 0xa843d981dd05b6 0xc1c140868b16ae)) (q (w 0x1f543c787cd01e6 0x21dc18183051af6 0x258449089590d46 0x125c25884bd160a) (w 0x2cc4b7832f160b 0x2ff4606432f9272 0xb6c3c787b30d52 0x35ec5a287d50f9a)))) (q (q (q (w 0x63c6df8dcd12b2 0xc1c182830301d6 0x49443b868b0502 0x248405a8dc7015e) (w 0x22dc5828a87002a 0x36ec19780b5025e 0x24e44b486970e72 0x2574059896f026e)) (q (w 0x1a842e78c38865f 0x1efc54089070e73 0x318c4a88965150f 0x125424b84b706be) (w 0x30f2582c551091e 0x1a842d64bfd896e 0x18b44b589650b96 0x5ec37486190c52))) (q (q (w 0xc1c1818487020a 0x318c3df8a81015e 0x2c145fe8951094a 0x2cc4b7895d1272) (w 0x1ba2243c32f12aa 0xfac0578ccd02f6 0x2ff424389df0916 0x25544ae8939160a)) (q (w 0x121e059896f065e 0x122e082817b0dcd 0x502582c2b70dcd 0x154437382b705d6) (w 0x4dc24384430cfa 0x1bb41c1448792b2 0x654606c96b17fb 0xd9443b8951192a))))) (q (q (q (q (w 0x123c24a8899096e 0x304a62bc0b5025e 0x4fc666c2130432 0x1c26ddc96911b2) (w 0x101c4a88855096e 0x12dc67c40718802 0x2cdc2e2895112ca 0x1a24181896118b2)) (q (w 0x2c5c4834cf992de 0x12dc43b89511b7f 0x1f143d5830315ca 0x1fe43d5807119f2) (w 0x33e64b78c630f8a 0x19ec0eb8d0f0439 0xccc2fe870b0b46 0x285a6e3c96911b2))) (q (q (w 0x241a50bc96911b2 0x30e44834dc98b92 0x25846e486a11873 0x371e64a89651b8e) (w 0x36ec0988cf912d6 0x257463187bf1502 0xbfc005895512de 0x1f8c277896918ae)) (q (w 0x25bc4ae8c63147e 0x306417e4c5792aa 0x15b40cc885505a6 0x371c4b586ed00e2) (w 0x1c64b7896911b2 0x1b9c3548b0b1a5d 0x2c2e4b788d90dda 0x1c45858a1712d5)))) (q (q (q (w 0x21dc0058ccd027e 0x2bc0ba817b05fe 0x13bc4b488d918ae 0x1efc54089590d12) (w 0x29e441e8a3f0fc6 0x25544b7895d18c6 0xbfe15d8b0480e3 0xd940c78c951819)) (q (w 0x125425b887712a2 0x50469680b5091e 0x13bc03888b705fe 0x318c51f87e312b2) (w 0x1c64aa896f12ba 0xbf250bc18f10ed 0x23c0904b059b12 0xb6c58281ab10aa))) (q (q (w 0x494075817102de 0x1bb44b58ce310ee 0x4f450b85690ace 0x1cb4277896911b2) (w 0x1f8c3e4870d0e8a 0x23e45b8c63147e 0x1a842da81e5120d 0x1bb44b5862312ca)) (q (w 0x21dc30c818f0ad2 0x23c15d82b70dca 0x13bc1838303116e 0x28fc3f187bf1502) (w 0x14a44b7895d18c6 0x23c0b08cda811f 0x1c64ac895500e2 0x21da047c6790d4d)))))) (q (q (q (q (q (w 0x24e42438071094e 0xcbc4aa895d026e 0x302c43b40718166 0x318c09bc7bf13c2) (w 0x1c40b7c499027b 0x24e44ae832f12aa 0x36aa038c0b312de 0x1a1c62c432f92d2)) (q (w 0x2b4c339448792c2 0xc0c07984808b6b 0x6bc2c048d9860a 0x150c057848a942f) (w 0x1274514448b97da 0x32c24589591816 0x19d433c869712aa 0x24e418083050d4e))) (q (q (w 0x25bc345807110ee 0x32c514448b8166 0x12ec4ac89551816 0xc041828497096a) (w 0xb640e58dc4960b 0x1a2c582848a85b3 0x2cc4b789391242 0x1a9a038c07110ee)) (q (w 0x69c2c140b3896a 0x1234029848e834f 0xa0406582d88917 0x258434688771242) (w 0x2c2e2e5896a960b 0x303621d84b10915 0x254424b8a8718c5 0x1d0e3a1878c98af)))) (q (q (q (w 0x258406585c905b1 0xb6634b869512aa 0x2484140868b0d4e 0x315c4aa4ccd920e) (w 0x12d425884b712ba 0x115a62bc877199a 0x25544a880cb150e 0xc1424b84b1096e)) (q (w 0x248434986a70602 0x2bcc4aa4a879272 0x24845438691199b 0x33e625b86a6950f) (w 0x315c4b78a8710ed 0x1a5467c4a879272 0x175c4b0895118af 0x34b64b589070ba6))) (q (q (w 0x124c1f184410021 0x12dc1c88a610922 0x318a023c04700a2 0x188c2dd4391894a) (w 0x2584697c58d14c3 0x241c02389510baa 0x3284696836112d2 0x1a9a696c3611a5a)) (q (w 0x2c144834d898cee 0x16346c484b112aa 0x14425a8be49b57 0x16825f2c3610b7e) (w 0xcdc2d24dbb8bf6 0xe440e1896f159a 0x1d8c51f8695040a 0x1ebc3d38b0500d6))))) (q (q (q (q (w 0x12c4690895510ee 0x12421c8c951092e 0x25ac2008391011e 0x25445f2895d14c2) (w 0x7740288047120e 0xd846968dab0b7e 0x24e44b48a8712ca 0x12421c8c071000a)) (q (w 0x41a530c5bf00a2 0xf940084a878a96 0x160c37484d5077e 0x41c0ba817b0afe) (w 0xe440388969150e 0x440438a5a820f 0x4fc0d1857f0a26 0x21e17f800d12d2))) (q (q (w 0x135437381770afd 0x15fa043c08709be 0x4e426a8175835e 0x3417f80870282) (w 0x9fc17e408780e2 0x188c0d785850836 0xacc15d82b70dca 0x4ec28982130432)) (q (w 0x136c2a5889b0282 0x1a9a09cc00d12d2 0x41c043417b8d0a 0x1b9a043c0710272) (w 0x4e6175810795d6 0x21da159c60b03b1 0x22dc0a08b451b1a 0xbfc083813905b6)))) (q (q (q (w 0x1c400681251272 0x21c4ae839112b2 0x2bbc5118c628273 0x1a4c4aa896f0932) (w 0x1a9c17fc3030d2e 0x21c4ae81390a52 0x21e1c889591272 0x1a5c34a8bdd19f9)) (q (w 0x141ae86a70cee 0x68e0d1857e8273 0xc1434880cb08ad 0x36fc4b5435d8602) (w 0x35ec3e887ab0c46 0x288e3518303060a 0x1b94543c67b1a51 0x25444ae8a2315d7))) (q (q (w 0xb6c4aa84bd0976 0x1e3c51f82a106ba 0x3cc6bd87d50f9a 0xc0c490828110ee) (w 0x125c4ac86a3060a 0x21e49c8391010e 0x28fc511c35d1241 0x302c582c7cd15df)) (q (w 0x125c43b84bb12aa 0x2f965158b4592ba 0x136c1f184190021 0x345a605c57f0b0a) (w 0x112424d8689026e 0x318e0338120826f 0x1034585cb0b06e9 0x1eac0d4858307ea))))))) (q (q (q (q (q (q (w 0xc141818d7b0fa2 0x128c2a486a30602 0x143c008813b10ee 0x135409b89550a16) (w 0x2d14006896909c6 0xfd4585413792ba 0x1eac0d485851816 0xc0c2518d7b0fa2)) (q (w 0x1a8c180830512d2 0xadc6994cfd90ee 0xf8c0a082190576 0x15fc2c28c0b09b6) (w 0x6bc09d42b7801a 0xddc58542bb89b6 0x1eac15d857d07ea 0x21dc2518d7b0fa2))) (q (q (w 0x25bc09b8cfd056e 0xc144b4830317ca 0x2574351800d0602 0x4de4ac8965168a) (w 0xdde3718d030dcd 0x102420f801109be 0xadc15d857d0826 0x2d144ae800d12d2)) (q (w 0xade4ac813712a2 0x44204889b0b05 0x135409d8513029a 0x25740068969056e) (w 0x256409b8951168a 0x160c20f83768277 0x19d45da81771a62 0x254409d854b0d4e)))) (q (q (q (w 0x1c44ae8b45026e 0x21c49c839112b2 0x1a5c0b7895480e3 0x7945ab41378d4e) (w 0x248443b89070942 0x35ea09dc3050606 0x1a8c18283030942 0xe4409d8958829b)) (q (w 0x1c404389651272 0x21e5828d7a80e3 0x30fa09dc14d10ed 0x5be21d84af0d36) (w 0x1ba20bbc64d05f9 0x63c2b442b78c52 0xe4634c8d368577 0xa82582c67d0915))) (q (q (w 0x25523a1c1710e86 0x17ec5024a239446 0x441974a058d32 0x10fe21f8464865f) (w 0x332a585c0111b51 0x25a41974b458bf6 0x25a4585432f881a 0x2d5e11d86149617)) (q (w 0x2f625f2c58d0b49 0x1a6c6ab4bd98d32 0x14f435b84e09817 0xf8c1f286e8987f) (w 0x22641648bd29997 0x1444289896f17a7 0x19f436a4cfd89c6 0x1a6c1de83c108c2))))) (q (q (q (q (w 0x255424e8a229a07 0x1f343538a3f0d2e 0x150c4ac86a311b2 0x255246cc9390a52) (w 0x15f267ec50b19fa 0x21dc1408cfd11b2 0x30e246cc9211272 0x30e654086a10b8a)) (q (w 0x2f4e271850317a5 0x34a43168b0b187e 0xa0461c8965187f 0x24844aa896f12c2) (w 0x19e434b86930d2a 0x1c449c86a70cee 0xa0461f4c3991b2 0x1a4c490895512de))) (q (q (w 0x1a9c33b86790d2e 0x258261fc0711272 0x1a4c34a8c590b8a 0x30fc4b286a70d0a) (w 0x30e661c87f311b2 0x193a0d3c54b034d 0x1a9c34986950c46 0x151c585464f92d2)) (q (w 0x3ac66f4c3f8a7a 0x22dc06180651956 0x6c40d4889910aa 0x1a8448381af03ca) (w 0x24e44908281030e 0x259461f858310ee 0x236461c896b0c9e 0x226611c86148c9f)))) (q (q (q (w 0x7744b28ba3090d 0x275454082070e72 0x1ebc3d387a50ec6 0x175c135806906f2) (w 0xf844b5895110aa 0x2c2c1978409081e 0x1aec1fa83010606 0x25541408bd2865f)) (q (w 0x19e434b84e11242 0x24e419786a70cea 0x25ba038c64f00e2 0x2c2a038c0711456) (w 0x193c03883e30a7a 0x121c4b74071920e 0x1ce44b28d4f1456 0x1e9c3d289d51502))) (q (q (w 0x241c2eb806906f2 0xfd449c83010606 0x104c4a883c1077a 0x106c42a841912d6) (w 0x21a038c64f00e2 0x25644aa88770d46 0x1c424b84b50976 0x1c649c83050606)) (q (w 0x1a9c043c4bd1445 0x53425087cd147e 0x24e4038895d10ee 0x1e944f0813a865f) (w 0x100424f85d71a42 0x24e4483832f12a2 0x1e9a09dc07112ba 0x125c1818b1715de)))))) (q (q (q (q (q (w 0x257425b895110ee 0x1a9c4aa890700e2 0x4ee09d895915e6 0x367429482bb19b5) (w 0x2c9c51f89e70fc6 0x32c25384531656 0x13bc49c8301060a 0x19d443b807112ba)) (q (w 0x25842f586ed1242 0x2574349896f0d2a 0x4ec34b895500e2 0x14a42988d8a8577) (w 0x19d415d895905fe 0x1c44ae89390276 0x172c4f18d208277 0x2544200849f1392))) (q (q (w 0x4f44aa42bb860a 0x96402385be827b 0xbfe2c6804786b2 0x241c02382d912c9) (w 0x1a44353867710ee 0x248414084b712d2 0x4f216ccccd1272 0x257449c8497097a)) (q (w 0x4f616c895900e2 0x28fc25080871455 0x1c44ae814d0f9a 0x21e49c82d912b2) (w 0x21c4b7813d026d 0x2564038895d1272 0x3562043c87705b2 0x25944b081378c46)))) (q (q (q (w 0x2014483873918e2 0x24e40a687d10f56 0x21dc255813b12d6 0x1c44ae808712a2) (w 0x5365a6811e827b 0x259216cc0cb06ba 0x2a0466d8739192a 0xd7416c87bf01d6)) (q (w 0x25ac57989551242 0x1c44ae84ab0276 0x2544035813d12b2 0x241c49c8877010e) (w 0x21e205865280e3 0x15a209dc5290ad5 0xcb46b0413d8a62 0xcbe220848e85b3))) (q (q (w 0xde62d28db10b3d 0xe4a243c6790cfe 0x1a6c230464f883e 0x151c65647398a1a) (w 0x22de3a981f090ab 0xcf211ac23503b1 0x163e1c5858f078e 0xa8a2d4c0cb0b51)) (q (w 0x543dd48d993fe 0x24e64c680110016 0x124c24783611a11 0xd1c0fc837a92c3) (w 0x12ec516496996da 0x263601a81d892d7 0x16b42d8824b03d9 0x2fc068870083db))))) (q (q (q (q (w 0x288e277883493c7 0x2c00880150fe1 0x104c00848899112 0x27fc1504aef8812) (w 0x27844f380f30d46 0x8e4158821c97a7 0x33c2158c6d90daa 0x363a61cc9c10016)) (q (w 0x141c61c4c3f8312 0x1a7416c4c598a32 0x31c62208d2485b3 0x19dc33d82d70dad) (w 0x3f462181d2995b 0x1db43b486ff0e9a 0x8ae11586ce8e9b 0x333612e83f30c69))) (q (q (w 0x298c163822b0521 0xf541a8422b93de 0x1e34569810a99b7 0x42e3518a0301f6) (w 0x337e035834713b1 0x165a554c4011551 0xc5c2cc4cf18bd6 0x34260dc81b319fb)) (q (w 0x48a68bc4230725 0x20142d74d2180ca 0xa8a696c78b1a4b 0x196c23d4d3181e6) (w 0x35863118b629a6f 0x1ba26c5c75d0c91 0xcda6c6c6190a52 0x19f424a4d9d878e)))) (q (q (q (w 0x19f42474da98dd6 0x36c6420875a9b57 0xe124e8c6ed13a1 0x17ac627438589de) (w 0x188c5814c4f91da 0x37160c981229b7f 0x16f46e3c3eb06c5 0x23443458c4e9b93)) (q (w 0x6cc0da8c84989f 0x4f60c7813c990b 0x23ea043c629010d 0x175c47688f1026e) (w 0x23a446685d50b9e 0x4de55088dd12d6 0x3214079870f0eb1 0x237443688cd11aa))) (q (q (w 0x4dc0db81b51542 0x6d4698413791c2 0x188c69441b7836e 0x2c6c51d81b691d3) (w 0x21b409b88d10366 0x6de2c688e8826f 0x12fc3534d3191e2 0x374633b88e89b9b)) (q (w 0x29fa09bc13711a9 0x8ec3094a7f857e 0x13b46254dd3879e 0x145628a86d89bab) (w 0x30026ebc45d1a9d 0xf8c2c24dd98c56 0x107c25c85849bb7 0x4dc35188d49bbb)))))))) (q (q (q (q (q (q (q (w 0x34262ea8d08826f 0x321447685cf1a61 0x239425b88dd1a12 0x1d7c34888cd026e) (w 0x235458d877f0ff2 0x34c6468886d0366 0xc4402b833f071d 0x1a842cc82050b62)) (q (w 0x237402388f10b92 0x19dc34a88ed1a12 0x1d7c3fc8d310d4e 0x2c6c3bc877f1502) (w 0x23d40da88d510da 0x4dc47281b90366 0x6ce4688691119a 0x23940d98af311c1))) (q (q (w 0x2bcc47241b3826e 0x13bc38341b5826e 0x23742eb8c848373 0x4dc47284b710da) (w 0x1dfc3af81b311f6 0x174c6274137919a 0x1a5434988ed11fe 0x1dfc3fc81b311f6)) (q (w 0x4dc35341b3919a 0x2d7c46841378366 0x21b409b81b511c2 0x6ce01a8336826f) (w 0x1de20dac2d714c9 0xc1c3d8438f8e1e 0xc1e183858a8f63 0x29322c5c3cf16ad)))) (q (q (q (w 0x1a5c66b486d8d26 0x234621d8dce919b 0xb621aec35d10ed 0x9f463b42d9895e) (w 0x23761df8d0291ab 0x20a2470c6991689 0x129c60b48298a0a 0x20c6347883091cb)) (q (w 0x30ea476c4ab1931 0x1a8c6bd48f18d62 0x23ee25289d091eb 0x2e7241ac6891069) (w 0x1a3c41748ff8d3e 0x27460ca8b90905f 0x2b1a532c6871921 0x1bb44f84ac78442))) (q (q (w 0x236635188d893e3 0x36e06d800701bd 0x330a06fc5c91969 0x129c4e843a18742) (w 0x2b1e3438ac693a3 0x2d161e283c902b5 0x13b627284ed0731 0x16240e5868f0b31)) (q (w 0xb0c1638c6896af 0x3046204b5f826e 0x546264b91826e 0x2ebc559887a973b) (w 0x1b6c6e9815e9567 0x18b42a386e2982f 0x10455b4c3b8cea 0xa4412182a70142))))) (q (q (q (q (w 0x2b3c1518203052a 0xa043c787630e1a 0x2ade09b81e50d42 0x2adc10182230521) (w 0x79414087630e1a 0x93c1268202956f 0x79435085c918f2 0x28437f424d81be)) (q (w 0x166415180250082 0x298c4ea89e7052a 0xa04347875b0eb2 0x72c350858900e2) (w 0x9609b81e50b92 0x1c3455b801b0529 0x1eda55bc0710502 0x1bfc19086ab0866))) (q (q (w 0xdbc1da863b0bf2 0x16642cb8909003e 0x80c01e8ab70ffa 0x1e744058025040a) (w 0x1c4347876d0e36 0x7942e485b11842 0xa0412685890d42 0x4dc06f85db0396)) (q (w 0x1abc21c87b6804b 0xc8455a87b6849b 0x1ed463387950d5a 0x25c221cc137076a) (w 0x9343db86f30862 0x89401284390d5e 0x165c1b783b50c76 0x1a3c55b87fd0b32)))) (q (q (q (w 0x37c2ed8c2100e2 0x16c4102803d0406 0x162435081e50b92 0x74414a424d826e) (w 0xc5c5d284508873 0x35222fcc42f0936 0x29a4147463b826e 0x1b5c27182bf08aa)) (q (w 0x25a42cc46af8daa 0x1f1454087ab0ff2 0x126c2178af90f7e 0x1b6a3cec68d0b12) (w 0x278446c4909878e 0x10842c248d993ce 0x25c61e281b292d3 0x39c23e4c218b42))) (q (q (w 0x1a7c1a384a3086e 0xa546e185989883 0x27ec4e64c4d8d1e 0x2bf45d04c4f823a) (w 0x1a2433586710d92 0xa9c154829e98cf 0x90c59185ae853f 0x17ac56e42a9848a)) (q (w 0xd1c2d64b238802 0x47a63cc58918ef 0x26c46474c8581e6 0x4840508c6c991f) (w 0x11ea050c1370246 0x1f7429b4c9181ce 0xd1c23e45378ece 0x17b42ca47dd8d3e)))))) (q (q (q (q (q (w 0x3266336865b062a 0x18ec1cc84eb08a1 0xa8a65ac1370e02 0x752661c0f70512) (w 0x65c44741d58442 0x6444244cd79096 0x25fa66bccd70316 0x15fa681c4070806)) (q (w 0x92c3244d099bb6 0xbac5da4d318482 0x35264ea882e976b 0x11ea6bdc3591751) (w 0xd4229ac0ed0a6a 0xa0c4ed4dcf8f46 0x106c207800a93b7 0x19dc33f84689ba7))) (q (q (w 0x15ac1d785689bb7 0x20de09b8836875f 0x1bca0f3c13703cd 0x4dc00146f3826e) (w 0x1bde09b86f68007 0x1c0255ac1371569 0x4dc37c4701826e 0x1bfe09b86fe8df3)) (q (w 0x1dba3b6c1370ed9 0x4dc3b4476f826e 0x1c6e09b871a8ed3 0x24ea38ec1370e39) (w 0x4dc63e493b826e 0x295e09b8a5698fb 0x38a634c13718d1 0x4dc22740e3826e)))) (q (q (q (w 0x31b609b8c6c889f 0x306a106c1370419 0x4dc68e4c1b826e 0x356e09b8d5a9a3b) (w 0x1d324f1c13713c5 0x133c2ac4137826e 0x377e1fb8a568e9b 0x7ba6f0c4b110fd)) (q (w 0x1db26f1c6ff0eaa 0x378443e4de58dfe 0x26540e5890e9bcf 0x1c4637987109bd3) (w 0x253a6f5c6ff0e9d 0x10043244ded955a 0x14ac2728a409bdf 0x1a8c0798c4e89cb))) (q (q (w 0x20426f9c0c51be3 0x269c00a800b0022 0x37d63808398934f 0x37de28e85091111) (w 0xbf26fcc4cf1111 0x19bc2d74dfb8356 0x37f63c78a810546 0xbac43a8a0310d5)) (q (w 0xf144844dff85b6 0x38060e582949213 0x380e43888750502 0x21ea6eccdd916c5) (w 0x242a416c88b105a 0x227a702c90d0952 0x57a703c0cb0186 0x4fa704c23b0472))))) (q (q (q (q (w 0x2732705c0b509ba 0x1f6427e4e0d893a 0x8c417e4e0f8eca 0x14ac3da42398472) (w 0xc4c6fa4e118a5e 0x38560e588fa9c27 0xaf633d86810579 0xa0435180f30541)) (q (w 0x38660ee85c29c2f 0x16ea70dc1cb0411 0x17942f185bd00aa 0x1ed43cd83509c3b) (w 0x388634986d69c3f 0xa72711c1e5159d 0x389e0f28e2581d6 0x38862f085e71c41))) (q (q (w 0x47a714c18d0241 0x17c452b4e2b8196 0x38be3378c769c5b 0xbcc2f185e70dc9) (w 0x38ce0f282069c63 0x27225c5cb8b0b2d 0x1cac61f4a399472 0x38de07988d89c6b)) (q (w 0x167a6e7c7011b9d 0x8544c6c5a1131a 0x1eca10ac5e50bc2 0x3dc23d4e39886e) (w 0xcc054830a9c77 0x30c661888f49c7b 0x79a5eacbd508d1 0x2d5a71fc283050a)))) (q (q (q (w 0xd1c5d84e41862e 0x1b6388806c9763 0x2ec2388c06b0411 0x204a5d8c9e11502) (w 0x187452b48138ede 0x1e762e7879c9c87 0x2fae56b87ff17d5 0x1b9210ac6950429)) (q (w 0x179c71085e305e2 0x16f470e81f48bcf 0x179e2f389c49c3b 0x72c6b78a830049) (w 0x86c2f18e1c938b 0xb0c4e2421b8bca 0x1a2c2f5884d058e 0x271654080de8bcb))) (q (q (w 0x35bc5c5863d0fe6 0x72c2f585890bca 0x7942e682151362 0x2464345821b1372) (w 0x27042f3894b1266 0x17842f18e310ca2 0x86e37f8754842b 0x1fdc68345e183da)) (q (w 0x20cc41c883b1502 0x23fc39145e38b12 0x1b1457e8af88bcf 0x72c34782908c7b) (w 0x13e02783648fef 0x1a2c2c481cb19e1 0x24ce01881d89233 0x37d24a5c2bf0525))))))) (q (q (q (q (q (q (w 0xa0c14849b18176 0x27065af8c691373 0x16c2405c71b1015 0xc7c2cc4afd83ce) (w 0x1ac1bf4b5f839a 0x1da40f186f899e3 0x1aac26286c49a0f 0x15ac2738c1c9c3b)) (q (w 0x3c43804e218ad2 0xb0c3634e3181ce 0x1c743a84e458d5a 0x199c2d7471d83de) (w 0x392607e86f89c8f 0x812725c4ef0d91 0x2ade0e58589156e 0x28f2726c4010ac9))) (q (q (w 0x34437c4a3d862e 0x164078811e9c9f 0x336e66d84769ca3 0x13b41cc831d08a1) (w 0x82412081f09ca7 0x1941044e55840a 0x396602c811e9caf 0x26fa72dc0430409)) (q (w 0x6bc4604e5d8c86 0x98417e4e5f8342 0x8140ea82069cc3 0x7c1b78ac483ab) (w 0x2b1623e811f07b2 0x2b12731c13102f9 0x115c1d98e0d1af2 0x2092562c42f08aa)))) (q (q (q (w 0xb4c6044e65802a 0x447324cb39966 0x281449a4e658016 0x1da2733c937125a) (w 0x6c01148b7916e 0x177c2ee88228047 0xf541ed86429cd3 0x98e13187689cd7)) (q (w 0x1ec2112c2250411 0xb5c44b4e6d8ed6 0x9a413287689cdf 0x13e427587b49ce3) (w 0x98e13382629ce7 0x98c120806d0409 0x98e43b86f90ed2 0x80a4dcc2c31371))) (q (q (w 0x39d643b81e704c6 0xd1c1cc875703e1 0x1a6451041f18682 0x21bc4468c010eaf) (w 0xa7c1314e77842a 0x19ac36242638446 0x22cc1758d60853f 0x396a73cc92f126a)) (q (w 0xe41024e5b807a 0xe672d847d007e 0xa3a016c02d0469 0x11f201fc1c5058a) (w 0x98c56b423581ee 0x188c2de42638396 0xdea73dc58d1cb7 0x16ca73ec34900ba))))) (q (q (q (q (w 0x21547324e7f83ca 0x399c49a85010a22 0x167a42ac2151256 0x18bc5564e658cf6) (w 0x30a607b8c289ccf 0x1c04013801f0409 0x18240ec4e819986 0x3a162c6859e9d07)) (q (w 0x8724e9c21513a5 0x854544421d842a 0x286610a8a189513 0xb42581c2151605) (w 0x85455c42d1842a 0xb3610a82cc9573 0x304a600c2151801 0x8540054c13842a))) (q (q (w 0x297610a8a5c8017 0x4260cc2151831 0x85400a4011842a 0x226e10a889a802b) (w 0x32f2662c2151989 0x85465b4cbd842a 0x31ee10a8c7a996f 0x34ea671c21519c5)) (q (w 0x8546584d3b842a 0xac610a82b09963 0xbfa023c215008d 0x85457742ff842a) (w 0x374e10a8dd295df 0x36fa5cec2151739 0x8546ec4dbf842a 0x208e1438822842b)))) (q (q (q (w 0x23ca619cc331165 0x6f447788fd1cf6 0x1884132864a9bb3 0x1ab44114e878c86) (w 0x3a2600588249047 0x14de52b82dd0a6d 0x3a2e00580150fd5 0x2c746c0150f79)) (q (w 0x3a3e209840915de 0x2c00a80110fdd 0x3a4e0d088aa9d23 0x212274ac67b0dc5) (w 0x194a74bc1a50342 0x6a44474e998c32 0x274a74dce5f1146 0x447444e9d8bfe))) (q (q (w 0x168a750c0151d3f 0x543c94ea38bfe 0xbbc6c94ea58016 0x3a9e2c485969b27) (w 0x247c754c0cb10e9 0x7b602081ec9d57 0x3a32756c66b0521 0x24aa746c00b0022)) (q (w 0x1b22757c8810196 0xd2423e4eb19d5a 0x1ba466681829d67 0x365e1778d969d6b) (w 0x2bec43480cf10e5 0x3ae606588829d6f 0x3aca75dcd971825 0x17ac2ce4eb381fa)))))) (q (q (q (q (q (w 0x3afe04080949d7b 0x22d2760c0ed187d 0xfac3714ec38352 0x2d8c1f785589d8b) (w 0x101c0cd4ec79642 0x3b2631586528337 0x2c00a8011002d 0xcf603d833c9d97)) (q (w 0x1332766c2330db5 0x4475244cd8d56 0x3a2e0088e8a9d4b 0x7ba767c61d0c91) (w 0x330c6148ed1848e 0x3b562f485969da7 0x384a761cec31285 0xc5c5624e138632))) (q (q (w 0x3446f24ed788ae 0x89c0e94de5817e 0x13ec1648bc283a7 0x37242df42279806) (w 0x372666681809787 0x273276cc58715fd 0x23d276dc0fb0a62 0x3cc08e4d5f9abe)) (q (w 0x1cac5698ac49dbb 0x3b7e3c3878d147e 0x2c7a770c6090439 0x18bc6944b2f965e) (w 0x23c4309886c9dc7 0x3b9656683368c27 0x16942d080331b39 0x3b9e4f088f49b3b)))) (q (q (q (w 0x14bc1fd834d16f9 0x1a242778b5a9dd3 0x29160c78a449dd7 0x3bb630e81e90b5d) (w 0x52716c5ef1c59 0x1142777c5030a26 0x28d44594a6f94de 0x29162988a449de3)) (q (w 0x1baa779c2d71129 0x32e40904ef58c66 0x3bde19b8ab89973 0x304a771cee31825) (w 0x18b45564cd199a2 0x3bee26785209df3 0x2c0a537c31714dd 0x3bf616682d30c56))) (q (q (w 0x3bc629485311de1 0x140c777889b1d11 0x3bbc74f489b8a26 0xa82744c5130a06) (w 0x1f443c788051c5e 0x186435187dd0faa 0x38be5908aad05b6 0x3a7e28085111d41)) (q (w 0x206277fc3491be9 0x29e45624a339466 0x1de43c089e10e56 0x3c0607989dd158b) (w 0xa8a781c77b0239 0x18645054f0583ba 0x3c26123820c9e0f 0x3c3670b8f0b8546))))) (q (q (q (q (w 0x27222fbc80b0bed 0x3542405c401170e 0x354632189c98622 0x3c3e0cc84070ad9) (w 0x1592176c2ed1611 0x10642c24b0999b6 0x3c460c48b5a99b7 0x1952789c2bf13b9)) (q (w 0x144c4444f15882a 0x35d625f8d749e2f 0x3c6634f86a3128d 0x3c020d1c54b0345) (w 0x3c22780c0cb0d22 0x13ec4344f1b858e 0x3c7e3a98e109e3b 0x3c861a7834d1be9))) (q (q (w 0x1f2243cc8791399 0xd3c3e34f2395ce 0x278c2764f2583d6 0x18bc1778b6289db) (w 0x3ca615f815e9e4f 0x181c1948e650da9 0x6545ad4e658d32 0x1c143c34f2b89e2)) (q (w 0x289e51385648e0b 0x472796c8150c85 0xd3c47f8f2f8e46 0x144474548ff81e2) (w 0x18b473382b10a02 0x37b44a386b11642 0x1a4c35d88d71286 0x153c2ab8e8a9bdb)))) (q (q (q (w 0x3cc616886d89ccf 0x304a799ca1f0d4d 0x2cd42b54f358aae 0x182479a4b358c86) (w 0xb4436c86d71bee 0x399279ac86f0d62 0x153c2ab88891bee 0x1a4c79a82ef1642)) (q (w 0x6ec6dd88fc9ccb 0x1b643868f129b77 0x2eb423d84e30faa 0x1a8c0658691085e) (w 0x385c2af87049e27 0x14a437382db13da 0x1a4c21786b11e26 0x1c1635180cb0d22))) (q (q (w 0x11ea79aca810499 0x3f47924aaf955e 0x72c18b8a6c9e4b 0x2ffc22a4f378d22) (w 0x1e044f08a7908f6 0x14525ffc42f0ef2 0x29ac22a4f3985ae 0x331460b4a6b8396)) (q (w 0xcfc6e783d31bee 0x3cee442886f10ee 0x331426f8b971111 0x305c0ac86d9036a) (w 0x32b20dac2d710de 0xd5c2df85871daa 0x98c0ee81b51bee 0x1d8c38689d50522)))))))))) (q (q (q (q (q (w 0x11dc3ea87cd0f1e 0xa042c881cb1e76 0x3f416b887b110a 0x6d607d886b0342) (w 0x98e0f183490f8d 0x2f9a26fc06917c5 0x6d443c4b978806 0x1a9c44182db0a52)) (q (w 0x18b46ac86e5155a 0x1a442178449110a 0x37dc05f80d1016e 0xb5c28a88811442) (w 0x1a8c35886931d6e 0x3cd20dac8750502 0x165c3fe87f30ec6 0x21e614085890396))) (q (q (w 0x39946dc89d31d8d 0x1ac428a886f1106 0x1a4c16b8a210a12 0x21e443a4be790f6) (w 0x17a40688691036a 0x2f9c34982d7149a 0x21aa0dac46d1d6e 0xb6c17585290216)) (q (w 0x42e35886e5155a 0x1b9c60bcdb913a5 0xdac26086a6995b 0x3adc16b8515036a) (w 0x21c4349846d0892 0xb5c51041b58d62 0x2b6c27188690a2b 0x2882662c69108aa)))) (q (q (q (w 0x18b42c68acd1bf2 0x2c8444181c3057e 0x380c14a82930dca 0x1f243c7870d1bfe) (w 0x10bc3538a1f198a 0xa0435886910d26 0x8fc31a4acd90ea 0xafc1f7813717b2)) (q (w 0xa9c44181c50392 0xa5414986e51642 0x37fc7118cc31c06 0x1ac443b878f0e1a) (w 0x22140f282810d46 0x1f246628f329bf3 0x10bc43a8acd1bf2 0x1302566c6910d26))) (q (q (w 0x18bc3538e770ade 0xd1c3ea84768adf 0x14a42b788851bf2 0x220c6dc89d31642) (w 0x1a8c140810b1e6e 0x10bc236844910ea 0x21bc34886930d76 0x21c40da8acd06d6)) (q (w 0x274c31786e48217 0xb5c45388911802 0x2c820dac6b105aa 0x15be35886e507de) (w 0x39fa085c10b10e5 0x2c8430c85291472 0xd1c34f86b10dca 0x33166e382589473))))) (q (q (q (q (w 0x313a587c199161d 0x29726e3c0ed031e 0x9c413b86b5185a 0x2142616c2fd1832) (w 0x6ac3968df9961e 0x37cc4e688950faa 0x380e0c3891f01e6 0x115c0fc85931225)) (q (w 0x1c3451f811f1636 0x1f3456986730e5a 0x273455786a90faa 0x10bc07982811e26) (w 0x3482339c0cb0d22 0x108c32a4d218332 0x3a62732c6a70982 0x21442d7827d0846))) (q (q (w 0x1c8c3378925161e 0x79446c8aaf0e12 0x1f44402890301e6 0x24bc48f80f3139a) (w 0x19bc5384e77885e 0x14440d94e999e6e 0x17ec5028d4f0b42 0x72c58d4f138b1a)) (q (w 0x3cce3c38edf14c6 0x32c34880f31c2e 0x1cb40fc811e9e6b 0x2b1455787d51636) (w 0x10bc0798281139a 0x39c279bc0cb0d22 0x1d4e72a82090ea6 0x1a440e583171d31)))) (q (q (q (w 0x384e1808e129d33 0x2f2279dcdcd1255 0x2494079806b029a 0x5363468591123e) (w 0x1c125e4c189189d 0x1fe4417470581e6 0x3cf63e487c50e1a 0x138c79fce6f1441)) (q (w 0x17a479e8adb08aa 0x251435881cb0d5e 0x14c46e34f418d22 0x10bc3828f409b8f) (w 0x3d0608580cb0d26 0x2c6c0ef81c50419 0x2b1415182a11e02 0xa040388dc71dbe))) (w 0x32c34886a301e6 0x23c42678e8a9b8f 0x3c0635886930db2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,10920940888539839766533),(18,886396201694690895436865437737),(22,1351821),(28,56830500705233119050761780671291883527),(31,11363433064927097757716),(32,108203214755541699262603271),(35,127008761372873),(39,1035941177416278159),(54,178283313818643190094904737796),(56,67),(67,132505044328624),(68,131401304367238),(71,1769683),(80,46524764912514075745789031187625345030),(81,841834288957424684238159142931),(82,126033542186047456325828627),(89,16376406231),(109,14228357269),(111,13208364209366676987945),(113,8052809885671217246535492279984153),(131,14899937470),(133,76468469268791667322429464),(141,19275591001400993670816077920654770184),(155,231980319633811849511895247523618401842687926962634756),(156,127008090169479),(157,106393699950458326357770272),(158,871548476862218111512295497753),(166,4056732011217847879430205566296084),(183,1139528917520589001),(186,1013431976714764445),(187,8892407134143825543328),(189,1769589),(205,713087618361816311629506379800),(209,1013430876934234269),(211,1013428677374107793),(217,954875284611965093),(218,139100905324572),(219,16175128805),(220,316950432567985021336018133012),(233,10773348932546904498180),(234,6004316231099598000573751083728900),(236,11544076420),(237,15302172804),(243,2150190453584585897409895756611588),(246,59488916131983744046680402108340305943),(247,10847144907794660253702),(248,144294679154188313281223648958407906746374),(250,11678310534),(262,3910993503941141299230),(266,1139543209628115106),(269,1328598175166021636),(270,102266259734690),(274,89464532510089730620424200),(275,2535603292888878097688151082835997),(277,1032480683002443303964715139117),(282,846786653429897554816791928851),(284,130304879992992),(292,11437512780695877312527),(294,59488956659663841706005026728650768388),(296,103365838430368),(299,130857387704417),(300,127008761233542),(305,1785067471473855427935320284512263),(314,72845455265533977341075596),(325,12483715218),(327,1387141674136010772),(332,16442687540),(333,71946574860353840919886549875855400968),(334,1396149973036613654),(335,114852675792886373586534451),(338,1396220891536605206),(340,7261870196598804012843447135625254),(343,1270082716897075218),(344,76473782561661418252648610),(345,1067479019526856836),(347,132506051010750),(348,1466523),(349,60450460408816211336028227),(350,1022421581635739802),(358,103915527094429),(360,1139514621251829917),(364,1031445275377049801),(368,9003002018649834405909),(374,8191196629828961018006),(383,127008962699465),(387,213861857525859),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(400,11953868503918762827780),(401,11953940561512800755716),(402,11953940565911115702276),(405,15436906723),(407,999919528296767638),(411,954875284611965060),(412,1026932878649892996),(413,1026937276696404100),(414,68916594024816563794845828),(424,12027736546106405347334),(425,12027736550504854511622),(430,1531272257522393141),(433,963883583378350214),(434,1035941177416278150),(435,1035945575462789254),(436,1035950524204638342),(443,1126031863674814670),(444,1099004218327990404),(449,871548477452536442067221741593),(450,841837009926003066741935742996),(455,11400619292548458135574),(456,1139548160853319900),(460,15053020595190753755202),(462,923326993851793540),(464,132506654974114),(465,932334193106534532),(467,986377388634980484),(468,119860593524899),(471,106390194929471083827011616),(477,126034501605920164077404172),(495,124825649582289029129879566),(540,93091568209844249846513669),(543,9003002018649833898131),(546,9224371956933029240979),(547,981902380739747986),(551,28110329535436439895031814),(553,12544200349672429617172),(556,129661574212671980068962324),(557,21270000932260853722454807573319385108),(561,990910679573102740),(565,9261364524272049627284),(572,12617996333166656798742),(575,10367493556174091501590),(579,125908242956420),(581,999917878962176135),(613,15385107004170954899476),(614,126035128804232467466305562),(623,812122821762932697843544432657),(626,21270000932260551491008913864999043092),(630,2150175606465360032561456377667590),(650,139104597278877),(657,1135030266232471708),(659,8302034751047723458720),(666,846786653540582525608260788249),(667,144295676237479092629783422816950273032236),(668,262472003637517751443241058334),(695,16980238526),(709,138554573168781),(711,71637267500358471861739718),(721,129757741613220),(724,84628017489329076144701465),(730,103669890568996971143118898),(731,4868332964281059952614886513688712),(732,130857387704519),(752,3991994021096221501340137090413146846458331140),(753,518611597229054346448373855143963048845353),(754,316950433158348394484891820073),(755,695755551375809803273168797718),(763,277331515939669825596911108140),(764,2353017036080536666313911580565512),(775,1135039063399366860),(776,1135039063399366828),(777,9335151511562809213100),(778,1135039063399170220),(779,1135037413527748780),(783,1648379043718479918),(784,1648378493358686254),(794,1080995317645164718),(797,247610980104290664207699984388),(798,174245343525695838983103707213150439489609),(807,8892344072204908527752),(825,344406301402542736853914655001796470546457),(850,8117414155483744403489),(855,344407298648350289697609408256735699042324),(877,139104060407996),(878,12618009843414641926169),(889,1751936540138848260),(890,67102393472023290916814995),(891,1769950938648330244),(892,1787965337157812228),(893,765085634516693075998571724820),(894,124824616366432827151122451),(895,1823994134176776196),(896,1842008532686258180),(897,107598678076773038304157764),(898,626426979576546890729841401881),(899,316950432383517580598922616852),(900,255044061096568090691153240086),(901,129757741859012),(902,3547445),(903,15237542059880044871702),(904,89464347903039054343864345),(907,15089778950056423038980),(908,3514641),(909,1751958533056086060),(910,262474118076930293647676858374),(915,2892057),(917,3514649),(918,3547417),(921,3318043),(922,3350811),(923,3416349),(924,9335065929974743187652),(925,3514653),(926,3547421),(929,2393557084698662332589892580884502),(930,3547423),(934,8265145769249180598430),(937,402913099930024543022337191212044221743110),(939,139103590645948),(942,3023145),(943,3481897),(945,3547433),(946,14352044320389790793794),(947,14499618272979467206722),(948,1783483730447679532),(949,14942340130748496445506),(950,1819512527466643500),(951,1842030525603495980),(957,2531609),(958,1866199586675493380595453123526664),(961,115154169283443240294711316),(962,2548009),(964,3449143),(967,3547447),(968,103365905481791),(969,80273342496808),(970,3252549),(972,3219781),(973,3252551),(974,255046176864326375480163336233),(976,1026900988382969956),(980,3023177),(981,3481929),(982,2941257),(984,222108194734179),(985,126035018231867610875183154),(986,14610298737421724516418),(987,130568490055422470280331314),(988,900800198816596040),(989,954843394345042004),(990,1134987379439861884),(992,2810165),(993,102762974726248130400378900),(995,217903744076384856869003640854),(997,606637771710656292831057092630),(999,3449175),(1001,138000387637410),(1003,1080944183911415920),(1006,103366958002694580072947734),(1007,963850593599782998),(1012,3514721),(1013,80273342496822),(1015,1035908187637710950),(1016,80273342496792),(1018,8458074323888559693652228924153924),(1019,11363649245956354228265),(1020,3481957),(1023,2941225),(1025,3449191),(1026,3481959),(1029,21269940099888834617535075798051602505),(1032,1008886589873487968),(1033,1652879341253935148),(1037,3481969),(1038,127008760193063),(1041,1022576255735541137062188507191),(1042,80273342496820),(1043,657604719426961424),(1044,9335137989218249908424),(1045,309519165997544756919897989124),(1046,1080973871396036632),(1047,881506399244266231986032812052),(1048,107598382910851808959569961),(1050,1032480683002335215376782622780),(1051,419247152002633912475140212974033521770502),(1056,126034796825896133218549796),(1062,38690238422648848235536425),(1066,9334611009230189887540),(1067,114852675792889672457035836),(1078,16980476092),(1084,2353026940507951205470604561293316),(1092,119860593524760),(1100,1135039063399170237),(1101,8302039257396062429236),(1115,262474118076966323544475885574),(1116,711649014467035166),(1126,120960709206164),(1128,122060220833942),(1130,132503768916113),(1132,124825059259460919339827222),(1133,9335178535360200933549),(1134,1139529467276435661),(1136,1139543212245352635),(1138,3579051193653321211912),(1140,16175128802),(1142,99135754568056224505602065),(1144,139104597156028),(1146,103366404595866019574505497),(1148,76473782561672415852331212),(1149,37783101282034714451451940),(1151,2231322579062941979595812234231815),(1156,139101979844796),(1164,881451091072486304541118472233),(1169,1035937871297044532),(1177,11544076437),(1180,981901280825409620),(1181,65969876167093161339265914265216925700),(1189,11364045593509888409620),(1193,2596428236361126799441400929918993),(1195,128452648465125391567962148),(1197,93393799696301145501483044),(1199,93394057986749173678776356),(1200,69823657410009289765077124),(1201,71636529450430094686429320),(1203,61964864639088881522802824),(1204,8302025743848065728657),(1205,1843413),(1206,972895731105456151),(1208,995412079304810661),(1222,1099008066820260012),(1229,981902380337037398),(1235,1008926177124515936),(1240,17614096554156082120614521895129235460),(1244,11363757363134139375652),(1248,419248647587067170928275128061873673764880),(1250,15237506057474727665705),(1252,127008961830981),(1253,2596457943597154655709695360311318),(1254,103367511432038939215175702),(1255,63145226135999178799926349408452124740),(1256,316947712484877374873250537497),(1257,12819202210),(1258,3416421),(1259,232759326963731751916120752136),(1260,3579060201952221798408),(1261,93091568137790504703533081),(1262,11363577188362450542617),(1263,972895731106570438),(1264,3383639),(1265,15089819494550180372486),(1266,12138380987250208456726),(1267,3383607),(1268,2547993),(1269,2393542229418190921537392270819348),(1270,2393542236369772647757286555721750),(1271,3416445),(1272,2535588436701306430498064354770969),(1273,21270183535851542844599138460688384080),(1274,21270183535851542844599138460688384032),(1275,15973728467),(1276,1032480683002407281767987511332),(1277,2810137),(1278,2393557092255444932944096265420817),(1279,12617996333166656643094),(1280,11437512784544503603222),(1281,11437373172956055117855),(1282,139104396026076),(1283,139104060408021),(1284,102762974726247580644745236),(1285,21270183535851543029125133690326450256),(1286,93091568025196665124397081),(1287,16980476124),(1288,129757137043508),(1289,1067421288924741684),(1290,1134995625105686558),(1291,1013431976714698909),(1292,105014904504479),(1293,119302649348148),(1294,119302649348120),(1295,119303454654488),(1296,139104597278908),(1297,8458081755156015568616188358983740),(1298,9003042556543501901988),(1299,93998705278421135054798928),(1300,103669669072943054303297556),(1301,2072792),(1302,1769685),(1303,123709823844511),(1304,111229919670204060412805168),(1305,3023157),(1306,16779034783),(1307,16778977439),(1308,42040689282045319888237830691487146025),(1309,2548021),(1310,881448370657337257603008897060),(1311,3416405),(1312,21270000932261458332952081026183856148),(1313,8449581680389965529224),(1314,21270041497080061025804663764105240598),(1315,3449173),(1316,1013428127752511638),(1317,73752592536779443454714057),(1318,139104597409980),(1319,8191327264457543114887),(1320,3121511),(1321,1139543212245614780),(1322,139104663273524),(1323,262470492037476332793191841836),(1324,7933005284632488460420),(1325,123705729663118),(1326,76473561092628549555568802),(1327,9335025395928627650708),(1328,69823804983961882663108743),(1329,3416373),(1330,7708197101385844351988185782845500),(1331,10367592619970448998420),(1332,2793781),(1333,19275854690058815708675330310209347604),(1334,2352977417163207235219136799080468),(1335,19275996696640531701791573239889805385),(1336,19275915559573569796066474858350149652),(1337,316941969718299323909473042461),(1338,117111814414470),(1339,128150748948012475185659933),(1340,3514709),(1341,217903139613466041255649902612),(1342,1134960438653132824),(1343,139102985756733),(1344,3383655),(1345,2941285),(1346,107900983300638041969311782),(1347,16846274791),(1348,8302007725051375820960),(1349,703187724824897537175839735820),(1350,3121461),(1351,316950433490362739825284718617),(1352,13023797650400015974408),(1353,1998937),(1354,2531625),(1355,954873078675611700),(1356,954873078675611672),(1357,1031448573777617060),(1358,11363716812595618291732),(1359,16376307913),(1360,1745097),(1361,13540387581146570522690),(1362,3449161),(1363,21269757543346214365297005674463756296),(1364,21269940102364714622300837407023693832),(1365,21269757543346214365297005674597974024),(1366,16980492510),(1367,2393557092557860895833533362520086),(1368,12818235422),(1369,109960826789897),(1370,262468981064678267941168398340),(1371,4828598669015099560052797649971023293461110822),(1372,76171329727819428086251716),(1373,129359785628248726321930260),(1374,126035239624324992524320828),(1375,106692426510490925729022012),(1376,21270183535851542438748247541600976928),(1377,11363716799950899028004),(1378,3445625765726124080235897855332908330989568020),(1379,940942028977764200924332826669),(1380,2793801),(1381,9335151505515361181892),(1382,42038985520019695744722164100402184212),(1383,11437512784544503603238),(1384,104465416298529),(1385,3514711),(1386,117661971980340),(1387,89464348029142593159110694),(1388,9335151503865624019122),(1389,102762273731957281459183645),(1390,21270183520993844115684454984462073888),(1391,107598124629397786098835497),(1392,3121433),(1393,812122821762973238486863740936),(1394,1876184),(1395,15975263202941212065817),(1396,3514697),(1397,15973802174),(1398,1080989263283986486),(1399,1013429776953188487),(1400,1099004218328064164),(1401,1761493),(1402,9261274453928635383966),(1403,38690238310050060988465181),(1404,102762421323925919114084425),(1405,85767611424789),(1406,32702415023542671729326757736682564768141433520132),(1407,332153643850445937005517072049050961485844),(1408,63145226135999178799854289615189409812),(1409,9298244511516996272300),(1410,1130525566757953671),(1411,132507124498513),(1412,263428914319018307120754575414236396161091961809862662),(1413,119860593524803),(1414,8855464086055177527368),(1415,84628386437713650757320721),(1416,1026930671908069428),(1417,940873120095352198416701169733),(1418,812122821504678280811744927752),(1419,99136086609449551411879961),(1420,66497856896837421320347788),(1421,11363577185613537116185),(1422,1026930671908069381),(1423,940873120095352198418110652508),(1424,16980361406),(1425,174245343403993951605190214109625999392800),(1426,21270183535851542254262790756862754836),(1427,2596457951153457568679633971986452),(1428,316950433379731836421955821588),(1429,1020101282609553472421054029844),(1430,316950432973831407007082897428),(1431,517288350962096842560927001475288666964036),(1432,812120101089475198925517692953),(1433,1080989261941514281),(1434,21269940117223320082491742647799644192),(1435,812122821652252239999162458182),(1436,11400484171913575432200),(1437,11363577184513824161817),(1438,2695449),(1439,1139536614974136484),(1440,99438428704291852191825940),(1441,900799097895395409),(1442,7564052382712339865754),(1443,79169736351753),(1444,2596388617443576016437586547605512),(1445,1031448573777313925),(1446,2793753),(1447,134698496237605),(1448,93393873393196100668145686),(1449,217903744187065321311462260761),(1450,10957762314144546209800),(1451,107598235332395619655786537),(1452,26297272838392927807021076),(1453,2352987321590326626475598363672596),(1454,84931318886932350073716756),(1455,881448370657337264749968433157),(1456,84628054247701536751951879),(1457,16980492478),(1458,711616573504430103),(1459,10367592616121956859924),(1460,84628054328761381772492805),(1461,11437512780696078565398),(1462,13208332683068834390054),(1463,103367511405016790554009622),(1464,66497856775239681491239059),(1465,84628054238689389224984581),(1466,89464237222577360865640456),(1467,84931392507254564823752729),(1468,62870636653085369849487502),(1469,1099002567986733211),(1470,2596388618048038957796489825615894),(1471,12138353934861957513224),(1472,8191210140627843006487),(1473,89464237222577360865640473),(1474,940873120095352198418110259245),(1475,103670111835338168452448336),(1476,13614165527149926465544),(1477,2353026940507877404979661744947236),(1478,972895731106177174),(1479,107598678076773038303895588),(1480,14942159953224739758086),(1481,132507124736176),(1482,2292130184724220264900957787332628),(1483,812120101421584147895967621137),(1484,89464679944432381115809817),(1485,108203214782563847118676038),(1486,981897982156251301),(1487,102763306745121808962527257),(1488,102763306749625409193877524),(1489,127008962560166),(1490,103064763441275221303656456),(1491,8302007728900404797638),(1492,1013430327178879174),(1493,137454054727870),(1494,2393611563733162676467502080507924),(1495,900799093062967305),(1496,8376927351593283010995480424947750),(1497,16778772575),(1498,16779059359),(1499,102762421305909871135719444),(1500,75564874335441879278280861),(1501,21270041536699583187071434083579330598),(1502,287233222348656069942127542292),(1503,940872213290279999756806357052),(1504,8302025743848334500000),(1505,8523413693230765883526),(1506,13171371602989692387336),(1507,1139548161053663293),(1508,19608019702233996569240671811220455444),(1509,8302007728900270194847),(1510,8892344072205848141984),(1511,8302021240249377882269),(1512,7220825053633943386419414843031561),(1513,124825059259460919809728537),(1514,484602636411945350640138360852266651238436),(1515,66497856896837421320347796),(1516,1139548160853319868),(1517,8855401035659521876039),(1518,127008760733831),(1519,15973769406),(1520,1071983718196297894),(1521,812122821762932697843544236040),(1522,1099005318040944804),(1523,9335016357935664660504),(1524,16778772591),(1525,2393596711475411687838498813190182),(1526,1013428677844287638),(1527,1126030763827601617),(1528,227807566732794247322431307796),(1529,1080943078694789144),(1530,1071961176597168290),(1531,9298239956233342033961),(1532,6494006103054195196039),(1533,8855337954475728314409),(1534,871547570758171731095340711961),(1535,420626394433058042468580287241072830234644),(1536,139100905914530),(1537,102763306749625409194074141),(1538,130857387729094),(1539,846786653983331405525146026057),(1540,1085489568739066018),(1541,16980287645),(1542,122060220833927),(1543,227807566732794247322431291400),(1544,9261364533069014925476),(1545,999894786331918495),(1546,9298185943824139460677),(1547,139103590408354),(1548,102266460979345),(1549,14647012062339038109700),(1550,123314603042287727034376258),(1551,84628054144112147782762501),(1552,604186074244249558057104244933),(1553,871548476862213607912533917727),(1554,84931208287543697500405808),(1555,88514310144016),(1556,11437512798288868728851),(1557,139102650876063),(1558,5132053817007005630795461552242833),(1559,19275672138467954986321925487148081172),(1560,56830784658962734433899197080849817622),(1561,139103119507486),(1562,16980304031),(1563,84628054247696588882518024),(1564,1080983771162443888),(1565,134705678393551),(1566,972895731106570441),(1567,84628054238688839737745430),(1568,12618036865012607426579),(1569,93696104699460626541625351),(1570,62871559003799854209179781),(1571,103365905481887),(1572,53199119357155448965939336),(1573,871548477452536442068228743200),(1574,257522057164172478927826354196),(1575,2393557092557860909331686183059476),(1576,84628054328766330044620822),(1577,88521222373392),(1578,93696104730988573316341785),(1579,15369691337),(1580,8855432568010047725680),(1581,871548477895258297638033424416),(1582,1032479775865302696979031826468),(1583,14020102025498824892508),(1584,114852675792886372512530491),(1585,84628054328761381772509201),(1586,103365905473693),(1587,2596457942085776020266373943107604),(1588,33853833920188962826453008),(1589,881448370804924729784841445381),(1590,25390246441303524251942918),(1591,999917329072070806),(1592,120411020517574),(1593,13134604256868827963428),(1594,93696104699460627078701094),(1595,886400735498763035597200875593),(1596,886400735498763035597402202185),(1597,8412697195593711812805),(1598,462803294968600701273900144005811613515780),(1599,1135029716073283614),(1600,11437841578103627202598),(1601,132506654998704),(1602,84628054391824420939399176),(1603,132506655113406),(1604,122609975345182),(1605,107602773289988398068310052),(1606,812120101089506725772310945817),(1607,1026940575633997924),(1608,846786653651262990050518048787),(1609,812120101421584151194838286344),(1610,132506655113313),(1611,84628054328766330044620820),(1612,107598567378292547061915721),(1613,89464348029139843910148101),(1614,767558489697981452630001631241),(1615,2109588490735310581555671108583432),(1616,132506654916774),(1617,8043618174189278814354),(1618,999917878962077719),(1619,1135044559480258590),(1620,97314295693328),(1621,93696104699460626340372505),(1622,1139548160047956130),(1623,1139544862318100653),(1624,65894390187793823386845316),(1625,8892330547109757706397),(1626,2084287482279466971426255273293812275740530572418982395908),(1627,132506050724002),(1628,2109588500407897874208609993408520),(1629,63145550647122476612680803369643114532),(1630,132507124506786),(1631,89464348038150891455676424),(1632,1085471976418697361),(1633,11437512798288398827539),(1634,8818584123006265131142),(1635,106393183302011025042898976),(1636,604183655912936430039030988932),(1637,14027448510),(1638,131957436235919),(1639,2941239),(1640,1085489567531024543),(1641,217896187293743957622208512008),(1642,1004420928631373854),(1643,711654512695975969),(1644,1004420927825969182),(1645,8892344074404938490016),(1646,15827450544176243048456),(1647,31133418915280303409061913),(1648,871548477895258300936567914521),(1649,132503634845858),(1650,999917328869679127),(1651,84931761631311415976001568),(1652,2596388618048038926244901134958600),(1653,1134960438653132854),(1654,126034796825896133218549828),(1655,108202698242201285109932073),(1656,812120101089506725772176728089),(1657,555399311443214344427040739565295853125664),(1658,114852675792886373586534491),(1659,66195625320336024197562508),(1660,16376324297),(1661,7969961829225025052831),(1662,881448370657337264749968695332),(1663,68916741666351189388239046),(1664,114854926309179113373270108),(1665,1080973868241920017),(1666,1139542662556926158),(1667,17613609726801645310645872814238875652),(1668,1013430876934627488),(1669,7707632599821125209438413417865249),(1670,139104395894989),(1671,137455128141983),(1672,7895918079571503816727),(1673,102763306749625409193877529),(1674,107599010100150317097787465),(1675,8892303531561589022856),(1676,1067478469435760772),(1677,93696104915636158038458375),(1678,3456759802610970293228846808983953707041439748),(1679,1765472634030112814),(1680,84628386437713650757304337),(1681,871548476862200092715202641951),(1682,128452722261108885795127334),(1683,108207678930658481849253926),(1684,15973802210),(1685,1076486768202145926),(1686,93998336402091954316001318),(1687,132506655170758),(1688,111225898279992691584786471),(1689,9224453027223007903918),(1690,972894631594852500),(1691,103367511535625029246705686),(1692,114852565071885135562563644),(1693,132506654744738),(1694,940872213290279993158461399100),(1695,1085493418237993136),(1696,103367696007569365969592342),(1697,57430433512784046031290513),(1698,569517707998579934010404946054),(1699,21269940117222110898395189689482346528),(1700,1032535084037082625523725967380),(1701,16980099167),(1702,1099008066954502308),(1703,129757876101316),(1704,7464498731657690610087219778158661),(1705,972895731307823254),(1706,103366958029716727928627222),(1707,139104597221533),(1708,130857387728993),(1709,31240913386210107012432263249245265173528812134404),(1710,19608344260406572436277187413438677014),(1711,160630559239959010684460686724348699263001),(1712,139104396042430),(1713,73752924596188818204934345),(1714,812122821762932697843544301585),(1715,124523196739434889154707464),(1716,1139540463198052540),(1717,1085497267669508272),(1718,102762421346446116274118676),(1719,107598678099293235598630948),(1720,21270041497080665636306441369171525654),(1721,2596457949944125916191783693582358),(1722,1085491220154228896),(1723,8892344075504382976160),(1724,102762974739760578751537172),(1725,8523409192380991725769),(1726,9224471042172816867506),(1727,1126026915805282482),(1728,3579051193653321211926),(1729,9003002018649834406021),(1730,990910679573217413),(1731,871548476862218111511825719321),(1732,1859800),(1733,89767464981836323879518256),(1734,12751593567),(1735,84628054238689389493559318),(1736,12581201908815595192340),(1737,132506050748575),(1738,12544222866020157857817),(1739,999895335282401430),(1740,8892344075504718635209),(1741,8117540287063193264261),(1742,73752924623208216073109653),(1743,1040450275608510671),(1744,127008761307337),(1745,137455128600798),(1746,130856984895678),(1747,132506252337342),(1748,8781650096413811916950),(1749,1130525566757953686),(1750,557140121031335525053537443990),(1751,93091568137790504300855325),(1752,89767022237457257977364516),(1753,139104060407965),(1754,130856984756383),(1755,132505044238495),(1756,16980418733),(1757,9335151505515360837744),(1758,16980345020),(1759,9298244507668705575084),(1760,8302034751047723122833),(1761,2924853),(1762,84628054130599149541924872),(1763,17614299425297467682529438480032145433),(1764,594283460661206683532781674650),(1765,972895731106570390),(1766,16376406217),(1767,252563344724350999821138575364),(1768,16443646183),(1769,1013429776952729733),(1770,871548477452536439869004161056),(1771,8707903660213745164501),(1772,89617714692196),(1773,1022438075987951764),(1774,8892344074404737130656),(1775,17614238560735380151456110419145769004),(1776,119311306506264),(1777,252559716987521837668862312452),(1778,2150145887743171664255145149112326),(1779,119302783664152),(1780,1026938368556441637),(1781,1319590975911280644),(1782,1139532758361309238),(1783,911162558709727164257830248496),(1784,232759326963799318555384815636),(1785,232759326963799318555384848409),(1786,262470492037476332790507159556),(1787,1139532215585316888),(1788,693289946908383776250714595350),(1789,855787295105851537),(1790,8783305932520993448434993025302550),(1791,1396220893684211736),(1792,93091568209844249846685716),(1793,26753106979693443464442676853025873945),(1794,954873078138339353),(1795,954848886466486293),(1796,8744747577974843482260),(1797,116010960257179),(1798,103367511432038389324652566),(1799,2150173130585465956269840052797468),(1800,119687567288493311217205314),(1801,262470492295739760873408970758),(1802,309519165702428380786294431785),(1803,11437373172956055117849),(1804,1071983720075411495),(1805,89464348029142593159110664),(1806,114852675792886373586559067),(1807,2150187984958800258232302042628102),(1808,555399311443244057103935836931018419879968),(1809,93696104915640006664953897),(1810,11437260579115939127321),(1811,93695551328666361425813529),(1812,84628054139606348930883592),(1813,84628054382816122173046792),(1814,2535581007852476998544656895000622),(1815,42041338319152636409650003676756369430),(1816,15089828501747556081668),(1817,89464348038150891925479432),(1818,129660541019333776495550486),(1819,124825059259460919339827225),(1820,1032478869355459468289835941907),(1821,846786653651262990050518294547),(1822,7342691439533838475398),(1823,2150190453584401461496005454520324),(1824,881444743842984925567394422825),(1825,18777597050402363529304283675741339692),(1826,114852675792886373586264117),(1827,108203399286036679835312166),(1828,119989097627488584571437060),(1829,940873120095352198417036779580),(1830,871548477452536443168008896585),(1831,119989023840511190087385094),(1832,84628054391816724358004743),(1833,4549814823795215721576071658839280791474257986),(1834,6004321182859828938078344638955526),(1835,89464347790445215033270289),(1836,84628054184642345204613127),(1837,132506655146150),(1838,911196409186078698285703168080),(1839,88521222914078),(1840,104466222415921),(1841,57430876234641815261855886),(1842,604187585659769482327960715409),(1843,122609238007862),(1844,15237542093418975084594),(1845,111225898279994892218916935),(1846,262474119626695511910847709250),(1847,139100904931356),(1848,14610330271413866733609),(1849,119688268305299409180672066),(1850,27038962371691806019827908198121344988148683292676),(1851,328070419410245349189027085045378836758553),(1852,1139472285221421086),(1853,132506655170726),(1854,812120101089538250969568321543),(1855,886400735498763035595321565225),(1856,4560924392418323822031692019704357676793511942),(1857,1139541013221908612),(1858,1099008066954502340),(1859,61151911484967872861376903478199828521),(1860,1013431426018943028),(1861,119860593524790),(1862,1135026966690889852),(1863,9298172442926567202940),(1864,1035947774888738918),(1865,1080952431926181916),(1866,15973769438),(1867,88521356574736),(1868,2109620689267213718255721400049684),(1869,88517128732700),(1870,1085497817693675682),(1871,1139534415615606836),(1872,119860593524788),(1873,1085493417432424612),(1874,119860593524776),(1875,107598678076773038438522916),(1876,46732868493333),(1877,5704695829),(1878,11363748355934951743524),(1879,123151745458197),(1880,7708078259142072991503992664530980),(1881,846786653429897554816993255431),(1882,72544035679055238495723670),(1883,10469679125),(1884,1026875696326549525),(1885,8191129076934129213590),(1886,881451091183207301929778053156),(1887,53199193144132843315757192),(1888,84628054391823321830498329),(1889,88517128929310),(1890,137453853335751),(1891,9335061427474694389918),(1892,132505111232687),(1893,981897982155915292),(1894,1139540462862180517),(1895,911162558709700142109169156143),(1896,10847144917140509089798),(1897,6288274921542192841291292821577734),(1898,107603142224867673034735652),(1899,2096708343687157076980366313254206956855244326288335486996),(1900,332153642592847408989479809626323076947988),(1901,846786653761943454492976930847),(1902,84628054391824421409202196),(1903,3467926510924654703377433573605556692495548436),(1904,9335119980315284979874),(1905,8523413697626933313695),(1906,626466879220458551021313228932),(1907,124824837894025687425540121),(1908,2596428234849711229998977534656534),(1909,2535541387423584514093872616488980),(1910,886400735609443500039457923119),(1911,1013431426018943123),(1912,1125953239532625972),(1913,139100904914972),(1914,1126021966526398639),(1915,5111771407403391016002445263831172),(1916,139103724880079),(1917,8265145769249046364316),(1918,76171218993289796712153245),(1919,17614096576439607659686152916426702852),(1920,1139533315097198646),(1921,11400484171913575448596),(1922,11437733491712570310678),(1923,39713282832025515455812407327766315088),(1924,3910993503941007040542),(1925,51509978423461052133042600512445464598),(1926,3456776136663468934723753534793701462294863894),(1927,871548477452536442068228317201),(1928,19275672138467955724083600394803134484),(1929,626471413245770012429723009224),(1930,1085497266327330992),(1931,8302030248547540246552),(1932,15436013655),(1933,37782842856461103320588318),(1934,702630267588354072),(1935,89162190343223924555874370),(1936,2150190460839210870385628521054212),(1937,12581062293378654568473),(1938,31133086873891925379137543),(1939,139103724495007),(1940,8117288054694178029629),(1941,2352999700990719480276698087473172),(1942,124524082295756912920952912),(1943,15200513451097743081492),(1944,76473782561661417111699613),(1945,232728608583637164742054249315648872207890068401209364),(1946,160630891242694577270320359908550518317081),(1947,1315888263054137954977051704284550606652514329),(1948,1139548161054613661),(1949,134153908256820),(1950,103064911087296948547690516),(1951,1139544860907716636),(1952,42041460018562321040314871793137917993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570120,get4 s2570120 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570120 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3441bc03f106d 0x2b6c11f80f10f92 0xafc7378c011e56 0x274c590856f1e02) (w 0x10bc03888d71b72 0x16446e380cb0d22 0x3cae0858f411b8f 0x3cac7a0c7051209)) (q (w 0xbac6164f2b8216 0x234c73c88b30c6e 0x15c1fa8962985b 0x4842b382f313a6) (w 0x30b40b0818f1d8e 0x1cb43f08b0f10a2 0x11ec28487d513c2 0x3bc44698afb1c06))) (q (q (w 0x1a8c2ad842f08da 0x1b6427186d701e6 0x16ac4b1c6b10d26 0x8e43c782a4985b) (w 0x39dc23d86130faa 0x258c77881e51c06 0x1b5c07986a3085e 0x3cac61686930d62)) (q (w 0xb5c57d42a58216 0xa9608582a512c7 0x3bc4496868d1759 0x1a4c51084e31c07) (w 0x13c47014e778d62 0x1ac473b82d7112a 0x3cc3518f2b054a 0x15bc75042a58216)))) (q (q (q (w 0x234c57d89d30a12 0x1b6436b83cb0c12 0x258e4b186b10d26 0x2c842b784cf1d41) (w 0x23c45108db913a6 0x37c2701c69311a6 0x225435881951de2 0xa944b18e0305ae)) (q (w 0x3cac48f8f2b0216 0x19ca152cf2b1206 0x19ce35186931a96 0x19cc2c88d4b1e6d) (w 0x1a8c0388f3505b6 0x3cf44a246738216 0x28842f484e308aa 0x32c348842f149a))) (q (q (w 0x3b425f8bfe9a97 0x22d4147893d1e32 0x2ed40e58e990c5e 0x250c4a286e51802) (w 0x10bc17c82f111ae 0xafc35880cb0d22 0x3a2a5ffc6931a96 0x250c4e985010ade)) (q (w 0x1a4c4788a2111ae 0x3c640768bc89a97 0x2ed4294862f116a 0x39bc3728b211802) (w 0x1ac417888d71286 0x2ffc6dc8d4b1793 0xa9408580cb0ce6 0x2ffe3498f388ce7))))) (q (q (q (q (w 0x2ffc57d8f3b0299 0x1ac4349892b125a 0x6242948df2829b 0x274c45988951642) (w 0x24ac4698bb517fe 0x5346a5cdb90d62 0x247c33982a50216 0x3ccc15146738ce6)) (q (w 0x36e607986910502 0x288415f89dd1209 0x10bc348845509c6 0x1c9451f8a630d26) (w 0x224c0628189023a 0x2ed445880ed17fe 0x37ce48189110d62 0x42e08582a50ce6))) (q (q (w 0x95a152cf3d08a9 0x29fc41746738c32 0x32c6dc482f851e 0x31de34f8c7694ff) (w 0x1e1c08f8c9d1635 0x39a43d987230ef2 0x177c48b89490502 0x10bc06586910bba)) (q (w 0x3cc4a445dd910e 0x1a8c4a44c9d910e 0x177664e89310bba 0x34ec043410b8216) (w 0x174c6fb88851116 0xb5c5f38a210b92 0x21cc4378acd1d6e 0x42c349846d10e2)))) (q (q (q (w 0x180c4e94acd86d6 0x1abc4a68d6117cf 0x251435881cb0ba6 0x1c146e388d7128e) (w 0x2b340658691085e 0x11b422486a70982 0x1abe08586930ab6 0x371c35785c91289)) (q (w 0x13045668f410e0a 0x156c23684490d4e 0x30b2357c10b0d26 0x240c0628963036a) (w 0x39da382c92f123e 0x37c40ca81b51c06 0x247c07986a30e0a 0x3992382c6b11de2))) (q (q (w 0x173449a8a1304fa 0x2c3c42887050b92 0x3bc44e687d50e5a 0x247c35886a301e6) (w 0x130456686af1206 0x1aec23684490d4e 0x1abe2ad810b0d26 0x175c4418f131115)) (q (w 0x21c4442836b0baa 0x1c163498a1f1102 0x258e4a184bf1279 0x284e50f85cf10e1) (w 0x171c48884bf1215 0x1dec08f4acd8b92 0x72c0ff8b1b185b 0x3cc0a680cb14fe)))))) (q (q (q (q (q (w 0x1a9c2ea89630d46 0x42c34986af00e2 0x7ec58d414d8b22 0x1a8c0798a7f158a) (w 0x3c020fdc0cb0d22 0x250c6f68bc90a8e 0x53403880cb03f6 0x1a4c35387051be6)) (q (w 0x29fe224810b0d5e 0x29fc48f8d4b1259 0x11243828df3029a 0x42c34986af0d4e) (w 0x21540fd8962829b 0x2b346f985cd0b9e 0x1aec038814d1426 0x42c34986af0d4e))) (q (q (w 0x53611981d88217 0x2932085c5dd0215 0x2aba0fdcd6117ce 0x8f22eec0fd03c6) (w 0x3a0c2d246af83b6 0x1942382c6990b3e 0x34ec3118d6117ce 0x284e02885be90ab)) (q (w 0x195253fc9e30f45 0x338c1948b9d0816 0x19ec2d0859f0d66 0x17ec34c8bd911c2) (w 0x2b363178b62958b 0x9325e4c7e30ac9 0x27543af880516be 0x162434687870f16)))) (q (q (q (w 0x9625f3c2810396 0x274c5664c9d801a 0xa8a566cc0105aa 0x34b632e86591a5a) (w 0x5400580110f71 0x3cc0768ec29a97 0x2c6c0e989dc9b73 0xa3a3a5c74b03a7)) (q (w 0x15246d64dc78ef6 0x23864708ce29b5b 0x1b62565c3291595 0x2f9c7114ded8a12) (w 0x380e2e48ea69be7 0x8bc32a4e658ff2 0x353c4c685a1070e 0x353c3538c210b1a))) (q (q (w 0x140ec4c218b1a 0x263411785a09cef 0xa141418afc845f 0x39e60ee85c095fb) (w 0x1c2c2d089090365 0x17ec3498bd90cf6 0x3a0e2e98f3c8367 0xe274cc63516c5)) (q (w 0x3b8201cc75b0f9a 0x147436a46b58d6a 0x19ec4c64ea78c0e 0x3b8602c81209d87) (w 0x3a42780c0051989 0xf0447c4f138a9e 0x1b6435a86da9e57 0x15bc74c46b585a2))))) (q (q (q (q (w 0x301e34f8c069d33 0x1c1236acf2b0da9 0x3b9600481bb1dca 0x2cfa795c3370e09) (w 0x169a59fc6091d9a 0x13240954ecd8466 0x3cce02e8b148993 0x872382c3110e09)) (q (w 0x186c7214f3585da 0x3cde0e282909c87 0x111a79cc4db0281 0x98a26ec0b509ba) (w 0x1a4c478426381fa 0x35ee2598d7a9e77 0x2d5a227c3b3089d 0x174464c4b578b92))) (q (q (w 0x330e3518cc29933 0x3732614c6a31851 0x7046dd4f418d2a 0x3a9e34c8ea69b77) (w 0x4f255ac3051569 0x10d429a413d8942 0x10e634784388a6b 0x18ea63cc69f18f1)) (q (w 0x1a444ed43018602 0x276e2ea8e408c77 0x1b2711c6a11c45 0xc0c6e7406d90ee) (w 0x39063508e7e9b9f 0x2e125afc68d16bd 0x171448c4b858d16 0x3af63438ebc9233)))) (q (q (q (w 0x3aca58fc687163d 0x1a4c3094eb38d46 0x3bb63508eec8c27 0x1ad226fc5d709bd) (w 0x1a2451146b58d32 0x8ae345822a9447 0x319a2fcc68d0bf1 0x12746f84c6789f6)) (q (w 0x2ec634f8bb09be3 0x89a70fc3031c3d 0x176471642278d16 0x3c861818f209c5b) (w 0x390a696c6a11a59 0x1a7c6ae4e438bb6 0x313e24e8c4e9abb 0x29c2154c1e90551))) (q (q (w 0x10d42724a718d1a 0x2fae2e48bea89cb 0x3b4a659c2eb1965 0x172443c4ed38002) (w 0x202e24f880a90f3 0x2aba775c4a71dd5 0x12845224aaf8d46 0x177635185dc948b)) (q (w 0x93263ec68d18f9 0x1bb4591424d8396 0x178e2e685e29647 0x356a0f8c34903e1) (w 0x1a8c09b4d5b8946 0x32d655a8cb4826f 0x31e26ddc6991b75 0xc5c3ce4c798b8e))))))) (q (q (q (q (q (q (w 0x2f9e2e48be68f3b 0x1392154c6a10551 0x1a8c76944e58932 0x21e634788789da7) (w 0x2c8a522c0ed1489 0xc0c0f84b238d0e 0x3bf616b8efc83e3 0x373265ac6891969)) (q (w 0x1ac6424f438d26 0x2ede18b8bb6990b 0x26ea1eac3d51b9d 0x1dfa7a2c5d70b9e) (w 0xb6c7114e659cca 0x2a043af824c9e8f 0x1a4c549810a9e93 0x3d2e66785b08217))) (q (q (w 0x18827a6c70f0e45 0x72414a48139026 0x3d462a385269e9f 0x1a8c6af866f0f8d) (w 0x12644404d5f81e6 0x100465c4f53893a 0x155c1778ef49eab 0x2eee30c8bba9deb)) (q (w 0x3d5e2c6862d1a51 0x396e0de81c11cb5 0x4400a800b061d 0x3d6e29e8c389eb3) (w 0x3d7648185d51259 0x25cc7afc96b12ed 0x298c4ea882e9ec3 0x3c0c14a482f8396)))) (q (q (q (w 0x4727b1c28501ce 0x298c6a4447f88fe 0x3d962f48a069a93 0x26a27b3cf431309) (w 0x24427b4c98f12d6 0x13027b5c90d12d6 0x1a9c2fd8a051bae 0x3db44b58c209edb)) (q (w 0x3a92610c5fb140a 0x24fa7b6c5050a2e 0x3dbe0858693153e 0x3dc64a688d710a9) (w 0x1fb47b9c4e30705 0x48c392872d105e 0x251449e85d300d6 0xc6c10d4f758942))) (q (q (w 0x47c5718e5501ce 0x1c943ad87a71ca2 0x146c417806b0942 0x24f444b81cb0ba6) (w 0x3dd40ca8071128a 0x42c49f85ab1ee2 0x14c4619421b923e 0x3dbc10d4c338a52)) (q (w 0x1a4c54f8f668437 0x3dbe4b589429ecf 0x42c10d8f71927e 0x3dd6393811c8437) (w 0x3dde29880ed0ad6 0x14a47bccab11641 0x3dde2508f7719d2 0x18c435986071d15))))) (q (q (q (q (w 0x146c35a86d90db6 0x3ddc0ca88971cde 0x235c49e806b0802 0x2a7c6ac8c21129a) (w 0x241410d893f1ee2 0x86e085869308da 0x288235ac51b1b65 0x86c43a4db3959a)) (q (w 0x1ac2008ce88437 0x2d2c01884629cdf 0x9c452e4b4b866a 0x1ac5484a5d85fa) (w 0x1ac446d8a069523 0xa0c14a48db8d36 0x145c44442838ea6 0x1d8c1414f718a0a))) (q (q (w 0x35c0af42838e1a 0xf646e740d780ee 0x3dee04181829eef 0x3df628085111271) (w 0x20c0c183e30139 0x28ce51986429eff 0x3e0628285171d95 0x3e0e16082c50ed9)) (q (w 0x24ec21a8c990f69 0xef419c4f8588f6 0x2c8428b8e669f0f 0x1a6c46b8ab11b66) (w 0x3545b84f89916a 0x38063478e0096e3 0x156c0858c851ed5 0x3e362868db29f17)))) (q (q (q (w 0x36ca7c7c8cf121a 0x12ec2868ae511de 0x36cc2b78f7c9f23 0x3e3c7008f9111c6) (w 0x298c4f38e1705b6 0x42c34987250e46 0x3d827c7c21b0502 0x42c10d8f8f1f16)) (q (w 0x1a4c5498f430ab6 0x47439383829ec3 0x138c0fd81951236 0x302c6d98acd1126) (w 0x42c467890d1222 0x143824f8b81e6 0xfac1b185d706f6 0x2e8c7b485bd067e))) (q (q (w 0x1a4c4d0858d1842 0x24ec3b4470586d6 0xa9c0e281c9135e 0xcfc14982951746) (w 0x14a423d84790cb6 0xb6c0ee82471642 0x27847008e170546 0x1c943918a6313ce)) (q (w 0x1c43518f8b190a 0x86c140869301e6 0x2a7c4854c219ec2 0x3d9c4bb4f69921a) (w 0x1fc11d80949f17 0x35c17987b91432 0x146c35a8b7114ba 0x2ebc44e88bb05ae)))))) (q (q (q (q (q (w 0x297602b8a9f11be 0x1474284856f1271 0x22f444f8db305d6 0x6540c78a5d11c6) (w 0x297608f811d030e 0x15bc28285171a95 0x2dc654f88df1b66 0x2b2c5d7c4cf1271)) (q (w 0x36cc2b78b210b1a 0x2dc44718973130e 0x279c7008e1705b6 0x2974392872314c6) (w 0x3cc6108f691f16 0x86c140810b0d26 0x128c7c54a5d9ec2 0x42c7b08a5d0942))) (q (q (w 0x42c7c6892694bb 0x6547374b7191a6 0x302c6b08895126a 0x24ac6198bd305b6) (w 0x128c642872316e2 0x249c4818a9f124a 0x86c085869314ba 0x36cc2b78f708437)) (q (w 0x25ac43e4a5d9bfe 0xac2610c10b16e3 0x21ac177862d1ee2 0x14a42988b21155a) (w 0x42c43e869b10de 0x146c79842ef8d62 0x35243f14c338d36 0x175c7ab85651106)))) (q (q (q (w 0x222c44485e90802 0x138c28285170dae 0x36cc56681fb10e2 0x2a7c43d849f05de) (w 0x1a6c61088810d62 0x86c439886f10fa 0x54184421b8216 0xcd419883a90022)) (q (w 0x541868468866b 0xea4008800b18f6 0xdf418a8efe8daf 0xd244eb4c2186fe) (w 0xf46e74c7b80b6 0x3cc63cb83249dff 0x31ea770c0f11dc1 0x71409b4c7b81e2))) (q (q (w 0x174c4bc41378396 0x24e27b0cb3312fe 0x12ec3534ded9bda 0x175c6784f698d26) (w 0x1c414081369ee3 0x1ac47938c32826f 0x11f42978efe9867 0x3cc5b24eff88f6)) (q (w 0x1004673812096cb 0x3b40c7853100d6 0x22ac4478893113a 0x18b42ab8aac9f17) (w 0x22447c08db29f1b 0x3e343498c0b0186 0x228c42a8f8a9f1f 0xe7c2ac4f8b9122))))) (q (q (q (q (w 0x302c7c54f918736 0x30c7b48a9f1f1e 0x37b27c5c6930436 0x3c9c7c682d11e76) (w 0x37b635888e30d26 0x36ca5ffc6b117fd 0x385c16d8ec70a12 0x3e3e08588e308da)) (q (w 0x15ac01e837107a9 0x2b4c3f481210dba 0x14c47c7878d0e56 0x24fc5ff8985031e) (w 0x227c6f688bd01da 0x30c2d5810b1f16 0x1a4c10d80bb018e 0x3a8201ec6931526))) (q (q (w 0x153c2ab83718a2e 0x35846d18d0f0562 0x190a1eac6b111a6 0x181c40d892d0ba2) (w 0x18642b58ea10fce 0x304c5b185290a9e 0x284446d82b10bd2 0x100435888d30d76)) (q (w 0xdc6282837091b7 0x24d444a819511b6 0x3e341ea8f271866 0xf5654f892511a6) (w 0xeea46dc8d31b65 0x30843da836f0bda 0x24b40a281290ba2 0xb6c7ab86f902e2)))) (q (q (q (w 0x3b1c75080b90182 0x146c2828517112a 0x1d1455288db09c6 0xd043f687e30fca) (w 0x10045be856b0692 0x2494490893108da 0x14c40c780ed153e 0x295425083d51166)) (q (w 0x42c4938f691256 0x24d205cc03d0436 0xf446980b910aa 0x30621a847a8173) (w 0x21dc379871f01a5 0x4a621b8e3a81a7 0x29720a2c4f514ad 0x42c43e869b10de))) (q (q (w 0x5c42718a2682e3 0x21cc44584011b66 0x3da444082ef10de 0x21f434d8a9f10f6) (w 0x21bc42a80b90216 0x125c51540b98172 0x4205cc0b902e3 0x11ea10dc3bd07ca)) (q (w 0x3f462142ef95a6 0xeee19c873886df 0x1fda1eac6991a99 0x298c700471f8502) (w 0x21562f488788e8b 0x2e2a46dca810049 0x72c3478beb0c72 0x2a0c6b746398b12)))))))) (q (q (q (q (q (q (q (w 0x10f42304a2781be 0x3bb4162820c94ab 0x279c54082931c2e 0x474392872314c6) (w 0x1a3c06180f30502 0x236252ec5890b8a 0x3d3408e4a8383ca 0x2ffe079828103ca)) (q (w 0x201470080cd0499 0x1e1c3c58a630ebe 0x1d7c7404c338502 0x33421c8c4d0efe) (w 0x30cc1b78cc30dee 0xa040e585c90b12 0xb1414940cd83ca 0xb7c16e865b0ede))) (q (q (w 0x298c4f08bd308f6 0xa0476087250e46 0x30ce29880ed0186 0x28820fdcacd03f5) (w 0x18a460088890a0a 0x310e437869b0c56 0x28845ec8505191d 0x343e68686b10d36)) (q (w 0x298c4f08d370525 0x30c08e87250e46 0x34de14080f3032a 0x11ec4ff865b0525) (w 0x1c943918a6313c2 0x2a0a6a6c0c3023a 0x38d43c64a8381f6 0x2ffa6b0c0fb1c2e)))) (q (q (q (w 0x6545ff4e358186 0xd1c4854bff8186 0x278407d84791506 0x218c201897a9507) (w 0x396e72d81fa9c77 0x2f525d8c1e51761 0x2c3a5eac42d0cda 0x1cb45874e8181e6)) (q (w 0x9ac6128b0e9e4f 0x274c10a4c25880e 0x10f4341421585aa 0x6fc0e083a91f17) (w 0x274c2ac8c089f1b 0x21b451086030a0a 0x1ac434d8f8d042a 0x30cc4374c099a1a))) (q (q (w 0x23dc457889111ae 0x274c301886c9867 0x30cc4694603842a 0x30242b78f190c06) (w 0x396c60586ef108a 0x156c34d846d0d76 0x1fda619c63702e2 0x34dc4384f938ef2)) (q (w 0x2c3c42c4f959126 0x2a0c3848723143a 0x34dc4354a8381f6 0x34dc4424f97911e) (w 0x34dc43d4f99914e 0x3ec7cc8709113a 0x35327cbcf951f2e 0x21d444b80ed031e))))) (q (q (q (q (w 0x2a8478c8f97116a 0x3e346d98a21057e 0x15bc2948f910a0a 0x1a6c2368b211d8e) (w 0x353660586b10ab6 0x224446b8d6110dd 0x2a0c4274f91915e 0x1fa42b38e3b1a06)) (q (w 0x22c2541ca030f1a 0x223c462886b1c6a 0xbd404d8cd71506 0x8ec118810b1456) (w 0x274c1748c0110da 0x2a8435182db1f22 0x35844244a839816 0x335c2b38d03105a))) (q (q (w 0x20b417a809a905b 0xb6c501878d0fd2 0x2f4c3bc8e00905b 0x21ac45888c30186) (w 0xa0454f882d111e 0x8ec11884e3182e 0xf8c4e98c0110da 0x1414236855907e2)) (q (w 0x302c16d8f910562 0x3534174869b0d62 0x352439243f18ab6 0x3b461f80c30ba6) (w 0x21d44828897128a 0x2222416c94d116a 0x2a0a424cecb1ac2 0x20b431683f307ca)))) (q (q (q (w 0xba4600886d0bd2 0x302c16d8f91182e 0x4442488b89507 0x2ab2424c0150016) (w 0x212427183f11506 0x305c43685e9105a 0x1a6c35882b10a0a 0xba47c88c011e76)) (q (w 0xfc66058d4d05b6 0x22c43168bff1189 0x14c4556888f10d6 0x1a8c42483f10a52) (w 0x141479d8c17105a 0x17a434d86b10562 0xb6c7c88c0110da 0xfc66a682e91816))) (q (q (w 0x20b607d80f310d5 0x240a424c7270acd 0x3574336891f1472 0x2a8449289230b96) (w 0x18642828db3125e 0x1a6c23686e51d8e 0x234c3588ef10ab6 0x22cc43980ed126a)) (q (w 0xbd404f492387e2 0x159c428805707ea 0x1c8c3f08b0f0242 0xb6c3588ef117a6) (w 0x21b411d8231123e 0x234c4e982e91802 0xba415884e31206 0x21cc076818f1246)))))) (q (q (q (q (q (w 0x1a6c1f888d31166 0x278436e49238d62 0x30cc4914a398e46 0x334733492382e2) (w 0x1a7c5108d0f1eda 0x2c2c7488ea1042a 0x21142a783a91d96 0x1bbc5908db71086)) (q (w 0x1aec1758e5b1816 0x248c68686370d36 0x1a3c0e58a26819b 0x222c438888310ea) (w 0x229446c8f928ddf 0x3e5469b81e501e6 0x370c6b748458502 0x1a3c0e588ff106e))) (q (q (w 0x25142e680c3032a 0x25344828949112e 0x1bbe3778071108a 0x8fc3778f99128d) (w 0x34da377ce991e32 0x6d443788458d46 0x1bbc2d58db31f12 0xafc50385e91816)) (q (w 0x2c84294869b1442 0x6d635886e50c32 0x4418680d908d1 0xcd41d480150016) (w 0xa2a377c69b0c0e 0x23fe34184690156 0x58450386ef0369 0x2c842a7856f1816)))) (q (q (q (w 0x325c7b641b585d6 0x10042b387ed0e5a 0xc3469a84bd1a96 0x30c0ca80d90612) (w 0x5400580111112 0x145c7c08c390752 0x15bc60581b509c6 0xbac590854f0a52)) (q (w 0x10b41778806836b 0x247c47f80f301be 0x24b419589030d3e 0x281c49786ef078e) (w 0x3cec28b82cf159a 0x6d446988731d42 0x15bc294854f0c32 0xbac6058b210dca))) (q (q (w 0x3340dac6b10d36 0x3802066c1711246 0x1ff43b1870d0046 0x17240e588791c06) (w 0x8e0f282810d1e 0x30c0ca8f031c01 0xbbe4d688a702e3 0xa040118bc70fed)) (q (w 0x2db43ff8b7490f3 0x23fe6e381228fff 0xdf2491c8d91e5d 0x18fc31c4a2796fe) (w 0x3d2a31cc1e50046 0x2a0e3e382a30cda 0x2972585cf050b7d 0x30c0ca811d1472))))) (q (q (q (q (w 0x19c47174a3981e6 0x1c242e78a830a52 0x1c261a386a303ca 0x23ca52ec5051111) (w 0x2a0a5bfc1c111d2 0x37a5e3cd5f0ce2 0x186414e8c33999e 0x7945908aad05b6)) (q (w 0x333e00a80d8992f 0x333a66bc3111061 0x20a420c86d70016 0xbe46ee85851a12) (w 0x20a6286869b05ae 0x333e2d3893308d1 0x2f52687c1e516d9 0xc6c2cc4bd58cb6))) (q (q (w 0xbac6db4d37839a 0x141428b89a69a9b 0x35be1748da49abf 0xeea6e3c19318c5) (w 0xeee286869b1b06 0x1864603866d18ed 0x2f1e0798bc69bbb 0xd1c5e34e2f83ca)) (q (w 0x18cc6b74e3583ca 0x37d621a8df49adf 0x74437b8c410641 0xa8c2cb859503d6) (w 0x1dfc4f389e10ff2 0x3cc14082930ef2 0x1e6634785890f32 0x23e271dc0a701b1)))) (q (q (q (w 0x23e63588a21042a 0x23e2651cca302b9 0x23e606688eb0d36 0x1a7c06187991285) (w 0xafc4d188a31102 0x36cc60588430bd2 0x24ac3788a071442 0x257434d810b0d76)) (q (w 0x23e41d580cd11d6 0x3212378c0cd1342 0x3584460479996ce 0x24ac2b782db05d6) (w 0x22044a184a3019a 0x1bc428d88a31abe 0x268a378c0cd12ee 0xa8c0ee81e50e0a))) (q (q (w 0x1c8c39489e70f56 0x1a8c488810b08da 0x228a382c92b0502 0x1c1464280c31816) (w 0x1ac251859101e6 0x22044a1892b1222 0x1bc606689770de2 0x3d9a382c69f1c5d)) (q (w 0x1bc606686f10216 0x1bc406685d51221 0x17ec6eb8a049087 0x175c4d189a90d4e) (w 0x268434d89110b9e 0x1bc637880cd1086 0x1a6c3788a9f12ed 0x19f41dd40cd819a))))))) (q (q (q (q (q (q (w 0x20a46b486d90c02 0x1612378c50d0d36 0x1b6436a882985f2 0x237441489088dab) (w 0x1b5433e83bb08c2 0xeee286869b0de2 0x1b5648580231249 0x25ea066cf690199)) (q (w 0x1bc67a2897f0b9a 0x246c48585cb1229 0x236439148298de2 0x288479d8bae9087) (w 0x180c10a8b210ade 0x21e246ec69311c6 0x28aa47cc8090e1a 0x2426066846d0982))) (q (q (w 0x1f72503c5471df1 0x3df46d94b678ce2 0x3cc3848989140e 0x1a4c471887d0946) (w 0x25cc484810b121a 0x38d2384c10b019a 0x30c2484c4a30d46 0x17044f389e1067e)) (q (w 0x334c09081dd0e46 0x24fa2e0c0f30d46 0x1c2608580cd0e12 0x2ada618c5cf1211) (w 0x18e255bc76303ca 0x243449386398ba6 0x42c46e898f130e 0x33449f869f019a)))) (q (q (q (w 0x27546454d5f8216 0x3e3c49c87871b42 0x5c444f8ded0a12 0x17a40e5868f0502) (w 0x3cec24b8a1b01e6 0x2b34353887d10da 0x357c4c4893f1b66 0x238c46e898f0ba6)) (q (w 0x24344c2870906d6 0x42c0668693130e 0x125c5ff8a1c91bb 0x24fc44f89270d4e) (w 0xdac4718ac505ae 0x42c0668699121a 0x3492645c69f0e12 0xa8c557878b0cda))) (q (q (w 0x24fc079828103ca 0x125c50e86190a52 0x28ac5b18b21124e 0x322c4c785cd182e) (w 0x24341b588e30d3e 0x322e384810b019a 0x3d5c6d98baf1641 0x26242c68acb182e)) (q (w 0x238c46e86991916 0x33408589850e12 0x156c7b38708819b 0x3632066c10b019a) (w 0x155c789470985b6 0x229c0ca888491bb 0x13d627a856c9597 0x2ebe43781951121))))) (q (q (q (q (w 0x3b72645c2eb1161 0xc1423b4d25832a 0x3d1c37443038606 0x35a613087909abf) (w 0x2b8a27ac3ff09e9 0x38c26d0c0630636 0x17c60f4dd780be 0x37b61a08f84983f)) (q (w 0x26da07bc0f71c91 0x3972718c5db18f2 0x347a71ac5d90bb6 0x31e45b687670496) (w 0x7c192424b9c62 0x2c2a1bac37d06ea 0x363a3b3c33f08e6 0x2ec3804b0b81e6))) (q (q (w 0x11bc2d64b6d818e 0x186463b45ad8cda 0x33405c888498ef 0xf041de859e9a3f) (w 0x2cc2213c4270783 0x3b346674b31868e 0x363e20c8888999f 0x1782648c4371921)) (q (w 0x3d6a2f0c3471882 0x2e445b44e318a8e 0x2da63a887550dee 0x11e25c8c26b1cad) (w 0x23e46874ded9bda 0x25ec36a897891f3 0x11fc3018bb28dab 0x28e40ca80c31236)))) (q (q (q (w 0x245c3588c0b1126 0x127c1a380f3119e 0x2454489890b10e2 0x23e44414a399222) (w 0xbba47cc5cf1212 0x221424f8c0b01e6 0x1a6c35888f91346 0x1ad444e42ef8502)) (q (w 0x21ec2f484a117fe 0xbbc4bd89770daa 0x240a177c6a31472 0x24bc43989251862) (w 0x180c5b142ef85de 0x1b56686886f1886 0x1b9c2b78e671811 0x11b436a8cdf1562))) (q (q (w 0xfc236acd0d0d62 0x241424f86d5036a 0xbbc4a1894705de 0xbbc48f82ef127a) (w 0x278454085e0836b 0xfc638d877085df 0x3daa0dacf690369 0x128443d45e18ab6)) (q (w 0x33405c46d5893e 0x1fd20dac1b50173 0x147a3b8c5d1062e 0xefc2bb87f589aa) (w 0x23e604f815f02aa 0x28e64df84011c69 0xc5c626867114e1 0x12325ffc1cb0baa)))))) (q (q (q (q (q (w 0x5b408e4c098cf2 0x27546394c4382ca 0x2a7654e84549c6b 0x392625380cb0239) (w 0x37ba683c1df1a0d 0xee403a4e578bae 0x17ac2e986448773 0x341c60d82a29cb7)) (q (w 0x397614080bb018e 0x16f42dd805503e9 0xa4c54686cc9ccf 0xb2434580cf09f6) (w 0x29e45698ed69d8f 0x3b3624d842f0e56 0x1a240678d911805 0x72418c8a6c9807))) (q (q (w 0x16762e9859c94db 0x1a0a6c8c48b06c9 0x1b6a0dfc1bf0382 0x12d451546db85aa) (w 0x249c08589289daf 0x2dd412082089dbb 0x3802120c1cb00d6 0x2acc485495b92b6)) (q (w 0x15042934ef9968e 0x1947144f038966 0x3c4e71f82049e0b 0x24e2797c10b11c5) (w 0xd927a2c99b0216 0x37027a3c3e10022 0x140824dc18a82 0xa7e32e829e9e97)))) (q (q (q (w 0x197636586570d9d 0x1b2e35b86b10a3d 0x324091801f08a5 0x1f8c51f87ed0e5a) (w 0xd9e24483669eb7 0x6e090801b0239 0x1a8c0f5834f178d 0x108c13d809e869f)) (q (w 0x2f1e2a18b2084f7 0x15669780551cf5 0x3d9e19a850b08c1 0x123279bc2c71e6d) (w 0x1eba7b5c30b061a 0x42c49f4f6d8e1a 0xb340af4f819282 0x1ab43558e2c9f0b))) (q (q (w 0x390e72186429f13 0x34543ee84c70495 0xf5c4ea89e11502 0x48451387250e46) (w 0x16242d584a313ae 0x227a125c3470b8e 0x2d6a1ebc85b0356 0x131e7a984fb085e)) (q (w 0x3ac49e806b1209 0x171e0c7811d0246 0x24944818f5d19e1 0x2eda7c7c9271622) (w 0x16fa7c8cbff0cda 0x239c1ac81bd0382 0x15442a68ea09f27 0x3e5e34a83789f2b))))) (q (q (q (q (w 0x2df27ccc10b11cd 0x3e6e1a38401093e 0x6fa1eac5fb07a9 0x2f0a7cec43b0d36) (w 0x2f0e0e081bd001e 0x3e327cec6b11f39 0xfcc6d44f8d8d6e 0x393a6d4c18307da)) (q (w 0x10cc22a4e4f817e 0x7040dd8a9a9f3f 0x18a41b284949f43 0x3e8e37386e90cfa) (w 0x15925e0c50b1781 0x6ec5784fa58a66 0x168430a8af18382 0x3ea63b887a09f4f))) (q (q (w 0x1faa7d5c34108f1 0x3eb600780090026 0x3ebe236836b1785 0x3ec623c834711e6) (w 0x233a797c1b51e5d 0x4c7d787ef1a1e 0x1f44402800f0012 0xd8a3e8cfb11f5a)) (q (w 0x6f40078ba31eae 0xd1c38288ce9a1f 0x343c3f785cb10de 0xdac00780090026) (w 0x1f44477846d1f5a 0x6ec1088fa68fa3 0x343c7974fa78382 0xb244264d0f88da)))) (q (q (q (w 0x13bc3b88bc89e5f 0x1f44079886e9793 0xfc413647d19f5a 0x1a5431b8fa687e3) (w 0x388c16d8e989f5f 0x2c5c19f8ba30fde 0x3c00480130c6e 0x3ebc4678217037a)) (q (w 0x1fb43f2878f154a 0x234c7d684010aca 0x18dc3ab8fa69f63 0x1eea3abc4e30d2a) (w 0x5c06c84f1119a 0x138c3ab8faf05ae 0x4c00487d10fbe 0xcda3abcfb1001e))) (q (q (w 0x2457885a515e6 0x1a541b581c10376 0x298c4a58a209f5f 0x4745ad872509c6) (w 0x32c21680eb031e 0x238c0df88b90d22 0x24047ce86b1186a 0x1a5443787570dda)) (q (w 0x4c00487d10fbe 0x3eb44698281001e 0x3ac6c080168eaf 0x22e416b87f1062e) (w 0x3e7461a861311c6 0x84431b86ed1202 0x1e843e887df1f5a 0x3c00480130eae))))))))) (q (q (q (q (q (q (q (q (w 0x240427786fa9297 0x32c15f82d713ba 0x2f262008bc89f63 0x3ec45e486131201) (w 0x238c18b89d11122 0x3eb420082110c6e 0x4c3ab87a10d1e 0x252c469800f0012)) (q (w 0x38047b68cf09f63 0x233418880b70f26 0x2400987a108c2 0x1a5c21d84b1001e) (w 0xce406c8d349edb 0x2c7c48085170a36 0x138c2b287e313de 0x1a5c0df86a91eda))) (q (q (w 0xdac7d884b10876 0xa043e887df0802 0x1e842e88fad11a6 0x3c00480130eae) (w 0x23ca19cc86f1296 0x20545408c791786 0xbac37486190c86 0x12c44738531115e)) (q (w 0x14a4200836b145a 0x17ac2e886ed0672 0x3c00480130f42 0xe7c7c647579202) (w 0x1a747d347d1874a 0x3a623abc6370eae 0x14c468788af05d6 0x1d5c10b8f9d11ce)))) (q (q (q (w 0x85e19c836b0c6e 0x233a19cc0cb1f21 0x205c325837f0402 0x1dc447d85eb0f4e) (w 0xc5c2e884010dda 0x36023abc21711c6 0x30d445c87f101d6 0x3e6400780090026)) (q (w 0x240430982d7002e 0x3eb410886370eae 0x2400987a1062e 0x5e10b88e3001e) (w 0x1d5e18985ef139d 0x42c457c6951f4d 0x5c10b88e30c6e 0x1f7c7d78016842f))) (q (q (w 0x3c0098009042e 0x5c255886e802f 0xea428c80d8802f 0x6fc23084d3187a) (w 0x1f7c34b843b08ce 0x21bc25384a10f76 0x125c00780090026 0xea20dfc01711be)) (q (w 0x1a5c21d8c3d0fa2 0x12843dd87df064e 0x4c0df886f094e 0x5c46f800f0012) (w 0x139c67a41bf892e 0xea606388d2842f 0x3cc47980470fbd 0xb0c08f87eb004a))))) (q (q (q (q (w 0x21343928801058e 0x1bb40df81c11a92 0x237c35d88af0f42 0x243c98637002e) (w 0xea44698013001e 0x24009879300be 0x199c4ab43a9801e 0x23ee02f88ce8fa3)) (q (w 0x298c4ea8b8f0871 0x184a4a5c1d10d1e 0x23ec5b98baf05ae 0x18dc2c8894b0e4a) (w 0xea448081bf0422 0x33e43ef4211818e 0x184e54d88e30216 0x24009821111de))) (q (q (w 0x237c0e081bb001e 0xea44808693002e 0x6ec2d0421191a6 0x17ac3d043a98382) (w 0x4c31b8901115e 0x23ca47dc00f0012 0x47c0f280f31f26 0x1e043af872b040a)) (q (w 0x31c14084390efe 0x4c3f5805f03a2 0x1e843c9800f0012 0x209447d86930752) (w 0x2400982110bd2 0x6fc00b88df001e 0x1de47a4877e83a3 0x1ad444842118502)))) (q (q (q (w 0x2c6c14a87bb0186 0xa0400780090026 0x224605c8f928753 0x1a3c0e582110751) (w 0x4c30943a990aa 0x7040dd800f0012 0xea447786138d26 0x209444887ef0f26)) (q (w 0xea600780090026 0x13bc065842f0549 0x16fc1ab8a7511c6 0x3c01188f31f26) (w 0x233c34381c1037a 0x22bc47d87a1104a 0x4c31b83a91202 0x5c46f800f0012))) (q (q (w 0x4c3f581d1037e 0x6f6437800f0012 0x233a0dfc613115d 0x6f40df87a10ba6) (w 0x4c31b801711be 0x23d200bc00f0012 0x12745a941bd8f82 0x9644b5833f11c6)) (q (w 0x243f581c11f26 0x24020e8c013001e 0x1a8431c85e51456 0x12fc43781d10fde) (w 0x1e4c41281cb0fd6 0x3c004801711d6 0x12a419c41d18026 0xa945348b1a854b)))))) (q (q (q (q (q (w 0x143c06c43398396 0x23aa1d4c4611a6a 0x1eec00bc01712d6 0x1fc43c987eb0672) (w 0x1e840e887b9104a 0x74600780130012 0x2f2a2dfcaf30fbd 0xaa468e46138352)) (q (w 0x6fc0e08ee48553 0x3e9c00b863703a2 0x5e31b81d10d2a 0x209a0dfc3bf0afd) (w 0x13fc2bf41c19722 0x12323e0c53b03a3 0x13ac3644855896a 0x22be25b8a2a9123))) (q (q (w 0x2f22477c5550209 0x308c67948fb894a 0x1d5e27c875692af 0x2f605e80c90dfd) (w 0x1eec4e7c06b1c55 0x125c25b84b10f72 0xc2c24a8f6b01c2 0xa044124a69861a)) (q (w 0x63c7244a758542 0x2d4e27785649537 0x18d25d7c54310a9 0x86417286e504b2) (w 0xc3c31b86830516 0x5c1d1830d0616 0x3dac47784908433 0x23be186830b0962)))) (q (q (q (w 0x22e40c780eb1395 0x3ea25e1c5290aaa 0x12dc39287b91572 0x1fac5e1848d14d2) (w 0xc3c31b88250f26 0x129c186830b0612 0x5c1ce88ef0f76 0x86435887bd0dda)) (q (w 0x1b9c17581048433 0x1bb43f58bc3092a 0x19d434988250f7a 0x1eec186830b0432) (w 0x269c444801711de 0xe8c186830b175e 0x86600b839d074e 0x174c0e584210381))) (q (q (w 0x3d0425f87a10b06 0x3343de86ed134e 0xe741d182191336 0x5520e0c017074e) (w 0x2dc765882700f2 0x128c6428ec11e0a 0x1d7c39581c10f72 0x50445c878b0f1a)) (q (w 0xbac17882f514ea 0x1a8c16d82e513a6 0x266c3c9882501e6 0xe741d383a30432) (w 0x9643f741c1802e 0xc3c2eb890911df 0x1fc43f587930616 0xe9c1d182191336))))) (q (q (q (q (w 0x352a484c017073a 0x1b9c33a89091b9a 0x1bb44d387eb0382 0x8644cd80cd0f7a) (w 0x5c1d3839d0746 0x8c47741c18fe2 0x1e4c18788250fd6 0xc2c7a087a10bd6)) (q (w 0x3343de86ed134e 0xe741d182191336 0xa4a477c017074e 0x278422a89ff0d82) (w 0x1c943918a63147e 0x10bc251806b023e 0xea2360c0cb0d12 0x1b043dd86970976))) (q (q (w 0x23bc3dc88250f26 0x14a42a588b901da 0xc3418487f10382 0x3343de86ed134e) (w 0xe741d182191336 0x2ae20e0c017074e 0xc3c31b83a98d2a 0x1b0600b839d0612)) (q (w 0x22e634b850f08c1 0x2e442c28421104d 0x3cf422a875b09c6 0x10bc24e80cb1a92) (w 0x6bc25f88b90f76 0x21340e582c91d96 0x1b043d085eb0ba6 0xc2435d868b0fe2)))) (q (q (q (w 0xe8c10c899b061a 0x70400b83a7073a 0x3d1425d87388d83 0xc3418486c10f7a) (w 0xe9c1ce83a30432 0x17ac74146c1802e 0xea427787a108aa 0x10bc34880cb0f7a)) (q (w 0x12f43dd8f450fe2 0xc241878637092e 0x1b044d382191336 0x5c1d3839d0746) (w 0x2c9c3e887c48e73 0x32c44447d188aa 0x17ac2e981cb0fa2 0x1ef41d484ef0f42))) (q (q (w 0x3d1421786910932 0xc2418786370f76 0x269c0e082191336 0xe9c1ce83a30d82) (w 0x199c4ad4219802e 0x72c3c18b1f053e 0xea43d085eb0ba6 0xc3c31b86bb0d16)) (q (w 0x34d405b81c1073a 0xc3434b846109c6 0x1ce410c80170612 0x1ef428d80d88383) (w 0x1a5c69a84610382 0xc3418487390432 0xe8c1d38d4b002e 0x11820e0c017073a))))))) (q (q (q (q (q (q (w 0x73c7564219897a 0x73e3478b85058e 0x70641281c10f25 0x10bc6428b4d176d) (w 0x1a2431e439d8936 0xe9e16d8bb28747 0x122a0e0c9090381 0x19a423e43a98a76)) (q (w 0x1adc7c5463d8cbe 0xe3620b838c8d83 0xe6420bc4351045 0x78c35187011a0e) (w 0x199c32b8a6e8e73 0x3ac58746578cd2 0x1ef632b86c48f27 0x702413c0bb0ded))) (q (q (w 0x54477cc390016 0x14f4484c41315de 0x12fc2bf8d090b0a 0x10bc0de89dc94d3) (w 0x19c459241bd893a 0x1a2437d82970cd6 0x298c4f78eb0852f 0x29be1648c028df7)) (q (w 0x29d67698f1f0251 0x1be40798e1108f5 0x72c7b140d381a6 0x28f42284aef8176) (w 0x28f63468a3f13aa 0x18402d869f05dd 0x2c965aa820885df 0xff45d7c4f30ad9)))) (q (q (q (w 0x2dae0f28b6a9767 0xa043cc4bc381e6 0x27c1f380948f33 0x4c415e43e78356) (w 0x2f262fe859e857b 0x1a8c0f283471505 0x14bc1fb8b7c9807 0x7ac7a6812096fb)) (q (w 0x128469241eb80b6 0x33ce05d8de298f3 0x124426783e90669 0x12321f4c43b12c2) (w 0x32fa1f7c5bb07de 0x284c12c449180d6 0x1ac5aa8b7492c3 0x1464283800a9427))) (q (q (w 0x2e9e1af8ba696ab 0x336a626c5891899 0xb241474cbf8a16 0x13540a04cdb8186) (w 0x33d61618d0689ab 0x1972687c3d91c3d 0xa82165c2cb0be2 0x77c1064d259e16)) (q (w 0xc92715c5311a6b 0x72c6264e83875a 0xcbe29d832e989b 0x2f92206c40d0af9) (w 0x12ac6284be58d2a 0x12ac0358aaa98a3 0x141c2324e99832a 0x2d5c0f28a849d5b))))) (q (q (q (q (w 0x842542c5c90b12 0xa043fb8a850636 0x10dc6fa4eb18d42 0x27542cc87b3039a) (w 0x19ac33882269beb 0x1ac1db8300844f 0x52c22980a300b2 0x29e408e8c1f0246)) (q (w 0x316062872b0e76 0x19ae1118221051d 0x16e62c685b91809 0x2cc2302c6051e29) (w 0x129c62d4b318946 0x32c41aa800a980b 0x32c61df8ea098b7 0x3142760c4cf07c6))) (q (q (w 0x11e2765c56b0e4e 0x3cc4f08e37103a 0x20546a88cf0903b 0x240c48f881d0f4a) (w 0x356430c84010b1a 0x106c2078ea099e3 0x3b9612e808a9da7 0x249a785c2990d4d)) (q (w 0x1a5c52a4f1f8bf2 0x205c3338cec94ab 0x17ac34386431416 0x170e74a85c299db) (w 0x24dc78584bd0369 0x358a74acaf31252 0x30c426b89251436 0x2c842b789031d42)))) (q (q (q (w 0x28443038c1710e6 0x24bc224829911a6 0x2bcc4948e950172 0x305c2b744d7926e) (w 0x234c26b83711ac7 0xdc648f8e95126e 0x212226bc06b11c9 0x24d42e385290802)) (q (w 0x21cc75b88b31642 0x234c61a8c17042a 0x22bc54b8925124e 0x50c271886d1dba) (w 0x171e49b83711422 0x171e2e3819510e5 0x3a842a886331559 0x225475382d10a12))) (q (q (w 0x234c508886d0b8e 0x24dc1b88edd0d62 0x3e5460b8b2085a3 0xdc476e88d30c0e) (w 0x24aa168c2d1126e 0x3b7414c82d10166 0x3a82168c93706e2 0x24bc75b862d0a12)) (q (w 0x3ac3468c97185e 0x63c2538aad09c6 0x24b4493890310e6 0x30d445982db05a2) (w 0x1ac417482b1123e 0xdc476e8f3b1f2a 0x24dc46989d305aa 0xf942c145c78532)))))) (q (q (q (q (q (w 0x24ac25a8e9f05ea 0x3cec7ca8aad0b8e 0x274c17482d50562 0x3b74358829911a6) (w 0x1c8a16ac93706e2 0x129c08e8903138a 0x24bc75b818901d6 0xb5c7798873123e)) (q (w 0x24b449388d3159a 0x22cc5b1861905a2 0x3cec5e3892b1856 0x3b7416a8b211f2a) (w 0x362168c93706e2 0x38ec66442d5800a 0x2b8c02e835286e3 0xd4e20085d7166e))) (q (q (w 0x11846c18d190d69 0x171e258843b0a36 0xbf41308e33123d 0x161429d8ed28d6b) (w 0x144c75048498afe 0x6b442485031b82 0x271635b8ed29093 0x23346c18e3b17d9)) (q (w 0x13ec49386970876 0x284627182d1112a 0x284454bc54302e9 0x27dc2464a1189c6) (w 0x10ac59bc3e507c2 0x150c2c181750a26 0x21261b581af1092 0x10142c181b110a1)))) (q (q (q (w 0x27142c14bc787ea 0x3adc1ce49c58dc6 0x2b94493892d073b 0x3b4c2c285130a16) (w 0x151c29e89291d42 0x21cc0d889c50a86 0x10dc39c8e36938b 0xd0418d8593038e)) (q (w 0x32e459289fd0e46 0x63478283ab144e 0x152c29e88b31d42 0x24c449085290a8e) (w 0x3cc25186a300d6 0xf8470c45938d0e 0xefc0c6842b19a6 0x19ec2c1857f1166))) (q (q (w 0x1b8c16d82f505d6 0x2b9449685930dd2 0x128c61880f3125e 0x175c035836b05a2) (w 0x2714428826b10e6 0xf84658442b926a 0x215417a85830afe 0x1ba437189f70d6e)) (q (w 0x10ac49447398a86 0x27144288739080a 0x143c0ba442b926a 0x371c7c78895138b) (w 0x208440c872d154a 0x101413585930c8e 0x3d7407984a306d6 0x21cc572892d0bd6))))) (q (q (q (q (w 0x13fc78f459385a2 0x160c2bf8ed309c6 0x142c78f49f78362 0x3b4c750858509c6) (w 0x27de0d889f70a7a 0x142c289839d124d 0x2f1c2c2853d1d42 0x21440d889f707ea)) (q (w 0x188c31689350b26 0x2b947ae892d00d6 0xe764398c31125e 0x32e22c9cdd10d4d) (w 0x1612615c405031a 0xfd45e3889b9136 0x6bc615885113ee 0x22cc076811b112a))) (q (q (w 0x19d41688687176a 0x164c49a85d11876 0x2b9449683170952 0x249c217887300d6) (w 0x3adc3be411b8d2e 0xcfc4248a11178e 0x46c494854310aa 0x164c49a867900d6)) (q (w 0x249c18b88730952 0x240c572892d0d2e 0xd541ac83768237 0x150c0598c090cea) (w 0xbd42c143558966 0x212625a8ae48efb 0x46c604848b1a55 0x150c49280b30cf2)))) (q (q (q (w 0x389a08dc4b50e72 0xb6c459892f1866 0x19dc3738bb5008e 0x247c2a188730cea) (w 0x24b425a87390c32 0x22ca08dc11b1206 0x1ce616d82eb1c4e 0x212425a811b0d4d)) (q (w 0x2c5c3d685b28237 0x2afc2b245b38b9e 0x2c3c2038ce68f5b 0x34dc6f648558332) (w 0x2a7c49689251ec2 0x196c336892f1746 0x11ec0ee81e5067e 0x27544f08e3708f2))) (q (q (w 0x24c449087e30fc2 0x1a5c31b80f30d46 0x36846fa87a68cb7 0x19a43368d5b0636) (w 0x27fc23d81e30682 0x1a8c4f08e3708f2 0x3a1a4fbc5d701e6 0x205458a8e6b1546)) (q (w 0x1a1c2f589f70f4a 0x30c44978cf1125a 0x24c449085d700d6 0x24924fbc2d10dda) (w 0x139c4fb89ff9542 0xb44376856509e6 0x27fa32dc9270cb6 0x21cc481865b0802)))))))) (q (q (q (q (q (q (w 0x208232dc927123e 0x9dc6f788511e4e 0xb3460982fd04c2 0x175c618892f0c5e) (w 0x1ba430c8aa1124a 0x14c445982eb0342 0x234c493865b0a52 0x24a443980f31206)) (q (w 0x196e16886ed123e 0x17e42608ae51259 0xdac2eb840100d6 0x11242ad88731252) (w 0x20722fcc2d109de 0x191460988150a52 0x98411785e90462 0x186431782cd05fa))) (q (q (w 0xbac34a85b90b1a 0x3bc470646458342 0x205460c89e10d72 0x234c6128e5b10a2) (w 0x98416885eb0dda 0x28465ef825693ef 0x27dc54fc2cd05f9 0x24b450886190c5e)) (q (w 0xbac07988d30c8a 0x13bc52288b30342 0xb4437686a310e6 0x240c32d8929085e) (w 0x340417e4645923e 0x1a242f589f70bc6 0x13bc52288b305d6 0x178e21782d10dda)))) (q (q (q (w 0x27de41f8dfd1065 0x8fc3678f890d91 0x8ba367c2bf059a 0x304c33d8aa38462) (w 0x94c31a85570dce 0x1a544fb86cf05fa 0x248430c85e3125a 0x1a2431b80f311a6)) (q (w 0x291445981a105d6 0x10bc16886ed09de 0x38bc1a681e50cb6 0x1a8c4818645125e) (w 0x178e4948873123e 0x20cc3df8b1f1969 0x38dc1d582890192 0x155c7508aaf175a))) (q (q (w 0x1ba435486b70a52 0x7941a685e30dca 0x19144978e2f069e 0x1a2407989311242) (w 0x13bc52288b305d6 0xb4437686a310e6 0x196c2fc8929085e 0x56a2f1c91f1206)) (q (w 0x87430a81310796 0xbf4117858b0462 0x1a542c6862f059a 0x174c497892d1422) (w 0xbac0d085e30b9a 0x10bc2778a451166 0x1aec46986ed0cb6 0x1a8c439890305a2))))) (q (q (q (q (w 0x178e31b8929123e 0x174c4928f411259 0x140c0af45f98bae 0x182c11b8ea11b3a) (w 0xef42c046458b16 0x353c0eb83370a26 0x274c37086450b42 0x1a540d782d10d76)) (q (w 0x12ec2c68f571e82 0x234c31782cd15ca 0x56c26e8b7a8c8b 0x8c410e86150a26) (w 0x191417e822f0b16 0x12ec2dc862f059a 0x30c44978ae50b1a 0x234c34a8f41124a))) (q (q (w 0x247c49482d10d76 0x19160d788731206 0x29a40af80330675 0x3b4c289807b07a2) (w 0x1844373853d1d42 0x1aec46987d304fe 0x1ea4323427f85a2 0x249458884051aca)) (q (w 0xf447448a6887a3 0x18b413f827710a2 0x17e431b88730c32 0xb4449685eb1206) (w 0x249c0d782fd04c2 0x18dc322896b15d6 0x275a13fc5e31256 0xcfc45983d1831a)))) (q (q (q (w 0x2f8403285290a96 0x18bc12888510dd2 0x240c17e827f04e2 0x247c494887301e6) (w 0x9462f1892b035e 0x944166862f15d5 0xa1c683425191a6 0x279c62a8c2904ff)) (q (w 0x2c946698723039a 0x9ac032818d1e0a 0x3152143c0f30d46 0x326a13fc29d04fe) (w 0x9fc33781cd1b62 0x3cc3518c551852 0x27c2108924839b 0x1aba13fc05700d6))) (q (q (w 0x144c0a0860f000e 0x183e0af81550a06 0x31540e681f7171d 0x1c8c4ea89e7053a) (w 0x183c05b811f0e4a 0xa1c428807904fe 0xbac4e988b3043e 0xb6c17882f305ca)) (q (w 0x1aec46989311242 0x24a443980f30d46 0x240c2fc81af123e 0x191449685eb0d0e) (w 0xb4431b85e31256 0x151c6658582839b 0x29a428185131d42 0x24bc6188925097e)))))) (q (q (q (q (q (w 0x24ac0d781cd04a2 0x240c48f89290bc6 0x29a20e6c63710e6 0x2494495850f035e) (w 0x73425184a115aa 0x73643989290c6e 0x24a425189ff15a9 0x151c44d41f790e6)) (q (w 0x94625f8d75083e 0x164c33d8bef0ca5 0x24bc47486231a76 0x6bc12889251862) (w 0x240c48f892911a6 0x9460e6893510e6 0x8ec17a84db02b5 0x284476083e30ab2))) (q (q (w 0x194c77e8c650ca2 0x325469d858d1606 0x1aec46988e90c46 0x210a13fc92b05a2) (w 0x214435b8b0f1de2 0x102c21184151d42 0x18ac54f428781e6 0x1ce442886e504fa)) (q (w 0x1f54391878f161e 0x234c7788d5511b2 0x79449581f701e6 0x30c44928aa1124e) (w 0x24d4128827f125e 0x21cc48f8929039a 0x18143e9440b9206 0x21c3298ea10c56)))) (q (q (q (w 0x234c35c86b719c6 0x6ac3918df88ab3 0x1564778840b11b2 0x30c40f28925050e) (w 0x944495827f125e 0x3cc0e6893503ee 0x24a448f890310e6 0x173c25b8924839b)) (q (w 0x19bc34a85af0d4e 0x1a8406f8cab125a 0x1b9430c8623125e 0x1c8c16d89e71502) (w 0x3ac0328b0f19a6 0x6840d588b310a2 0x73408d892b030e 0x9fe2aa8cb284a3))) (q (q (w 0x188c49785cf0d69 0x1d7c372862b059a 0x3144669872905b6 0x46c495818f00d6) (w 0x73413f88b301d6 0x37a143c25111a6 0x279c540873917d2 0x27c19e839281bf)) (q (w 0x15c13e8423188a 0x1c8c587812110a2 0x24bc34a892d01be 0x12dc57985930d4e) (w 0x63c1288287124a 0x22cc075811b1256 0x94646981cd04fe 0x325469d8b931f29))))) (q (q (w 0x46c49588d30c46 0x12ac4ff8926850f 0x9c37f433d894e 0x16c43b688ed0696) (w 0x19bc144822118d2 0x1eac1518491040e 0xb7c4f38a810ebe 0x334c391872905ba)) (q (w 0x24940358c510b9e 0x1a84128867519f2 0x24c449080eb03ca 0x63c143892f0c6e) (w 0xcf4469827f1166 0x247c0e6811b1256 0x110c8731206 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1335409),(13,10330573015638421454853),(17,3984960646211910934569),(18,886396201694690895436865437737),(22,1351821),(28,8437774580403684574902514461474823),(30,9335092903185538785305),(31,11363433064927097757716),(32,108203214755541699262603271),(35,127008761372873),(39,1035941177416278159),(42,132506655170695),(54,21761550277852453192908804),(56,67),(67,132505044328624),(68,131401304367238),(71,1769683),(80,46524764912514075745789031187625345030),(81,841834288957424684238159142931),(82,126033542186047456325828627),(89,16376406231),(92,16980435031),(94,14942245541958624911366),(96,103367511432040588549742614),(98,583943817470738052515207732173487128944665),(102,16979599447),(105,17174873765240725465646167734978189669675404543548283047428100),(107,66498779238544706290983045),(109,14228357269),(111,1022614034113934194376687558681),(113,8052809885671217246535492279984153),(123,14647106643980540108804),(131,14899937470),(133,16979255381),(141,15101255732),(148,103367511432038939214929939),(155,421967749017621098016838501415330152333316),(156,127008090169479),(157,106393699950458326357770272),(158,106390194929469984247898137),(162,17614238568165740544017971682778382365),(166,12684927108),(183,1139528917520589001),(184,2048763556934763688188181169250326),(186,1013431976714764445),(187,8892407134143825543328),(189,1769589),(205,713087618361816311629506379800),(209,1013430876934234269),(211,1013428677374107793),(217,9335137994715539505340),(218,1139536064346128471),(219,16175128805),(220,316950432567985021336018133012),(222,26297272838395678129823769),(223,8302034751047857709216),(224,80273342496881),(230,14362583092),(231,940927521867928830322038710317),(232,8302034752697594978464),(233,6247705145133938837241673724141572),(234,6004316231099598000573751083728900),(236,11544076420),(237,15302172804),(243,2150190453584585897409895756611588),(245,19608202243916197087186761753984942087),(246,59488916131983744046680402108340305943),(247,10847144907794660253702),(248,2150158273491089243907087965470759),(250,11678310534),(251,14362026036),(253,1139544862318452898),(262,3910993503941141299230),(264,93393320049403090404974596),(266,139104395698338),(267,114852675792886373586575451),(268,9003002017000365564100),(269,1076480171736342663),(270,102266259734690),(272,16174522420),(274,89464532510089730620424200),(275,37782916756040582982688797),(277,126035239624308495621701677),(279,1099008066820260017),(282,846786653429897554816791928851),(284,130304879992992),(288,732891939054826197901163962393),(292,11437512780695877312527),(293,170159794741748499914795756004939950899208),(294,7261835529744121302002566739337220),(299,130857387704417),(300,127008761233542),(305,217903744076398367667885776903),(314,72845455265533977341075596),(317,72845197002109745213046920),(319,1085485718569214109),(321,39553181657314319228860920348047566830391867277318),(323,132506655055924),(325,12483715218),(327,1387141674136010772),(331,2596457942085776020266374077382676),(332,16442687540),(333,71946574860353840919886549875855400968),(334,1396149973036613654),(335,14020102025498287898675),(338,102762421292392473237463065),(340,267915721892509537641014176775693528544831823258206212),(343,1270082716897075218),(344,76473782561661418252648610),(345,1067479019526856836),(347,132506051010750),(348,1466523),(349,60450460408816211336028227),(350,8375677596759980499101),(357,114852675792884723244965917),(358,103915527094429),(360,1015860),(362,85771907383431),(364,1031445275377049801),(368,9003002018649834405909),(374,8191196629828961018006),(375,562163752206666397268494687689722889969673),(383,127008962699465),(384,30225949719762040749342724),(385,12618104422856315822147),(387,213861857525859),(388,887298196832829572),(389,896305396087570564),(390,950348591616016516),(391,124804368744580),(400,11953868503918762827780),(401,11953940561512800755716),(402,11953940565911115702276),(405,15436906723),(407,1013430327178879126),(410,1031444175731146949),(411,954875284611965060),(412,30528513220554930210021401),(413,1026937276696404100),(414,53332287062041),(423,31435871735624142365597703),(424,12027736546106405347334),(425,29964418740575449868721609491568420628426773790761),(426,131956496589001),(430,1531272257522393141),(433,963883583378350214),(434,1035941177416278150),(435,8486479664990051819654),(436,1035950524204638342),(439,93696104843578564000686087),(440,4949472509238775234879742398357636),(442,54504919585414888494128214616442478662),(443,1126031863674814670),(444,1099004218327990404),(449,871548477452536442067221741593),(450,841837009926003066741935742996),(454,7564070402610823307400),(455,11400619292548458135574),(456,1139548160853319900),(460,15053020595190753755202),(462,4848053033576480587186592645808169),(464,132506654974114),(465,21270183535849124734682970873263702089),(467,16777994303),(468,8302021240249378291847),(471,106390194929471083827011616),(476,9887945740058032709636),(477,9335079445721628975304),(480,1099004218328096973),(488,1906764406486890507193261574201352),(490,1139543212379906212),(491,954851637325955088),(495,124825649582289029129879566),(499,7637744766371566289032),(500,38386103597323469354081110995491799172),(503,69823804983961882663182534),(504,32038674262801896899411984),(518,8892344075504718643407),(523,8376944686985552994818397932314679),(531,604187283170069174335345115336),(533,594283158245257253212150726697),(540,11363649242107861958661),(543,9003002018649833898131),(546,9224371956933029240979),(547,981902380739747986),(551,3431418694817707868166),(553,12544200349672429617172),(556,129661574212671980068962324),(557,21270000932260853722454807573319385108),(561,990910679573102740),(565,9261364524272049627284),(572,12617996333166656798742),(575,232759326963731751916120752148),(579,125908242956420),(581,999917878962176135),(584,732891939128613175295111102489),(611,37220919470406487286985056718703214612),(612,10404391531424638009371),(613,15385107004170954899476),(614,126035128804232467466305562),(618,995397782834733202),(619,29319587400947447055491097),(622,117661972979867),(623,99136086568917154631327761),(626,316947712484904400320446332948),(630,2150175606465360032561456377667590),(634,871548477452536439868466921501),(650,139104597278877),(657,1135030266232471708),(659,8302034751047723458720),(666,103367511418528140332621849),(667,144295676237479092629783422816950273032236),(668,262472003637517751443241058334),(695,16980238526),(709,138554573168781),(711,71637267500358471861739718),(713,16175128792),(718,881448370989410184922258546724),(721,129757741613220),(724,84628017489329076144701465),(726,886400735498763035596999549011),(729,19608405122490663825724948915696222233),(730,103669890568996971143118898),(731,4868332964281059952614886513688712),(732,15973802213),(735,959346993972412502),(736,4827785440566825450830532121403400),(737,1071983719806976166),(739,76473561128672192397639837),(750,232759326963785807757710794759),(752,15100182568),(754,316950433158348394484891820073),(755,695755551375809803273168797718),(763,277331515939669825596911108140),(769,139104395714722),(777,1013428677844271263),(778,1135039063399170220),(779,1135037413527748780),(783,1648379043718479918),(784,1648378493358686254),(794,1080995317645164718),(796,319424197616734829433634332713),(797,11363577188362718978073),(798,12618126937555850543126),(807,8892344072204908527752),(811,304565894498710824090293936201),(814,14020102025498287898684),(821,1387137825576951828),(825,127008760520801),(850,8117414155483744403489),(864,1099002568590926002),(869,1130526666605101260),(871,517260604017365990755971409990106172997698),(874,109957673066583),(875,4949472510447885535449209307201684),(877,139104060407981),(878,12618009843414641926169),(887,626469297182814283415617650844),(888,1080990367828746281),(889,1751936540138848260),(890,67102393472023290916814995),(891,1769950938648330244),(892,1787965337157812228),(893,1032480683002443303965184925732),(894,124824616366432827151122451),(895,1823994134176776196),(896,1842008532686258180),(897,107598678076773038304157764),(898,257522661258232982507327135769),(899,316950432383517580598922616852),(900,7449862207),(901,129757741859012),(902,3547445),(903,15237542059880044871702),(904,89464347903039054343864345),(907,15089778950056423038980),(908,3514641),(909,1751958533056086060),(910,262474118076930293647676858374),(911,11363649245956488470569),(915,2892057),(917,3514649),(918,3547417),(921,3318043),(922,3350811),(923,3416349),(924,93698798140270919767367705),(925,3514653),(926,3547421),(929,2393557084698662332589892580884502),(930,15385039450176544382996),(933,7870337527507329603326250598998020),(934,8265145769249180598430),(937,402913099930024543022337191212044221743110),(939,63145226135999178799948865207364329545),(942,3023145),(943,3481897),(945,3547433),(946,14352044320389790793794),(947,6288118973738830344828393240322098),(948,1783483730447679532),(949,14942340130748496445506),(950,1819512527466643500),(951,1842030525603495980),(952,1032479775865289183980522479689),(957,2531609),(958,1013431976446263487),(961,115154169283443240294711316),(962,2548009),(964,3449143),(967,3547447),(968,103365905481791),(969,693275741697813286195451600913),(970,3252549),(972,19275591006350033265347205977769975828),(973,3252551),(974,31133566511758590756855849),(976,1026900988382969956),(981,3481929),(982,21270183535851542438757256940416008252),(984,222108194734179),(985,126035018231867610875183154),(986,14610298737421724516418),(987,130568490055422470280331314),(988,900800198816596040),(989,954843394345042004),(990,517250467903347458308703382702900283875401),(992,8302021240249378316448),(993,102762974726248130400378900),(995,217903744076384856869003640854),(997,606637771710656292831057092630),(999,3449175),(1000,1427417853165417046930549137165839327885033492),(1001,138000387637410),(1003,1080944183911415920),(1006,103366958002694580072947734),(1007,963850593599782998),(1012,3514721),(1013,80273342496822),(1015,1035908187637710950),(1016,80273342496792),(1018,9298167940976408625307),(1019,11363649245956354228265),(1020,3481957),(1023,255046176679795866753950859272),(1025,3449191),(1026,3481959),(1029,2596428234849711257023324615229513),(1032,1008886589873487968),(1033,33551602663459632861003820),(1037,3481969),(1038,1022608296254158559967556591641),(1041,1022576255735541137062188507191),(1042,80273342496820),(1043,118779396986059571631013892),(1044,131956832010345),(1045,309519165997544756919897989124),(1046,86867257516055),(1047,1032518465439133596883513319444),(1048,107598382910851808959569961),(1050,1032480683002335215376782622780),(1051,419247152002633912475140212972383449022470),(1056,126034796825896133218549796),(1058,1967626490881175717851449484615705),(1060,15369773271),(1062,38690238422648848235536425),(1066,2596428233036211820087299123888145),(1067,114852675792889672457035836),(1078,16980476092),(1084,6247608631151459093943436681060393),(1092,119860593524760),(1096,940873120095352198416634126396),(1100,1135039063399170237),(1111,16980304073),(1115,262474118076966323544475885574),(1116,8302007727800893079709),(1126,120960709206164),(1128,122060220833942),(1130,132503768916113),(1132,124825059259460919339827222),(1133,1022569606016082725675769102377),(1134,1035950523533221990),(1136,9335137994713928704162),(1138,3579051193653321211912),(1140,16175128802),(1142,99135754568056224505602065),(1143,8855419053362740609158),(1144,139104597156028),(1146,103366404595866019574505497),(1148,343040685466027991641699281211697637982344),(1149,316950433158339385089231331401),(1151,217895582757038166813528195080),(1156,8855450585157538005193),(1164,107599010140683813456879657),(1169,1906764406486337136400096171311124),(1177,11544076437),(1180,981901280825409620),(1181,65969876167093161339265914265216925700),(1189,126034501659974902866935813),(1193,2596428236361126799441400929918993),(1195,4549831159342811909546317738509894780283256863),(1197,19275996696640531701615911960748261396),(1199,93394057986749173678776356),(1200,127008761233559),(1201,119303454654518),(1203,61964864639088881522802824),(1204,8302025743848065728657),(1205,1843413),(1206,972895731105456151),(1208,995412079304810661),(1222,1099008066820260012),(1229,981902380337037398),(1235,1008926177124515936),(1240,17614096554156082120614521895129235460),(1244,11363757363134139375652),(1248,419248647587067170928275128061873673764880),(1250,1013431976446304413),(1252,127008961830981),(1253,2596457943597154655709695360311318),(1254,103367511432038939215175702),(1255,693273021504119760228584726550),(1256,316947712484877374873250537497),(1257,12819202210),(1258,3416421),(1259,232759326963731751916120752136),(1260,3579060201952221798408),(1261,107598198429891477224464425),(1262,11363577188362450542617),(1263,972895731106570438),(1264,3383639),(1265,15089819494550180372486),(1266,12138380987250208456726),(1267,3383607),(1268,2547993),(1269,2393542229418190921537392270819348),(1270,2393542236369772647757286555721750),(1271,3416445),(1272,2535588436701306430498064354770969),(1273,21270183535851542844599138460688384080),(1274,21270183535851542844599138460688384032),(1275,943345977305890528239674507286),(1276,1032480683002407281767987511332),(1277,2810137),(1278,2393557092255444932944096265420817),(1280,11437512784544503603222),(1281,11437373172956055117855),(1282,139104396026076),(1283,139103724904655),(1284,102762974726247580644745236),(1285,21270183535851543029125133690326450256),(1286,93091568025196665124397081),(1287,16980476124),(1288,130857387409505),(1289,2048741269480584687254327867416598),(1290,1134995625105686558),(1291,1013431976714698909),(1292,105014904504479),(1293,119302649348148),(1294,119302649348120),(1295,119303454654488),(1296,139104597278908),(1297,1032480683002357733374919475260),(1298,9003042556543501901988),(1299,2109588500407897883215809248149512),(1300,103669669072943054303297556),(1301,2072792),(1302,1769685),(1303,123709823844511),(1304,111229919670204060412805168),(1305,93394242440680211672268880),(1306,16779034783),(1307,16778977439),(1308,111230030418220847813369929),(1309,2548021),(1310,8458022326779689468425633375223844),(1311,3416405),(1312,21270000932261458332952081026183856148),(1313,8449581680389965529224),(1315,3449173),(1316,1013428127752511638),(1317,73752592536779443454714057),(1318,139104597409980),(1319,8191327264457543114887),(1320,3121511),(1321,1139543212245614780),(1322,990912329042010308),(1323,262470492037476332793191841836),(1324,7933005284632488460420),(1325,123705729663118),(1326,9335047913926496452632),(1327,9335025395928627650708),(1328,69823804983961882663108743),(1329,3416373),(1330,7708197101385844351988185782845500),(1331,10367592619970448998420),(1332,1080987620392640672),(1333,19275854690058815708675330310209347604),(1334,19275591001400993855382609395498254341),(1335,37782178872765186451062813),(1336,2109620692289638961272484285153300),(1337,316941969718299323909473042461),(1338,31243054274084713649863772765341454508998917423123),(1339,128150748948012475185659933),(1340,3514709),(1341,217903139613466041255649902612),(1342,1134960438653132824),(1343,12064553466461813907462),(1344,3383655),(1345,19608222563468536569923854163635388438),(1346,292184982837762413827774128169),(1347,16846274791),(1348,8302007725051375820960),(1349,703187724824897537175839735820),(1350,3121461),(1351,316950433490362739825284718617),(1352,106690950536733312483008532),(1353,1998937),(1354,2531625),(1355,1013430876934693021),(1356,954873078675611672),(1357,84628386424209449347653654),(1358,6896781871368011104488712401494036),(1360,1745097),(1361,1099004218327834797),(1362,3449161),(1363,21269757543346214365297005674463756296),(1364,21269940102364714622300837407023693832),(1365,21269757543346214365297005674597974024),(1366,16980492510),(1367,232759326963785807757710770198),(1368,12818235422),(1369,109960826789897),(1370,32039670540121858879045636),(1371,71951726661730808404745035325595099177),(1372,76171329727819428086251716),(1373,129359785628248726321930260),(1374,126035239624324992524320828),(1376,21270183535851542438748247541600976928),(1377,11363716799950899028004),(1378,9335137994714801209506),(1379,940942028977764200924332826669),(1380,2793801),(1381,1035913683048079393),(1382,139103724609698),(1383,11437512784544503603238),(1384,104465416298529),(1385,3514711),(1386,117661971980340),(1387,89464348029142593159110694),(1388,9335151503865624019122),(1389,102762273731957281459183645),(1390,21270183520993844115684454984462073888),(1391,107598124629397786098835497),(1392,3121433),(1393,812122821762973238486863740936),(1394,1876184),(1395,15975263202941212065817),(1396,3514697),(1398,1080989263283986486),(1399,2353009604511107419697400464482323),(1400,134155788198051),(1401,1761493),(1402,9261274453928635383966),(1403,38690238310050060988465181),(1404,102762421323925919114084425),(1405,85767611424789),(1406,32702415023542671729326757736682542253991788879876),(1407,332153643850445937005517072049050961485844),(1408,63145226135999178799854289615189409812),(1409,9298244511516996272300),(1410,1130525566757953671),(1411,132507124498513),(1412,263428914319018307120754575414236396161091961809862662),(1413,693273021577825671729526317081),(1414,8855464086055177527368),(1415,84628386437713650757320721),(1416,1026930671908069428),(1417,940873120095352198416701169733),(1418,812122821504678280811744927752),(1419,99136086609449551411879961),(1420,66497856896837421320347788),(1421,11363577185613537116185),(1422,1026930671908069381),(1423,114852675792889672457035868),(1424,16980361406),(1425,2535581005434293326934769056317472),(1427,2596457951153457568679633971986452),(1428,316950433379731836421955821588),(1429,1020101282609553472421054029844),(1430,316950432973831407007082897428),(1431,517288350962096842560927001475288666964036),(1432,812120101642940573180854870041),(1433,1080989261941514281),(1434,21269940117223320082491742647799644192),(1435,999917878962168015),(1436,11400484171913575432200),(1437,11363577184513824161817),(1438,2695449),(1439,1139536614974521517),(1440,99438428704291852191825940),(1441,900799097895395409),(1442,7564052382712339865754),(1443,79169736351753),(1444,2596388617443576016437586547605512),(1445,8449626720235536687237),(1446,2793753),(1447,134698496237605),(1448,93393873393196100668145686),(1449,871548477895258300936769675344),(1450,995412629462950021),(1451,13134545706772720951337),(1452,26297272838392927807021076),(1453,2352987321590326626475598363672596),(1454,84931318886932350073716756),(1455,107598235323386772274356229),(1456,84628054247701536751951879),(1457,16980492478),(1458,86867257270295),(1459,103366958002694579468787734),(1460,49020961637157307526595834805215182854),(1461,93696104915636158239940630),(1462,15089733919008555704326),(1463,103367511405016790554009622),(1464,15100182552),(1465,84628054238689389224984581),(1466,89464237222577360865640456),(1467,84931392507254564823752729),(1468,62870636653085369849487502),(1469,1099002567986733211),(1470,2596388616234613298853753334792214),(1471,16174571622),(1472,8191210140627843006487),(1473,89464237222577360865640473),(1474,114852675792889672456642605),(1475,103670111835338168452448336),(1476,13614165527149926465544),(1477,2353026940507877404979661744947236),(1478,972895731106177174),(1480,89464680084040120937947153),(1481,132507124736176),(1482,2292130184724220264900957787332628),(1483,812120101421584147895967621137),(1484,89464679944432381115809817),(1485,108203214782563847118676038),(1486,981897982156251301),(1487,102763306745121808962527257),(1488,102763306749625409193877524),(1489,127008962560166),(1490,103064763441275221303656456),(1491,8523409190731657134287),(1492,1013430327178879174),(1493,137454054727870),(1495,871548477895258297637697855520),(1496,8376892688969730191000593328693289),(1497,871548477895258297637496496160),(1498,16779059359),(1499,102762421305909871135760404),(1500,75564874335441879278280861),(1501,39713282814691634527534510238354243622),(1502,287233222348656069942127542292),(1503,940872213290279999756806357052),(1504,8302007727800557576352),(1505,767558491469035524589986586649),(1506,13171371602989692387336),(1508,9003096601389707141316),(1509,8302007728900270194847),(1510,8892344072205848141984),(1511,8302021240249377882269),(1512,7220825053633943386419414843031561),(1513,124825059259460919809728537),(1514,7221142000137944994869303342424100),(1515,66497856896837421320347796),(1516,1139548160853319868),(1517,8855401035659521876039),(1518,127008760733831),(1519,15973769406),(1521,812122821762932697843544236040),(1522,127008962543780),(1523,93997782959226897801060393),(1525,292187098531873319065309487142),(1526,1013428677844287638),(1528,227807566732794247322431307796),(1529,1080943078694789144),(1530,1071961176597168290),(1531,9298239956233342033961),(1532,6494006103054195196039),(1533,8855337954475728314409),(1534,871547570758171731095340711961),(1535,250093509865237177021342490644),(1536,139100905914530),(1537,2109625641027444606210823382442006),(1538,871548477895258295988430045209),(1539,103366958029716727928602697),(1540,1103503968993730758),(1541,16980287645),(1542,122060220833927),(1543,227807566732794247322431291400),(1544,9261364533069014925476),(1545,999894786331918495),(1546,9298185943824139460677),(1547,139103590408354),(1548,102266460979345),(1549,14647012062339038109700),(1550,123314603042287727034376258),(1551,84628054184646193965113349),(1552,245448422574926069058715598029328151317532899547348996),(1553,871548476862213607912533917727),(1555,88514310144016),(1558,11400484168065083408392),(1559,19275672138467954986321925487148081172),(1560,3800421132487614603289),(1562,16980304031),(1563,84628054247696588882518024),(1564,1080983771162443888),(1566,972895731106570441),(1567,84628054238688839737745430),(1568,12618036865012607426579),(1569,84628312650749450949697556),(1570,62871559003799854209179781),(1571,103365905481887),(1572,53199119357155448965939336),(1573,871548477452536442068228743200),(1574,257522661737762750684671057940),(1575,292182262238226981049451331604),(1576,84628386370159656816549910),(1577,88521222373392),(1578,93696104730988573316341785),(1579,15369691337),(1580,8855432568010047725680),(1581,8043748802220925706402),(1582,1032479775865302696979031826468),(1583,14020102025498824892508),(1584,114852675792886372512530491),(1585,84628054328761381772509201),(1586,103365905473693),(1587,316950432235930103465864568852),(1588,33853833920188962826453008),(1589,881448370804924729784841445381),(1590,25390246441303524251942918),(1591,999917329072070806),(1592,120411020517574),(1593,13134604256868827963428),(1594,93696104699460627078701094),(1595,108207678867607536974618697),(1596,84628386433217747979804692),(1597,28413003779754060390014983),(1598,56494340006368608151984496294695583748),(1599,1135029716073283614),(1600,11437841578103627202598),(1601,132506654998704),(1602,693273021577906737622934560788),(1603,132506655113406),(1604,122609975345182),(1605,12818120734),(1606,812120101089506725772310945817),(1607,1026940575633997924),(1608,103367511432038939214684179),(1609,812120101421584151194838286344),(1610,132506655113313),(1612,13134590742770001485897),(1614,127008761233555),(1615,2109588490735310581555671108583432),(1616,132506654916774),(1617,4462669911486872354917104068214924),(1618,999917878962077719),(1619,1135044559480258590),(1620,97314295693328),(1621,93696104699460626340372505),(1622,1139548160047956130),(1623,1139544862318100653),(1625,1085489566859911325),(1627,132506050724002),(1628,2109588500407897874208609993408520),(1629,63145550647122476612680803369643114532),(1630,132507124506786),(1631,8892344072205713907872),(1632,1085471976418697361),(1633,1396163716931960851),(1634,8818584123006265131142),(1635,106393183302011025042898976),(1636,604183655912936430039030988932),(1637,14027448510),(1638,131957436235919),(1639,4949492320208892375100748774015165),(1640,1085489567531024543),(1641,217896187293743957622208512008),(1642,1004420928631373854),(1643,107601666449312979251273769),(1644,1004420927825969182),(1645,11363757328497979400217),(1646,15827450544176243048456),(1647,31133418915280303409061913),(1648,871548477895258300936567914521),(1649,132503634845858),(1650,999917328869679127),(1652,2596388618048038926244901134958600),(1653,1134960438653132854),(1654,2596457948433448315573355990876228),(1655,108202698242201285109932073),(1657,16948995716527066676862577939511820292),(1658,170158797070203461017491916287379673071620),(1659,66195625320336024197562508),(1660,16376324297),(1661,7969961829225025052831),(1662,881448370657337264749968695332),(1663,68916741666351189388239046),(1665,1080973868241920017),(1666,1139542662556926158),(1667,2150098843603716459575852614696964),(1668,1013430876934627488),(1669,7707632599821125209438413417865249),(1670,139104395894989),(1671,262474119442187531080121769990),(1672,7895918079571503816727),(1673,102763306749625409193877529),(1674,107599010100150317097787465),(1675,8892303531561589022856),(1677,93696104915636158038458375),(1678,3456759802610970293228846808983953707041439748),(1679,139095066730520),(1680,84628386437713650757304337),(1681,871548476862200092715202641951),(1682,6287839163020074151458660036100118),(1683,108207678930658481849253926),(1684,15973802210),(1685,1076486768202145926),(1686,35365138975855109248172054),(1687,132506655170758),(1688,111225898279992691584786471),(1689,9224453027223007903918),(1690,262462331160910047852194226206),(1692,114852565071885135562563644),(1693,132506654744738),(1694,940872213290279993158461399100),(1695,1085493418237993136),(1696,103367696007569365969592342),(1697,57430433512784046031290513),(1698,569517707998579934010404946054),(1699,21269940117222110898395189689482346528),(1700,126034501659974902867107860),(1701,981897982156275784),(1702,16174932127),(1703,129757876101316),(1704,7464498731657690610087219778158661),(1705,972895731307823254),(1707,139104597221533),(1708,130857387728993),(1709,3813588059840100953665745196412329075820142596),(1710,2231322579063310946033274303594518),(1711,93700532670168592602800169),(1712,217903743338447538825424248857),(1713,139103590539426),(1715,124523196739434889154707464),(1716,103364830945329),(1717,1085497267669508272),(1718,102762421346446116274118676),(1719,15101190319),(1720,21270041497080665636306441369171525654),(1721,2596457949944125916191783693582358),(1722,1085491220154228896),(1723,8892344075504382976160),(1724,102762974739760578751537172),(1725,1040455223679312073),(1726,9224471042172816867506),(1727,1126026915805282482),(1728,3579051193653321211926),(1729,9003002018649834406021),(1730,990910679573217413),(1731,871548476862218111511825719321),(1732,1859800),(1733,89767464981836323879518256),(1734,12751593567),(1735,8892344073304957108248),(1736,569519521424225367597751271623),(1737,132506050748575),(1738,12544222866020157857817),(1739,999895335282401430),(1740,8892344075504718635209),(1741,8117540287063193264261),(1742,73752924623208216073109653),(1743,1040450275608510671),(1745,137455128600798),(1746,130856984895678),(1747,132506252337342),(1748,67103316020913201512439958),(1749,1130525566757953686),(1750,68010047279112320812572822),(1751,93091568137790504300855325),(1753,1139544861647274146),(1754,130856984756383),(1755,132505044238495),(1756,725132322403459095),(1757,139103590178928),(1758,16980345020),(1759,9298244507668705575084),(1760,8302007728900203085969),(1761,2924853),(1762,84628054130599149541924872),(1764,594283460661206683532781674650),(1765,972895731106570390),(1766,16376406217),(1767,30830486416546749686530052),(1769,1013429776952729733),(1770,871548477452536439869004161056),(1771,123615875086324775648419849),(1772,89617714692196),(1773,1022438075987951764),(1774,7261949461331324320545016308752457),(1775,17614238560735380151456110419145769004),(1776,119311306506264),(1777,252559716987521837668862312452),(1778,2150145887743171664255145149112326),(1779,119302783664152),(1780,1026938368556441637),(1781,1319590975911280644),(1782,32522225018673593348898117115195992547684008509444),(1783,911162558709727164257830248496),(1784,28412966877248818111520788),(1785,2393581855892634949342602126073897),(1787,1139532215585316888),(1789,855787295105851537),(1791,1396220893684211736),(1792,11363649242107862130708),(1793,107598678076772488547999780),(1794,954873078138339353),(1795,954848886466486293),(1796,8744747577974843482260),(1797,116010960257179),(1798,103367511432038389324652566),(1799,2150173130585465956269840052797468),(1800,119687567288493311217205314),(1801,262470492295739760873408970758),(1802,309519165702428380786294431785),(1803,11437373172956055117849),(1805,89464348029142593159110664),(1806,114852675792886373586559067),(1807,262474119257666047147497807878),(1808,555399311443244057103935836931018419879968),(1809,11437445230550093045801),(1810,11437260579115939127321),(1811,93695551328666361425813529),(1812,84628054139606348930883592),(1813,17614238573116593453369939951668764711),(1814,309519165997544756919495245870),(1816,1080987620593991792),(1818,15385107033861393260580),(1819,124825059259460919339827225),(1820,1032478869355459468289835941907),(1821,85772041625732),(1822,7342691439533838475398),(1823,2150190453584401461496005454520324),(1824,108202919607636518030991401),(1825,4103511359879034376757657827126801516070387756),(1826,114852675792886373586264117),(1827,108203399286036679835312166),(1828,84628386424209449414762518),(1829,940873120095352198417036779580),(1830,871548477452536443168008896585),(1831,14647097636781151133702),(1832,84628054391816724358004743),(1833,4549814823795215721576071658839280791474257986),(1834,6004321182859828938078344638955526),(1835,911162558709727160407928733737),(1836,84628054184642345204613127),(1837,911162559152462536124544712745),(1838,4427119891651573693960647503465179189317148693),(1839,88521222914078),(1840,104466222415921),(1841,57430876234641815261855886),(1842,93393799696300595745202212),(1843,130857387704494),(1844,15237542093418975084594),(1846,262474119626695511910847709250),(1847,21269940085032647230299278407731716116),(1848,14610330271413866733609),(1849,119688268305299409180672066),(1850,27038962371691806019827908198121344988148683292676),(1851,11544076423),(1852,130857387474983),(1853,132506655170726),(1854,812120101089538250969568321543),(1855,886400735498763035595321565225),(1856,693275741697957409080779939857),(1857,11953940565911451246596),(1858,1099008066954502340),(1861,119860593524790),(1862,1135026966690889852),(1863,9298172442926567202940),(1864,1035947774888738918),(1865,1080952431926181916),(1867,88521356574736),(1868,21269757543346214070117573646639931417),(1869,88517128732700),(1870,1085497817693675682),(1873,1085493417432424612),(1874,119860593524776),(1875,1139548160047816861),(1876,46732868493333),(1877,5704695829),(1878,73752555643291296035217556),(1879,123151745458197),(1880,255046176163273525740431646761),(1881,103366404595866019775832071),(1882,72544035679055238495723670),(1883,10469679125),(1884,1026875696326549525),(1885,8191129076934129213590),(1886,107599010140684363212816420),(1887,53199193144132843315757192),(1889,1130537662728151212),(1890,137453853335751),(1891,37783433354946639397535773),(1892,132505111232687),(1893,21269615559049534883982886479201509398),(1894,583944150102290214421471279212986682753044),(1895,911162558709700142109169156143),(1896,10847144917140509089798),(1898,107603142224867673034735652),(1899,16980386007),(1900,332153642592847408989479809626323076947988),(1901,846786653761943454492976930847),(1903,3467926510924654703377433573605556692495548436),(1904,84628054391816724827807751),(1905,8523413697626933313695),(1906,1076473571243581574),(1907,124824837894025687425540121),(1908,2596428234849711229998977534656534),(1909,309514329408786528776199782420),(1910,108203030288100962167349295),(1911,1013431426018943123),(1912,1125953239532625972),(1914,137452846440607),(1915,5111771407403391016002445263831172),(1916,109960826658825),(1917,8265145769249046364316),(1918,8892357568158705664157),(1919,3813588059175547798050338205386086438236397572),(1920,8818584123006265131141),(1921,1013428127551529120),(1923,39713282832025515455812407327766315088),(1924,3910993503941007040542),(1925,14496530484),(1926,3456776136663468934723753534793701462294863894),(1927,871548477452536442068228317201),(1928,19275672138467955724083600394803134484),(1929,3300654586388159899672982579534833490765873156),(1930,1085497266327330992),(1931,8302030248547540246552),(1932,15436013655),(1933,37782842856461103320588318),(1934,702630267588354072),(1936,262474421489161483201370275844),(1937,12581062293378654568473),(1938,31133086873891925379137543),(1940,8117288054694178029629),(1941,76473007717341131984928900),(1942,124524082295756912920952912),(1943,38690238422648847765676061),(1944,14315123807345938309124),(1945,812122821504678280811744927751),(1946,549697972062271710891632468118),(1947,93091900318791571029205033),(1948,1004404982089474194),(1949,16980222140),(1950,103064911087296948547690516),(1951,1139544860907716636),(1952,15369773257),(1953,16980385993),(1955,8486484173537817460935),(1957,86871553228933),(1958,10367601624420723245078),(1959,93091567993669817861308421),(1960,1013428677307343008),(1961,123151275712597),(1962,18777455051247683161416557542986924040),(1963,15504023759),(1964,124809201172684),(1965,106691098178264085825789957),(1967,117111410917448),(1968,1080989268317118505),(1969,2352977417766600089743441606639635),(1970,139102986608749),(1971,4949474987839121394242693149343949),(1972,16980386005),(1975,14294974518),(1976,812122821172600858687819816985),(1977,871576585531316864749637206041),(1978,13023797650400015990804),(1979,30831113605845255811284996),(1980,139103119523870),(1981,67103020796430335752716433),(1982,9335065932723455115348),(1983,512564606734553706001419346056),(1984,139102583947318),(1985,14905446626656480772125),(1986,66497340275413366634348684),(1987,1026935627428962436),(1988,37783470270965980770877486),(1989,9224471039423366734002),(1992,841829755338013659395004899348),(1994,122609976574004),(1995,125909249589380),(1997,2596428234849711257020574896226326),(1999,102762974726248130400124947),(2000,125908377215139),(2001,596756620361503886289763745926),(2002,871548476862218111511826128927),(2005,103366625961301253099692054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570120 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249428c83270431 0x215425384ab124e 0x3064459885101d6 0x1ae429485551f2a) (w 0x1b9437486750cfa 0x88449a86ed11a6 0xb440e6811b1256 0x946481891f10e6)) (q (w 0x249c2eb84ef1a8d 0x1bb425b84b1124a 0x21521c9c49705a2 0x155445980eb067a) (w 0x101c1c981070a52 0xb4449a86ed0332 0x2bcc49341078c32 0x207c3f48ce10727))) (q (q (w 0xbfc496440b85a2 0x102c72b8e5b124a 0x15444598635031e 0x1ae437385290aaa) (w 0x94c08388511832 0x247c48182510c32 0x88449a86ed11a6 0xb440e6811b1256)) (q (w 0x1e4a083c26110e6 0xbcc08342518e4e 0x129c1288c04820f 0x1bb42038393031e) (w 0x24ac1688221126a 0x94643981cd0236 0x24b43f080df125d 0x19dc34a8c05008e)))) (q (q (q (w 0x2bcc35389270cea 0xb4411089350dda 0x63c6288925096e 0x21cc075811b1256) (w 0x110c61e4253839a 0x311403788250116 0x94c1fa809f0136 0x41c6288925096e)) (q (w 0x46c495818f02c2 0xba443980eb039a 0x94442880790356 0x277a17fc8d313a6) (w 0xd64023808b0cfe 0x26c492806f096e 0x1be1fa8401013e 0x1bc045cc050725))) (q (q (w 0x279c3f68739125e 0x1e417f87230e5a 0xba412888510356 0x24d437688d313a6) (w 0x58408382d10442 0x73408d892b031e 0x1fb4045406f90e6 0x63c16886ed0e5a)) (q (w 0x24ac110893510e6 0x22e12981cd0236 0x1ed441e87e91845 0x13bc25380e30d9e) (w 0x38e0c786ed0d12 0x13bc0718ae10d9d 0x6ac17e83930d12 0xfec1ff840710a2))))) (q (q (q (q (w 0x24c4490806f0116 0x88449a86ed11a6 0xb440e6811b1256 0x1be48f810710e6) (w 0x23344fb8e4b124d 0x17340f286a11a5a 0x604497814f02a6 0x365c12e862f01c2)) (q (w 0x1aa430c82bf059a 0x1b9c37482fd123e 0x22cc17585550342 0x24d437688d300de) (w 0x73408d892b0442 0x1be481810705a2 0x129c4fa86691481 0x225427b88731d6e))) (q (q (w 0xc7455a408b8d12 0x36045ad81e3063e 0x65407585331956 0xffc29c40e3894e) (w 0x2c9c505843107f6 0x1b9c37486a90c32 0x279c07188b305d6 0x2ca45958b2d0a52)) (q (w 0x24842e985eb0116 0x247c27b846d1262 0x1bb444a81951206 0x1bc75b82d10d12) (w 0x46c4958873094e 0x2ff46ea83008117 0x1fa460f8b611b2a 0x20f4219872d148e)))) (q (q (q (w 0x1b14593883f1072 0x1a24376819509ee 0x2a4419140e3894e 0xfec3cf89d1180a) (w 0x1bb40ca8ab50e02 0x41e21984a70d12 0x2d8407781e31e99 0x14e20a7c6630ce2)) (q (w 0x3d6c6028ce107f6 0x13dc218814f020e 0x41e25386ed032a 0x1f8c25b8bfd1249) (w 0x11540708a3f091e 0x38c2f781071dd6 0x1554373867d0d52 0x24c449088b305d6))) (q (q (w 0x240c48f84f708da 0xb443448895032a 0x21cc253806f1d6e 0x22e045811b1256) (w 0x1fb4165876f12ad 0xb7c392872d13de 0x3ac617811d05ba 0x1a2475b84a70116)) (q (w 0x247c27b89311242 0x1bc44a8873032a 0xb4408d892b0dda 0x345c588408b8726) (w 0x365402b88510622 0x1c8c3df81231a42 0x19d434a892d01be 0x2bcc4938eb70d4e)))))) (q (q (q (q (q (w 0x22540ca8903123e 0x24ac439833d00de 0x24d4143892f0236 0x53c6f540e38116) (w 0x1d7c5d081d50866 0xc643928729147e 0x173c75b8123062e 0x2494493806b09ae)) (q (w 0x79407184b70962 0x24d4143833d125e 0x240c43981950116 0x248408d892b123e) (w 0x22e037889505a2 0x22c4948c85123d 0x2e7c3e4872d1206 0x1bc44a82d115f6))) (q (q (w 0x249c24b808b1252 0x195c1d140e3924a 0x38e0718872820f 0x65426380f3123d) (w 0x12fc49588731d6e 0xb44493868901c6 0x22c494806f112a 0x240c0798c5081c7)) (q (w 0x2ff43f6872d123e 0x112450d808b1252 0x24ac0ca82d109ee 0x21cc03788950976) (w 0xb6c508415381c6 0x30c449786230b82 0x24a448f890300d6 0x112450d84970116)))) (q (q (q (w 0x225425d892b032a 0x24d4071887300de 0x3bc43e540e382a6 0x21cc07986a70cea) (w 0x24bc34f806f123e 0x22c49480e30b26 0x115406f87be82a7 0x10bc75b8903125a)) (q (w 0x247c33a869509f6 0x7dc4b586a7124e 0x24bc0a9892b10e6 0x2254168859302f6) (w 0x38c045892900de 0x10bc75b8f1081bf 0x249c56a88b309f6 0x19d43428697176a))) (q (q (w 0x24a4037889505a2 0x2d6a0a9c8730116 0x2b54344842f1d6e 0x5ee4398929124e) (w 0x24a421586190739 0x247c06f80e30116 0x373449240df9206 0x24a4079815301be)) (q (w 0x24ac48f88730116 0x654516817a81bf 0x13dc48f887301e6 0x22c49480e301be) (w 0x1be168806f112a 0xb3416986271605 0x175c134864a8117 0x32145a68a0881bf))))) (q (q (q (q (w 0x54e20a8d3e81c7 0x5ee1398c0111c1 0x1a0a0e6c65f1579 0x29c055848f09b2) (w 0xfa405886828157 0x2ac232846709a6 0x2c62c6869d0876 0x3b920eacf470925)) (q (w 0x16c37c41f787e6 0x1541b1422180c2 0x341c15140559a5e 0x1baa128c6710866) (w 0xd0c70942539b92 0x10ec24642878696 0x7343f142ff8962 0x1060208d1a839b))) (q (q (w 0x34120d3c421034d 0x9f46fd43238a86 0xe4e2a88aac867b 0x854657439d8c52) (w 0x14b452b43a3996e 0x2344053830a87d3 0xb52053c2ff181a 0x38f427042d5801a)) (q (w 0x664631430b88c2 0x30641668b1887e7 0x1adc1bb440b84e2 0x86634b82188857) (w 0x1b9c158825b1559 0xfdc691425b8d62 0x27544f78a648563 0xbc1e483368887)))) (q (q (q (w 0x17ac3818bb6805f 0x119e4ea8a3f062e 0x398a263c0c7104d 0xb8e0cf8c1905c6) (w 0x2282269cef9023d 0x24a426bc87f0186 0x85e343821689b3 0x7b229cc01f0641)) (q (w 0x278423c84770cda 0xecc18041ed9502 0x23f22acc45708aa 0x6ee0dd801707aa) (w 0x1f5a2e0c0171bb1 0x5c47e45e38382 0x18162208ad88bf3 0x183e31686c10021))) (q (q (w 0x184643e810b10fd 0x189e486810b121d 0x191657b80cf18cd 0x224a32bc3350b3d) (w 0x196e486891d15ee 0x267433fc42f14dd 0x1abe4c789c71156 0x2f9232bc69d0cad)) (q (w 0x163419a86570566 0xf3c1e48d4e8567 0x10c427584cc8793 0x1ad60d88dc0899b) (w 0x1b6a360c0c31b89 0x3b8437c460d8c1a 0x25c41ea46cf983e 0x36ea1eac5fb1d0a))))))) (q (q (q (q (q (q (w 0x1a746be4017802e 0x15ac2738dde8db7 0xa8a381c3af0ad2 0x17e239cc2a11da2) (w 0x14347be476f96fe 0xee611683b88f53 0x4a21b3c05306cd 0x1a2c72241298d46)) (q (w 0xea622083a88f97 0x2f22220c4bb1171 0x154459b47d78d2a 0xf6066803c904b) (w 0x16b21b7c6a306dd 0x1bb447d45ad8cc6 0x1dc62528770904f 0x33f2421c5571b51))) (q (q (w 0x1a2c79b48518d1a 0xfbe1af83ee90ab 0x273a44ac5cf1661 0x1a84542489b8952) (w 0xfce25583f29167 0x3a02322c2c90c89 0xa0412648b98942 0x234e2fc8eba849b)) (q (w 0x1bea470c34116f9 0x173c24846fb8d16 0x23ee18b8a3c8923 0x313247ec6a113ed) (w 0x1a5c2e349038b92 0x102e0d5840a8b8f 0x37ca490c3031275 0x2ec7b149278d42)))) (q (q (q (w 0x248e07989229257 0x102496c5cf1805 0x12ac73740418d42 0x24c634f8a82925f) (w 0x2ada49ac69d199d 0x344536493b8b92 0x25c62558eca92af 0xbba0f5c0ef03d5)) (q (w 0x127407142ef80d6 0x1ef634687bc81c7 0x1f42238c4710ecd 0x127476f47678d12) (w 0xc0e1818dec8fa3 0x24da128c30504a1 0x167a182c88d0196 0x1f44151459f8472))) (q (q (w 0x89c53749cf8502 0x27460438888844f 0x1eca4efcd3b1905 0x1b223d9ce691cda) (w 0x261a4fbc6ab098a 0xa4a4ffc9950216 0x1ca50dc2810d16 0x29060038a3d801a)) (q (w 0x2162522cc750405 0x49403f8147032e 0x28320bfc17f0306 0x68a0cbc68b0592) (w 0x352a506c50f0976 0x10fa523c40f0836 0x91c29b443f81aa 0x385c151847b07b2))))) (q (q (q (q (w 0xa044f389e111ea 0x343a29bc0f30d46 0x11ec27c84eb03ca 0x11541b782a311ea) (w 0x1c8c51f89e713c2 0x1a8c24e842f0e4a 0x32c140868901e6 0x29e47398c7c94cb)) (q (w 0x2e8c3c0879b12f2 0xf644bd8b1b06a2 0x7740f281f9067e 0x278415188f508f6) (w 0x1a8c217895113ce 0x47c02f8e510502 0x25f4085898114ca 0xd4624e80cb01e6))) (q (q (w 0x15640fc87d11985 0x1de43df8b1b1c02 0x394408f805f06a2 0x25f414080cb14ca) (w 0x1a8c24e842f12a2 0x42c4c0868901e6 0x23d4687847a86a3 0x47a3cdc0f30d46)) (q (w 0x2492064c05f0192 0x2496485893d06a2 0x6fe2a281bf1795 0x2c14246841306c9) (w 0x29b633e839b0afa 0x1de408e8ad113b9 0xdea541c0cb0e46 0x742542c37d1d06)))) (q (q (q (w 0x33743c041d18a7e 0x247470080650a7f 0x26d2548cf41136a 0x2a7e25a81cb15ca) (w 0x1c945318b1b123a 0x2a444c084a9187e 0x32c14080eb10ce 0xb6c61748678312)) (q (w 0x260435b84a90dce 0x138c1df84210a4a 0x219c0d8857f0b06 0x150c25a88ad0312) (w 0x108634880cb0892 0x6bc74688250b05 0x12d40ba85030a26 0x20943be45258a86))) (q (q (w 0x10844b589908efb 0xa6405944218a4a 0x232c210894e8a4b 0x19e414c8bed02f2) (w 0x150c37384b50166 0x19d40594179911a 0x28542c1417982f2 0x3a3429288250842)) (q (w 0x253c44684b50ab6 0x108408d42998a86 0xa6435b888d194e 0xefc2c1411b929e) (w 0x46c0bc82998afe 0x2cea08dc4b50a86 0x1ca4531875f1e26 0x47a0bcc1190e4a)))))) (q (q (q (q (q (w 0x28a43ee43bf967a 0x36446044421885e 0x207423888f48a4b 0x175470d486793c2) (w 0x116633684589453 0xe2e1c583c519fd 0xa765cc87850539 0x151430981bf03a9)) (q (w 0x3ac19788cb142a 0x12420eac55b01c2 0xa8c3c5875f153e 0x12d449b828103aa) (w 0x22341b58c31133e 0x24740f286a10b56 0x3804063824c83ab 0x20143af878714c6))) (q (q (w 0x1e16151824d8f16 0x3d044da8f0b0502 0x24740f286a1111a 0x28560ea8981097e) (w 0x232c1978e8f0c25 0x38407980eb133e 0x7544c084bf142a 0x127477341d5911a)) (q (w 0xcfc4cf8779085e 0x264412c80471636 0x4e47858677169e 0x247425f8dcd1542) (w 0x28560ea89bd111a 0x118c1de843d0dad 0x143c2c28d0908ca 0x2dc06188ad035e)))) (q (q (q (w 0x2a4625187988daf 0x1b5c548811b133d 0x72c34789910d2e 0x2b9478589b50672) (w 0x223448e8a151302 0x1c8c2c688668237 0x1a4444d89b50fa2 0x270c14083390196)) (q (w 0x10bc07986a312de 0x267c4c882d10673 0x46c24b84b50976 0x7544de8a151302) (w 0x226a08dc88d123a 0x75621787dd13f6 0x1b5e2178b411129 0x2ffc3e4866f15cd))) (q (q (w 0x12a406581cb054a 0x46e08d894e854b 0x1f7653d866f14e1 0x232a0d3c4bf034d) (w 0x1a845f54867831e 0x1e413d489583ca 0x182c1948d4e84f7 0x24043e986b71d1a)) (q (w 0x1de458d49fb9eae 0x70c4a78937103a 0x3a34194888d17ca 0x126451a85290a9e) (w 0x26044fd858d1eae 0x46c4d58d590c5e 0xc146f8894e93f7 0x14c4446818f111a))))) (q (q (q (q (w 0x27ec465811b1356 0x356431189c70bae 0x285648e811b1356 0x1f543c78e1705a1) (w 0x253c35180f3139a 0x14a4508888d05b6 0x174c4e38c950c46 0x26ac24c8a15136a)) (q (w 0x273a168c91d0236 0x1a4434f80f303ca 0x24dc182894f139f 0xb444de85c9111a) (w 0xb4648e896f1386 0x1c3408f81f91635 0x273455787d50e5a 0x1a8c21780f30196))) (q (q (w 0x126444689cd8502 0x285648e811b1356 0x2232538c36304b1 0x247424c89fb0672) (w 0x46c4d585311196 0x72c58d888c8673 0x26f450a8339136a 0x13b47c849fb923a)) (q (w 0x387c11a44ed95f2 0x29ec18f831d0e02 0xa04351842f13c6 0x29e401c84ed1ca6) (w 0x1de43c08a6313c2 0xce44da81cb13f6 0x26f450a852f0a56 0x1264217896f1386)))) (q (q (q (w 0xb4448e811b1356 0x8d649b86910d46 0x223218ec31f0421 0x1a8c5f382a301e6) (w 0xce6140891d03ca 0x330c102801f0ab1 0x1e044f3875f14f2 0x29ec14a87790efe)) (q (w 0xa0479281e50d22 0x9ac03644ed885e 0x13b2036c2050406 0x24741688339060a) (w 0x26ac24c8937046a 0x30c444642d18236 0xb4611a891d05a2 0x72c4468305139d))) (q (q (w 0x25bc4e1823505a2 0xe3211ac937123a 0x4cc12942d18652 0x1a445ad41338d6e) (w 0x8d611a894e84a7 0x1b9a19cc6231421 0x313a1c6c6b70a9e 0x37c2276c0cb01da)) (q (w 0x15663e88b5908e2 0x2742a783c31d19 0x24de7bf80950306 0xa2c24a86df0d05) (w 0x26aa4b7c00d00a2 0xbac49b49fb8236 0x10c42198e12926f 0x26f250ac45308aa)))))))) (q (q (q (q (q (q (q (w 0x2a7e0ee81e51cf6 0x2ade5108f3b1df5 0x24a255fcb5f1569 0x345455f4929854a) (w 0x48a55fc5d50cda 0x2eba568c11d1bae 0x14bc2958399183a 0x2b662508ad59c42)) (q (w 0xf3e11d83cf0c2d 0x284568879f0a71 0x16ba050cee118da 0x324a30bc61d03c2) (w 0x2dbc150479f8682 0xa8635189e713c2 0x1492570c41b0b09 0x1dc43f145258cf2))) (q (q (w 0x19a455e477197fa 0x1567ab8054957b 0x137626e82b90d05 0x2b9e1fb83411555) (w 0x361a177c2ef0fc1 0x182c32b4aeb89ee 0x6e00d8f2095f3 0x13cc2b283b10d89)) (q (w 0x3b4648801a8763 0x6e298818f0dba 0xdfa57dc5f101bd 0xe942154b0380c2) (w 0x13e1f6804e8857 0x77c3c787631489 0x29162f4802287db 0xb6c1758c55117d)))) (q (q (q (w 0x22fa58cc2fd1623 0x2c9616d82eb1c4e 0x266a594c41f13bd 0x2c4a280c5010a22) (w 0x136450d4b138766 0xafc47382cd00de 0x14f42a3899a965b 0x24a649489829663)) (q (w 0x1b9a3e0c4ad0f81 0x306c6284b378d6e 0x63c2988970967b 0x27544f083029683) (w 0x2d3e2788990969b 0x2d66166840b1d7d 0x67c0a88d430599 0xb9e17382cc82a3))) (q (q (w 0x247420085eb0c8d 0x2b025b0c91b1226 0x1a241648adb0cd2 0x13bc2b687e3147e) (w 0x267c11a899096df 0x9347a089b296fb 0x3cc14081e50546 0x263c24e86ae96ff)) (q (w 0x2dfc4dd8aa1007a 0x1abe236888b0502 0x140c71885271871 0x1a8c35745278a26) (w 0x29a4293894d0d5f 0x25fc48d84bf00de 0xd6433b82588a4f 0x12fc09c8dcd16ff))))) (q (q (q (q (w 0x149c1aa899c971f 0x1534215435592fe 0x380418e89028a4f 0x36ac51a431d8502) (w 0xa8c46480e10aaa 0x1a840f2824d1956 0x246c4a68b9f8502 0x4e45bf86a69743)) (q (w 0x26cc5d089bb16ff 0x2b944d94ba195ca 0x246c0f282a3049a 0x2eb607986a30502) (w 0x32c21784ef14d5 0x263c4d98685138e 0x2a8457286a7007a 0x25341408bad1376))) (q (q (w 0x2e844ce84a11236 0x38ac1514a6b9116 0x273470b89dd10aa 0x253414086a301e6) (w 0x1f243c7870d1236 0x8d421784ef08aa 0x263c34880cb0216 0x125c25b84bd133a)) (q (w 0x26a444589bf14d6 0x2e86277845494d7 0x1bc4bf835514d5 0x24fc0c784ec86ab) (w 0x32c0dc4a6b916a 0x38044e785c08373 0x23dc46788d70502 0x3c222e0c0cb00e2)))) (q (q (q (w 0xa8c23d8e691886 0x3cc3518e17058e 0x1e3c21782811436 0x27843e4870d0e5a) (w 0x1a4406583850f7e 0x2ac42988a6a91ef 0x3c6416682fd188e 0x89c44b8c830c56)) (q (w 0x108c32a86530bd2 0x241469088531952 0x1cb438685c111ee 0x1a4421783850f92) (w 0x3a7432a45c18196 0x29ae13e842305fa 0x19ec4e981770dc9 0xc442d185a50bfe))) (q (q (w 0x21740cc8065181e 0x1a5448788e714d6 0x2c6c15f81c31bd2 0x29ae27780cb1436) (w 0x17a436682bf1631 0x19a413e84230caa 0x348422a885d0cc6 0x279c3958a79107e)) (q (w 0x29ac3bc87810e1a 0x170448789410502 0x1706065869109de 0x8545b1817710d9) (w 0x42c47381778c06 0x1e122e0c5c116fa 0x27a445c478583ca 0x9f40f2885b0546)))))) (q (q (q (q (q (w 0x3cc19c82fd1312 0x1e442d4a6b8d46 0x49458780b702aa 0x1d0c395811d113e) (w 0x1e340c785311ac2 0x274c1758e17117a 0x24344718a6b05b6 0x49635180f30502)) (q (w 0x216c16684231d91 0x1cac0cb8b0f113e 0xa8c3c3878d14c6 0xbc419c898903ca) (w 0x5dc5be812505ee 0x24fc14080f30d46 0x17044718983121a 0x82442a89c0824b))) (q (q (w 0x1cb43b1870d161e 0xd5455081248413 0x1e0c362412580de 0x6640328c9e8b83) (w 0x2706065831c8e87 0x24fc65480cb0e85 0x9840e585c9112a 0x29ae5bb87928e87)) (q (w 0x230c14081e50d42 0x9f43a1894510c2 0x323c4e08e8a8e87 0x1d0c32a84151272) (w 0x1b942a685550c32 0x19d45728af30dce 0x12dc3538679187a 0xa041268e228e87)))) (q (q (q (w 0x303c18f81789633 0x214c065819900ca 0x72c2e48b19127e 0x6644f64b7780e2) (w 0x25144c388610d42 0x2c644a48b76975b 0x138410f84e3175a 0x4c00a80af196e)) (q (w 0x122c24780e1020a 0x19543708423082a 0xb6c17982eb0ca2 0x19d45728af30e86) (w 0x12dc3538679187a 0x2cec3388ba0815f 0x253c3868a790196 0x8c3fe87fb127e))) (q (q (w 0x230a10fc1cb1c06 0xa8c65580e1171a 0x27c02481f6882b 0x235404d86530b1e) (w 0xafc430827d0846 0x298c39589dd1a42 0x32c20a87870f1a 0x261c14081e50d42)) (q (w 0x17a41e7821f128a 0x2b9457988af015e 0x12dc35386850cf2 0xafc63281f6815f) (w 0x3b1c366809b114e 0x163c2f483cf06b6 0x9f421186530caa 0x34845d088630cd2))))) (q (q (q (q (w 0x1c343958a79107e 0xa042778e010f02 0x251c4d689bd0196 0x2bcc45780af1312) (w 0x19dc023868515ca 0x3472057c4b70d4e 0x298c4f389dd058e 0x10cc18f87250e46)) (q (w 0x2fc472482df05ba 0x63c0758c2f16b6 0x108e27780cb0502 0x279c38684391a39) (w 0x2c9c595883f0866 0x122e06582810d8a 0x123e2118a371161 0x24344898915123a))) (q (q (w 0x11c0578917120a 0x2b9433a86770d0a 0x12dc4578af30d4e 0xd540378071024a) (w 0xc74474897a815f 0x25e4485893d0196 0x19dc34b869512e6 0x22e17b808a824b)) (q (w 0x13864b98af312e9 0x352a2c7c64d045d 0x274c3728ccb0d6e 0x19443298b930bfe) (w 0x1382326c8df197a 0x1e0439580c518f2 0x30c0ca84f7032e 0x237c15f82cd113a)))) (q (q (q (w 0x1b02370c68b0502 0x22ea430c1970ef6 0x218444e8bb914d6 0x216455987d30d02) (w 0x9f413c8ce30b1e 0x242c14088df05fa 0x141c6a5458f8c56 0x2dc03c841d02be)) (q (w 0x4744b98ab3113a 0x1cac4f68cd3032e 0x63c075865514c6 0x22ec2ff87870f1a) (w 0xbcc17589d31c46 0x18a4370858f05b6 0x1a840f2864d0c56 0x237c4bc81b712f6))) (q (q (w 0x242c092893d0502 0xb343c88b18824b 0x237c311862b12f6 0x1f429481728b1f) (w 0x63c0758095192a 0x2c6445d807912f6 0x237c16d82eb13a6 0x8444bd407d84fa)) (q (w 0x19ec15f88e90fee 0x17c03e86e505fa 0x9f42c7828100ae 0x237c77e82fc80fb) (w 0x63c61b40958b22 0x1f404a82eb1176 0x3364659407d84fa 0x1e4c45c88bb12ea))))))) (q (q (q (q (q (q (w 0x389445d409591be 0x341c17e88d505b6 0x26e415f80bb018e 0x1e243fb8e0110aa) (w 0x1f439f874114c6 0x254404a885904fa 0x72c345828112fa 0xf8c3a68e0880fb)) (q (w 0x32543288af3188e 0x188c69d8dbf1906 0xafc05b802512f6 0x380442a89b912e6) (w 0x298c5408b1b0fee 0x156c03e87250e46 0x1a2c35d828111be 0x3e8a012c1cb0b22))) (q (q (w 0x3364175817f192a 0x3ac39d89751176 0x5c43c080e101e6 0x30c16484f7032e) (w 0x242c0928025113a 0x2bc1aa893d0502 0xf946a5402580de 0x141428b86510caa)) (q (w 0x6d4502817b0bf6 0x242c46f835112e6 0x1e040ca80c480fb 0xafc16b89dd113a) (w 0x164450281b309c6 0x2bcc4b986911216 0x260204ac07d12ea 0x2bc46f802502ee)))) (q (q (q (w 0x32ac45e402586aa 0x28dc35081e5049a 0x19d448689891306 0xa0435385931542) (w 0x26240238982815f 0x31635386770d2e 0x4964868af3121d 0x129c2508497015d)) (q (w 0x5ce5728986815f 0x2bcc4a0417b9542 0x5ec057893f02ff 0x125c25384a109c2) (w 0x961aa806f004a 0x1134151896d1165 0xc7435081e517ce 0x19dc33c8047110a))) (q (q (w 0x21f424c887f0d4e 0x21d414088711542 0x2b94441417b892e 0x5ee24b817b07cb) (w 0x1f5c17b82bd19c5 0x3534444832902a6 0xaf643782eb071a 0x163e07d8531155d)) (q (w 0x22140f282bd10d6 0x2df45378869036e 0x12dc43f8611085e 0x5ec438844915ca) (w 0x1bc44188750502 0xaf61aa802510f6 0x220c15e8a1d15c9 0x2a8443e42bd804a))))) (q (q (q (q (w 0x2252340c87b0c9b 0x1fdc30c82bf1cc2 0x34416d82110dca 0x22142e4831d124e) (w 0xa0435386750b26 0x1b86340887110ea 0x83435e83ed0f6d 0xa8c10880fb0fee)) (q (w 0x2f9c49385f501a2 0x16242e48023063a 0x10bc0e5868f03ca 0x56a2fac6a30502) (w 0x194426784db079e 0x34ec64a808b13a2 0x17d444286230742 0x21bc1408a6f10d2))) (q (q (w 0x16440bd8871110e 0x18445be8875085e 0x112437084b710fe 0x9443d82bd0d02) (w 0x220a012c35500de 0x21fc442811b0bea 0x150c4ef8a2b1e82 0x21c443a8aa110fa)) (q (w 0x21ec50f841f1aea 0x22e4378881110e 0x2a241b480490c9d 0x35d42c98049883e) (w 0x107c2c28f410716 0x26820bdcd750a86 0x32c57289a3063a 0x5ec4c289110b26)))) (q (q (q (w 0x15c13d885e82f7 0x16a408f88c1031a 0x29944518cb3196e 0x27344d58a6f0a52) (w 0x5dc06580f3085e 0x26944c289111326 0x125c25f84b711d6 0x25d20bbc28102f6)) (q (w 0x242a0bdc4b5124a 0x2b944bd8979063a 0x25dc065817b0b26 0x22e045817712e6) (w 0x1bc1aa80251ebe 0xd54012808b1542 0x2a8449e408b80de 0x150c024838a82ef))) (q (q (w 0x35d45948f410b0a 0x250c46b8963083e 0xd540458177127a 0x28c0f34025804a) (w 0x1d7c0bc89b9040a 0x1ca41338a63147e 0x348464f8b1d0e4a 0x32c25384ef181e)) (q (w 0x2acc57989730d16 0x6944ba897710b2 0xa8c45d80f30352 0x794350824d1956) (w 0x25f44a881870b92 0x1264bc81cb0502 0xce4641857b12ed 0x242c024897b0b26)))))) (q (q (q (q (q (w 0x65c075853e8093 0x227445d8ab30186 0x61c0d781a90362 0x2a4c08e408b8502) (w 0x30c0cb87810e56 0x1382051c0eb0502 0x32aa0bcce491172 0x6dc4bd81e50d42)) (q (w 0x21640bc872313ce 0x3ac051889d0356 0x28e34a8281030e 0x21645598a9310c1) (w 0x22ec0d081a5113a 0x1a5404589770146 0xbd449e82810092 0x126012890b05f6))) (q (q (w 0x28e392874512f1 0x260403e8c3512e9 0x28c72441798092 0x125c4b980950196) (w 0x2cc5158af312ee 0x1f44ba82811216 0x5e445d80eb0d26 0x1244c08025030e)) (q (w 0x138c33882528093 0x1c94531882f1c02 0x24f203ec0cb1c92 0x7ec4cb40498092) (w 0x189c4738995063a 0x1124065810b1f02 0x262204ac693115e 0xf407986a30f0a)))) (q (q (q (w 0x24344c189870502 0x25455080a39f02 0xbe45624095915e 0x243200bc095002e) (w 0x2444487890511ee 0x34840d28852812b 0x1f24129872d16ca 0x23dc2778385085e)) (q (w 0x5e634581870196 0x1cac06188b907ad 0xa8c298878d1246 0x26241c681e5117a) (w 0x1a8c04381b71272 0x5e449f828101e6 0xbec0a982f5030e 0x1a5435384971542))) (q (q (w 0x250c53285a8810f 0x61c0438985134a 0x22fa043cf411542 0x10cc68381a11956) (w 0xb0c0e488a10cc6 0x2c6c0cb885508aa 0x298c51f89e71436 0x266434587250e46)) (q (w 0x22fa0a9c0cb0502 0x3484075885d034a 0x32c2778153023a 0x21c4a089831326) (w 0x125c25b8b7d012a 0x61c5508f410d4e 0x12400b80710d2a 0xbd45ef4087804a))))) (q (q (q (q (w 0xc744cb88e90c46 0x25044ca89830196 0x16a47348a6482a7 0x1a8c140868b085e) (w 0x2ca419c898482f7 0x1c8a0f3c8e31312 0x216a0bdc5a902f6 0x6bc0d589851172)) (q (w 0x1c8c3bc8197113e 0x7940f342678502 0x279c70b82a305b6 0x3cc351817b04ce) (w 0x2df40a981870502 0x940438049002e 0x6bc27d889682f7 0x5e46dc894304a6))) (q (q (w 0x24fc065842f093a 0x61c5be815302f6 0x21c0128049002e 0x17a47328cda82a7) (w 0x72c0d78d6b112e 0x79e2f4874282f7 0x5ec4a184a7043e 0x251449f894f128e)) (q (w 0xbd417d86a70d0a 0x79c011417b896e 0x3ac54141e7815e 0x28dc20a88c313ce) (w 0x1a840f38987094e 0x1a9c33c867503ca 0xa0425b82f505f6 0x218c0d288c483cf)))) (q (q (q (w 0x1cac7248d2101d6 0x32c2538e010f02 0x61c0f380c5135a 0x1a9c33b804708da) (w 0x33720f3c281096e 0x218c3c080eb00ca 0x6a40d88e01118a 0x3144d689a30196)) (q (w 0x2302062c281030e 0x17a46558d6b146e 0x1a9c33a8023049a 0x1a840f28281096e) (w 0x65c51d8caa843f 0x6bc0d488a51186 0x794350821f1342 0xbec23681e7018a))) (q (q (w 0x12dc3538677008e 0x27044de40c58502 0x3140f3c991136a 0x1a9c33b804702f6) (w 0x12400b8153096e 0x123a062c087004a 0x24744868917015e 0x12dc35386750d1e)) (q (w 0x2bc5d58910815f 0x12dc353867505ea 0x29bc0d78892815f 0x243c217849d012a) (w 0x54e4828281121a 0x1a9c48a8677008d 0x24740a984b7015e 0x1c406289051226))))))))) (q (q (q (q (q (q (q (q (w 0x21c0128049002e 0x1c9433884ca802f 0x11e0658e491dd6 0x5e0248aa1002d) (w 0x14c444281e5155d 0x2204435833901f6 0x29bc43481af0342 0x2212024c42f0502)) (q (w 0x164c6b58883148a 0x12424b8f5315ca 0x126550887d10e2 0x15342f48f1513a1) (w 0x220c44286e70046 0x33e457285930cea 0x12411a4087896e 0x21f4043887f0c22))) (q (q (w 0xbd443a88711542 0x9400b887b05f6 0x6bc357401780de 0xf44dd40499236) (w 0x65c15189c703ca 0x1c943918a6313ce 0x3cc03782811616 0x263a043c6a31116)) (q (w 0x14c427680af9542 0x12840438e931192 0x61c35180491352 0x222c037894d1236) (w 0x9600b802512fe 0x12614086a10f09 0x26ea043c4b716fd 0x315c4d98087173e)))) (q (q (q (w 0x246c012899d096e 0x25fc445806f129a 0x4046374025802e 0x366c67d8b54818b) (w 0x10ec52780c50bc6 0x111452c40c5895e 0x118a0bdc6b70a9a 0x87e27186c319ae)) (q (w 0x1ba133c2851c71 0x133c2c2427b9c0e 0x14ec6cc42858b06 0xbee3e58a56857b) (w 0x9cc67182cd17ad 0x13dc44f42738342 0x2ec227435589de 0x2f9411b893286d3))) (q (q (w 0xd8a1c5c45f1a9e 0x1c2c12c83eb0702 0x83c11b800d1cce 0x163401881d901ba) (w 0xe0464e80dc8743 0xe845f28d9d0066 0x11b41c5858d0d2a 0x303c0c38b448067)) (q (w 0x8dc3858311066e 0x24140ec814d00d6 0x13bc06d80dd0152 0x24f46ce89430062) (w 0xcc4a084b7096a 0x125c43a838b127e 0xc62c68695016e 0x2f942d083310c29))))) (q (q (q (q (w 0xce0ec858d0d2a 0x2982054caf91d15 0x2e44a040db86c2 0x3bea1c5cae50962) (w 0x2c8479d8e8b0a12 0x3d5c60b8db3159a 0xe2c2ad88d70d2a 0xf5e1ea8a048717)) (q (w 0x250c25d84b51f01 0x26321c5cae50716 0xd8c1cd84158c2a 0x16f42dd820f03e6) (w 0xa0a0f9c58d1cce 0x1f2451f86650072 0xc440e1845714f6 0x10bc34a870b0b42))) (q (q (w 0x57c31782cc841f 0x89c44b81af0507 0x3aac10785e90b16 0x235c2c685ab00de) (w 0x10bc34484971292 0x21d4035893f1282 0x258c482894d0bae 0x12fc25a81b703e6)) (q (w 0xc434a89430976 0xd8e1c5894f15ca 0xac5f1809f10a5 0xcdc3d583110462) (w 0xf2c3e28ab90c2a 0x3aac1078a090b16 0x1a244a4869500de 0x21d4035894f127e)))) (q (q (q (w 0x15dc271894d0bae 0x16342d583630af2 0x258c4828941092e 0x12ec25f84b5036e) (w 0xae1c58ae51286 0x26c2029c0530305 0x1adc054409f818e 0x3e2a107c8d70fa6)) (q (w 0xcc10980a90516 0x83c538800d000a 0xe2c5728695097a 0x95c3178f57036e) (w 0x55a054c58d0056 0x3a2c098858b0796 0xbf41c68c19045e 0x4f442988b51562))) (q (q (w 0x28fc39687e31a42 0xe1444b82bf0f92 0x3aac0bc86450372 0x21d4054893f09de) (w 0x235c2c686951282 0x1bc3458905092e 0x6dc4a686ed1eae 0x253c57280310056)) (q (w 0x2dec0ae40a98716 0x263437383cb0906 0x4c610982e50d72 0xc441e286a508b5) (w 0x4c410e860b0e16 0x18bc24b86950792 0x114a0abc58d04ae 0xc447b881799592)))))) (q (q (q (q (q (w 0x225c15f81571572 0x13bc75586450372 0x21d449e893f0802 0xc405484b70962) (w 0x125c46b858d0d2a 0x1bc345890515ca 0xac0db894d0dda 0x2b8a015c38b129e)) (q (w 0x186420085d71aa2 0xf5a018c58d04ae 0xf2c6a740a98d2a 0x83e2558a9882af) (w 0x128434580cb0709 0x1eac40d8030843b 0x224c24e822686c7 0x2c77b4385921a))) (q (q (w 0xf5e2688d7e8717 0x41e2f585d1020d 0x31c4a587a715c5 0x11162e880610636) (w 0x2dc0618a5f112d 0x361421e8dd288b7 0x143c21f85850382 0x10c58b89430976)) (q (w 0x309c44b8753006e 0x2e4466d89b910a6 0x1d8c3868ae916ea 0x72c2cb87fd0ff6) (w 0x1a5c2e9894900de 0x241403586870bd6 0x2b847454037928a 0xc440d88a551a12)))) (q (q (q (w 0x2e44271883110a6 0x1dfc3ad86cd0ff2 0x30c0cb8d490f06 0x1a1c2f585d30592) (w 0x27f222fc4bb0396 0x2d945708853031a 0x14f445a89411d16 0x14a468481a30a86)) (q (w 0x225c0d7850f138a 0x251403784bb08be 0x352405b821e8347 0x87e0e589d513f2) (w 0x2dd43a98043162d 0x1ac2e9875b0f4e 0x183c186445f8396 0x11a415c80b500f6))) (q (q (w 0x35c0ac815f04ae 0x20c427180b70622 0x117c4ea89f91a92 0x214c61382bf0586) (w 0x2a3c4a9884d112e 0x72c0d189430dda 0x199c336858700de 0x16ac01b866f0cc2)) (q (w 0x24142e989490bf2 0x25144a685eb0d2e 0x3dca01bc1770056 0x352441787ed0c7e) (w 0x48c64f87250e5a 0x250c44b84ab032a 0xeec0e5845b0b8e 0x1ac4a0843b00de))))) (q (q (q (q (w 0x174c550893d036a 0xac4a2894d120a 0x250205ac037129e 0x2d425884bd036a) (w 0x21d40158037129e 0x24f4152891e806f 0x24fc0158945120a 0x25040438875006e)) (q (w 0x3aac79e821c816b 0x21d40858235123e 0x42c11a85eb0ba6 0x138c4b4885281af) (w 0x1d6c22a81af1722 0x24f44b18f3d112e 0xa9406582271a92 0x17ac34685d30396))) (q (q (w 0x247c4a1890510ea 0x10bc43a80d7093a 0x24fc05a810b046a 0x25340158945006e) (w 0xa940374037920a 0x1bb42778106816b 0x14c451a88b481af 0x257c36641598a52)) (q (w 0x227c08588a082ef 0x260c15289748347 0xc3631389950c22 0x116e24f879f1841) (w 0x43c11088e10f69 0x229222fc49f0176 0x1d9a231c89d054a 0x1dc2247c5c10cd2)))) (q (q (q (w 0x2ce470044cb89de 0x232c0c78c5089a3 0x63c45d44e19302 0x2d0203ec2a500fa) (w 0x19b43ee44ed81da 0x13ec0bb453f97fe 0x5de34782c919b6 0x25da26ac4d502a9)) (q (w 0x15de4d5869319f2 0x26544ba82a510fd 0x22ec152886a8af3 0x116456f457b9186) (w 0x29dc14787f90f02 0x13ec0e582c9019e 0x21d4152801688b3 0x2f7a2d4c06f0c6e))) (q (q (w 0x24122ddc8e90c46 0xa9445d45a98b52 0x171e46185bd9162 0x17261428f170b09) (w 0x24fa2f1c36b0049 0x250c01b896b0b52 0x21d22d4c02b128a 0x2afa05ac945016a)) (q (w 0x1eac3fc837f00ba 0x24fa2fac3170baa 0x284a05ac02b016a 0x2764076833f1cf2) (w 0x21d40358ab1031e 0x251401b86230672 0x5fc2d4849f0056 0x127c573402b816a))))))) (q (q (q (q (q (q (w 0x2414015806e816b 0xae01b8637004a 0xc5c2ea81cb0a7d 0x142428e8938806f) (w 0x260405c897482ff 0x16a65aa8d828a7f 0xf6423882891b9d 0x207472880c911ea)) (q (w 0x1f243df872d13c2 0x1c42d587d108ae 0x8d4344842f0d46 0x326079849d0216) (w 0x71427c84eb0a6d 0x226c54880e30e46 0x8d4344842f00e2 0x32c079849d0216))) (q (q (w 0x10bc24c8ba08513 0xf6608582350d12 0x3e5a22bc7f502a9 0x21543b6463f866e) (w 0x1fcc38683ed1046 0xa0434488510ffa 0x302327c1cb0baa 0xfb410440c18a56)) (q (w 0x34a104c68b0502 0x39f41bf8bd507fa 0x8243d787d50ffa 0x5c454880bb018e) (w 0x1a8c03885d50396 0x1a2c079806b0502 0x38046e18ebc87fb 0x27bc59746658396)))) (q (q (q (w 0x1a062f5868713aa 0x32ea346c4a31909 0x1a9634785eb0592 0x1a5c21d84b108c1) (w 0xc5413180d288c3 0x5c403883fd17aa 0x31c05d80b70502 0x1ff43ea868f0f32)) (q (w 0x1ac0e585d50412 0x65a069c0f30d46 0x1fa455d42098e1a 0x1eac53a8c2087fb) (w 0x1ca418a89e713c2 0x35cc0908cb90e46 0x3cc351807111c2 0x186454386ea8d5f))) (q (q (w 0x159432182db0a52 0x1e1c3f188171c2e 0x116a370c4a10056 0x4ac0528221077e) (w 0x14bc70883990e6a 0x2960ca818f0942 0x19a40528b8708f5 0x2c7c32e828d062a)) (q (w 0x27e434087cb042e 0x174422286e113de 0x1c420086ed0bd6 0xa0425080f30d46) (w 0x186479640a58056 0x12840158257103a 0x205c5a688148257 0x116e7d58d5a877f))))) (q (q (q (q (w 0x27bc56387cb07e1 0x91422d87cd13aa 0x11141df864b0c86 0xefe25085eb0ba2) (w 0x1d5408e89e90e71 0x1a8c038876b08be 0x128407988e10502 0x3c6c14943f180b6)) (q (w 0x1e343c08e170546 0x1a2c14080f30d46 0x1cd62d48cc88dc3 0x11e20abc3c502ad) (w 0x1eb207ec0fd0692 0x61239fc4e70d56 0x2e1417d474189ba 0x140c289838a85f7))) (q (q (w 0x181415a8b208717 0x39c215ac6930a9a 0x2dd456b805d1c9e 0x1c3442a89b91a0e) (w 0x2fc06887fd0ec6 0x1c42f586650b3a 0x72c18b82810d12 0x363c2e447438baa)) (q (w 0x2f3c3a1888b179a 0xc5c22c8869035e 0x2b94037887b1106 0x221c4388881171e) (w 0x220222cc6890056 0x379222cc459096a 0xfb41b788551372 0x19943fe878f0e1a)))) (q (q (q (w 0x17ac34480711062 0x1d1635181cb0502 0x104c444850314d1 0x29bc43481af0b92) (w 0xd5c140842f0c6e 0x19dc015813904b2 0x15c453447539b9a 0x21a437381af0b92)) (q (w 0x1e1c3fc86a51bfe 0x38046a487830efe 0xd5c3a9844d0896 0x4e433a867704b2) (w 0x1d14140887b1b9a 0x1bc2e981cb0e86 0x17ac438888710fe 0x220422c802b0c6e))) (q (q (w 0x112c2c9888a8897 0x193c2c388e88897 0x255c13180bf0dfe 0x1c40378281006e) (w 0x21c444384970d12 0x21fc217802b0d46 0x222c3a1806e889b 0x287c4438871089a)) (q (w 0x112e22c802b0896 0x21a40d7838b0505 0x3bdc537839b0792 0x34002828101ba) (w 0x16340f98cc500de 0x21fc441842f0d2a 0x1aec0158497097e 0xf94141c5f90892)))))) (q (q (q (q (q (w 0x112c44084590c6e 0xa0c1b580548717 0xe2c012888315ca 0xa0e22c88810896) (w 0xa0c1c5cb711101 0xe6e76b86108507 0x27ec440838b0892 0x272432e42838506)) (q (w 0x3692225c9ef106a 0xf842e1444d8c5a 0x341c03644598c5a 0x1d6c01c831f017e) (w 0x1d143b382c70586 0x17ac0e5884d18ba 0x1a8c37680710ba6 0xe621784ef0932))) (q (q (w 0x1b603882c719e9 0x17d441d431f8522 0x35c67687bd07ba 0x13bc2f58317104e) (w 0x15c620085d70dda 0x3b6a06bc42f01ad 0xe7c15945c98d46 0x84c14585f58c1e)) (q (w 0x1aec7ab80330c1f 0x3314002800d0d2e 0x163423682831ab2 0x222a327c63706d6) (w 0x2e4446864f00aa 0x1e1a327c46d06d6 0x37fc2c385e91082 0xce447486230ca2)))) (q (q (q (w 0x175443782831a76 0xdac0da888d0d0e 0x193c441806f0396 0x19ca3a1c87110fa) (w 0x206c2cb86430b0e 0x19ce3c3878b13aa 0x1be43b5852f0251 0x1db410b84f318d6)) (q (w 0x27e46a489e10ed2 0x20541f689d513de 0x18643218821102e 0x19cc1b78dff1422) (w 0x17ac42682c3058e 0x1d0c44584010dda 0x127c351888700e2 0x223434385d50506))) (q (q (w 0xac140836b036a 0x193c441806f0396 0x220a10bc87110fa 0x164c572888b01ae) (w 0x112408584c1111a 0x156c236849f042e 0x15c206bc36b0506 0xf2c4444217894a)) (q (w 0x3ce42a6823d02b6 0x29c06a81db00f2 0x16a44e982e505d6 0x21bc6cf82fd0e6a) (w 0x21fc21d869706d6 0x9845f981ab01ae 0x87c43488170c96 0x1bc42682bf0592))))) (q (q (q (q (w 0x17ac10b887d1bce 0x100406b88870dda 0x21c444585d70506 0x154c17f40a78b22) (w 0x367c52e40d586be 0x10ec5668db31e76 0x35c43f886f1bc2 0x36ca0edc88d0d26)) (q (w 0x29c446869310de 0x17453f8352842f 0x1e9c6fb8ae307a6 0x72c01b88fb1d6e) (w 0xc5c43885d700e2 0x83c10b887309c6 0x29c44681db10fa 0x35c1b582830b56))) (q (q (w 0x28c42d0405d9116 0xa5457181c30402 0x1f1438687ab1036 0x175c20084530f92) (w 0x3bec65640a78d22 0xc446a786070da2 0x3d5c6fb8eb7014e 0x125c6f3806f0502)) (q (w 0x156c0158ae515e6 0x35c43f886f10e2 0x18642c686951116 0xa0c02e88831ab2) (w 0x2bcc29141db89c6 0xf92100c2830ab6 0x9dc044421780ba 0x6840c18c1305fa)))) (q (q (q (w 0x1b2a17fc2cd05d6 0xbf4373822f0796 0x2fcc0c88d4686a7 0x274a1e9c88b108e) (w 0x6ac1a982f316f2 0xbfc43581f707a6 0x21c42ad848906c2 0x125c27186190b1a)) (q (w 0xbce437862f059a 0x125477b83c5090d 0xbcc12c8961000a 0x109c445888d0dda) (w 0xbce2ad858d0c5a 0x222410983cb1319 0x15345d1825912de 0x18b417984850906))) (q (q (w 0xdac10082170962 0x175c20080d710fe 0x163434a88711116 0xa0c02e88831ab2) (w 0x36c18441db83b6 0x10ec2308b4b087e 0x8062c686951bc2 0x7dc1e981ab012d)) (q (w 0x122424282ff10d6 0x21bc438825900e6 0x57a039c62f0c32 0x3406e81311946) (w 0x3bdc1cf83c900e6 0x18b42138ae5041e 0x18bc166855b0b1a 0x223427786ed1ab2)))))))) (q (q (q (q (q (w 0x100443885d71b66 0x21f434a836b1116 0x17444181db0402 0xa0c43780d710fe) (w 0x57c014809680e7 0x7dc1e981ab00ee 0x122424282ff10d6 0x13bc039800504b2)) (q (w 0x223421382cd0dda 0x36cc316862f15ca 0x156c100887d041e 0x35c43f836b10de) (w 0x21c444585d70802 0x356430c858d0d2a 0x76c141805d1106 0x379c3768af68053))) (q (q (w 0x36cc572888d092e 0xa0434a886f0506 0xa4434802b00de 0x222c02e888303b6) (w 0x1760db802981ae 0xbd44e98e090ca1 0x3adc2dd86231a76 0x1744418037016e)) (q (w 0x21f4037886f10e2 0x21fc0148af3041e 0x176141836b01ae 0x32545c9854d0a3d) (w 0x2bcc2ad86231a76 0x35c43f828310de 0x194a039c05d0052 0x1894423827d0822)))) (q (q (q (w 0x3adc3d38df7172e 0x72c01b831711f6 0x1a4c1ea88830baa 0x83c02e84e300e6) (w 0xa40378af310fa 0xa0c1b580d710fe 0x12dc43f402990e2 0x21ec34980b90d4e)) (q (w 0xeac70840378052 0xe343168b091112 0x278c43587a305d6 0x1f8c1b785c91c9e) (w 0x1c42d587870f9a 0x1a8c14084ef0dda 0x3564217855b1ea6 0x21c43f80391106))) (q (q (w 0x94438888700de 0x2a8443e8037111a 0xa0c015802910f6 0x57435484dc80bb) (w 0x17a42c583cb0d8a 0xafc1888d4f1572 0x28fc4f7844b08a2 0x1a4431b80b700ba)) (q (w 0x1914434842f09de 0x1a54376855b1ea6 0x21fc01c88830b1a 0x21c4443806f010e) (w 0x21f401b888d004a 0xa0c014887b1542 0x8e430a405d8056 0x2f942d081a10652))))) (q (q (w 0xa542e481c310d6 0x1e3c38689e11bfe 0x1741ec87c90f7e 0x220c43486950b1a) (w 0x21fc7a980390c8a 0x1bc3488281010e 0x156c0158aa110fa 0x18dc43d8871110e)) (w 0x9401b888d0dda 0x14c2830052 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,16174153800),(13,3813808564807951136572150871303575201181327385),(17,3984960646211910934569),(18,917576),(20,1892376),(21,1892406),(22,1351821),(23,116561655931021),(24,500950147141252233440200679053092362461192),(25,76171182113334440890826884),(30,1139537705156648985),(31,11363433064927097757716),(32,886458763716739102561779728391),(35,2535588431865160322075044725596182),(36,31133566345106709893292054),(39,126457260597391),(41,67102725648525156399825031),(42,1085494519158980808),(54,2535563662182935433296210846433284),(55,52),(56,67),(62,2821316519762023115619114958532505467873337366),(68,131401304367238),(69,4564037385501216247294756156416025),(71,1769683),(74,554661822953182231403994349593),(79,2150158270771006118239077379776518),(80,3122224121644501774910455706255907342176690194),(81,76472970769809780983111705),(82,2575906230391243068052238710991047926122553369),(83,1495887026674052068606181144833915816242169868755038183444),(84,9335137995816192082120),(85,604183051560720600715033223315),(87,131954885132372),(88,4685803661178187157829537433280644),(89,16376406231),(90,2596405950115504678759645254516744),(94,14942245541958624911366),(96,103367511445551387431854102),(98,72543740499637508886487197),(100,2576043703304282901756106000114242676815241236),(102,16979599447),(105,12254251342947704624489440250915208775145890999600054714834969),(106,1040449725718454431),(109,8523413694331284504711),(111,911162558709718143862825132073),(113,2352987321288095131052189881147412),(123,14647106643980540108804),(126,103366625961301252696891399),(131,2596457948433116220129686395174985),(133,16979255381),(141,16913277052),(146,5772050472),(148,12617996333166656675859),(149,314458460322256300474694469286948158177305),(153,594280740282951134638903648413),(155,421967749017621098016838501415330152333316),(156,127008090169479),(157,106393699950458326357770272),(158,106390194929469984247898137),(162,17614238568165740544017971682778382365),(166,12684927108),(167,26599430438758599270539271),(168,470474342650882534234549002381),(169,64685353494018176737148953),(171,127008962748621),(172,1125953239532625974),(183,1139528917520589001),(184,2048763556934763688188181169250326),(185,118761483698260),(186,1013431976714764445),(187,63140865368410444705311086503610523673),(188,12138371980050819481620),(189,544759813907196506535418372228),(191,9335047913376740253780),(203,11363757328498918924313),(205,713087618361816311629506379800),(209,1139528367697264668),(211,123708548309137),(217,9335137994715539505340),(218,1139536064346128471),(219,16175128805),(220,316950432567985021336018133017),(221,139103724937379),(222,26297272838395678129823769),(223,8302007728900068868255),(224,80273342496881),(230,106692426510489276461580348),(231,940927521867928830322038710317),(232,8302021240249243664543),(233,6247705145133938837241673724141572),(234,2089306092920309132497576909807638),(236,11544076420),(243,5111736741454885917758870650167321),(245,2393579375478051402244477753171975),(246,562195321675817293192200774836860364439592),(247,10847144907794660253702),(248,2150158273491089243907087965470759),(249,623995533130337290029677330632),(250,11678310534),(253,1139544862318452898),(260,15975443346926306828313),(262,3910993503941141299230),(264,93393320049403090404974596),(266,139104395698338),(268,990909030104375492),(269,1076480171736342663),(270,102763306790158905553362969),(271,567626881500481745796256933744929296261161),(272,14647043593583743614985),(274,89464532510089730620424200),(275,37782916756040584928862237),(277,126035239624308495621701677),(279,1099008066820260017),(282,138546787311701),(284,130304879992992),(288,732891939054826197901163962393),(292,11437512780695877312527),(293,170159794741748499914795756004939950899208),(294,770029838001851637697752670233),(296,421969743245047415084816250992950400696324),(297,1866199586675567077478861807730708),(299,130857387704417),(300,127008761233542),(301,1139544861043294370),(305,217903744076398367667885776903),(307,1032478869355459468289835966483),(313,72845897996400045136781460),(314,72845455265533977341075596),(317,116558701731861),(319,1085485718569214109),(322,1013430327178821792),(323,262474421489152474352848510994),(324,2150173128771892709854917366718489),(325,12483715218),(327,1387141674136010772),(331,2596457942085776020266374077382676),(332,1013431976446238880),(333,71946574860353840919886549875855400968),(334,2292093043198753985496359578574870),(335,14020102025498287898675),(336,124824837894019089818902550),(338,3726625148993387438105),(340,267915721892509537641014176775693528544831823258206212),(343,1270082716897075218),(344,871548476862200092165044174879),(345,69823915673432424395153540),(346,1139534965237276859),(347,132506051010750),(348,1466523),(349,60450460408816211336028227),(350,8892344074405139898569),(357,114852675792884723244965917),(358,103915527094429),(360,8449532134196792926344),(362,10470203527),(364,1031445275377049801),(368,9003002018649834405909),(369,53500944979185885357678734),(371,860291443549528221),(374,8191196629828961018006),(375,58654294939653462651035739978771669001),(381,34712091304463106746803237062709643074433423155246),(383,591802440581596991533247283334),(384,30225949719762040749342724),(385,3969998171224803875597914686913573309043097604),(386,138546787295253),(387,213861857525859),(388,887298196832829572),(389,2787925302296982284059550938786404027631575174),(390,76472970769809788768010293),(391,124804368744580),(398,31133566480215799031472148),(399,3434484921033132443516923968822504812766707716),(400,11953868503918762827780),(401,9335133491666540486862),(402,11953940565911115702276),(405,15436906723),(407,1013430327178879126),(410,1031444175731146949),(411,954875284611965060),(412,132506654851169),(413,1026937276696404100),(414,1085471976418680977),(423,31435871735624142365597703),(424,495202312986999510088120868889),(426,954848891298914397),(430,1531272257522393141),(433,70619923079707327072215574135454375944),(434,1035941177416278150),(435,1035947224730230935),(436,28110181947964255511945222),(439,11437373169107428777991),(440,4949472509238775234879742398357636),(442,54504919585414888494128214616442478662),(443,1126031863674814670),(444,1099004218327990404),(449,871548477452536442067221741593),(450,4300257111049327920057919887179801),(453,6443139096),(454,14698397855),(455,11400619292548458135574),(456,1139548160853319900),(457,139104194584783),(460,15053020595190753755202),(461,139103322144792),(462,139104395911375),(464,69823915668929374925922453),(465,1139544862318379170),(467,16777994303),(468,1013430327178879111),(471,106390194929471083827011616),(472,63145469524914422841368397206182887501),(476,1207024624592855044),(477,9335079445721628975304),(479,3534115427271502478711449837787135607148901133820750430454938412995756048),(480,1099004218328096973),(484,127008962617485),(487,138554371768461),(488,1906764406486890507193261574201352),(491,9224412494277612626098),(492,1531277205459083284),(495,124825649582289029129879566),(499,7637744766371566289032),(500,17614238573113873849913672600012554271),(502,1072091741169988442425332670500),(503,8523413694331284504783),(504,95790654889935420518236603355828653064968865363206153),(505,10330613570575056158737),(510,106692426510474429296189460),(517,66497450955877259135819916),(518,8892344075504718643407),(522,76171329727819428086251692),(523,8376944686985552994818397932314679),(528,2353014556271264705351282738774036),(529,11419275129166033258295693063534596637190961487897),(531,604187283170069174335345115336),(533,131956832190683),(540,11363649242107861958661),(543,9003002018649833971859),(544,1013427028241186973),(545,1032480683002407281767987314748),(546,2292179710790080410022006860488709),(547,981902380739747986),(550,127008694198462),(551,3431418694817707868166),(553,12544200349672429617172),(555,41875225674209645930340890209701494924),(556,1040453573740716198),(557,31240913386210107012432263249171464682584049631236),(559,11693195170187259413690508651156351611643239768073),(560,120960709206212),(561,564561109960881122918252380185),(563,69288544868725441439903952752473612308),(565,9261364524272049627284),(568,767592648161374726387134816306),(572,12617996333166656798742),(575,232759326963731751916120752148),(581,431410574818988976896729916936069843346976078468553829927032178704409),(583,1427417853165417046930549137165839325938876436),(584,89464311009554755215458329),(611,14499438108649850052614),(612,10404391531424638009371),(613,309519165702428380786294259737),(614,15385147559110341468186),(616,2048741263435844908713440731889672),(617,84632186719220252580954132),(618,4482878044082744748514611005898892),(619,963856087936049173),(620,117658213859349),(622,9224471039423031181467),(623,99136086568917154631327761),(624,5679698671254388260722213331869718),(626,316947712484904400320446332948),(630,316941969718276802062240178201),(634,871548477452536439868466921501),(640,9335065932723589333078),(650,139104597278877),(657,1135030266232471708),(658,74055192953587822306640072),(659,131956832166103),(666,103367511418528140332621849),(667,37726193083782838196819537885029680833363750256665),(668,11953868503918762827785),(671,1040449175089545288),(684,1416195003817408301394848324965958895708249607625515384852),(695,16980238526),(699,1008924522353262664),(700,68916667825264620825124905),(701,68916151127278820704722974),(709,138554573168781),(711,240186967199498089407105515551),(713,16175128792),(718,881448370989410184922258546724),(719,73752924623199419309072544),(721,129757741613220),(724,73752444949314405359919237),(726,108202919607636519708975187),(729,19608405122490663825724948915696222233),(730,103669890568996971143118898),(731,4868332964281059952614886513688712),(732,15973802213),(733,16175128766),(734,60452120606769046119235609),(735,959346993972412502),(736,174245343525695838983214428212186218528788),(737,1071983719806976166),(739,68916151127278820704632857),(740,103366736641765695759507487),(750,232759326963785807757710794759),(752,15100182568),(753,1646704),(754,316950433158348394484891820073),(755,695755551375809803273168797718),(762,40546301939332724364703764554246578308),(763,277331515939669825596911108140),(764,1966243),(769,139104395714722),(770,9335151503865624060082),(774,139102986543277),(775,332155305487013677995653239225639928651908),(776,139102583947288),(777,1013428677844271263),(779,886400735609443500039457857577),(783,1648379043718479918),(784,1648378493358686254),(787,139102583947304),(794,1080995317645164718),(796,319424197616734829433634332713),(797,11363577188362718978073),(798,12618126937555850543126),(799,8449626715836684763268),(802,4722929481207282835485),(806,13489569816),(811,8707894651365021622478),(813,623985858624231894027170365480),(814,14020102025498287898684),(818,2535581006341135157492696559722516),(821,1387137825576951828),(831,37782178881774034973245469),(832,1032480683002429799766124363844),(838,84628017435285879810891796),(850,63145550647121569770728624058783793181),(855,52662423585869920714243579154999611210191470185175304379505377284),(858,1013428677844263057),(864,84628054238687739957616648),(871,65968618583419216146528560072083316754),(874,109957673066583),(875,19275895244974200466237708197312012308),(877,9224412494277075681458),(878,12618009843414641926169),(880,8681180827412480487501765500149780),(887,626469297182814283415617650844),(888,1080990367828746281),(889,1751936540138848260),(890,67102393472023290916814995),(891,1769950938648330244),(892,1787965337157812228),(893,126035239624308496091488292),(894,124824616366432827151122451),(895,1823994134176776196),(896,1842008532686258180),(897,32154463439131367859401997353390191127631898181664),(898,257522661258232982507327135769),(899,316950432383517580598922616852),(900,7449862207),(901,129757741859012),(902,3547445),(903,15237542059880044871702),(904,89464347903039054343864345),(907,15089778950056423038980),(908,3514641),(909,1751958533056086060),(910,262474118076930293647676858374),(911,11363649245956488470569),(915,2892057),(917,3514649),(918,3547417),(921,3318043),(923,3416349),(924,6288274921542192697173355966676998),(925,3514653),(926,3547421),(927,2596457949339663019896917323284540),(928,41543324335837913071969241069641711758),(933,7870337527507329603326250598998020),(934,8265145769249180598430),(939,63145226135999178799948865207364329545),(942,3023145),(943,3481897),(945,3547433),(946,14352044320389790793794),(948,1783483730447679532),(949,14942340130748496445506),(950,1819512527466643500),(951,1335398),(957,2531609),(958,8302034751048260378815),(961,115154169283443240294711316),(967,3547447),(969,693275741697813286195451600913),(970,3252549),(973,3813571725621793616136866401730003971386580998),(974,31133566511758590756855849),(975,812120101421584155593287475208),(976,1026900988382969956),(980,1139534415615606868),(981,3481929),(984,222108194734179),(985,38094991692897557402730144775817828058288905273394),(986,14610298737421724516418),(988,900800198816596040),(989,954843394345042004),(992,1013430327111753888),(993,102762974726248130400378900),(995,217903744076384856869003640854),(997,14020102025498287628341),(999,3449175),(1001,138000387637410),(1003,1085493419445952708),(1007,963850593599782998),(1012,3514721),(1013,80273342496822),(1015,1035908187637710950),(1016,80273342496792),(1020,3481957),(1023,255046176679795866753950859272),(1025,3449191),(1026,3481959),(1029,2596428234849711257023324615229513),(1032,1008886589873487968),(1033,33551602663459632861003820),(1037,3481969),(1038,1022608296254158559967556591641),(1041,1022576255735541137062188507191),(1042,118761685917903),(1044,131956832010345),(1045,309519165997544756919897989124),(1046,86867257516055),(1048,107598382910851808959569961),(1051,419247152002633912475140212972383449022470),(1056,126034796825896133218549796),(1057,7933032301282316247190),(1058,1967626490881175717851449484615705),(1060,15369773271),(1062,38690238422648848235536425),(1066,11363757328498919055401),(1067,114852675792889672457035836),(1072,309511608144956658305802051592),(1075,9297870650066969305113),(1078,16980476092),(1084,6247608631151459093943436681060393),(1096,940873120095352198416634126396),(1098,33249260523575288963399721),(1100,1135039063399170237),(1101,84627943648308485461057558),(1115,262474118076966323544475885574),(1116,84628386433217748785111057),(1126,120960709206164),(1128,122060220833942),(1129,8855437049066599735446),(1130,132503768916113),(1132,124825059259460919339827222),(1133,1022569606016082725675769102377),(1134,1035950523533221990),(1138,3579051193653321211912),(1140,16175128802),(1142,99135754568056224505602065),(1143,8855419053362740609158),(1144,139104597156028),(1146,103366404595866019574505497),(1147,309514329519489540355665600537),(1148,343040685466027991641699281211697637982344),(1149,1032473428561973812063675949092),(1150,115154243070420634778779670),(1151,217895582757038166813528195080),(1153,31133566403653505653219348),(1156,8855450585157538005193),(1164,107599010140683813456879657),(1168,8052963399303364421297108674592772),(1169,232759326963664201220714864660),(1172,64685353223780759960363033),(1173,287228688692211925017509961747),(1174,255042247670882120309248696342),(1175,2596428233036211752533305183117332),(1176,2109625641027444592700024500305942),(1178,584376917884791657619460227261),(1179,5111603023376948925511746670624892),(1180,981901280825409620),(1181,8783169758512061568340150718996521),(1193,2596428236361126799441400929918993),(1197,19275996696640531701615911960748261396),(1199,93394057986749173678776356),(1200,127008761233559),(1203,61964864639088881522802824),(1205,1843413),(1208,2596388618047743746819472662667286),(1222,1099008066820260012),(1229,981902380337037398),(1235,1008926177124515936),(1244,11363757363134139375652),(1248,31133566480215799031472153),(1250,1013431976446304413),(1252,127008961830981),(1253,2596457943597154655709695360311318),(1254,232759326963799318556794232857),(1255,144296839413380026924446053385247345811476),(1257,12819202210),(1258,3416421),(1259,232759326963731751916120752136),(1261,107598198429891477224464425),(1262,11363577188362450542617),(1264,3383639),(1265,15089819494550180372486),(1266,12138380987250208456726),(1267,3383607),(1268,2547993),(1269,2393542229418190921537392270819348),(1270,2393542236369772647757286555721750),(1271,3416445),(1272,2535588436701306430498064354770969),(1273,21270183535851542844599138460688384080),(1274,21270183535851542844599138460688384032),(1275,114852675792886372714111036),(1276,1032480683002407281767987511332),(1277,16912449632),(1278,2393557092255444932944096265420817),(1279,1139536064413335652),(1280,11437512784544503603222),(1281,11437373172956055117855),(1282,139104396026076),(1283,139103724904655),(1285,21270183535851543029125133690326450256),(1286,123709353615517),(1287,16980476124),(1289,2048741269480584687254327867416598),(1290,56494542842844045061542538519756570630),(1291,1013431976714698909),(1292,105014904504479),(1293,11363757332347545362452),(1294,119302649348120),(1296,139104597278908),(1297,1032480683002357733374919475260),(1298,9003042556543501901988),(1299,2109588500407897883215809248149512),(1300,89464237222577361335427080),(1301,2072792),(1302,1769685),(1303,123709823844511),(1305,93394242440680211672268880),(1306,16779034783),(1307,16778977439),(1308,111230030418220847813369929),(1309,2548021),(1310,109961028903044),(1311,3416405),(1312,13422977161),(1313,8449581680389965529224),(1315,8302016732800453058632),(1316,1013428127752511638),(1317,73752592536779443454714057),(1318,139104597409980),(1320,3121511),(1321,1139543212245614780),(1322,990912329042010308),(1323,262470492037476332793191841836),(1325,123705729663118),(1329,3416373),(1331,10367592619970448998420),(1332,1080987620392640672),(1334,621515421257923492424256774349),(1335,37782178872765186451062813),(1336,8523413693231168815238),(1337,316941969718299323909473042461),(1340,3514709),(1341,217903139613466041255649902612),(1342,1134960438653132824),(1344,3383655),(1346,54504919585414888494128210767748595716),(1349,703187724824897537175839735820),(1350,3121461),(1351,316950433490362739825284718617),(1352,2352974937655355013874126740987924),(1354,2531625),(1355,1013430876934693021),(1356,954873078675611672),(1357,84628386424209449347653654),(1358,6896781871368011104488712401494036),(1359,76171218997757654090457127),(1360,1745097),(1361,1099004218327834797),(1362,3449161),(1363,21269757543346214365297005674463756296),(1364,21269940102364714622300837407023693832),(1365,21269757543346214365297005674597974024),(1366,16980492510),(1367,232759326963785807757710770198),(1368,12818235422),(1369,109960826789897),(1370,32039670540121858879045636),(1371,76473561110662191867461788),(1374,126035239624321692378751036),(1376,21270183535851542438748247541600976928),(1377,11363716799950899028004),(1379,940942028977764200924332826669),(1381,1035913683048079393),(1382,139103724609698),(1383,11437512784544503603238),(1384,8296198800915111078599154133573652),(1385,3514711),(1386,555399311443244057103935836927719817887776),(1388,555399311443244057103935836927168652509209),(1389,102762273731957281459183645),(1390,21270183520993844115684454984462073888),(1392,8302025743848334164113),(1393,812122821762973238486863740936),(1394,1876184),(1396,3514697),(1397,871548477895258297637697462297),(1398,1080989263283986486),(1399,2353009604511107419697400464482323),(1400,134155788198051),(1401,1761493),(1402,9261274453928635383966),(1405,911162559152462519629991223337),(1406,32702415023542671729326757736682542253991788879876),(1407,332153643850445937005517072049050961485844),(1408,63145226135999178799854289615189409812),(1409,812120101089506725772176596997),(1410,1130525566757953671),(1411,132507124498513),(1413,693273021577825671729526317081),(1414,8855464086055177527368),(1415,84628386437713650757320721),(1416,767587508935472861294073626649),(1417,114852675792889672658165829),(1418,812122821504678280811744927752),(1419,99136086609449551411879961),(1420,31133566376633007601950745),(1421,11363577185613537116185),(1422,1026930671908069381),(1423,114852675792889672457035868),(1424,16980361406),(1425,2535581005434293326934769056317472),(1426,767587508935405307299662995481),(1429,1020101282609553472421054029844),(1430,93095184168065989614420023),(1432,1013432526067826774),(1433,1080989261941514281),(1434,21269940117223320082491742647799644192),(1435,14899962046),(1438,65968618605697905613359809160942919684),(1439,1139536614974521517),(1441,900799097895395409),(1443,79169736351753),(1444,2596388617443576016437586547605512),(1447,9298113844446847803421),(1448,93393873393196100668145686),(1449,871548477895258300936769675344),(1450,995412629462950021),(1451,13134545706772720951337),(1452,4462598103105616735667037930619016),(1453,2352987321590326626475598363672596),(1454,84931318886932350073716756),(1455,107598235323386772274356229),(1456,61149599567606382061974649203318980648),(1457,16980492478),(1458,86867257270295),(1459,103366958002694579468787734),(1460,49020961637157307526595834805215182854),(1461,93696104915636158239940630),(1462,15089733919008555704326),(1463,2596457943596933294795655662010397),(1465,84628054238689389224984581),(1466,89464237222577360865640456),(1470,138552828133500),(1472,8191210140627843006487),(1473,89464237222577360865640473),(1474,114852675792889672456642605),(1476,13614165527149926465544),(1477,2353026940507877404979661744947236),(1479,127008694264009),(1480,89464680084040120937947153),(1481,132507124736176),(1482,2292130184724220264900957787332628),(1483,812120101421584147895967621137),(1484,89464679944432381115809817),(1485,108203214782563847118676038),(1486,981897982156251301),(1488,841837009926003066741801500692),(1489,127008962560166),(1490,103064763441275221303656456),(1491,8523409190731657134287),(1492,1013430327178879174),(1496,8376892688969730191000593328693289),(1497,871548477895258297637496496160),(1498,16779059359),(1499,102762421305909871135760404),(1501,39713282814691634527534510238354243622),(1502,287233222348656069942127542292),(1503,940872213290279999756806357052),(1504,8302007727800557576352),(1505,767558491469035524589986586649),(1506,13171371602989692387336),(1509,8302007728900270194847),(1510,8892344072205848141984),(1511,8302021240249377882269),(1512,7220825053633943386419414843031561),(1513,124825059259460919809728537),(1516,1139548160853319868),(1517,8855401035659521876039),(1518,127008760733831),(1522,127008962543780),(1528,227807566732794247322431307796),(1530,1071961176597168290),(1531,9298239956233342033961),(1532,6494006103054195196039),(1533,8855337954475728314409),(1534,871547570758171731095340711961),(1536,139100905914530),(1538,871548477895258295988430045209),(1539,103366958029716727928602697),(1540,1103503968993730758),(1541,16980287645),(1543,227807566732794247322431291400),(1544,9261364533069014925476),(1545,999894786331918495),(1546,9298185943824139460677),(1547,139103590408354),(1548,102266460979345),(1549,14647012062339038109700),(1550,123314603042287727034376258),(1552,245448422574926069058715598029328151317532899547348996),(1555,88514310144016),(1558,11400484168065083408392),(1559,19275672138467954986321925487148081172),(1560,3800421132487614603289),(1562,16980304031),(1566,972895731106570441),(1567,84628054238688839737745430),(1568,12618036865012607426579),(1569,84628312650749450949697556),(1571,103365905481887),(1572,53199119357155448965939336),(1573,871548477452536442068228743200),(1576,84628386370159656816549910),(1577,88521222373392),(1579,15369691337),(1580,8855432568010047725680),(1581,8043748802220925706402),(1583,14020102025498824892508),(1584,114852675792886372512530491),(1586,103365905473693),(1587,316950432235930103465864568852),(1588,33853833920188962826453008),(1592,120411020517574),(1593,13134604256868827963428),(1595,108207678867607536974618697),(1596,84628386433217747979804692),(1597,28413003779754060390014983),(1599,1135029716073283614),(1600,11437841578103627202598),(1603,132506655113406),(1604,122609975345182),(1605,12818120734),(1606,812120101089506725772310945817),(1607,1026940575633997924),(1608,103367511432038939214684179),(1610,132506655113313),(1612,13134590742770001485897),(1615,2109588490735310581555671108583432),(1616,132506654916774),(1618,999917878962077719),(1621,93696104699460626340372505),(1622,1139548160047956130),(1625,1085489566859911325),(1627,132506050724002),(1628,2109588500407897874208609993408520),(1630,132507124506786),(1631,8892344072205713907872),(1632,1085471976418697361),(1634,8818584123006265131142),(1635,106393183302011025042898976),(1638,131957436235919),(1640,1085489567531024543),(1641,217896187293743957622208512008),(1642,1004420928631373854),(1644,1004420927825969182),(1645,11363757328497979400217),(1647,31133418915280303409061913),(1649,132503634845858),(1650,999917328869679127),(1652,2596388618048038926244901134958600),(1653,1134960438653132854),(1655,108202698242201285109932073),(1657,16948995716527066676862577939511820292),(1659,66195625320336024197562508),(1665,1080973868241920017),(1667,2150098843603716459575852614696964),(1668,1013430876934627488),(1669,7707632599821125209438413417865249),(1670,139104395894989),(1672,7895918079571503816727),(1673,102763306749625409193877529),(1678,3456759802610970293228846808983953707041439748),(1679,139095066730520),(1680,84628386437713650757304337),(1682,6287839163020074151458660036100118),(1683,108207678930658481849253926),(1684,15973802210),(1685,1076486768202145926),(1688,111225898279992691584786471),(1689,9224453027223007903918),(1690,262462331160910047852194226206),(1692,114852565071885135562563644),(1693,132506654744738),(1694,940872213290279993158461399100),(1696,103367696007569365969592342),(1698,569517707998579934010404946054),(1700,126034501659974902867107860),(1702,16174932127),(1703,129757876101316),(1705,972895731307823254),(1707,139104597221533),(1708,130857387728993),(1709,3813588059840100953665745196412329075820142596),(1710,2231322579063310946033274303594518),(1711,93700532670168592602800169),(1713,139103590539426),(1715,124523196739434889154707464),(1716,103364830945329),(1718,102762421346446116274118676),(1719,15101190319),(1720,21270041497080665636306441369171525654),(1721,2596457949944125916191783693582358),(1723,8892344075504382976160),(1724,102762974739760578751537172),(1725,1040455223679312073),(1727,1126026915805282482),(1730,990910679573217413),(1732,1859800),(1733,89767464981836323879518256),(1734,12751593567),(1737,132506050748575),(1739,999895335282401430),(1741,8117540287063193264261),(1742,73752924623208216073109653),(1745,137455128600798),(1747,132506252337342),(1750,68010047279112320812572822),(1751,93091568137790504300855325),(1753,1139544861647274146),(1754,130856984756383),(1755,132505044238495),(1756,725132322403459095),(1758,16980345020),(1760,8302007728900203085969),(1761,2924853),(1765,972895731106570390),(1773,1022438075987951764),(1774,7261949461331324320545016308752457),(1777,252559716987521837668862312452),(1779,119302783664152),(1780,1026938368556441637),(1783,911162558709727164257830248496),(1792,11363649242107862130708),(1793,107598678076772488547999780),(1794,954873078138339353),(1795,954848886466486293),(1797,116010960257179),(1798,103367511432038389324652566),(1799,2150173130585465956269840052797468),(1800,119687567288493311217205314),(1802,309519165702428380786294431785),(1803,11437373172956055117849),(1806,114852675792886373586559067),(1809,11437445230550093045801),(1812,84628054139606348930883592),(1814,309519165997544756919495245870),(1818,15385107033861393260580),(1819,124825059259460919339827225),(1821,85772041625732),(1823,2150190453584401461496005454520324),(1824,108202919607636518030991401),(1825,4103511359879034376757657827126801516070387756),(1827,108203399286036679835312166),(1828,84628386424209449414762518),(1830,871548477452536443168008896585),(1831,14647097636781151133702),(1834,6004321182859828938078344638955526),(1836,84628054184642345204613127),(1838,4427119891651573693960647503465179189317148693),(1839,88521222914078),(1843,130857387704494),(1844,15237542093418975084594),(1848,14610330271413866733609),(1849,119688268305299409180672066),(1850,27038962371691806019827908198121344988148683292676),(1851,11544076423),(1855,886400735498763035595321565225),(1864,1035947774888738918),(1867,88521356574736),(1868,21269757543346214070117573646639931417),(1869,88517128732700),(1873,1085493417432424612),(1874,119860593524776),(1875,1139548160047816861),(1876,46732868493333),(1878,73752555643291296035217556),(1879,123151745458197),(1880,255046176163273525740431646761),(1881,103366404595866019775832071),(1882,72544035679055238495723670),(1883,10469679125),(1884,1026875696326549525),(1886,107599010140684363212816420),(1889,1130537662728151212),(1890,137453853335751),(1891,37783433354946639397535773),(1894,583944150102290214421471279212986682753044),(1895,911162558709700142109169156143),(1898,107603142224867673034735652),(1899,16980386007),(1900,332153642592847408989479809626323076947988),(1904,84628054391816724827807751),(1905,8523413697626933313695),(1908,2596428234849711229998977534656534),(1909,309514329408786528776199782420),(1910,108203030288100962167349295),(1911,1013431426018943123),(1914,137452846440607),(1915,5111771407403391016002445263831172),(1918,8892357568158705664157),(1919,3813588059175547798050338205386086438236397572),(1920,8818584123006265131141),(1921,1013428127551529120),(1923,39713282832025515455812407327766315088),(1926,3456776136663468934723753534793701462294863894),(1927,871548477452536442068228317201),(1932,15436013655),(1934,702630267588354072),(1936,262474421489161483201370275844),(1937,12581062293378654568473),(1938,31133086873891925379137543),(1940,8117288054694178029629),(1941,76473007717341131984928900),(1943,38690238422648847765676061),(1944,14315123807345938309124),(1945,812122821504678280811744927751),(1946,549697972062271710891632468118),(1948,1004404982089474194),(1949,16980222140),(1950,103064911087296948547690516),(1951,1139544860907716636),(1952,15369773257),(1953,16980385993),(1955,8486484173537817460935),(1957,86871553228933),(1959,93091567993669817861308421),(1960,1013428677307343008),(1961,123151275712597),(1962,18777455051247683161416557542986924040),(1963,15504023759),(1964,124809201172684),(1965,106691098178264085825789957),(1968,1080989268317118505),(1970,139102986608749),(1971,4949474987839121394242693149343949),(1972,16980386005),(1975,14294974518),(1976,812122821172600858687819816985),(1978,13023797650400015990804),(1979,30831113605845255811284996),(1980,139103119523870),(1981,67103020796430335752716433),(1984,139102583947318),(1985,14905446626656480772125),(1986,66497340275413366634348684),(1987,1026935627428962436),(1988,37783470270965980770877486),(1995,125909249589380),(1997,2596428234849711257020574896226326),(1999,102762974726248130400124947),(2000,125908377215139),(2002,871548476862218111511826128927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570120 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f9201bc43d1d59 0x33146944039944a 0x242c18b890c80bb 0x1de0798d1080e7) (w 0x140c043c01111dd 0x265204bc5131dde 0x5404340b99252 0x35e0d68ae0810f)) (q (w 0x35c5e78dc1010d 0x3c0477b4131835a 0x244a0edc58d03e6 0x7de7b0891b0ba2) (w 0x80625384ab12e5 0xe4a01cc58d0071 0x71c388420f8c5a 0x340c43241c784d2))) (q (q (w 0x71c3ae80de842f 0x1aac4f940df8bae 0x1e7a0e3c52b09ce 0xa0e297834113ca) (w 0x170a179c0eb09c1 0xa845e9833f0a52 0x3144669872303ba 0x35c21a9c06b01e6)) (q (w 0x26021c9c52b09d2 0x25d21e9cb7d096e 0x243a1eac4bd0962 0x260a1f2c90b096e) (w 0x10461ea8973096e 0xf4e1e984bd1301 0x161c3fc8ed51499 0x174c12b877f05e2)))) (q (q (q (w 0xa044ca8de91c02 0x1bc01e86930056 0x95e5b18d590052 0x25e403ec0eb00f9) (w 0x12dc2aa8cd91ec2 0xac6ac8aad04ae 0x104434880cb092e 0x1bc01e83e50c6e)) (q (w 0x1f42de42578052 0x18dc7b08979186a 0x133c79d808680fb 0x1f46d98acd195a) (w 0x125c349802b096e 0x1ac42d5876f0822 0x1bc01e83e50c6e 0x30bc45f407d8052))) (q (q (w 0x68c51a82db032a 0x21c28484cf166e 0x36cc56684e31e76 0xac12b862d00fa) (w 0x32c1ea84970d26 0xa401e84110d22 0x1ac42d5876f00de 0x133c043407d8c6e)) (q (w 0x1ac43498f3b0db2 0x1f603e802484af 0x1aec29f84bf1325 0xf56014806f007a) (w 0x1f41ea84b50aed 0x654268407d8d76 0x1ac4c984d91142 0x243c186850d0a36))))) (q (q (q (q (w 0x1a4c01582811b66 0x239c03e836b092e 0xa4037803d132a 0x96c3038b30861b) (w 0xf44738693141e 0xdac01484c100de 0x14021eac30d00fa 0xf426083d5140e)) (q (w 0x1f41b5802900de 0x2e8c73b81f487ab 0x1824225c3eb0c62 0x145c6a78be51336) (w 0x264c6ac845d0a0a 0x1bc01e83d50976 0x29c222ec30d0052 0x1b6a241c58d000a))) (q (q (w 0x762242c43d0d66 0x163459f844b0906 0x264c6ac807d06d6 0xf41ea830d0976) (w 0x112e22e802900de 0x1b62243cf570619 0x29c4006828b059e 0x12142c6836b0d26)) (q (w 0xe4243899b0d66 0xc341ea845d0896 0xa4037803d0d26 0xe7c795403d80fa) (w 0xf4258807d06d6 0xc3614580070b1a 0xf560438607141d 0x18141ea430d861a)))) (q (q (q (w 0xf42c68693061a 0x142428e8086861b 0x32b45668ab687ab 0x1a4c18683d50d62) (w 0x6ec01e84b1096a 0x1f41b580a88377 0x6ec054c03d0962 0x181c15a80868377)) (q (w 0x84c2c68693131a 0x3d5c01e80a90376 0x6ee15289108153 0x1845b9877b0871) (w 0x1e34395811e856b 0x1f40dd89a0861b 0xa401e80a9096a 0x30d401e443980de))) (q (q (w 0x224c0758c3e8897 0xa941b584970b7a 0x35b43e4872d0056 0xa4065843909c6) (w 0x1b64225807d00de 0xf52225c6b10d26 0x1a4c36c844b03f6 0x83c35885ab0ede)) (q (w 0x16ac3b78acd007a 0x30bc61a88c283f7 0x2294590819505b6 0x3cec64785090a9a) (w 0x7ec6d984e3159a 0x1bc06586910872 0x125c34980290056 0x83c2d5876f0152)))))) (q (q (q (q (q (w 0x1ac26841fb807a 0x227c0ca890d07ab 0xac140817f04f6 0x83c03e84970052) (w 0x7ec4c384b5130a 0x1bc01e84b10152 0x1a4c2d5876f1b66 0x1f606382b4807b)) (q (w 0x2a607781e31425 0xa8a01ec03d1455 0x298c4f38e01021a 0xa045ba875b0eb2) (w 0x30b470041fb80d6 0x141428b8086841f 0xa8c4f4889a856b 0x1da46838c1b0873))) (q (q (w 0x25da225c28100e2 0x134a0ddc9a10376 0x2a3432e445d96ba 0x121e09c8258890b) (w 0x3804123803b0e39 0x1cb43868a01023e 0xb1c16187d50f1e 0x12740de847d0f8e)) (q (w 0x1a8c07980cb085e 0x264c4d289a1130a 0xda475e44898502 0x78c4ea8d4913f2) (w 0xa0423e87c70f9a 0x174c2f580f30d46 0x1b7410643698396 0x1fcc1f689e10542)))) (q (q (q (w 0xda433685970ffa 0x174c0e5884d058e 0x128407986a30502 0x9404a86ed0bd6) (w 0x128447b898b130e 0xf45be848906d6 0x1bc572833f06b2 0xa862d5802b0052)) (q (w 0x37a41b4c5d3091d 0x942f586ed012a 0x265406584ef094e 0x2df424482a11306) (w 0x1a5c243833f06b2 0x1bc2d586a70d0a 0xdac01e80290056 0x812150cd8915ca))) (q (q (w 0x11c440e43598ba6 0x6f44ee877913ce 0x29a21f6c49d0502 0x9431b81af012e) (w 0x6c4534447186d6 0x1a940bb885b09c6 0x2a840e585d31722 0x1dfc3fc875f0c6e)) (q (w 0xa040cb870d107e 0x17ac014802b00de 0x9401e82a10236 0x6f448741b186d6) (w 0x6f44ca4487921a 0xb2424381b1130e 0xf408d806f0052 0xcfc5508ae5171e))))) (q (q (q (q (w 0x19dc015813904b2 0x38020d8c2a10d4e 0x10bc24e86a316a2 0x227c4508893114a) (w 0x1dc238827b0362 0x96419f8357176a 0x4e455086750cee 0xa845c78ae50d4e)) (q (w 0xa4015806f0502 0x11541d9879a8273 0xdbc6bc89a514f6 0xa044e688f7085e) (w 0x27844f380cb0d16 0x2c6c3c08a790ef2 0x943768b1e8363 0x264c2778ba10cd2))) (q (q (w 0x1c3453c883f0362 0x16ac0658b1b0f02 0x12fc24b80290056 0x4e41e9868b096e) (w 0x1bc0e5836b007a 0x165c2f98538837b 0xa8c3cb81ff0b32 0x17c4f387f90de6)) (q (w 0x83c3bc877f00b2 0x1a2c14080711c02 0x13cc69e40598396 0xd5e2f580248543) (w 0x1e5c15083210b36 0xdbc15186f300da 0x1c344f387f9107e 0xa0403887790efe)))) (q (q (q (w 0x12fc4c281cb0d16 0x31c33484bd1316 0x3cc336843700b2 0xf4c0de84110d46) (w 0xdac09c8497007a 0xa86014806f0056 0x1e1c2f585d31081 0xa4403682a3004a)) (q (w 0x10dc02c80c70542 0x1a2c24b82810cda 0x1bc0e5803d07a6 0x3cc35184bd1316) (w 0xdac09c81bd0822 0xd6202cc02b0052 0x2ec063898f1dfe 0x1d7c5698295192a))) (q (q (w 0x1e2c3c6852914c6 0x16ac1518aaf0f0e 0xf4c34584970502 0x261403781cb007a) (w 0x3cc35184bf097a 0xdac09c81bd0822 0xa8602c802b0052 0x278423e8f7708f5)) (q (w 0x1a8c036871f0ef2 0x17c107432183c6 0xeb43254359818e 0x3043cd85eb1062) (w 0x27843fc881b0dda 0x1dfc0ff81fd004a 0x2ec700820f0ef2 0xa840f183590642))))))) (q (q (q (q (q (q (w 0x262c35180f300b2 0x16ac0de8411130a 0x125c014802b0502 0x4e41e984bd097e) (w 0x166037836b007a 0x12f425f84970129 0xf409c83d3096e 0x6f6014806f06d6)) (q (w 0x12f4486405980b2 0x23dc48841fd8272 0x125c014802b03fa 0xf409c83d3097e) (w 0x1b120fec06f06d6 0x29e441f84531392 0x70c14a87810e1a 0x125c015828115fe))) (q (q (w 0x1a5406584ef0d16 0x1bb402c89950b1a 0xa425e8983004a 0x12dc25f899300de) (w 0xdac01e813907a6 0x168411c841483ff 0x21740e181ab0072 0x1c345888d211636)) (q (w 0x2cac3e489e70e5a 0x197c33486bd1742 0x18dc37681b903fe 0x32c34a858d004a) (w 0x260c4ca88a109de 0xa401582811326 0x12dc25e84bf092e 0xf409c83d30d16)))) (q (q (q (w 0x6f402c806f06d6 0x163418880c88473 0x70c4d289a117ca 0x16ac06581b111ee) (w 0x125c014802b00de 0xf409c83d3097e 0x8e40de805906d6 0x27417188bc8193)) (q (w 0x47442d8187031e 0xa8c3c6872b1172 0x9644b081dd009a 0xe1c1c083891746) (w 0x6f424b806f0502 0xa411c80f30d46 0x12fc4c288e30056 0x3244c3858d113e))) (q (q (w 0xa8602c8139097a 0x47431e85611a15 0x2074395883f067e 0x1e04386825913c2) (w 0x76414a80050ef2 0x2f942f482370386 0x125c14082a11a9e 0xdac01e83d30d16)) (q (w 0xa411c80f300de 0x163425f89850056 0x4e425e80c9130e 0x18bc79a42a180b2) (w 0x11e445e8529033e 0x8e407984970dba 0x227c471802b0052 0x261c25f89851ab2))))) (q (q (q (q (w 0x16409c84bd0192 0x1c3418f82a2833f 0xc7e34582810f1e 0x18bc50c87d30e81) (w 0x67c45e85290112 0x96419f86dd08f2 0x76400380050212 0x356447184b7092e)) (q (w 0x163434a84bf130a 0xc7c3ea8059130e 0xa8405d80c70386 0x3cc25e80c91316) (w 0xf4c0de82390d46 0xa41b5803d0272 0x572044c02b00de 0x3426e828b07ae))) (q (q (w 0xe045ce82590d6e 0x8cc6a78f570652 0xb40448213046e 0x163434a889f096e) (w 0x4e425e80c9130e 0xb615080b700b2 0x10542c58aa30131 0x1cac45c885b036e)) (q (w 0x77402682a30f1a 0xe041c48ba304b2 0x2f9401c85a1070e 0x261c34a858d005a) (w 0x1a8c07980c9130a 0x1bc14081bd0472 0x12f425f80290056 0xb602c803d0272)))) (q (q (q (w 0x47c4c281f90361 0x3cc0fe8c790546 0x12fc24b85ab0d46 0x1de44f380c3097a) (w 0xb40cb87810e56 0xf409c83d30502 0xa4015806f06d6 0x7fc3348ba080b3)) (q (w 0x29e402c89931306 0xb406181970f02 0x12f425b83d30d16 0xdac09c8497097e) (w 0xa4015806f0502 0x19c012402d807a 0x2a3c36686ed0772 0x1bcc3988713055e))) (q (q (w 0x39407780190006 0x474545814701d6 0x1cac39d883f0246 0xb2427b87810e1a) (w 0xa04038868b032e 0x65403780c30056 0x8dc77140198052 0x16346a78be50a52)) (q (w 0x26d418885671196 0x35b4229837301d6 0x29e43f48123023a 0x2404014802b0e56) (w 0x16601e802d1302 0x2604014806b1239 0x3052044c03d005a 0x224472831117ca)))))) (q (q (q (q (q (w 0x1643c08b1b0386 0x80400c899109e2 0xb401e802b032a 0x16603780290186) (w 0xcbc0df86b51271 0x260c45e885b096a 0x29242e34089930a 0x2b3c0f785790376)) (q (w 0x524096820b0556 0x1c5439787510772 0x353c58e8c1b0dee 0x10c41888ec70bd2) (w 0x114c3318669085a 0x61c04484fb14de 0x38407580e501de 0x16ac430811f0246))) (q (q (w 0xb24061802d00e2 0x1cec395877913ce 0x27ec0cb878114f2 0x1bc140803d00b2) (w 0x2b3a044c0290056 0x82c15580651bc6 0x1c54397812d0772 0x44460d81470296)) (q (w 0x30c03880eb01de 0x1cec3bc89e70592 0x26614081970f02 0x378c035835712f1) (w 0xa8c500803b048e 0x3b1c2f48d4f0132 0x10c42198311003e 0x29bc22986630cd2)))) (q (q (q (w 0xb403885ab09f6 0x29e43bc89e70186 0x1bc14081970f02 0x243200fc0290056) (w 0x22400f897300d6 0xf402c89fb005a 0x1ac702401f8052 0xee014802d12e6)) (q (w 0x25e47b081cb0d49 0x242c0128ae50c6e 0xec27d84a90113 0x20fc3bf87f9005a) (w 0x1644fd81970e1a 0xac0378281007a 0xee00f84970052 0x1dfc3fc802d0111))) (q (q (w 0xa040cb870d107e 0x13ec014802b00de 0x23e0478a488113 0x1644fd84a90111) (w 0x7c24b8029007a 0x3ac04788bc8113 0x23e015802901c2 0x72c4c784e30d49)) (q (w 0x10942bf89871666 0x184c2a28ae5121a 0x6240c988bd10b6 0x25cc0478119030e) (w 0xec04489851306 0x1cac41f801f092e 0x1dfc3c0870d0ff2 0xa0402c89fb032e))))) (q (q (q (q (w 0x30c016803d0056 0x28b400fc06f0052 0x16657289a08077 0xec25d84b11325) (w 0x12ac00c403b803e 0xf40148975133e 0x2c32044c03b005a 0x25fc376865d15ca)) (q (w 0x1c34255883f0b26 0x65c16484f70032 0xa4015806f0502 0x2b92047c4b1005a) (w 0x31fc46840998962 0x26d41ea891c8193 0x30c01582810132 0x2604255819500de))) (q (q (w 0xa401e802d011e 0x7e00f803b0112 0x16a46e580d50209 0x12c434b8007000a) (w 0xa9448e403b8876 0xa4037802d1302 0xf44c889b5007a 0x2a8c17e408995e6)) (q (w 0x15541758c13059a 0x24040d0808f8c5e 0x2662c68695007a 0x3560e1831117c9) (w 0x1eac48e8b1b1ee2 0x474392872914c6 0x26446580eb031e 0x2604255802b0802)))) (q (q (q (w 0xf44c880cb005a 0x3564579806f0052 0x23a44e340998112 0x2242c6803d0132) (w 0x3012044c03d115a 0x5204cc4a71eea 0x2c6058843f0a32 0x2ec082c06b041d)) (q (w 0x13bc0e583688223 0x1a2c4b9890b0196 0x4662f586ed0402 0x41450980bb00d9) (w 0x4b614080eb031e 0x1c940968a630e3d 0x10cc0e2844a825b 0x11c16e82df0cc6))) (q (q (w 0x3ac0c78c2f16b6 0x4e627780cb0d16 0x2e84161866304a1 0x28fc4f389dd10aa) (w 0x226c392872314c6 0x576065868b0502 0x22f208cc1190049 0x1c9c78741898b8e)) (q (w 0x4644bc419f9a42 0x466016802900de 0x2c740e48f2308a5 0xd8417f41b18196) (w 0x19f43748d97092a 0x28dc17585550342 0x4e40ae88c301c2 0xac03782810362)))))))) (q (q (q (q (q (q (q (w 0x25e42d5876f0052 0x244c27789af005a 0x8040448987114a 0x6c6014802d15e6) (w 0x19c6298e97111d 0x61c08e812301d6 0x98430c8b60837b 0x16ec17e86e903ee)) (q (w 0xb401e82eb0aaa 0x3ac0c78bf083df 0xafc0de81ef0b7a 0x1cb4386881b1436) (w 0xc5c6b687c90f8a 0xac03780cb09de 0xb457982010112 0x2bcc48681b10052))) (q (q (w 0x1e4a0dec02d1216 0x1f442d88bd025a 0xa040c381ab0342 0x31420f7c2a51316) (w 0x3ac0c78359025a 0x306442d412d8502 0x17ac166895305fa 0x1ae44c7862f0dda)) (q (w 0x28dc1758c870dd2 0x7bc096818919aa 0xa942ea898b113e 0x6c40de81cb0232) (w 0xac03785ab0ede 0xb457982010112 0x1a5404741198052 0x3564047c1a10b1a)))) (q (q (q (w 0x1bb401841b191c6 0x6dc3d5881b131e 0x3ac0c78c510e52 0xac44f81b1117a) (w 0xb457982010112 0xc6014806b0232 0x63c09c831917e1 0x32c46489bf01d6)) (q (w 0x28cc14a41b189de 0x2f946a781c30bd2 0x10042eb80a70622 0x1a2c01582810dda) (w 0x356430c858d0d2a 0x13bc03780290196 0x22ac04781b0814f 0xc4053876f11d2))) (q (q (w 0x224037802b0b56 0xa40168af30402 0xc608c8d590b1a 0x22c4075818f0131) (w 0x246c04786ed0802 0x3564044802b1126 0x32c2fc80310232 0x2bcc486806f0052)) (q (w 0x4642c688e90062 0xffc0e48ab48063 0x264023814f0a66 0x3ac0c782531396) (w 0x1bb4047890b1176 0x227401280cb09de 0xc44b9897d11be 0x2bcc10081191ab2))))) (q (q (q (q (w 0xac03780890d16 0xc600f802d0052 0x216435a80970261 0x72c6a4875b1722) (w 0x242c7b08b0d12f2 0x9425a863715ca 0xa40378977113a 0x22601e89fb005a)) (q (w 0x2f2c24983e1191d 0x3ac4618545037e 0x138c22e40a781c2 0x2e9c35a8d09085a) (w 0x4c62898a968233 0xa940538119191e 0x1bc065802d0056 0x12d45e780290952))) (q (q (w 0x7dc65c40a7835e 0xfd420c80eb031a 0x16142de8b47109e 0x12a428981bf01ae) (w 0x4620a7c913062e 0x3a942a0835f194a 0x6bc5e780a7029e 0x1bc065802d0056)) (q (w 0x29e25a80290952 0x6ec05384631125 0xf44fd868b005a 0x1bc01480cb0112) (w 0x2c6c06a837a814f 0x1c943948a630f56 0xa4254806f0056 0x16340478d2881ab)))) (q (q (q (w 0x1cac44d80eb1182 0x2444475802b0f02 0xa406580891146 0x33da047c0a700de) (w 0x175c4d441198342 0x3ac44d81b701aa 0xd7c4d381191182 0x18fc0028259067e)) (q (w 0x36745f28039005e 0x2c6c4ee81c3057e 0x228c488806b011e 0x224224802d0056) (w 0x1a5403780290196 0x29c42480a70b1a 0xfbc05888108113 0x12c421d803b01b6))) (q (q (w 0x212447589851146 0x23e04486950b1a 0x224053caf31309 0xec7c385848163) (w 0xb421d850f0882 0x4c449c403b896a 0xec0598679174e 0xee25a81af179e)) (q (w 0x12d401d8a2d113d 0xc4044808f0162 0x2e44874031803e 0xc44ba802912d6) (w 0x5340af403b805a 0xf2466283a1000a 0x76c0f985130072 0x22840d7802d007a)))))) (q (q (q (q (q (w 0x1a544b5801f0062 0x15401d8ae50b1a 0x7e018802d0076 0x1ac62883630e51) (w 0x1dc02a899d121e 0x7c4c984ab0056 0xc401689750052 0x14159899a8077)) (q (w 0x2b94662838d0982 0x16340168f5705d6 0xc400f89931ab2 0x22fa01dc03b0113) (w 0x264c014818f0112 0x2672044c031003e 0x22401d86ed00aa 0x264c01e899f005a))) (q (q (w 0x243a01dc031003e 0xbac044c8bf025a 0xac376899d0672 0x266401e899f00de) (w 0xa400f89930956 0xec4ca802d12ea 0x224015408f8062 0x266401e899f00de)) (q (w 0xb44ba80290956 0x7c4c9803b132a 0x264c19c82eb0062 0x1c3a044c031003e) (w 0x48451387230086 0x243a021c0ef00b6 0x264c255806f1426 0xa401d8995003e)))) (q (q (q (w 0x2c6018802d12ea 0x190c32582450ed9 0x27bc40d81cf0f96 0x17ac3c3878b14c6) (w 0x286c0e7820c8173 0x1f8c087870d13de 0xf6c2b58aab0fda 0x1004127862107ba)) (q (w 0x306c40780eb0ba2 0x12ac2f5844500e2 0x1db4120890e81ab 0x1c344f781cf0f96) (w 0x190c41088170ec6 0x1bfc05c8acf01aa 0x1c42d580b101ca 0x17ac222808f1332))) (q (q (w 0x1744021803d133e 0x2674200803b132a 0x7c4c984ab0112 0xa04016803112ea) (w 0x2c6015802900de 0x2c401581df121d 0x2cf438e40d58062 0x73c3e580d50ed2)) (q (w 0x205c396870d13de 0x266403885ab1042 0x267c2f58445011e 0x26542e88043007a) (w 0x2244ce84010076 0x25d400f89930956 0x1bc140802d0062 0x356058802b0052))))) (q (q (q (q (w 0xf5406f8e5d1ce1 0x19aa06dc28100e2 0x36c38e8de30176 0xa042e8804300e2) (w 0x1c7c6798a1a8233 0x17ac03881190586 0x46614085d10086 0x1f2c56380db0e39)) (q (w 0x1dfc38687f9107e 0x174402185eb0232 0xf7440940db8502 0x1fa43e58ac70ad6) (w 0x1e1c3c689d513de 0x190c3258d3101b6 0x26642d580b101aa 0x11142e88401011e))) (q (q (w 0x265401e899f0bd6 0x2244ce802b0076 0x7c4c984ab00de 0xb401889750052) (w 0x1b407281108163 0x2c4487884d03f6 0x111404789990502 0x265401e899f0bd6)) (q (w 0x2244ce802b0076 0x7c4c984ab00de 0xb401889750052 0x1d8c1308a288163) (w 0x165c15f87fd05fa 0x243c6f4806b109a 0x61c0c788bf05d6 0x1744047806f0d16)))) (q (q (q (w 0x267405886610bd6 0x265401e899f0112 0xa400f89930076 0x356018802d12ea) (w 0x1be46838e711715 0x37c05480bb0586 0x1c40e583d5109a 0x17ac2e8868b0502)) (q (w 0x2c433080d5121e 0x267420085eb088a 0xec4ca808f0112 0x266400f89930956) (w 0x1bc0188975133e 0xb401e80290056 0x1f41f886ae803f 0x3cc3518d730502))) (q (q (w 0x1a043f140318946 0x174427983150706 0x16ac48b80308077 0x174400f806f0056) (w 0xc6014803b0802 0x1c8c683846f1cd1 0x25c45778a270586 0x213406f8a1318a2)) (q (w 0x1c4200803100d6 0x17ac34580f30d46 0x7c251807d0ba2 0xa4037802b0502) (w 0x341c71a87248063 0x2bbc09082c70586 0x1ac0e5884d1426 0x174434580f300e2))))))) (q (q (q (q (q (q (w 0xee14084a300fa 0x1e1c05c83730885 0x131c37f87510e72 0x1c4090811d00b6) (w 0xa0403e85d10bd6 0x19a435585368113 0x110c0e78857062a 0x1c943918a6313de)) (q (w 0x174425185eb00e2 0x47405d8088811f 0x128c07986a3011e 0x91c38e40898076) (w 0x47439189e70546 0xa0400080bb13d6 0x32641fc82fa8003 0xd2475980430c7a))) (q (q (w 0xc0c1238e1d1bc6 0x279c4f08e170546 0x1c9439189d513de 0x1a2c07986a300e2) (w 0x128c03e85d10bd6 0x2f42047c03b0502 0x1ce43c380b913aa 0xa3426386ff0ea2)) (q (w 0x23c090811d00b6 0x22416382c30002 0x1f4018803b122e 0x1c42d584a30ba2) (w 0x7c07986a30502 0x1bc345802b0052 0x13cc05040018bd6 0x1e3441889f90e56)))) (q (q (q (w 0xc7c15187fd0f0e 0x12841ac8aef1a0e 0x3cc351828100e2 0x385a018c1cb0d16) (w 0x1e1c40b864b1ad2 0x12ec2c2821f07ea 0xc44bb808b0a1e 0xb2416382c3113a)) (q (w 0x174c4268973057e 0x44be890b06a2 0xa4015806f0bd6 0x17d2000c01f005a) (w 0xa2c34a8ba307d6 0xf400280330426 0x11b40168cc5001a 0x3122018c58d003e))) (q (q (w 0x1cac58788590356 0x77402682a30f1a 0x2f740198aa30062 0x356444e8cc5000a) (w 0x25ac4bb84a10032 0x1bc140835112e6 0x3cc351846d007a 0x18dc0158029003e)) (q (w 0xb44bc858d0d2a 0xee016890b0002 0x4745fe84f308bd 0x1e3439587e90242) (w 0x356401881dd0546 0x23dc4898917121a 0x1bc14080711ae6 0x18dc01580f30d46))))) (q (q (q (q (w 0x7c01d84a30002 0x32c2ac407d8052 0x24442c6896b121a 0xa040388913122e) (w 0x7c07986a300de 0x286a044c02b0052 0x222045c11d0ef6 0x4037868b00fa)) (q (w 0x1bf40b484c880fb 0x72409b8921086e 0x1db472e87331522 0x278425180710ed2) (w 0x279c15181df1c2e 0x22614080f30d46 0x2694217896b1315 0x1bc1408a391cd2))) (q (q (w 0x23e015801f0d46 0x1ec456a841709f9 0x1be437f87010fb6 0x72436485ef0176) (w 0x1ab431d87cb0116 0x23c04482c31372 0x1fb40cb885506de 0x298c4f789e71036)) (q (w 0x1c9439187290e5a 0x1f403585d70242 0x16ac000803b0946 0x3cc351828100e2) (w 0x18dc0158029003e 0x383a000c06f0d16 0x2a1421a8ae30682 0x1ec43cb8823064a)))) (q (q (q (w 0x17bc05d86ff0de6 0x1f2c50d81c90d92 0xb0c4dc86ad0c76 0x1eac42a836f0112) (w 0x1ca453189ef13ce 0xa0403887250e46 0x1ac251868b0d46 0xed4192403b8bae)) (q (w 0x1eac40d84df0c96 0x1f613584050bae 0x1f2c36485ef09f9 0x1a2c0ce807d1076) (w 0x282a03ec6ad0586 0x18843da84f30bde 0x10d403e84010506 0x1f6c3d887971046))) (q (q (w 0x1bfc3798747101a 0xdbc16e84c70df2 0xa0403889e71c2e 0x1ac251868b0d46) (w 0x2ec079889b0bae 0x82c01d868d018e 0x1d94798407d8d5a 0x23e14184e715c6)) (q (w 0x1bfc23d87b10b69 0x13f41a4843513ee 0x1b243cb87d9150a 0x323432082068143) (w 0x284379834903c6 0x1f2c36485ef011e 0x1f441987590f4a 0xa0403882c30d5a)))))) (q (q (q (q (q (w 0x1ac251868b0d46 0x2ec079889b0bae 0x1f601d868d018e 0x1e5437c83491509) (w 0x1d643d282071ce2 0x128c03880891a0e 0x1c42047c5d700d6 0x9a40e28855152a)) (q (w 0x30b40cb40a18bae 0x2ec04740a98186 0x1f434680c71136 0x2a4050868b0076) (w 0xa0407984a300d6 0x4ac2af8a0a8077 0x1a2c00f80290802 0x2a4203ec00100de))) (q (q (w 0x262c01c80cb0386 0x1f44d2896b03b6 0x176c4d786950b1a 0x175c01d85d90bbe) (w 0xf4014802b0b56 0x18dc00f846d005a 0xee000806f0d16 0x109c02882e30139)) (q (w 0x213c0188bdd00fe 0x3d5c449890d1162 0x1a542c68d5900ba 0x61c2fc846d005a) (w 0x6542ad86370076 0x128c015806f11ee 0x40cc818f003e 0x1f601d89130052)))) (q (q (q (w 0x3e12047c03b1225 0x37432d85130792 0x3400284bb1dee 0x1743178ae51222) (w 0xac03782810b72 0x17e4236802d007a 0x1a54014801f0946 0xec03e808f0b1a)) (q (w 0xee00081870c6e 0x13e427582c70a6d 0x2edc08383ed0f7e 0x128c03880cb085e) (w 0xa4015855b0bc2 0x245c01d801f00de 0x4ac2af80a480bb 0x245c02e89110802))) (q (q (w 0x400f802900de 0x17601d85d10bd6 0x29429484f3077d 0x6640e388b1146a) (w 0x1a8c0388401031e 0x1bc345802b01e6 0xa400f84a30002 0x17433d803b0bd6)) (q (w 0x3b343fd407d922e 0x1cc48685950196 0x1f4488896b122e 0x3cc351802d00e2) (w 0x1a2c0158029003e 0xec2e885eb00de 0x21a02ec05d0b0e 0x35c2bf8d090a7a))))) (q (q (q (q (w 0x28e427e8c5e80fb 0x27543fc88171076 0x1f6c1ca839718e6 0x78c05d86f91a0e) (w 0xd6408280a90586 0x72c42681fb0142 0x174402e806b054a 0xa0403884a30076)) (q (w 0xa400f80f30d46 0x1bc34586370056 0x4a4683403b8002 0x1e1c3e685290546) (w 0x1c425d821f138a 0xd6416182c70d46 0xac140801f01e6 0xa8a02ec02900de))) (q (q (w 0xa043c38e171a6a 0x1772047c0f30d46 0x2ec2af844f0cda 0x35244fc88310b2e) (w 0x25dc0c7808f13aa 0x25f4345828100ba 0xa400f835112e6 0x227416381cb0056)) (q (w 0x176016806f0592 0x161452a8a4710b1 0x1d6c28783111722 0x45c10f89770cca) (w 0x227402e84970942 0x174c0e5884d0592 0x40c382810bd6 0x1bc00f835112e6)))) (q (q (q (w 0xec016802b0052 0xcc1718c4880bb 0x145ee807f00a2 0x22ec42c8cc50062) (w 0x63c0cc8d59113a 0x16344b58977032a 0xd444b9805d12f2 0xf4014802b00de)) (q (w 0x17e400f846d005a 0xec00081870c6e 0x6016803b1216 0x242c1a8896b12e5) (w 0xa4015806f12ee 0x4376801f005a 0x279c38e82a28077 0x1c8c16e82df058e))) (q (q (w 0x134c02189eb0116 0xa040468405031a 0x10e458884f122e 0x10c6a489af0111) (w 0x286c16382c30d7e 0x134c392872314c6 0x2d1c054868b0d46 0x10e14080f30946)) (q (w 0x334c065818d10b5 0x103c0ee8b470086 0x128c07985ab08b2 0xb6c31b81f70a8e) (w 0x10e22682eb0312 0x1b8c174867b1ccd 0x1762a3862d089a 0xf434a815703b5))))))))) (q (q (q (q (q (q (q (w 0x1fe00f846d005a 0x2364c381051219 0x10bc0718a6f1125 0x25c13d807f011a) (w 0x3cc14084e300ba 0x1bc34586370056 0xa400f803b0946 0x26bc144405d92d6)) (q (w 0x310c706407f854a 0x1c943e686e11c2e 0x245c2338ecd0f0e 0x1c4046807f1226) (w 0x1a2c07986a30502 0xf0c794407f8946 0x130c26280870d9a 0xfd402183411842))) (q (q (w 0x199c3368a1708fa 0x20fc18185970a52 0xc7c3d787d50ffa 0x6bc2f5806b0396) (w 0x9ec4c3890d1316 0x2dc06580bb018e 0x1a8c03881f700fe 0x1bb4345863701e6)) (q (w 0x2a440a940438946 0x1b7c50b858104f6 0x353c145821b1afe 0x76411b84470426) (w 0xe400680050386 0x3d5c0ed8a71073e 0x10c34a858d0b72 0xf4014802b00ba)))) (q (q (q (w 0x18dc00f846d005a 0xec000806f0d16 0x7ec509403992d6 0x1ed426286cd00da) (w 0x98c23e86f90682 0x165c18a86670cda 0x1ff441f83031062 0x72c05d831f0faa)) (q (w 0x1c42f5810506b2 0x1a2c07986a30502 0x183a021c5d70946 0x120c5388033001a) (w 0x16342dc805d9eae 0x261434b80431342 0xe44d289110512 0x1bc00086ed0076))) (q (q (w 0xb401e80290056 0x631b801f08da 0x13845fb81a5126d 0x2a8c3af872b1732) (w 0xa8c019878b0f1a 0x144026800517ba 0xa040188cc503ba 0xac07986a300de)) (q (w 0xb44c080290c6e 0x7c2368b7d0d2e 0x44fd8d590b1a 0xf4000891d007a) (w 0x1e9c4ea859c800b 0x1ed461085ed062a 0x27841b780c10df2 0x1004351807113ce))))) (q (q (q (q (w 0x1382018c5d10506 0x1c7c13082bf18ca 0x1c8c3ac87791452 0x5c405d88ad0062) (w 0x1ac08283590396 0x144da868f123a 0x27ec4c089c30956 0xf403782810002)) (q (w 0xa400f80f3005a 0x219c1a940018056 0xce416d82eb123a 0x12ac00f802b0c46) (w 0xb44c0802913f6 0x1601e8001138e 0x65c34588550111 0x18b437440318502))) (q (q (w 0x34c1758c590aae 0x22ac4df812d1192 0x263c34b891b0032 0x128c015806f11ee) (w 0x4002801f0052 0x163402e8d588067 0x263c34b80331366 0x4236802d007a)) (q (w 0x128c015806f11ee 0xce00f8029000a 0x224c45480d31149 0xf3c3a684db02b6) (w 0x2e4c32883e31eb2 0xbac17882f50ca6 0xce433b84c1197a 0x23a42c98623192a)))) (q (q (q (w 0x6447b803300aa 0xf4015806f0ab6 0x14000846d005a 0x7c25185ab0ede) (w 0xf3c5fc40058052 0x19442ba83e30852 0x34ec17a86531726 0xcfc650825503ea)) (q (w 0x385c3c68ad308f2 0x16ec6d182db0a52 0x23a42c986230cf6 0xb401e806f00aa) (w 0x1dbc01580f308da 0xa400f84a30b56 0x263c144891a8033 0x644df89a912d6))) (q (q (w 0xac014801f000a 0x4012806f0002 0x29a47a880968003 0x3b142924005897e) (w 0x662a186751812 0x7e0008a2b1379 0x10bc24c84ef08a1 0x104c2a185828053)) (q (w 0xae17a890b0966 0x14ec6bd841f0855 0x3c0c0158ea5050a 0xae48582f50966) (w 0x141434d830b08c9 0x824449402d8d66 0x22c43e485551966 0x245c48384231ada)))))) (q (q (q (q (q (w 0x32c3488281119e 0xef432a403389de 0x3a9467185ff0fae 0xe3433d86b9196e) (w 0x28dc2aa8d4d05d6 0xb1c3b64039919e 0xb7c16e84330dfe 0x7ac0458bf1004e)) (q (w 0x63c02389ed1dd6 0x244c01c88b101d6 0x245c48384ef0066 0x381400089150d42) (w 0x18dc00b836b15e6 0x1bc06586910502 0x2ca013c46d024a 0x425a80198032))) (q (q (w 0x3cec2a68ea48067 0x1a4c1ce82150746 0x9c4824039919e 0x24444388039123a) (w 0x18dc00b836b0066 0x1e0438d874a804f 0x3b340f480730632 0xb0c16387c70842)) (q (w 0x10bc11a86890196 0x241c4868627090e 0xa04350836b122e 0xe6487834701e6) (w 0x11e445885291965 0x2bd201dc8cf0dba 0x97c3728081010a 0xb4c1668cb70c56)))) (q (q (q (w 0xa8c16d81dd067a 0x9f407982811c2e 0x1cb41f9884f00de 0x233c01d87d50f1e) (w 0x448a83470d3e 0x3cc31b80170946 0x247201dc911121e 0x14c416d8b210dc2)) (q (w 0x11fc4f5872b0a52 0x65403780c31616 0x245c488803b1126 0x448a83470d3e) (w 0x3cc31b80170946 0x25ac01c403b921e 0x5c2518001122a 0x1bc01d890f0c6e))) (q (q (w 0x9e0138871120a 0x12ec2868a050775 0x429e842a8077 0x63421689fc807b) (w 0x1bc0198038808f 0x245443889051c0a 0xce485896b0002 0x17ac0a980050709)) (q (w 0x246c0198f411226 0x2434487842f004e 0x11c4449403992d6 0x19f43548c3d1d8e) (w 0xe42a1802b0dce 0x21c4482806f0502 0x12fc7a089130bd6 0x9c48d803306d6))))) (q (q (q (q (w 0x2c82015c96b121a 0x12d419185430efa 0x4015891d0c4e 0x2cd2015c96b004e) (w 0x14a430c82b51eca 0x65437386e50ade 0x3340da8893182e 0x125c46786b11816)) (q (w 0x243c43880011052 0x12f448584010962 0x9c48d802b1222 0x17ac2f783748067) (w 0x192c30e826c8073 0x1dd43cb80390c86 0xb2c62082210de6 0x27bc4f08aa51036))) (q (q (w 0x1f9c033806100b6 0x2aa43f187e10fca 0x100427b81950ada 0x16b201cc6ed068e) (w 0x3cc47a84791b1a 0x1b7445882eb120a 0x243c1a387cf1006 0x242c41488710962)) (q (w 0x244424b890d097a 0x448a80270056 0x14c464586e8809b 0xbec03740518a52) (w 0x22c417586e50d52 0x15940c784e709e6 0x187430d80510ad6 0x100448b86430c32)))) (q (q (q (w 0x243c019891d0dda 0x242c41488710962 0x244424b890d097a 0x2454013891b0056) (w 0x1f9441c89070002 0x195a02ac04d1032 0x1ba437285570cf6 0x63c45882eb071a)) (q (w 0x1bb420080510ad6 0x242c43884b1121e 0xac4888497097a 0x244c2f4804d0fca) (w 0xcc48e80550bd6 0x146013891b121a 0x263407985871ab9 0x22c463282d3120a))) (q (q (w 0x100434b856b031e 0x243c01c8893068e 0x245424b88710962 0x244c2f487e5120e) (w 0x37bc13080550bd6 0x1bb448580510c32 0xac4888033123a 0x12f4414804d1032)) (q (w 0x9c48d8001121a 0x28d41698ec280b7 0x14a429888b118ca 0x18646f7826100b6) (w 0x17a42f5891300a2 0x224c026881900aa 0xcc48e86ed0072 0x242c4148871121e))))))) (q (q (q (q (q (q (w 0x243434b84bd0962 0x246c0008915120e 0x125c0158911004e 0x21c404a806e8067) (w 0x11b422484970056 0xe6019810b123a 0xbac458818f185d 0xafc12b404d85b6)) (q (w 0x298c590856f0526 0x39244f5872505b6 0x30d4458818f01d6 0x125c0158911004e) (w 0x1a4400089150d42 0xe448788710196 0x241403782810066 0x1bfc3a781d280a3))) (q (q (w 0x1fb47ad80e50e1a 0x301426581eb0132 0xa0406586a10802 0x306202ac4ef0dda) (w 0x22c44278a370d72 0x61c0c7819905fa 0x6e402682bf00aa 0x14448e86ed09de)) (q (w 0x241403786910196 0xe448783e510e2 0x233c48384970066 0x9c48d8001122a) (w 0x122a019c02b1222 0x3bb435486890bd6 0x2cac4588a81146e 0x17142c485eb0846)))) (q (q (q (w 0xb1c1618ae51226 0x1bc04a80cb0372 0x13bc3448871120a 0x245448b89070892) (w 0x244437680330002 0xe6013891b0056 0xcc01c8a2d1219 0x65c16484848073)) (q (w 0x118427185191126 0x1bc14083270bd6 0x2b944828ea51226 0xcc0008c3d0a4e) (w 0x242c013891b0dda 0x1284487843b0956 0x244401c84a7121a 0x1a9a013c8710056))) (q (q (w 0x9c48e86930066 0xae7ba856c804f 0x1592019c4a11089 0xf7a01cc3fb0a5e) (w 0x40437a404d8686 0x1460d082eb0aaa 0x47a02ac5571ef5 0x99a02dc061018e)) (q (w 0x1554668405d8d5a 0x1b633a8c1080c3 0x2c02039c0fb1259 0x1fe34487c9107e) (w 0x13ec03f873d0295 0x216000898880ff 0x3962044c2811b5d 0x152c469408d81de))))) (q (q (q (q (w 0x1bfa047c0e100ee 0x19043b6837d068a 0x1b2432e86ad1f12 0xb7416f876c812b) (w 0xc37f872101fe 0xc043348b128007 0x25e22a84530866 0x28ba04cc0670d81)) (q (w 0x250204ec4bb0a16 0x2282052c06f13ba 0x8f41408079032e 0x2cb424881c300de) (w 0x9ac531875f10ba 0xa743c3878b04c2 0x267c0f28b2500ee 0x274c1758c171282))) (q (q (w 0x265c47382db05d2 0x260a058c90f0002 0x283c15f82b513ba 0x21a05cca4d0ade) (w 0x3d52069c5070a32 0x125c4c98311031e 0x14f423488bf00ee 0x10f4215854f006e)) (q (w 0x376c2d340378c6e 0x18dc0698037066a 0x1dc0c78cb8806f 0x1b42ab8311117e) (w 0x1b9437484ab0802 0xdc6b786331326 0xa444c180b70386 0xafc59689dd0526)))) (q (q (q (w 0x1ac00089970b9a 0x65c450868b121e 0x18dc34a80b9133e 0xbf44a0806f0502) (w 0x12ac08f40378162 0x55428780b71326 0x3ce421540b182b6 0xf9c00a40b98282)) (q (w 0x2c405c8a41026a 0x1cac42e889b1306 0x182c11d878d04d6 0x274c1728b25053a) (w 0x319417e807705b6 0x7941b5863711ce 0x2c6487806b132e 0x95c32586ed133d))) (q (q (w 0x234c4c985570802 0xa8c45f80e1011e 0x1d8c4f388211956 0x9841188b990eb2) (w 0xa042e586370162 0x25040f286a100de 0x17a40008997121e 0x376c0e185a48163)) (q (w 0x260c50d8291016e 0x1a2c34a828113ba 0x347437687ca8173 0x39404781c91326) (w 0x1d7c41f82a30922 0x1de43bf870d13ce 0x2841e583c70172 0xb5c11f899f1132)))))) (q (q (q (q (w 0x2c415f82d3059a 0x256447389990bd2 0x1a8403782810c6e 0x265c487894103ca) (w 0x168c4ca408f8002 0x70c36982811c02 0x31a2050c2bf051e 0x81c57188ed0556)) (q (w 0x1d7c3d58147159e 0x1c8c394873713ce 0x1ac25581230e4a 0xc4419689750b9e) (w 0x14344c981950142 0x30044ee823f1306 0x1a844738999057e 0x138c000899703ca))) (q (q (w 0x38044ca88a1007e 0x1bc4a0828109ae 0x95c373403f921e 0x1ac460b856f17b2) (w 0x2c64ca80a191ce 0x38044ca803f0141 0x2504037828109ae 0x2846f4403f921e)) (q (w 0x1bc28d89831636 0x1a4c28a82d71282 0x135c6ab898281ab 0x35e349806f0196) (w 0x2c206dc2d70141 0x1bc14080d71206 0x265c188890f1282 0x18645b140b18002)))) (q (q (q (w 0xbc414986590b5e 0x26742e680b1057e 0x298c402803f140a 0x1a843c3878b01b6) (w 0x35c481899503ca 0x243c4a0806f0502 0xfe00089970622 0x3bd41c683c7010d)) (q (w 0x239c6008a0f0d62 0x32ac45f8acf05b6 0x28140f286a1007e 0xa0406b8903132a) (w 0x265c188894100de 0x2654050890f0002 0xa0418880d71206 0x44cb890f00de))) (q (q (w 0x15bc4cd40b19282 0x22fc05883c5071a 0xfc5678cab05b6 0x794350806f0502) (w 0x44cb890f1282 0x53430385a2807f 0x4fc34180070656 0x9740be82b91c16)) (q (w 0xbe416b8c01059e 0x2d8c1c6899b1e76 0x2c9445f80e10ade 0xa044738cab0546) (w 0x25040f286a100de 0x1a4c0008997121e 0x1fc6b1007e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,144294014114227627264418196650797851262980),(2,1080987619117236381),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,16174153800),(12,1035951623850614984),(13,3813808564807951136572150871303575201181327385),(15,14496530534),(17,3984960646211910934569),(18,917576),(19,40),(20,102763306875732796166021188),(21,2596388617443576016437586547621908),(22,5131999341297973902823682334802054),(23,116561655931021),(24,562197647966791730944219014152751562432537),(25,240188780588128432159266676761),(27,51180065053426944919044723951062818841),(28,871548477452536442068228825167),(29,1139543211977121992),(30,16107970779),(31,1396254987067768857),(32,886458763716739102561779728391),(33,20771479608898340068388040859938267161),(35,4279880608632740632390174188421137),(36,31133566345106709893292054),(38,1022571721710216170903888797710),(39,126457260597391),(40,118208171581587),(41,67102725648525156399825031),(42,7637807818416556523665),(44,123159798644832),(45,84628054328772926644600837),(46,8458074325400159676511986035105811),(48,1085485719240327327),(54,1130533264211607716),(55,52),(56,67),(57,255042247670882120309248696351),(59,963857185367072791),(62,72543851202621595796611217),(63,2596457940876739407581917187571724),(66,14227914836),(67,131956026753228),(68,93091568137790504435097629),(69,2535519096039289704697708442468372),(70,84628054247701536282148871),(71,4807498117286873609254919933075481),(74,10491759857597433780308887572112454427439782714996846924761553499418853380),(75,34714455187538037917233338292871699100523579883524),(76,84628054328772926913060881),(78,123709353992351),(79,2150158270771006118239077379776518),(80,1139536614168952918),(81,76472970769809780983111705),(82,11364158167010045820953),(83,123159731503188),(84,309511608144956658305802092552),(85,604183051560720600715033223315),(87,131954885132372),(89,16376406231),(90,2596405950115504678759645254516744),(92,419265929660635540585898258336905012092953),(94,14942245541958624911366),(96,103367511445551387431854102),(98,72543740499637508886487197),(100,9298127404177554374686),(102,16979599447),(105,1080985420899664029),(106,11364333877769089499161),(123,14647106643980540108804),(126,103366625961301252696891399),(133,16979255381),(141,16913277052),(148,12617996333166656675859),(153,594280740282951134638903648413),(156,1393940870750412935663588772933216773517549572),(157,106393699950458326357770272),(158,106390194929469984247898137),(162,17614238568165740544017971682778382365),(168,470474342650882534234549002381),(172,1125953239532625974),(174,1393940870750412935663588772933216773114871812),(183,1139528917520589001),(185,118761483698260),(186,1013431976714764445),(187,63140865368410444705311086503610523673),(188,12138371980050819481620),(189,544759813907196506535418372228),(191,9335047913376740253780),(203,11363757328498918924313),(205,713087618361816311629506379800),(207,2596428233036138033111004285665297),(209,1139528367697264668),(211,123708548309137),(217,9335137994715539505340),(218,1139536064346128471),(220,316950432567985021336018133017),(223,8302007728900068868255),(224,80273342496881),(230,106692426510489276461580348),(232,8302021240249243664543),(234,2089306092920309132497576909807638),(243,5111736741454885917758870650167321),(246,562195321675817293192200774836860364439592),(248,2150158273491089243907087965470759),(256,954873078675611673),(262,3910993503941141299230),(264,93393320049403090404974596),(266,139104395698338),(267,8855337954478413062225),(268,990909030104375492),(270,102763306790158905553362969),(274,89464532510089730620424200),(275,37782916756040584928862237),(277,126035239624308495621701677),(279,1099008066820260017),(282,138546787311701),(292,11437512780695877312527),(293,170159794741748499914795756004939950899208),(294,770029838001851637697752670233),(299,1139542662087033020),(301,1139544861043294370),(313,72845897996400045136781460),(314,72845455265533977341075596),(319,1085485718569214109),(321,257520847869503565512575205384),(323,262474421489152474352848510994),(324,2150173128771892709854917366718489),(331,2596457942085776020266374077382676),(332,1013431976446238880),(333,71946574860353840919886549875855400968),(335,14020102025498287898675),(338,3726625148993387438105),(340,267915721892509537641014176775693528544831823258206212),(344,871548476862200092165044174879),(346,1139542661952872654),(347,132506051010750),(349,60450460408816211336028227),(350,8892344074405139898569),(358,103915527094429),(360,8449532134196792926344),(362,10470203527),(364,1031445275377049801),(368,9003002018649834405909),(369,53500944979185885357678734),(371,860291443549528221),(374,8191196629828961018006),(375,58654294939653462651035739978771669001),(377,46528091514915948631836379312331939865),(384,30225949719762040749342724),(386,138546787295253),(387,213861857525859),(388,887298196832829572),(390,11474271144359921614856),(391,124804368744580),(398,31133566480215799031472148),(402,11953940565911115702276),(405,15436906723),(410,1031444175731146949),(411,954875284611965060),(413,1026937276696404100),(414,1085471976418680977),(423,31435871735624142365597703),(424,495202312986999510088120868889),(426,954848891298914397),(430,1531272257522393141),(434,1035941177416278150),(435,1035947224730230935),(439,11437373169107428777991),(440,4949472509238775234879742398357636),(442,54504919585414888494128214616442478662),(443,1126031863674814670),(444,1099004218327990404),(453,6443139096),(454,14698397855),(455,11400619292548458135574),(456,1139548160853319900),(457,2596440612436493993450895095078934),(460,15053020595190753755202),(461,139103322144792),(462,139104395911375),(467,16777994303),(468,1013430327178879111),(471,106390194929471083827011616),(472,63145469524914422841368397206182887501),(476,1207024624592855044),(480,1099004218328096973),(488,1906764406486890507193261574201352),(490,2048741269480584727788373781192724),(492,1531277205459083284),(500,17614238573113873849913672600012554271),(505,10330613570575056158737),(510,106692426510474429296189460),(517,66497450955877259135819916),(518,8892344075504718643407),(520,119302783664200),(533,131956832190683),(540,19607837123399689938582485279038447638),(549,10779756630519066279875238405321336348071161905156),(553,12544200349672429617172),(555,41875225674209645930340890209701494924),(557,31240913386210107012432263249171464682584049631236),(560,120960709206212),(565,9261364524272049627284),(575,232759326963731751916120752148),(584,89464311009554755215458329),(611,14499438108649850052614),(614,15385147559110341468186),(618,4482878044082744748514611005898892),(619,963856087936049173),(626,316947712484904400320446332948),(630,316941969718276802062240178201),(634,871548477452536439868466921501),(650,139104597278877),(657,1135030266232471708),(659,131956832166103),(666,103367511418528140332621849),(695,16980238526),(701,68916151127278820704722974),(711,240186967199498089407105515551),(719,73752924623199419309072544),(721,129757741613220),(729,19608405122490663825724948915696222233),(731,4868332964281059952614886513688712),(735,959346993972412502),(736,174245343525695838983214428212186218528788),(740,103366736641765695759507487),(753,1646704),(754,316950433158348394484891820073),(755,695755551375809803273168797718),(763,277331515939669825596911108140),(764,1966243),(769,139104395714722),(774,139102986543277),(776,139102583947288),(779,886400735609443500039457857577),(783,1648379043718479918),(794,1080995317645164718),(796,319424197616734829433634332713),(798,12618126937555850543126),(802,4722929481207282835485),(806,13489569816),(814,14020102025498287898684),(831,37782178881774034973245469),(838,84628017435285879810891796),(871,65968618583419216146528560072083316754),(874,109957673066583),(875,19275895244974200466237708197312012308),(887,626469297182814283415617650844),(888,1080990367828746281),(889,1751936540138848260),(891,1769950938648330244),(892,1787965337157812228),(893,126035239624308496091488292),(895,1823994134176776196),(897,32154463439131367859401997353390191127631898181664),(898,257522661258232982507327135769),(899,316950432383517580598922616852),(900,7449862207),(901,129757741859012),(902,3547445),(907,15089778950056423038980),(908,3514641),(909,1751958533056086060),(910,262474118076930293647676858374),(911,11363649245956488470569),(917,3514649),(918,3547417),(925,3514653),(927,2596457949339663019896917323284540),(934,8265145769249180598430),(939,63145226135999178799948865207364329545),(943,3481897),(945,3547433),(948,1783483730447679532),(949,14942340130748496445506),(950,1819512527466643500),(957,2531609),(961,115154169283443240294711316),(967,3547447),(970,3252549),(974,31133566511758590756855849),(975,812120101421584155593287475208),(976,1026900988382969956),(980,1139534415615606868),(981,3481929),(985,38094991692897557402730144775817828058288905273394),(986,14610298737421724516418),(988,900800198816596040),(989,954843394345042004),(992,1013430327111753888),(993,102762974726248130400378900),(1001,138000387637410),(1003,1085493419445952708),(1007,963850593599782998),(1012,3514721),(1013,80273342496822),(1015,1035908187637710950),(1016,80273342496792),(1020,3481957),(1023,255046176679795866753950859272),(1026,3481959),(1029,2596428234849711257023324615229513),(1037,3481969),(1042,118761685917903),(1045,309519165997544756919897989124),(1046,86867257516055),(1051,419247152002633912475140212972383449022470),(1057,7933032301282316247190),(1060,15369773271),(1062,38690238422648848235536425),(1066,11363757328498919055401),(1072,309511608144956658305802051592),(1078,16980476092),(1084,6247608631151459093943436681060393),(1096,940873120095352198416634126396),(1098,33249260523575288963399721),(1101,84627943648308485461057558),(1115,262474118076966323544475885574),(1116,84628386433217748785111057),(1126,120960709206164),(1128,122060220833942),(1129,8855437049066599735446),(1130,132503768916113),(1132,124825059259460919339827222),(1133,1022569606016082725675769102377),(1134,1035950523533221990),(1144,139104597156028),(1147,309514329519489540355665600537),(1148,343040685466027991641699281211697637982344),(1149,1032473428561973812063675949092),(1150,115154243070420634778779670),(1151,217895582757038166813528195080),(1156,8855450585157538005193),(1164,107599010140683813456879657),(1169,232759326963664201220714864660),(1173,287228688692211925017509961747),(1174,255042247670882120309248696342),(1175,2596428233036211752533305183117332),(1176,2109625641027444592700024500305942),(1178,584376917884791657619460227261),(1181,8783169758512061568340150718996521),(1197,19275996696640531701615911960748261396),(1199,93394057986749173678776356),(1203,61964864639088881522802824),(1205,1843413),(1208,2596388618047743746819472662667286),(1229,981902380337037398),(1244,11363757363134139375652),(1248,31133566480215799031472153),(1250,1013431976446304413),(1255,144296839413380026924446053385247345811476),(1257,12819202210),(1259,232759326963731751916120752136),(1261,107598198429891477224464425),(1262,11363577188362450542617),(1264,3383639),(1265,15089819494550180372486),(1267,3383607),(1268,2547993),(1269,2393542229418190921537392270819348),(1271,3416445),(1272,2535588436701306430498064354770969),(1273,21270183535851542844599138460688384080),(1274,21270183535851542844599138460688384032),(1277,16912449632),(1279,1139536064413335652),(1281,11437373172956055117855),(1285,21270183535851543029125133690326450256),(1286,123709353615517),(1287,16980476124),(1290,56494542842844045061542538519756570630),(1292,105014904504479),(1293,11363757332347545362452),(1294,119302649348120),(1296,139104597278908),(1297,1032480683002357733374919475260),(1299,2109588500407897883215809248149512),(1301,2072792),(1302,1769685),(1306,16779034783),(1307,16778977439),(1308,111230030418220847813369929),(1309,2548021),(1310,109961028903044),(1311,3416405),(1313,8449581680389965529224),(1317,73752592536779443454714057),(1318,139104597409980),(1320,3121511),(1321,1139543212245614780),(1323,262470492037476332793191841836),(1325,123705729663118),(1329,3416373),(1331,10367592619970448998420),(1334,621515421257923492424256774349),(1335,37782178872765186451062813),(1337,316941969718299323909473042461),(1340,3514709),(1342,1134960438653132824),(1344,3383655),(1349,703187724824897537175839735820),(1351,316950433490362739825284718617),(1356,954873078675611672),(1357,84628386424209449347653654),(1358,6896781871368011104488712401494036),(1359,76171218997757654090457127),(1360,1745097),(1363,21269757543346214365297005674463756296),(1364,21269940102364714622300837407023693832),(1365,21269757543346214365297005674597974024),(1366,16980492510),(1367,232759326963785807757710770198),(1368,12818235422),(1369,109960826789897),(1370,32039670540121858879045636),(1374,126035239624321692378751036),(1376,21270183535851542438748247541600976928),(1377,11363716799950899028004),(1381,1035913683048079393),(1383,11437512784544503603238),(1384,8296198800915111078599154133573652),(1385,3514711),(1388,555399311443244057103935836927168652509209),(1389,102762273731957281459183645),(1390,21270183520993844115684454984462073888),(1393,812122821762973238486863740936),(1394,1876184),(1396,3514697),(1397,871548477895258297637697462297),(1398,1080989263283986486),(1400,134155788198051),(1401,1761493),(1405,911162559152462519629991223337),(1406,32702415023542671729326757736682542253991788879876),(1409,812120101089506725772176596997),(1410,1130525566757953671),(1411,132507124498513),(1413,693273021577825671729526317081),(1417,114852675792889672658165829),(1418,812122821504678280811744927752),(1419,99136086609449551411879961),(1420,31133566376633007601950745),(1421,11363577185613537116185),(1424,16980361406),(1425,2535581005434293326934769056317472),(1430,93095184168065989614420023),(1441,900799097895395409),(1444,2596388617443576016437586547605512),(1447,9298113844446847803421),(1449,871548477895258300936769675344),(1450,995412629462950021),(1451,13134545706772720951337),(1452,4462598103105616735667037930619016),(1455,107598235323386772274356229),(1457,16980492478),(1458,86867257270295),(1459,103366958002694579468787734),(1460,49020961637157307526595834805215182854),(1461,93696104915636158239940630),(1462,15089733919008555704326),(1463,2596457943596933294795655662010397),(1470,138552828133500),(1472,8191210140627843006487),(1473,89464237222577360865640473),(1474,114852675792889672456642605),(1476,13614165527149926465544),(1480,89464680084040120937947153),(1481,132507124736176),(1482,2292130184724220264900957787332628),(1483,812120101421584147895967621137),(1484,89464679944432381115809817),(1485,108203214782563847118676038),(1488,841837009926003066741801500692),(1490,103064763441275221303656456),(1492,1013430327178879174),(1496,8376892688969730191000593328693289),(1497,871548477895258297637496496160),(1498,16779059359),(1501,39713282814691634527534510238354243622),(1502,287233222348656069942127542292),(1503,940872213290279999756806357052),(1504,8302007727800557576352),(1505,767558491469035524589986586649),(1506,13171371602989692387336),(1510,8892344072205848141984),(1513,124825059259460919809728537),(1517,8855401035659521876039),(1530,1071961176597168290),(1533,8855337954475728314409),(1534,871547570758171731095340711961),(1539,103366958029716727928602697),(1541,16980287645),(1543,227807566732794247322431291400),(1545,999894786331918495),(1547,139103590408354),(1548,102266460979345),(1549,14647012062339038109700),(1550,123314603042287727034376258),(1555,88514310144016),(1560,3800421132487614603289),(1562,16980304031),(1566,972895731106570441),(1568,12618036865012607426579),(1571,103365905481887),(1573,871548477452536442068228743200),(1576,84628386370159656816549910),(1577,88521222373392),(1579,15369691337),(1581,8043748802220925706402),(1584,114852675792886372512530491),(1586,103365905473693),(1587,316950432235930103465864568852),(1588,33853833920188962826453008),(1592,120411020517574),(1595,108207678867607536974618697),(1597,28413003779754060390014983),(1599,1135029716073283614),(1600,11437841578103627202598),(1604,122609975345182),(1606,812120101089506725772310945817),(1608,103367511432038939214684179),(1615,2109588490735310581555671108583432),(1621,93696104699460626340372505),(1625,1085489566859911325),(1630,132507124506786),(1631,8892344072205713907872),(1632,1085471976418697361),(1635,106393183302011025042898976),(1638,131957436235919),(1641,217896187293743957622208512008),(1642,1004420928631373854),(1645,11363757328497979400217),(1647,31133418915280303409061913),(1650,999917328869679127),(1652,2596388618048038926244901134958600),(1653,1134960438653132854),(1655,108202698242201285109932073),(1667,2150098843603716459575852614696964),(1668,1013430876934627488),(1670,139104395894989),(1673,102763306749625409193877529),(1678,3456759802610970293228846808983953707041439748),(1679,139095066730520),(1680,84628386437713650757304337),(1682,6287839163020074151458660036100118),(1683,108207678930658481849253926),(1685,1076486768202145926),(1688,111225898279992691584786471),(1689,9224453027223007903918),(1692,114852565071885135562563644),(1696,103367696007569365969592342),(1698,569517707998579934010404946054),(1702,16174932127),(1705,972895731307823254),(1709,3813588059840100953665745196412329075820142596),(1711,93700532670168592602800169),(1713,139103590539426),(1715,124523196739434889154707464),(1723,8892344075504382976160),(1725,1040455223679312073),(1730,990910679573217413),(1733,89767464981836323879518256),(1737,132506050748575),(1739,999895335282401430),(1741,8117540287063193264261),(1747,132506252337342),(1750,68010047279112320812572822),(1754,130856984756383),(1755,132505044238495),(1756,725132322403459095),(1758,16980345020),(1761,2924853),(1765,972895731106570390),(1774,7261949461331324320545016308752457),(1777,252559716987521837668862312452),(1779,119302783664152),(1780,1026938368556441637),(1792,11363649242107862130708),(1793,107598678076772488547999780),(1795,954848886466486293),(1800,119687567288493311217205314),(1802,309519165702428380786294431785),(1803,11437373172956055117849),(1809,11437445230550093045801),(1812,84628054139606348930883592),(1814,309519165997544756919495245870),(1819,124825059259460919339827225),(1821,85772041625732),(1823,2150190453584401461496005454520324),(1824,108202919607636518030991401),(1825,4103511359879034376757657827126801516070387756),(1827,108203399286036679835312166),(1830,871548477452536443168008896585),(1831,14647097636781151133702),(1834,6004321182859828938078344638955526),(1839,88521222914078),(1848,14610330271413866733609),(1849,119688268305299409180672066),(1850,27038962371691806019827908198121344988148683292676),(1855,886400735498763035595321565225),(1864,1035947774888738918),(1868,21269757543346214070117573646639931417),(1869,88517128732700),(1873,1085493417432424612),(1875,1139548160047816861),(1876,46732868493333),(1879,123151745458197),(1880,255046176163273525740431646761),(1882,72544035679055238495723670),(1883,10469679125),(1884,1026875696326549525),(1895,911162558709700142109169156143),(1899,16980386007),(1900,332153642592847408989479809626323076947988),(1904,84628054391816724827807751),(1908,2596428234849711229998977534656534),(1918,8892357568158705664157),(1923,39713282832025515455812407327766315088),(1926,3456776136663468934723753534793701462294863894),(1932,15436013655),(1934,702630267588354072),(1936,262474421489161483201370275844),(1938,31133086873891925379137543),(1943,38690238422648847765676061),(1945,812122821504678280811744927751),(1949,16980222140),(1950,103064911087296948547690516),(1951,1139544860907716636),(1952,15369773257),(1953,16980385993),(1955,8486484173537817460935),(1957,86871553228933),(1959,93091567993669817861308421),(1961,123151275712597),(1971,4949474987839121394242693149343949),(1972,16980386005),(1975,14294974518),(1980,139103119523870),(1984,139102583947318),(1985,14905446626656480772125),(1995,125909249589380),(1997,2596428234849711257020574896226326),(1999,102762974726248130400124947),(2000,125908377215139),(2002,871548476862218111511826128927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570120 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x186432c85cd0b5d 0x8545b18293133a 0x28460b84d7057e 0x298c402899501aa) (w 0xfc3c3878b049a 0x1a84037828111ce 0x265c487894103ca 0x1bb414b403f8002)) (q (w 0x69c4c1899309de 0x217468e82a71542 0x994089810f00be 0x80c1028b9104d2) (w 0x12444ba80250b9a 0xfc4cf89591332 0x22fc567877f0ebe 0x279c15180e51956))) (q (q (w 0x1a8403782810ef2 0x44cb890f03ca 0x1bb404b40a19282 0x3d04208899309de) (w 0x1ac087897515ca 0x13bc22940b18226 0x125c20889930196 0x25d41808ae51e82)) (q (w 0x1b24376819c81ab 0x13bc0ce40d78292 0x12a409180d709f6 0x264c2558ae281af) (w 0xeac4c18325013a 0x27406580d6813b 0x1eac15382ad0556 0x1e5c3a4873b0e56)))) (q (q (q (w 0x306c38a80750de6 0x266c1d580d5038a 0x9ac42e81a500aa 0x1c3441f80b1040e) (w 0x17343bf875f0d16 0x22fc16d838d01c2 0x7244ac8acf1956 0x3bc0508de90396)) (q (w 0x1de44f382a301ca 0x243c0f286a10502 0x29e44a08001132e 0x1bc01f899f0f02) (w 0x173405882071ce2 0x1d7c01f899f0d16 0x20fc3c08a790efe 0x306c0e58de90e1a))) (q (q (w 0xa8c07780a10392 0x265c0f286a10502 0x243c3bc89e70002 0x26644ac806f1282) (w 0x19541de85a280eb 0x81c2fe8261013b 0x36dc2e7806b1336 0xe3403a899d004a)) (q (w 0x22fc05081c31bd2 0x1d7c5678cab05b6 0xa043bc877f13ce 0x25040f286a100de) (w 0x1d60008997121e 0x36dc3158b931335 0xb6c17e8b2d071a 0x1d40cb88a10342))))) (q (q (q (q (w 0x1bc140803f133e 0x272050c2611282 0x25ac4c9409d8bfa 0x1b1c36689830ac6) (w 0x199c17e82bf13ba 0x17a42ff85af1432 0xfd432986550c32 0x1a2c0f286a111ce)) (q (w 0x265c48780250b9e 0x65c45081a10002 0xa0401f899f00ea 0x27bc4ce894100de) (w 0x2c63c588050f0e 0x161c2d782450c3d 0x323418883430b4a 0x1eac40280b106fe))) (q (q (w 0x203c0508e230f16 0x25640e181c91836 0x265c2e781e50d42 0x243c012806b0002) (w 0x1a544a0806f00ee 0x9844ce8ae5092e 0x279c54082a88143 0x124414a8759018e)) (q (w 0x25644cc80a11372 0xa0403a88550d16 0x173c037803f133e 0x44cb890f004a) (w 0x242050c94101ca 0x264c42e82490806 0x4344b58cc11a3a 0xa544c182bf018e)))) (q (q (q (w 0x26644dc8b1b0522 0x1d442a868b12b2 0x267401f899f0502 0x1d8438c80e500ee) (w 0x1d644f38acf05b6 0x942e7806b040e 0x243c4a081e50d42 0x2460378001132e)) (q (w 0x17f426083350b45 0x36dc659899b0a96 0xb6c04881c3071a 0x81c3ac89e7159e) (w 0x1a844738ae50142 0x1d40cb88a103ca 0x1bc140803f133e 0x44cb85cf06d6))) (q (q (w 0x1dc487802500d6 0x1d62048c99d1282 0x37a45c189b911b6 0x215434581e5132a) (w 0x3192050c90f0502 0x31a445f823f059a 0x264c09083f3031e 0x2664572896b092e)) (q (w 0x65c450885511ce 0x1e2c3af820704c2 0x226c4c185cf00d6 0xa04151878d0e56) (w 0x28404881e50d42 0x250401f899f00ea 0x940378001132e 0xd2c64640d5921e)))))) (q (q (q (q (q (w 0x22fc3b980b10dee 0xfcc05d818f04de 0x264c105811f0242 0x2b944b580d5092e) (w 0x226c0e482611306 0x1eac3958491040e 0xa8c3c5878d0ebe 0x173c03580a10122)) (q (w 0x7943508959004a 0x1d442a8001132e 0xfc4cf89410502 0x2e2048c06f121e) (w 0x994188809509c6 0x12441038ae3051a 0x1e2c4f7875f0f56 0x7944ac89990f0e))) (q (q (w 0x173414088550d16 0x1bb40358001132e 0x1b9204ac0bb018e 0x19ec2c388091a4e) (w 0xdc130822f0536 0x22fc08681a1011e 0x2b3c65582a305b6 0x22840f286a1012a)) (q (w 0xfc4cf8075032e 0x17344a0806f0502 0x1a5400089970122 0x362a01bc90f00d6) (w 0x39c43b48b990c3a 0xc34151408f8b9a 0x7240478c1b0143 0xdc50d82950586)))) (q (q (q (w 0x1ac4c986ed0802 0x266424b84110976 0x265c0f286a112b2 0x1d442a868b0002) (w 0xfc4cf89410502 0x1124048806f121e 0x12ac04a811e806f 0xa04151878d0e56)) (q (w 0x44cb81e50d42 0x143c03e409580d6 0x21740d580951326 0x65c4508b9904d6) (w 0x18dc01f899f00ea 0x1e2c3af80370122 0x1a8403782810546 0x265c487894103ca))) (q (q (w 0x2a844ba40958002 0xdc5724095812a 0x72460d808e806f 0x79450d82950586) (w 0x1bb414088550d16 0x1afc04740b18802 0x67441084050c8e 0x18745cc8b950ec6)) (q (w 0x2c422587491ce2 0x1a8407580e51836 0xa0442a819703ca 0x72416180cb0b9a) (w 0xa0421c84a91636 0x25a047c1e50d42 0x28fc4f7872b011a 0x2fd2046c7870f1a))))) (q (q (q (q (w 0x319411f863504ee 0x22fc070820d00aa 0xa8c42e8c5305b6 0x2340cf8acf1956) (w 0x264c37684a709de 0x72404789751e82 0x2940658b1b057e 0x239c4cc80371306)) (q (w 0x265c0f286a112b2 0x243c42a868b0002 0x267c03a81971142 0x25040378281007e) (w 0xde2c880910c6e 0x2652046c0c71e9d 0x1da430e8895006e 0x25644cc8c1b1ce2))) (q (q (w 0x44cb809110aa 0x1a2c4dc890f011a 0xa0403a803f133e 0x265201fc94100de) (w 0x260c01f8049012a 0x1bc00089971636 0xfe03a890f1282 0x1bc01f80371bd1)) (q (w 0xfe0118874806f 0x1d6042810b132d 0x2422047c4b31455 0x10bc68940918812) (w 0x35ec2154095893a 0x150c2c18d770122 0x29632f8e46812f 0x30f200dc4a10035)))) (q (q (q (w 0x2ca058c43b095e 0x153437140b98d2e 0x12403740d58d6e 0x21f4000898901d6) (w 0x36e4f48c5081af 0x3ac140818f0546 0x21246f3806f130a 0x79406b898702e6)) (q (w 0x11b431b8017121a 0x5e00089890d42 0x22f44718cd51965 0x376085823481af) (w 0x84c16984d502bd 0x38e533811c81bf 0x1a445318a3f1539 0x3fe0b38ace81cb))) (q (q (w 0x3e60f180f90545 0x3fe14080ff0545 0x1152080c1c50449 0x1c3453c883f1a72) (w 0xdc43f41058f02 0x225c164894e820f 0x43e1328ece821b 0x2502088c4e90289)) (q (w 0x22a03bcb6500ee 0x65416480c301e6 0x45e0f088368227 0x4665688ee116d9) (w 0x6e25085350035 0x27845408b9b08ed 0x496297861b069a 0xd92095c40116a5))))))) (q (q (q (q (q (q (w 0x4b625a8ba90752 0x12342be8a6d1e8d 0xe9409641318cfa 0xf1422b412d8002) (w 0x285209ac523005e 0xee209bc6911c9e 0x173400f41418e2a 0x1e0038f4a803f)) (q (w 0x25ca0a2c96b0735 0x41c08580271862 0x21240a2896b1e86 0x52405989fe8293) (w 0x358a059c69312d6 0x2cc00089ad11e6 0x52615280268167 0x5240428049004d))) (q (q (w 0x51407580b312d6 0x242c4e0897a8297 0x36b20a6c00112e6 0x2c6425a80e105b6) (w 0x164401380a30092 0x52c04288bd0352 0x3d0c059814d0292 0x3a42051c14512d6)) (q (w 0x30c430840b38002 0x5160858973010a 0x19f435983351269 0x17ec52983910cf6) (w 0x42c3d48145036a 0x28c7a18107004e 0x150c4e98b20828b 0x51676b81448293)))) (q (q (q (w 0x52e7038eb710f9 0x17e4288860d0291 0x4b40434149828a 0x5140518f430292) (w 0x52661880268147 0x3d0c4c18973010a 0x5367b480a30c22 0x28c308810b006d)) (q (w 0xde037814d1ed2 0x39fa051c0f308fd 0xb74501410b868e 0x53e3558890829b) (w 0x54e38182b107d1 0x24fa0aac4f110d1 0x2d3c456415799d6 0x4d40af415b86aa))) (q (q (w 0x31c02f88fe826b 0x57e5a1821680bf 0x22f2014c02901b9 0x8a0b3c9850a62) (w 0x3d9c05941698bd6 0x5bc0168c5a8167 0x8f2016c35b0876 0x274c17e417184f2)) (q (w 0x13dc0ca8ac082e7 0x1a84000899682fb 0x15342a880868313 0x5fe28d817e810f) (w 0x6361b581c10049 0x6763ef8af30676 0x235a0d3c86f0611 0xc2400087ef1862))))) (q (q (q (q (w 0x6343dc81a7033a 0x178c19b418d804e 0x1fac61885be833b 0x443787ef004e) (w 0x6341848fa10f72 0x70434a8af1033a 0x6220c6c18d0612 0x107c04841898d46)) (q (w 0x67606681068123 0x3720d3c2011531 0x87406e4095812a 0x6d634589b88363) (w 0x17220dbc4b91781 0x12cc04b41bb8932 0x6f6349825a812f 0xdda0a7c689029d))) (q (q (w 0x128c63d41c78002 0x74e3508638839f 0x185a0ecc49f0f3d 0x1a245d041db8b9a) (w 0x226348808883bb 0x17da0efc49f0505 0x173408741e38bb2 0x2ae05680aa821f)) (q (w 0x2ec2056c4a303a9 0x127447b41d58b9e 0x6e625381b883d7 0x54205ac52f0169) (w 0x6b403e415185ce 0x49634f812480fb 0x1d5a095c4a50255 0x153c09941ad8d12)))) (q (q (q (w 0x7be0d28b588267 0x7b2059c69d0165 0x1bb456c41ed8d3e 0x6e34f801a83e7) (w 0x1702001c8770005 0x12a40ae41f58d0e 0x4e6253813882bb 0x6360c6830f1f2d)) (q (w 0x1fc40e082a50049 0x7dc0c687a083ef 0x2bcc3dd418d804e 0x30c43f5418d831a) (w 0x401287ef004e 0x6343ef87f10382 0x7414a418d80de 0x1bfa00ec0c7023e))) (q (q (w 0x256a05ec0bd1f3e 0x3cf422a86710cda 0x22120e0c1cb0d22 0x2c0c641f78002) (w 0x4b4005c0150022 0x12d414c8bcd1aee 0x17f419885a28023 0x23040758048802b)) (q (w 0x7ee5aa8d9a83f3 0x7ec638850702f5 0x30d44fd417b8162 0x32ac2f581fb9182) (w 0x1a840f2824d0046 0x2b944a182811342 0x268c012802700de 0x125c0fec36b0002)))))) (q (q (q (q (q (w 0x12a405341ff9102 0x29e44081ff12ee 0x44d180231285 0x25da100c5eb03ff) (w 0x261444084a31542 0x29e05389931ea6 0x18643378c810dd5 0x279c5408e4119de)) (q (w 0x354a101c1e50d42 0x80402c42099a8a 0x80621d820880b3 0x32ac4f4816105e5) (w 0xdc49f41619196 0x75c199806c806f 0x30c44a7406d8c16 0x30c44a64209937a))) (q (q (w 0x218c0338e288417 0x19e4bd8885118a 0x42e442810b10f5 0x2220a6c14d0061) (w 0x32fc005420f8592 0x7445e6800a842f 0x6fe25681a9037e 0x12b45e687c1042d)) (q (w 0x10d40468d5a842f 0x2a10dcc070ce2 0x24210ec1d10a92 0x12e42c1857f09fe) (w 0x151c29e800a843f 0x1320dbc1b7043e 0x34ac246404d8c36 0x1b9c374867d160a)))) (q (q (q (w 0xafc05b8134843f 0xc440178a2308a6 0x3e92017c4ef147e 0x14b4266413587ee) (w 0x896300800a8443 0x8be6d3838d0015 0x8c61758555043d 0x390a0f1c1e903c5)) (q (w 0x8ce27384f30d86 0x53c3da85ef0cb9 0x63c446414f9ce6 0x3a9c00542359196) (w 0x17e43588d630a4e 0x8e62a6800a846f 0x1a6429388f10015 0x6a11dc5f91ac6))) (q (q (w 0x22f40b3818f075e 0x2a6a00dc9851316 0x1064005416781d6 0x35606a800a847b) (w 0xb7c07e81291bc5 0x4a61a58f3281fb 0x30d44618237111d 0x14b409b87b4847f)) (q (w 0x6b40948135026f 0x4a6277835d0256 0x312a09acbb302a5 0xec4790415389e6) (w 0x46608c81f28483 0x7c4161852b0e7d 0xd1c2008d31116e 0x17437941f18692))))) (q (q (q (q (w 0xc943cb871b060e 0x2e6410282650392 0x2bec03581f11706 0x1761a483470802) (w 0x7c62ff807902e1 0x31820f9c28110a9 0x76410d42458586 0xb424641d980d6)) (q (w 0x17e421d816f010e 0x206c119402d895e 0x8ce282800a82df 0x4c004800f0319) (w 0x12c02285b68013 0x13c0298364801f 0x614006813e8027 0x36027836706ca))) (q (q (w 0x80a003c00706e1 0x21f2022cb6b19ca 0x57c324404b82aa 0x23ea027c97f17f6) (w 0xf0400540538396 0x22142e5887a827f 0x6f42a6822482ab 0x57e004839d141e)) (q (w 0x2ae005832b0155 0x19d433c8c3d06ed 0x61625b80010d4e 0x4b611e82bd0259) (w 0x2444128131038d 0x24601e85430afa 0x4c6207841b0015 0x24625a80010121)))) (q (q (q (w 0x372c16c83270155 0xb5471d80d90402 0x12c44668d850d2e 0x2ae000843b08c2) (w 0x2442be840d0259 0x263a048c4b50a86 0x262206cc9c709de 0x21f2096c9bd09de)) (q (w 0x8c49f418d94fa 0x17a40438607130e 0x240428a0f037a 0x6f43038086810b) (w 0x138c0dec009141e 0x80628a88a4838f 0x80418e8515114d 0x13c406581c71e7e))) (q (q (w 0x138c0af8af3010a 0x21601386930002 0x21428a80ab0095 0x2f12025c4e30d26) (w 0x35a042cb5700d6 0x13bc0b040d7802e 0x794350827f01ae 0x941b581570502)) (q (w 0x4096815b0c6e 0x63c67440d78012 0x1ba20b0c52919aa 0x68475a41c7999a) (w 0x3ac45e820185d6 0x5860b080a101c2 0x33540c780eb12e1 0xd2c04f42038a52)))))))) (q (q (q (q (q (q (q (w 0x1e3c6af409f8686 0x2c5c2d987af0c32 0x10040b08203013e 0x13cc27386ed00d6) (w 0x56c4c8898b12e6 0x1a840f2828101b2 0x804465409f825a 0x28407080eb18fe)) (q (w 0x32c277898100d6 0xa040ad81a7013e 0x27e09686a103ca 0x56e4c88169130d) (w 0x32c277831d1369 0x55c04f8c5702b6 0x4b406b80d900e2 0x1ca204fc00115e6))) (q (q (w 0x22c08e82c302de 0x27c013408b8dda 0x27c579818c813f 0x7fc4d0404b8096) (w 0x57c0de85e9004e 0x4c24a409f941e 0x155417588430cfa 0x3ac4608e5f146e)) (q (w 0x25dc03580a101c2 0x1a8418e89a118ae 0x268c4a1828103ca 0x4e44080cb0002) (w 0x261427d88a3004e 0x29c04f89fb15e6 0x2c0a025c4e30096 0x3c7443e409f8632)))) (q (q (q (w 0x138c048804a81af 0x10cc21882868097 0x36607080a08123 0x47628c85070015) (w 0x4b616182c70ed1 0x24c04180d30815 0x3802041c00905c6 0x1a445318a3f0f86)) (q (w 0xfec074802a8127 0x1b14589882b0602 0x19a42198431011a 0x27bc22a84530ce2) (w 0x32c3488a63147e 0xb7c669402b831e 0x1fb412281351a0e 0x1c9439689ef0456))) (q (q (w 0x31c14080eb18a2 0x1a2c0c7806b0176 0x4d62a882b681d3 0x27e18c8179013d) (w 0xb320abc0090fa5 0x24609415f8012 0x5e60048c1882df 0x32ca0c6c0091979)) (q (w 0x2477e41bd8012 0x8060048c1683ff 0x852112c0090c05 0x2412d42158012) (w 0x9260048272847b 0x5420f7c00903dd 0x2403041518012 0x5ce004817280c3))))) (q (q (q (q (w 0x5ea127c00904fd 0x28ec5b540098012 0x5ee075820f0d42 0x2ad2128c2811c01) (w 0x19b402085b10686 0x114c56d83190626 0x1e1c400878114f2 0x1a8414080e50112)) (q (w 0x3fa020c4a5019e 0xedc116812703c6 0x29e4545814708a6 0x1e0408287870e76) (w 0x1a44350820f01ca 0x226164818b019e 0x28fc4f787ab0251 0x59471187870f16))) (q (q (w 0x49e200812b0ada 0x5b4110804d14ad 0x6b4122810f02d6 0x206c7118b6b01fe) (w 0x1e3c51f89ef0456 0x1fb43f187e10fce 0x7943488401024e 0x13637686a10502)) (q (w 0xc4c1a58343026d 0x1fa45cb837d0ace 0x1e2c3c68a3f0f56 0x100c03485cf0f0e) (w 0x72400140ff8322 0x1d8c386820503e6 0x5b407a85670fda 0x3fc7118b6b01f2)))) (q (q (q (w 0x173c03484030322 0xe350828103ca 0x1a2c0fa895f04a1 0xb240be40f58396) (w 0x2dbc4de40f98d16 0x2e2207fcacb114e 0x43e087826503c2 0x114a093c1db14ad)) (q (w 0x2e6c22a4129974a 0x1c943918a3f1502 0x4ae607812306da 0x1eac22a80911919) (w 0x4a43928729147e 0x28dc45e409180d6 0x15bc12b4137831e 0x38c16d82bf1642))) (q (q (w 0xa0435080eb13d6 0x3ac06d8caa828f 0x24fc14086a103ca 0x36e4c48137117a) (w 0xa0407582bf01c5 0x23144a3823b031e 0x2512071cc35135a 0x3cec11d8087008a)) (q (w 0x115415f8663085a 0x1c8c51f80e513ce 0x1a4435880010e4a 0x63c0ca823e808b) (w 0xa9407180450246 0x1ac06d86910196 0x11661a86b10002 0x8dc15f804110d1)))))) (q (q (q (q (q (w 0x10644288870476 0x220c4ed8dc310f1 0x379c43a81e50082 0x42368045110a) (w 0x1a4c35884b1092e 0x11609580908083 0x10600086f10081 0x5845a48195113d)) (q (w 0x1eea043c9890d42 0x40c38585a1006a 0x333450581830bd2 0x19ec35486e90c32) (w 0x28dc17580510342 0x21c70380e9117a 0x7940ad82030d2a 0x1004376868b0502))) (q (q (w 0x262c4c78991127e 0x12c424b80011312 0x5e201ac06b00e2 0x3842aa8c6505da) (w 0x5744318c53118a 0x67c07f82bf0272 0x10043768707013e 0x26dc4dd89bd128e)) (q (w 0x270c04840518196 0x1cb43f6840117fa 0x2441b68cee810f 0x19b404389bf129a) (w 0x1c8c51f8a8108aa 0x1ac0918c0f0e4a 0x234c33d859e810f 0x1a5451b855505d6)))) (q (q (q (w 0x231c096870681b7 0x210c31a40e3846a 0x15541758d970dd2 0x1bb408780e281ff) (w 0x38460d80ff046a 0xa0435081e50142 0x38e0c781870196 0x24406d80e11135)) (q (w 0x38c4a48945116a 0x100404f81290622 0x61c152806b00e2 0x40288087031e) (w 0x125c01a86910196 0x79406c80fe81b7 0x253446482810d42 0x21c0c3818f01b6))) (q (q (w 0xd434880cb00a2 0xd624b800100d6 0x1e1c2f4802f0e15 0x38430c8b6b1416) (w 0x3fc33d86a90dd2 0x28dc2aa82eb0342 0x1914441886b10d2 0x1bb470a86a1009a)) (q (w 0x223443a84010d22 0x221c442888b1bce 0x125c2368071006a 0x437884b50962) (w 0x63c0a3402f8082 0x30d445d893d006b 0x32c348800112f6 0x319435c81788083))))) (q (q (q (q (w 0x1c940b34051946e 0x14445d802b8056 0xafc42c893d063a 0x19140dc819f113a) (w 0x32c02089810dda 0x21ec4b9897b12fe 0x12c424b8001005e 0x3a6c430885e805f)) (q (w 0x23040fd80ff034a 0x79405080e101d6 0x268c4a182810d42 0x1ac020ceaf0002) (w 0xbc4408977130a 0x125c25884b5004e 0x3ac050402f8096 0x22d404f80e280a3))) (q (q (w 0x1ac0c788bd118a 0x21e03884ab0802 0x27e35080eb16d5 0x279c4de894f1196) (w 0x48c5a487230dda 0x100403584ab010e 0x22f437680e8810f 0x32c4c8898b127e)) (q (w 0x1bc41188071010e 0x28b451584ab0002 0x63c11888c8810f 0x27c46440d98002) (w 0x1c8c4f38231129a 0x26ec03584ab0246 0x263c06580d90002 0x8c2043c087145a)))) (q (q (q (w 0x134435809f8002 0x4442888710ee 0x21f4515888d10ea 0x21c4458a2d034e) (w 0x136017804b004e 0xaa043c02f1455 0x27c49e88bb0bca 0x1bb451681a712e6)) (q (w 0x25fc01380871302 0x12c026887b12f6 0x48a026c02f0002 0x116254806b008a) (w 0x1ac57980411309 0x9c02680a71102 0x6600080188083 0x13400c804112ed))) (q (q (w 0x1dec0b34019805e 0x262446281cb1636 0x129c01a402f935a 0x261c75c88c30d22) (w 0x22f43fc8b5e806b 0x21e4075877f0422 0xbc01a80490b12 0xbe35886930002)) (q (w 0xf34429805712cd 0xb5c17b82f90a42 0x29345078d210246 0x70404985e90e4a) (w 0x22d475484a7031e 0x28dc0178945127e 0x149c35886930ab6 0x12dc572801f0002))))))) (q (q (q (q (q (q (w 0xb435d836b004a 0x32ac07080c8803f 0x7943508049049a 0x253c4de89b50502) (w 0x31445340358002 0x26b44628f2f0aaa 0x1aa454788a48083 0xa042aa8a37018a)) (q (w 0x9437689451186 0x314086404d86d6 0x179442688b51912 0x1bb40008041009a) (w 0x1061b58025006a 0x8640cb85191149 0x2c3c3832714c6 0x79435085271956))) (q (q (w 0x44d689450502 0xb82026c43b0162 0x251c45380f501a6 0x34c525800a810f) (w 0x21c2f2810d0012 0x174c2f5884d1e5e 0xd43768041009a 0x4058843b0d2e)) (q (w 0x261b58025096e 0x61201ac1e7129d 0x3d2020c8c30aaa 0x1364a389890196) (w 0x24fc75484a70381 0x174c2f5804d0bca 0x129c015404d8dda 0x1344a289870082)))) (q (q (q (w 0x400480350dda 0x315c00f836b004a 0x21f40a5831c8013 0x2234436802d05ae) (w 0x8c0e985e50bd2 0x221457288751106 0xdac01284b70002 0x12dc42481fc803f)) (q (w 0x12dc04781fc8057 0x12dc05c81fc805b 0x230c0bd88a4806b 0x261c04b81a9035e) (w 0x1064d689a1128a 0x6bc3c18177114d 0x268c4c480970196 0x2e4466d8c26809b))) (q (q (w 0x250c3b1870d012e 0x13448c80230ffa 0x1042f585d30396 0x94000802d13f6) (w 0x7c01a802b06d6 0x12c013801f0012 0x5c45e40098032 0x26b41528988802f)) (q (w 0x2e0a00cc00103ee 0x88c3948e3f0ebe 0x327c09183d50636 0x1ac0e5808511fe) (w 0x72405e8776803f 0x29e4080824304de 0x388c6908491040e 0x1c943ad8781020a))))) (q (q (q (q (w 0x1c407289dd0f0e 0x1ac05080ef0b9e 0x1a2c35081e50502 0x15cc00388d08047) (w 0x6fc10b81af0156 0x1e34b84b10876 0xae4d082a51309 0x6ca016c2a51289)) (q (w 0x4fc32a4035842a 0x9e42ff867b0d6e 0x1a540308d4d146e 0x4e418c8c0e8083) (w 0x32c4de88c5031e 0x1ac4db89471312 0xa043508050809b 0x253c18288cb153e))) (q (q (w 0x63458340519322 0x11409186190122 0x1242022c5cf00d6 0x5c43c581c30ebe) (w 0xb6c03c85ff1c46 0x212c13e833d02e6 0x223c02281870332 0xafc16480eb118e)) (q (w 0x5c06580230142 0x1ac14081e50d42 0x1a2c0208637004a 0x198c51f81dc8047) (w 0x63c09180450e4a 0x252449f88b51d52 0x134028868b0046 0x69c00080350082)))) (q (q (q (w 0x8e31b802500d6 0x8943738f3b0471 0xd61ce86b1042a 0x19f435b800d0929) (w 0x27c51b82eb0426 0x93c03085551a9a 0x15ec00b400d8002 0x3607080eb001a)) (q (w 0x12405080cb130d 0xa040f286a1001a 0x3631b802500d6 0x34016c02d127d) (w 0x18dc01280230032 0x3a8c0b9400d834e 0x114c15f81c30622 0x298c51f80e5052a))) (q (q (w 0x58c66340198d22 0xcf40af862b0ca6 0x388c5b582db02da 0x9f435087870fc6) (w 0x9f40f881728047 0x18ac06a40458356 0x114178815f026a 0x23e2022c27d013a)) (q (w 0x1e40eb80df147a 0x70c56182bf02e6 0x298c00c80b7008a 0x211c13e81ab0046) (w 0xa04044800310d2 0x2b94020887510d6 0x18dc012846d0b22 0x22144438877034e)))))) (q (q (q (q (q (w 0x1a4401a888d0002 0x24ec43a400390fa 0x276c02987fd1002 0x173c34880031106) (w 0x34443888510fa 0x40258af3034e 0x2431b8025004e 0x5ec00988a28007)) (q (w 0x268c4a188c1002e 0x10424b84b11102 0x27ec0008ae51092 0x7e44d0400d806a) (w 0x27c00389431346 0x1e00680010962 0x150c00882f5043d 0xaa008c001096a))) (q (q (w 0x340088881000e 0x2431b80250006 0x2431b85e3004e 0x3cc1408f0c8007) (w 0x2b4c00e845a800f 0x1e1c3c68a630e56 0x73c276871c8013 0x385c00382df031e)) (q (w 0x100427980090546 0xb0c07982810d16 0x19d4235400d858e 0x16c01880fc8023) (w 0x27845e98e37000e 0x1f843c7872d0e1a 0xb1c16180f30fda 0x55c0368378800f)))) (q (q (q (w 0x2db404540138cea 0x14bc2af855d0732 0xd3c27984e701e6 0x2a0457e40178942) (w 0x1c8c33781c9038a 0x64c04c886111fe 0xb2406185cf00d6 0x1c3408b85b08033)) (q (w 0x3943e4866f1002 0xb2427d809514de 0x37421780cb0d22 0x8e0f580dc803b) (w 0x380c36781411515 0x1fe4395873b00ca 0x1dfc3c088ff00be 0x24ac0618cdb0592))) (q (q (w 0x1a3c25081cb032a 0xd64f3814c8057 0x298c4f08b670525 0x10608f87250e46) (w 0x11614081e51261 0x1b22007c633001d 0x1f844f789e11a82 0x1592025ce4d0fc6)) (q (w 0x12e200804b039a 0x15944058abd0fc5 0x7546b3404d8802 0x100c03483470b9e) (w 0x20f401c814e80a3 0xa45118a790fc6 0x1e9a01cc4ef0932 0x3dc1ba81c90df6))))) (q (q (q (q (w 0x14e2398e110f2a 0x311c6a6811d0491 0x161429e813080b7 0x3cc4a340618afe) (w 0x251a032c00103ee 0x1a600081f71616 0x1b544ba84ab10fd 0x2c2c07985e680db)) (q (w 0x2aa433382ee80f3 0x1fb409d86e6810b 0x30c4f5872d05b6 0x1ac468f806500d2) (w 0x21aa034c0011e32 0x2ab451a861900f2 0x21e35885290a62 0x27845408ddd0dc9))) (q (q (w 0x15ac41687e105d6 0xd1c2e580871f36 0x1a620086b100d2 0x1f840f6872d16d1) (w 0x3a6407380f10fda 0xd1c2e58f9b0ad6 0x1a443a894702b2 0x100403886b10002)) (q (w 0x27ac1d380a280d3 0x2f6c4a680c301e6 0x3c6403489bb1116 0x1ac40ce81070002) (w 0x220a034c00300da 0x283c37785e9007e 0x153c2ab8027056a 0x2b2c308886b146a)))) (q (q (q (w 0xc03481950316 0x225a01fc6b10002 0x21a445380271862 0xc0838001007e) (w 0x14a47c18032807f 0x13d459081e90ed6 0x279c3f682db0546 0x1cb41c98ee913d6)) (q (w 0xa0458580f30e46 0x24f40ca80c30d3e 0x25ec4bf887b113a 0x1b401f895112fa) (w 0xc083819d0002 0x40a489a2807f 0x22044bb80699286 0xfe0018107007e))) (q (q (w 0x2bac16484f707f9 0x267c376840100da 0xc4ce84d710fe 0x221408989bc810f) (w 0x28c38489ea8113 0x1e606180f300f2 0x2b7402685ef00a5 0x9c496867f0dda)) (q (w 0x1a2c16484f71646 0xa0403c8887111a 0x2242e583470802 0x42a029c001093e) (w 0x186401386c914a2 0x14a437386e90d52 0x13dc37682eb009a 0x2234435868b0592))))))))) (q (q (q (q (q (q (q (w 0x127c0fb85cb0002 0x1c402981950316 0x401f80871e32 0x271c089888a809b) (w 0xfc043849f009a 0x2bac04280f8809b 0xd1c200849f032a 0x21d437684f70b96)) (q (w 0x1344a68947129e 0xfc0008071010e 0x40a488a6809b 0x21a400188a1112e) (w 0x44c43d404d809a 0x2274001897500da 0x24f4026803f1302 0x1a44c9403f809a))) (q (q (w 0xc01f888112ee 0x1360018106807f 0x9a029c1c900bd 0x2c8415189bd03ca) (w 0x27ac39182db13ce 0x414080f31616 0x3de44a7405f8186 0x3c64294853100be)) (q (w 0x44202fc4a10002 0x138c1fd8dbd1386 0x91c3f685690ad6 0xb1449189eb0e5a) (w 0x3cc58582bf0582 0xce25080c30066 0xcc034caa1127d 0x3c6403880dd00be)))) (q (q (q (w 0xce06e80af0002 0x17e50e8a2b1119 0xce01980dd06d6 0xc0668aa116f9) (w 0xcc0ca805e80f3 0x37401f836b00f2 0x6e40344033809a 0x1bb416484a10226)) (q (w 0x1c5a02fc36b004a 0xffc60e80210452 0x139403f8297080e 0x1a2c24c80cf14e6) (w 0x193437684f70592 0xdac012805f110e 0x134019803f00e2 0x33c6338a6e8043))) (q (q (w 0x1bb4326842f0932 0xdac0108195004a 0xcc164804d007e 0x8c550889e8043) (w 0x1fa408c4033912e 0xfc019886880bf 0x8601080031142 0xce4f38b6b004d)) (q (w 0x44d1869f0e46 0x290c4d0406981e6 0x17343828049067e 0x3744c28027097a) (w 0x3cc05380011346 0x65c01987788093 0x1a408f80570092 0x30c053828101e6))))) (q (q (q (q (w 0x250c00089a30d3e 0x22044d489931146 0x86001803f0042 0x13406e896b006d) (w 0x84019c55b13f6 0x2dac346897a807f 0x1de43c089e70e56 0x872024c0f31436)) (q (w 0x4c42c185850a16 0x7449f84bb03a2 0x36e4078807710a6 0x1ac1a380410032) (w 0x252449e89470946 0x156c00186f10092 0x13478c80710186 0x9c164868b0002))) (q (q (w 0x71a00cc021007e 0x20b452d854b05d6 0x44371401d81c2 0x2efc24084e30a52) (w 0x2dc30c86670cda 0x2b4c50d810b19de 0x1e3453189ef100a 0x745b587870f16)) (q (w 0x1a2c34f84bb10e2 0xd1c00081550592 0x7dc001887f10f6 0x52c00e8bbc8023) (w 0x21d400880d710fa 0x21fc0fb800110f6 0x64019868b0006 0x4600c888b0042)))) (q (q (q (w 0xe3a00cc49d0cfd 0xa040f28a1b01e6 0x5a47a088828067 0x62020c1f710ea) (w 0x664a389890502 0x12741138ae515d9 0x64019893f085e 0x3c6416484bf0186)) (q (w 0x134020896b0002 0x441b58025004e 0x68a008c03f0042 0x3d0445240199ed2) (w 0x9c6188169113a 0x21a400088a7112e 0x5a44e7403f915a 0x228400c803e8083))) (q (q (w 0x8400888ab0006 0x302c10489808023 0x9c00181070022 0x302c44640198002) (w 0x6655080110032 0x1d44b98c311f01 0x41c06e89910002 0x804175802e8043)) (q (w 0x14540bf856f127e 0x261443e86930b9a 0x9c00c899100ea 0x41c06e80110002) (w 0x302c4c7402f8006 0x374008802f138e 0xda017c003020e 0xc08380dd0032)))))) (q (q (q (q (q (w 0x54a00cc02f0236 0x1c8c39687b30fda 0xa04021846f0e4a 0x3c644a38a270242) (w 0x14ac51a86a900ca 0x2594250868b0a52 0x100427688c5136e 0x1ac37680b50002)) (q (w 0x17414689f0805f 0x1d443b1881b1caa 0x11d43f687e30fce 0x15ac55384c701e6) (w 0x24bc0e78aab12e2 0x1284376868b005e 0x100400089b712ca 0x3c0af402f80d6))) (q (q (w 0x60c632812f0212 0x1ae466681790302 0x14a41758a350dd2 0x1be2007c0010342) (w 0x2ec00487b506de 0x12c02484f3018e 0x1284376868b0e7e 0x25ec20089b712ca)) (q (w 0x139c00640098502 0x77c00480071c9a 0x3c0328f19128e 0xc017819910c6) (w 0x259437884a10022 0x13b4462806b136e 0x64376897b0802 0x3c437c40078002)))) (q (q (q (w 0x1b1414f863d011a 0x157c12287691c5a 0x1284376868b0232 0x86a004c0710a56) (w 0x2415d8e4d09e6 0x1f9c6208a3915f6 0x27bc4f08125103e 0x2ba43d5872d0e1a)) (q (w 0x43c3d787a70f4a 0xd1c200806b162e 0x1bc425086ed0d16 0x3192004c69f0002) (w 0x13c3648179057e 0x1e2c5c2881b002e 0x3cc0f28b6b11fa 0x1ae43748619127a))) (q (q (w 0x1a2c51a82eb0d52 0x1a7c00086f10dda 0x22ec294895112fa 0x902006c0090a62) (w 0x20cc3f08669086a 0x236455780c70176 0xa0407981e50066 0x1284376868b127a)) (q (w 0x24f2007c97d0d3e 0x128400780178e0a 0x3400480010de2 0x20141d88126801f) (w 0x1f84334866d086a 0x38dc557878b1066 0xa0407981e516d6 0x1bb4345834d127a))))) (q (q (q (q (w 0x25444be869f0942 0xb1c161800d0012 0x1bc42508017001e 0x4400380090002) (w 0x9c02680190892 0x1284395805e800f 0x3e34f8bc2801b 0x250a003caa1000d)) (q (w 0x268c4bb80179862 0x12f402c402f8002 0xc0038993005e 0x2532003c0270032) (w 0x26ec25086f10e0a 0x44dd8bdb0002 0x26a42f18003133a 0x21c4003c027000e))) (q (q (w 0x24b46668b80805f 0xbac43a86e90502 0x14a4298886b0342 0x7ba01bc001110a) (w 0x3194069805702a2 0x211c0418055162a 0x75402880e10f4a 0x6841a38281125a)) (q (w 0x1ca01fc87505d6 0x444288750502 0x12401f886a8093 0x1b40008885006e) (w 0x220443f801110f6 0x2a840178003000e 0x5d2003c0071116 0x44003850f0976)))) (q (q (q (w 0x23140238862805f 0xf4506807d0166 0x10c0d789ad1a12 0x6400089b712f6) (w 0xc0c480110a1e 0x134079802f0a52 0xbe00384bb004e 0x1f45598bfb040d)) (q (w 0x3c618878b0ebe 0x12ec026802f03ca 0x1bc400380110a1e 0x251a017c001004e) (w 0xf44429403d8002 0x283403e8b65116a 0x143c25d89c50a52 0xf4251806b068e))) (q (q (w 0x440018941127a 0xbe0178027000e 0xf6140882d1259 0x19b4240852902e9) (w 0x1e344028ad319de 0x21ac07d8b6b0f16 0x143c25d8347141a 0x21ec43a81f70d3e)) (q (w 0x9c378802f10fe 0x4400380010006 0xbc0d781b6805f 0x9a003c011000e) (w 0x44dd888b0416 0xc003899d12fe 0x251a003c0070bc6 0x44d189890046))))))) (q (q (q (q (q (q (w 0x260048016805f 0x25dc4b980231279 0x64026802f0012 0x202a004c027000e) (w 0x127c21784ef006e 0x21ec43e81f70dda 0x9c004888110fe 0x1c00c80110006)) (q (w 0x157c6488f208013 0x5e34f84a109e6 0x9dc005855702dd 0x15c63282d104e2) (w 0x1a7c01980a1057e 0xbe0f280f30502 0x1bfc60e810f0ed9 0xbc05d8b6d022a))) (q (q (w 0xbac0998017048a 0x6c060818710b6 0x340f9808d1172 0x27bc3958ad30fd2) (w 0x1e1c3c6833f14c6 0x3c382815b069e 0x1a2c35d828101e6 0x25544c584a10dda)) (q (w 0x44c485cd0d3e 0x155c699400d927e 0x9c413b816f02ae 0x445a885318ca) (w 0xafc3f1813d1562 0x13bc0dc8a3f033e 0x3401180cb0362 0x4437684a1004e)))) (q (q (q (w 0x13400480070032 0x9c0208942801b 0x25744d289851d5e 0x4026800d1346) (w 0x3b62006c0070032 0x70c30e81db014a 0x388c14a81bb041a 0x1e3c38689e11502)) (q (w 0x1c1c3e487bf058e 0x1264376868b07b2 0xa042e6869f09de 0x1aa4783400f83ca) (w 0x28d43748c1d0bde 0x1bb4294852b1c22 0x66c4fa401785d6 0x2eea00dc6ed13e6))) (q (q (w 0x199c35686e51ce2 0x1bb4443801b0d52 0xbac3a481f70b9a 0x1d8c73a401b90d6) (w 0xe43e482c3051a 0x17c42f783010052 0x2fc2e686ed0d16 0xa643b8e4f01a2)) (q (w 0x21dc43580170035 0x7dc2e6869f110e 0x278c72780290b1e 0x3c944418695001e) (w 0x50c14081e502d2 0x1264217868b0022 0x21f444381f709de 0x21dc001887f000e))))) (q (q (q (q (w 0x220443888750032 0x26004836b001a 0x267444580231299 0x1c4d4898f0006) (w 0x30c449f40098012 0x25ca006c0011312 0x6bc013800d000a 0x44001898310fa)) (q (w 0x251a003c009000e 0x156c4db897b0512 0x127436b400d8002 0x296c6668db4801f) (w 0x38407680771562 0x40018c31015a 0x5e00380270012 0x3400b83511279))) (q (q (w 0x240038027009a 0x21d400e8044801b 0x126c0fb83470002 0x1bc4006887f10f6) (w 0x1c00480010006 0x6bc0024007804e 0x1600480070022 0x2ab411e86290465)) (q (w 0x251a003cd0d0d2e 0x1400089a3028a 0x250c01d8f808013 0x1400180091862) (w 0x261b58027009a 0x15bc46e874d1441 0x8946868007042a 0x2a003c6970002)))) (q (q (q (w 0xe340e189ad002a 0x6d416d871f1a9a 0xc470b8d25118a 0x298c4f381f3006a) (w 0x9c00287250e46 0x13403289b71e32 0x3600089470502 0x20403d841d0135)) (q (w 0xbac1c6815f0016 0x9f44628c651a9a 0x31444318187031e 0x224453800d1172) (w 0x8c4c480070412 0x4001894700ca 0x1342518027000a 0x343401040078ab6))) (q (q (w 0x461b580010412 0xcd46c9867b0025 0x275c4a2852902b2 0x128c03886370496) (w 0x2c008834700d6 0x22d46a68ab1071a 0x1340138c3119be 0x14a009c003000a)) (q (w 0x38440de86f9021a 0x5e4a480710a52 0x47402d824903fd 0xac05b88970342) (w 0x128c0388945003e 0x2c00889490b9e 0x22d46a68ab1071a 0x1340138c3119be)))))) (q (q (q (q (q (w 0x76200cc003000a 0x201c3868ae915a6 0x6e2e784a31012 0x19ec2c38c770dc9) (w 0x2c19a87d6803b 0x6c00e8019003f 0x4c07380f1002e 0x128c0008f1900e2)) (q (w 0x1aec1d589490b9e 0xe3400580110d16 0x337c45a8d4d1562 0x1402680271862) (w 0x9d40af40118006 0x225c46a807b083a 0x61c0cc819510a6 0x1304572802c8027))) (q (q (w 0xe3400580130022 0x337c45a8ab11a9a 0xc2ad80071862 0xdac013804d000a) (w 0x28340308066800f 0x3425d850f035e 0xa240548989114e 0x251c03289a30502)) (q (w 0x1ac251836b136e 0x13400380090412 0x1f5a006c0270002 0x2ac45da822f0cf6) (w 0x3c07680770622 0x24fc01680cb015a 0x3461889431ede 0x1c00482090d16)))) (q (q (q (w 0x13400280010006 0x1431b8025004e 0x220a004c871000f 0x19ec031801f0ffe) (w 0x14a47088a3501ee 0x221c001887f10ee 0xeac00381f703ca 0x3534175838d0016)) (q (w 0x70c00a400d800a 0xafc7588ac31106 0x754423877911aa 0x2234345800d00a2) (w 0xbac1c6800b1a1a 0xa0401e892d1a9a 0x21fc0fb8347000a 0x1c43a80070006))) (q (q (w 0x94004800710fa 0x2202005c0050c6e 0x21f4003800b12d6 0x1e74013400b800e) (w 0x22142608ae51106 0x156c1b584490002 0x1c43f80dd09de 0x6f2000c00b0006)) (q (w 0xf400288690a96 0x374140867f03ee 0x4440800910fe 0x21d40058003000e) (w 0x1431b8025000e 0x127c24d838a8003 0x21fc0028637004a 0x1bc00380010006))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570120 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,Z2028,Z2793⟩,⟨⟨Z334,(R Z3931 u76 76),Z334,Z334⟩,(R u57 Z1239 57),Z2196,(R u121 Z2943 121)⟩,⟨⟨Z551,Z4014,Z551,Z551⟩,(R u37 (R u1 Z1666 1) 37),Z2358,Z3327⟩,⟨⟨Z774,Z4112,Z774,Z774⟩,Z1846,(R Z2485 u128 128),Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1077 21),Z2055,(R Z2832 u63 63)⟩,⟨⟨(R u1 Z408 1),Z3951,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1364 u28 28),Z2230,(R u57 Z3014 57)⟩,⟨⟨(R Z590 u28 28),(R Z4036 u90 90),(R Z590 u28 28),(R Z590 u28 28)⟩,Z1734,Z2377,Z3427⟩,⟨⟨(R u96 Z806 96),Z4133,(R u96 Z806 96),(R u96 Z806 96)⟩,(R u101 Z1892 101),(R Z2589 u116 116),Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u121 Z2102 121),Z2875⟩,⟨⟨Z470,Z3972,Z470,Z470⟩,Z1506,(R Z2271 u76 76),Z3174⟩,⟨⟨(R Z670 u69 69),(R Z4055 u91 91),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1770,Z2413,Z3463⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4155,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1934 101),(R (R Z2645 u116 116) u123 123),Z3708⟩⟩,⟨⟨⟨Z156,Z3910,Z156,Z156⟩,Z1182,Z2164,(R u57 Z2920 57)⟩,⟨⟨Z512,Z3995,Z512,Z512⟩,(R (R Z1577 u32 32) u63 63),Z2325,(R u127 Z3257 127)⟩,⟨⟨Z724,Z4087,Z724,Z724⟩,Z1811,Z2445,Z3514⟩,⟨Z943,(R u101 Z1985 101),(R u101 (R u85 Z2736 85) 101),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1015 u28 28),Z2042,Z2797⟩,⟨⟨(R Z349 u69 69),(R Z3935 u76 76),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1251 57),Z2205,(R u57 Z2952 57)⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4021 u84 84),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u101 (R u65 Z1692 65) 101),Z2365,Z3335⟩,⟨⟨Z778,Z4117,Z778,Z778⟩,Z1859,(R u57 Z2490 57),Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1082 21),Z2059,(R u127 Z2840 127)⟩,⟨⟨(R u65 Z437 65),Z3955,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1452 21),Z2238,Z3105⟩,⟨⟨Z622,(R Z4040 u90 90),Z622,Z622⟩,Z1750,Z2382,Z3436⟩,⟨⟨(R u96 Z813 96),Z4137,(R u96 Z813 96),(R u96 Z813 96)⟩,(R u101 (R Z1904 u69 69) 101),(R Z2593 u116 116),Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1141 21),Z2117,Z2884⟩,⟨⟨Z474,Z3977,Z474,Z474⟩,Z1519,(R u37 Z2291 37),Z3181⟩,⟨⟨Z696,(R Z4059 u91 91),Z696,Z696⟩,Z1774,Z2417,Z3471⟩,⟨Z897,(R u101 Z1938 101),Z2651,Z3715⟩⟩,⟨⟨⟨Z160,(R Z3918 u76 76),Z160,Z160⟩,Z1195,Z2168,(R u57 Z2924 57)⟩,⟨⟨Z517,Z3999,Z517,Z517⟩,(R u127 (R u96 Z1588 96) 127),Z2333,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z740,Z4092,Z740,Z740⟩,Z1817,Z2458,Z3521⟩,⟨Z954,(R u101 Z1995 101),Z2753,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),Z2047,Z2801⟩,⟨⟨Z378,Z3942,Z378,Z378⟩,(R Z1310 u28 28),(R Z2220 u123 123),(R u57 Z2956 57)⟩,⟨⟨Z570,(R Z4025 u84 84),Z570,Z570⟩,Z1712,Z2369,Z3351⟩,⟨⟨Z786,Z4122,Z786,Z786⟩,(R Z1869 u116 116),Z2541,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R u57 Z2070 57),Z2851⟩,⟨⟨(R u65 Z446 65),(R Z3963 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1475 85),(R u124 Z2252 124),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z647,(R Z4044 u90 90),Z647,Z647⟩,Z1755,Z2389,Z3446⟩,⟨⟨(R u96 Z823 96),Z4143,(R u96 Z823 96),(R u96 Z823 96)⟩,(R u37 Z1908 37),Z2618,Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3901 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2138,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z479,(R Z3983 u90 90),Z479,Z479⟩,Z1536,(R u101 Z2307 101),Z3192⟩,⟨⟨Z705,Z4079,Z705,Z705⟩,Z1788,(R u127 Z2425 127),Z3500⟩,⟨Z903,Z1957,Z2659,Z3721⟩⟩,⟨⟨⟨Z180,(R (R Z3922 u76 76) u84 84),Z180,Z180⟩,(R u96 Z1216 96),Z2187,(R u57 Z2928 57)⟩,⟨⟨Z521,Z4003,Z521,Z521⟩,(R u96 (R u92 Z1633 92) 96),Z2342,(R (R (R Z3287 u32 32) u60 60) u63 63)⟩,⟨⟨Z747,Z4100,Z747,Z747⟩,Z1825,Z2463,Z3545⟩,⟨Z962,(R u101 Z1999 101),Z2768,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1066 85),Z2051,Z2806⟩,⟨⟨Z402,Z3947,Z402,Z402⟩,(R Z1314 u28 28),Z2224,(R u121 Z2977 121)⟩,⟨⟨(R Z586 u28 28),(R Z4029 u84 84),(R Z586 u28 28),(R Z586 u28 28)⟩,Z1727,Z2373,Z3397⟩,⟨⟨Z795,Z4127,Z795,Z795⟩,(R u37 (R Z1888 u5 5) 37),Z2565,Z3633⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1111 85),(R u57 Z2083 57),Z2861⟩,⟨⟨Z460,Z3968,Z460,Z460⟩,(R u85 Z1490 85),Z2260,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z665 u69 69),(R Z4051 u91 91),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1761,(R Z2408 u63 63),Z3454⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4149,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 Z1915 37),Z2639,Z3670⟩⟩,⟨⟨⟨Z149,Z3906,Z149,Z149⟩,(R u85 Z1168 85),Z2142,(R u57 Z2916 57)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3991,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z1546,(R u101 Z2316 101),(R Z3207 u128 128)⟩,⟨⟨Z720,Z4083,Z720,Z720⟩,Z1799,Z2430,Z3508⟩,⟨(R (R Z930 u84 84) u90 90),(R u37 Z1969 37),(R u37 (R u21 Z2710 21) 37),Z3742⟩⟩,⟨⟨⟨Z287,(R Z3927 u76 76),Z287,Z287⟩,(R u96 Z1223 96),Z2192,(R u121 Z2933 121)⟩,⟨⟨Z529,Z4008,Z529,Z529⟩,(R u96 (R u92 Z1644 92) 96),Z2346,Z3321⟩,⟨⟨Z756,Z4106,Z756,Z756⟩,Z1841,Z2474,Z3563⟩,⟨Z992,Z2017,Z2777,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1011 u28 28),Z2029,Z2794⟩,⟨⟨Z335,(R Z3932 u76 76),Z335,Z335⟩,(R u57 Z1242 57),Z2197,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z556,(R (R Z4017 u84 84) u90 90),Z556,Z556⟩,(R u37 (R u1 Z1672 1) 37),Z2359,Z3328⟩,⟨⟨Z775,Z4114,Z775,Z775⟩,Z1849,(R Z2486 u128 128),Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),Z2056,(R u127 Z2837 127)⟩,⟨⟨(R u1 Z421 1),Z3952,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1365 u28 28),Z2232,(R u57 Z3015 57)⟩,⟨⟨(R Z591 u28 28),(R Z4037 u90 90),(R Z591 u28 28),(R Z591 u28 28)⟩,Z1735,Z2378,Z3432⟩,⟨⟨Z807,Z4134,Z807,Z807⟩,(R u101 Z1894 101),(R Z2590 u116 116),Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3888,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R u121 Z2106 121),Z2880⟩,⟨⟨Z471,Z3973,Z471,Z471⟩,Z1507,Z2276,Z3178⟩,⟨⟨Z671,(R Z4056 u91 91),Z671,Z671⟩,Z1771,(R u127 Z2414 127),Z3465⟩,⟨⟨Z883,Z4158,Z883,Z883⟩,(R u101 Z1935 101),(R Z2646 u123 123),Z3710⟩⟩,⟨⟨⟨Z157,Z3911,Z157,Z157⟩,Z1188,Z2165,(R u57 Z2921 57)⟩,⟨⟨Z513,Z3996,Z513,Z513⟩,(R u96 Z1582 96),Z2329,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z730,Z4088,Z730,Z730⟩,Z1813,Z2449,Z3515⟩,⟨Z944,(R u101 Z1986 101),(R u101 (R u85 Z2742 85) 101),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1050 21),Z2043,Z2798⟩,⟨⟨(R Z352 u69 69),(R Z3936 u76 76),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1282 u90 90) u91 91),Z2214,(R u57 Z2953 57)⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R Z4022 u84 84),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,(R u101 (R u65 Z1698 65) 101),Z2366,Z3337⟩,⟨⟨Z781,Z4118,Z781,Z781⟩,(R Z1865 u116 116),Z2511,Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),Z2060,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z440 65),Z3957,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1461 21),Z2241,(R u57 Z3111 57)⟩,⟨⟨(R Z642 u5 5),(R Z4041 u90 90),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1751,Z2383,Z3437⟩,⟨⟨(R u96 Z817 96),Z4139,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1905,Z2594,Z3656⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3897,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1142 21),Z2128,Z2885⟩,⟨⟨Z475,Z3979,Z475,Z475⟩,Z1520,(R u37 Z2296 37),Z3182⟩,⟨⟨Z697,(R Z4060 u91 91),Z697,Z697⟩,Z1775,(R u127 Z2418 127),Z3488⟩,⟨Z898,(R u101 Z1939 101),Z2653,Z3716⟩⟩,⟨⟨⟨Z161,(R Z3919 u76 76),Z161,Z161⟩,Z1201,Z2169,(R u57 Z2925 57)⟩,⟨⟨Z518,Z4000,Z518,Z518⟩,(R u127 (R u96 Z1589 96) 127),Z2335,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z741,Z4095,Z741,Z741⟩,Z1818,Z2460,Z3522⟩,⟨Z956,(R u101 Z1996 101),Z2764,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),Z2048,Z2802⟩,⟨⟨Z382,(R Z3943 u84 84),Z382,Z382⟩,(R Z1311 u28 28),(R Z2221 u123 123),(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z574,(R Z4026 u84 84),Z574,Z574⟩,Z1723,Z2370,Z3372⟩,⟨⟨Z788,Z4124,Z788,Z788⟩,(R Z1870 u116 116),Z2551,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u57 Z2074 57),(R u127 Z2852 127)⟩,⟨⟨(R u65 Z449 65),(R Z3964 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1481 85),Z2254,(R u121 Z3137 121)⟩,⟨⟨Z648,(R Z4045 u90 90),Z648,Z648⟩,Z1757,Z2391,Z3447⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4144,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 Z1910 37),Z2619,Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3902 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1159 85),Z2139,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z481,(R Z3984 u90 90),Z481,Z481⟩,(R u96 Z1540 96),(R u101 Z2310 101),Z3204⟩,⟨⟨Z707,Z4080,Z707,Z707⟩,Z1791,Z2426,Z3501⟩,⟨Z906,Z1958,Z2660,Z3722⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3923 u76 76) u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u96 Z1217 96),Z2188,(R u57 Z2929 57)⟩,⟨⟨Z522,Z4004,Z522,Z522⟩,(R u96 (R u92 Z1637 92) 96),Z2343,Z3317⟩,⟨⟨Z749,Z4103,Z749,Z749⟩,Z1831,Z2465,Z3546⟩,⟨Z981,(R u101 Z2000 101),Z2770,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),Z2052,Z2812⟩,⟨⟨Z403,Z3948,Z403,Z403⟩,Z1358,Z2225,(R u121 Z2978 121)⟩,⟨⟨Z587,(R Z4030 u84 84),Z587,Z587⟩,Z1728,Z2374,Z3401⟩,⟨⟨(R Z798 u32 32),Z4128,(R Z798 u32 32),(R Z798 u32 32)⟩,(R u101 Z1889 101),Z2566,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R u121 Z2093 121),Z2863⟩,⟨⟨Z462,Z3969,Z462,Z462⟩,(R u85 Z1493 85),(R u124 Z2261 124),Z3158⟩,⟨⟨(R Z666 u69 69),(R Z4052 u91 91),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1762,Z2409,Z3456⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4150,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1931,(R (R Z2641 u116 116) u123 123),Z3672⟩⟩,⟨⟨⟨Z150,Z3907,Z150,Z150⟩,(R u85 Z1170 85),Z2143,(R u57 Z2917 57)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3992,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,Z1553,(R u101 Z2317 101),(R Z3208 u128 128)⟩,⟨⟨Z721,Z4084,Z721,Z721⟩,Z1800,Z2435,Z3509⟩,⟨(R (R Z933 u84 84) u90 90),(R u37 Z1970 37),(R u37 (R u21 Z2716 21) 37),Z3745⟩⟩,⟨⟨⟨Z288,(R Z3928 u76 76),Z288,Z288⟩,Z1224,Z2193,(R u121 Z2939 121)⟩,⟨⟨Z531,Z4009,Z531,Z531⟩,(R u96 (R u92 Z1649 92) 96),Z2348,Z3322⟩,⟨⟨Z762,Z4107,Z762,Z762⟩,Z1842,Z2479,Z3564⟩,⟨Z993,Z2019,Z2790,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1013 u28 28),Z2030,Z2795⟩,⟨⟨Z336,(R Z3933 u76 76),Z336,Z336⟩,(R u57 Z1245 57),Z2201,Z2946⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4018 u84 84) u91 91),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u37 (R u1 Z1677 1) 37),Z2361,Z3331⟩,⟨⟨Z776,Z4115,Z776,Z776⟩,Z1853,(R Z2487 u128 128),Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),Z2057,Z2838⟩,⟨⟨Z429,Z3953,Z429,Z429⟩,(R Z1366 u28 28),Z2234,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨Z618,(R Z4038 u90 90),Z618,Z618⟩,Z1737,Z2380,Z3433⟩,⟨⟨(R u96 Z811 96),Z4135,(R u96 Z811 96),(R u96 Z811 96)⟩,(R u101 Z1895 101),(R Z2591 u116 116),Z3652⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3892,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),(R u121 Z2109 121),Z2881⟩,⟨⟨Z472,Z3974,Z472,Z472⟩,Z1517,(R u37 Z2278 37),Z3179⟩,⟨⟨Z676,(R Z4057 u91 91),Z676,Z676⟩,Z1772,Z2415,Z3467⟩,⟨⟨Z894,Z4159,Z894,Z894⟩,(R u101 Z1936 101),Z2648,Z3712⟩⟩,⟨⟨⟨Z158,Z3914,Z158,Z158⟩,Z1189,Z2166,(R u57 Z2922 57)⟩,⟨⟨Z515,Z3997,Z515,Z515⟩,(R u127 (R u96 Z1583 96) 127),Z2330,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z734,Z4089,Z734,Z734⟩,Z1814,Z2456,Z3517⟩,⟨Z945,(R u101 Z1987 101),(R u101 (R u85 Z2745 85) 101),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2045,Z2799⟩,⟨⟨Z353,(R Z3938 u76 76),Z353,Z353⟩,Z1305,(R Z2217 u123 123),(R u57 Z2954 57)⟩,⟨⟨Z566,(R Z4023 u84 84),Z566,Z566⟩,(R u101 (R u65 Z1703 65) 101),Z2367,Z3339⟩,⟨⟨Z782,Z4119,Z782,Z782⟩,(R Z1867 u116 116),(R u121 Z2516 121),Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1086 21),Z2064,(R u127 Z2849 127)⟩,⟨⟨(R u65 Z441 65),Z3959,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1462 21),Z2250,(R u57 Z3112 57)⟩,⟨⟨(R Z644 u5 5),(R Z4042 u90 90),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1752,Z2386,Z3439⟩,⟨⟨Z818,Z4141,Z818,Z818⟩,(R u37 Z1906 37),Z2615,Z3658⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),Z2132,Z2889⟩,⟨⟨Z476,(R Z3981 u84 84),Z476,Z476⟩,(R u96 Z1529 96),Z2299,Z3183⟩,⟨⟨Z701,(R Z4061 u91 91),Z701,Z701⟩,Z1782,(R u127 Z2420 127),Z3491⟩,⟨Z899,(R u101 Z1940 101),Z2654,Z3718⟩⟩,⟨⟨⟨Z163,(R Z3920 u76 76),Z163,Z163⟩,(R Z1203 u32 32),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z519,Z4001,Z519,Z519⟩,(R u127 Z1595 127),Z2340,Z3278⟩,⟨⟨Z743,Z4096,Z743,Z743⟩,Z1819,Z2461,Z3524⟩,⟨Z957,(R u101 Z1997 101),Z2765,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),Z2049,Z2803⟩,⟨⟨Z400,(R Z3944 u90 90),Z400,Z400⟩,(R Z1312 u28 28),(R Z2222 u123 123),(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z576,(R Z4027 u84 84),Z576,Z576⟩,Z1724,Z2371,Z3375⟩,⟨⟨Z790,Z4125,Z790,Z790⟩,(R u37 Z1876 37),Z2562,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u57 Z2076 57),Z2855⟩,⟨⟨(R u65 Z450 65),(R Z3965 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1484 85),(R u124 Z2255 124),(R u121 Z3138 121)⟩,⟨⟨Z651,(R Z4046 u90 90),Z651,Z651⟩,Z1758,Z2395,Z3449⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4146,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 Z1911 37),Z2620,Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3904,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1166 85),Z2140,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z492,(R Z3985 u91 91),Z492,Z492⟩,(R u96 Z1541 96),(R u101 Z2311 101),(R Z3205 u128 128)⟩,⟨⟨Z718,Z4081,Z718,Z718⟩,Z1796,(R u127 Z2427 127),Z3505⟩,⟨Z908,(R u37 Z1959 37),Z2663,Z3724⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z3924 u76 76) u91 91),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1218,Z2190,(R u121 Z2931 121)⟩,⟨⟨Z524,Z4006,Z524,Z524⟩,(R u96 (R u92 Z1638 92) 96),Z2344,Z3318⟩,⟨⟨Z751,Z4104,Z751,Z751⟩,Z1839,Z2466,Z3547⟩,⟨(R (R Z983 u84 84) u91 91),Z2011,Z2771,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2053,Z2813⟩,⟨⟨Z404,Z3949,Z404,Z404⟩,(R Z1362 u28 28),Z2227,(R u121 Z2980 121)⟩,⟨⟨(R Z588 u28 28),(R Z4032 u84 84),(R Z588 u28 28),(R Z588 u28 28)⟩,Z1729,Z2375,Z3403⟩,⟨⟨(R Z801 u32 32),Z4129,(R Z801 u32 32),(R Z801 u32 32)⟩,(R u101 Z1890 101),Z2567,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1128,(R u121 Z2096 121),Z2868⟩,⟨⟨Z463,Z3970,Z463,Z463⟩,Z1496,(R u124 Z2263 124),Z3167⟩,⟨⟨(R Z668 u69 69),(R Z4053 u91 91),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1763,(R u127 Z2411 127),Z3458⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4152,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1932 101),(R (R Z2642 u116 116) u123 123),Z3680⟩⟩,⟨⟨⟨Z151,Z3908,Z151,Z151⟩,(R u85 Z1171 85),Z2154,(R u57 Z2918 57)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3993,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z1565,(R u101 Z2320 101),(R Z3210 u128 128)⟩,⟨⟨Z722,Z4085,Z722,Z722⟩,Z1801,Z2437,Z3510⟩,⟨Z936,(R u37 Z1972 37),(R u37 (R u21 Z2719 21) 37),Z3752⟩⟩,⟨⟨⟨Z300,(R Z3929 u76 76),Z300,Z300⟩,(R u96 Z1228 96),Z2194,(R u121 Z2940 121)⟩,⟨⟨Z532,Z4010,Z532,Z532⟩,(R (R u96 Z1656 96) u128 128),Z2351,Z3323⟩,⟨⟨Z771,Z4108,Z771,Z771⟩,Z1843,(R Z2482 u128 128),Z3566⟩,⟨Z995,Z2022,Z2791,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1014 u28 28),Z2031,Z2796⟩,⟨⟨Z344,(R Z3934 u76 76),Z344,Z344⟩,(R u57 Z1248 57),Z2203,(R u57 Z2951 57)⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z4020 u84 84),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,(R u37 (R u1 Z1678 1) 37),Z2362,Z3333⟩,⟨⟨Z777,Z4116,Z777,Z777⟩,Z1855,Z2488,Z3574⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),Z2058,Z2839⟩,⟨⟨(R u65 Z434 65),Z3954,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1449 21),Z2236,(R (R u124 (R (R Z3099 u116 116) u123 123) 124) u128 128)⟩,⟨⟨Z621,(R Z4039 u90 90),Z621,Z621⟩,Z1749,Z2381,Z3434⟩,⟨⟨Z812,Z4136,Z812,Z812⟩,(R u101 Z1898 101),Z2592,Z3653⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3895 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),Z2112,Z2882⟩,⟨⟨Z473,Z3975,Z473,Z473⟩,Z1518,(R u37 Z2287 37),Z3180⟩,⟨⟨Z694,(R Z4058 u91 91),Z694,Z694⟩,Z1773,(R u127 Z2416 127),Z3470⟩,⟨⟨Z896,Z4163,Z896,Z896⟩,(R u101 Z1937 101),Z2650,Z3713⟩⟩,⟨⟨⟨Z159,Z3916,Z159,Z159⟩,Z1194,Z2167,(R u57 Z2923 57)⟩,⟨⟨Z516,Z3998,Z516,Z516⟩,(R u96 Z1587 96),Z2332,(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨Z736,Z4090,Z736,Z736⟩,Z1815,Z2457,Z3519⟩,⟨Z946,(R u101 Z1988 101),(R u101 (R u85 Z2746 85) 101),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),Z2046,Z2800⟩,⟨⟨Z360,Z3940,Z360,Z360⟩,(R Z1309 u28 28),(R Z2219 u123 123),(R u57 Z2955 57)⟩,⟨⟨Z567,(R Z4024 u84 84),Z567,Z567⟩,(R u101 (R u65 Z1704 65) 101),Z2368,Z3341⟩,⟨⟨Z784,Z4120,Z784,Z784⟩,(R Z1868 u116 116),Z2537,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u57 Z2067 57),(R u127 Z2850 127)⟩,⟨⟨(R u65 Z443 65),Z3962,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1467 21),Z2251,(R u57 Z3124 57)⟩,⟨⟨Z645,(R Z4043 u90 90),Z645,Z645⟩,Z1753,Z2387,Z3445⟩,⟨⟨(R u96 Z819 96),Z4142,(R u96 Z819 96),(R u96 Z819 96)⟩,(R u37 Z1907 37),Z2616,Z3660⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3900 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),Z2135,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z478,(R Z3982 u84 84),Z478,Z478⟩,(R u96 Z1530 96),(R u101 Z2304 101),Z3184⟩,⟨⟨Z703,(R Z4063 u91 91),Z703,Z703⟩,Z1785,(R u127 Z2424 127),Z3495⟩,⟨Z901,(R u101 Z1941 101),Z2657,Z3719⟩⟩,⟨⟨⟨Z174,(R Z3921 u76 76),Z174,Z174⟩,(R Z1206 u32 32),Z2181,(R u57 Z2927 57)⟩,⟨⟨Z520,Z4002,Z520,Z520⟩,(R u127 Z1599 127),Z2341,(R (R (R Z3286 u32 32) u60 60) u63 63)⟩,⟨⟨Z746,Z4099,Z746,Z746⟩,Z1822,Z2462,Z3525⟩,⟨Z959,(R u101 Z1998 101),Z2767,Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3827,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),Z2050,Z2804⟩,⟨⟨Z401,(R Z3945 u91 91),Z401,Z401⟩,Z1313,Z2223,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z578,(R Z4028 u84 84),Z578,Z578⟩,Z1726,Z2372,Z3380⟩,⟨⟨Z792,Z4126,Z792,Z792⟩,(R u37 Z1885 37),Z2563,Z3632⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,(R u85 Z1109 85),(R u57 Z2080 57),Z2859⟩,⟨⟨Z459,Z3967,Z459,Z459⟩,(R u85 Z1487 85),(R u124 Z2257 124),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z657,(R Z4048 u90 90),Z657,Z657⟩,Z1760,(R Z2406 u63 63),Z3452⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4148,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 Z1912 37),Z2636,Z3668⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,(R u85 Z1167 85),Z2141,(R u57 Z2915 57)⟩,⟨⟨Z503,(R Z3986 u91 91),Z503,Z503⟩,(R u96 Z1542 96),(R u101 Z2313 101),(R Z3206 u128 128)⟩,⟨⟨Z719,Z4082,Z719,Z719⟩,Z1797,(R u127 Z2428 127),Z3506⟩,⟨Z928,(R u37 Z1960 37),Z2666,Z3735⟩⟩,⟨⟨⟨Z284,(R Z3926 u76 76),Z284,Z284⟩,(R u96 Z1222 96),Z2191,(R u121 Z2932 121)⟩,⟨⟨Z528,Z4007,Z528,Z528⟩,(R u96 (R u92 Z1643 92) 96),Z2345,Z3319⟩,⟨⟨Z753,Z4105,Z753,Z753⟩,Z1840,Z2472,Z3550⟩,⟨Z990,Z2016,Z2776,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,Z2054,(R Z2830 u63 63)⟩,⟨⟨Z405,Z3950,Z405,Z405⟩,(R Z1363 u28 28),Z2228,(R u57 Z3013 57)⟩,⟨⟨(R Z589 u28 28),(R (R Z4034 u90 90) u91 91),(R Z589 u28 28),(R Z589 u28 28)⟩,Z1732,Z2376,Z3412⟩,⟨⟨Z805,Z4131,Z805,Z805⟩,(R u101 Z1891 101),(R Z2588 u116 116),Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u121 Z2100 121),Z2874⟩,⟨⟨Z469,Z3971,Z469,Z469⟩,Z1500,(R u124 Z2266 124),Z3173⟩,⟨⟨(R Z669 u69 69),(R Z4054 u91 91),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1765,Z2412,Z3462⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4154,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 Z1933 101),(R (R Z2644 u116 116) u123 123),Z3707⟩⟩,⟨⟨⟨Z155,Z3909,Z155,Z155⟩,Z1180,Z2158,(R u57 Z2919 57)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3994,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,Z1570,(R u101 Z2322 101),(R u127 Z3251 127)⟩,⟨⟨Z723,Z4086,Z723,Z723⟩,Z1808,Z2439,Z3512⟩,⟨Z941,Z1983,(R u37 (R u21 Z2720 21) 37),Z3756⟩⟩,⟨⟨⟨Z331,(R Z3930 u76 76),Z331,Z331⟩,(R Z1231 u84 84),Z2195,(R u121 Z2942 121)⟩,⟨⟨Z534,Z4013,Z534,Z534⟩,Z1659,Z2356,Z3325⟩,⟨⟨Z773,Z4110,Z773,Z773⟩,Z1844,(R Z2484 u128 128),Z3568⟩,⟨Z999,Z2025,Z2792,Z3784⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
