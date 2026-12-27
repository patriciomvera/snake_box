import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2520914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 57349) (lf 57349)) (node (lf 52231030431771) (lf 12885450816) (lf 52231030431771) (lf 52231030431771)) (lf 1564735) (lf 1826911)) (node (node (lf 40133852274697) (lf 3457381) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119098552453) (lf 983140) (lf 95119098552453) (lf 95119098552453)) (lf 56630151028807) (lf 1071984270166769830)) (node (node (lf 7674638256168252850312) (lf 92369177608216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234829) (lf 14832771277) (lf 132507192074449)) (node (node (lf 7896026205551489900690) (lf 13423108168) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1499191) (lf 1613973) (lf 8389599345))) (node (node (node (lf 872488965) (lf 3506487) (lf 872488965) (lf 872488965)) (node (lf 18144022470681) (lf 14362894422) (lf 18144022470681) (lf 18144022470681)) (lf 106115691372703) (lf 123710025162911)) (node (node (lf 92919001391241) (lf 3408241) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059377319) (lf 17047576702) (lf 100617059377319) (lf 100617059377319)) (lf 127008023044231) (lf 66527500738601)) (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 100949364644900102929432590) (lf 811091)) (node (node (lf 119307817394327) (lf 1335416) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 118761685827734) (lf 3326211))) (node (node (node (lf 13221798021) (lf 3375433) (lf 13221798021) (lf 13221798021)) (node (lf 123705863954589) (lf 17046683715) (lf 123705863954589) (lf 123705863954589)) (lf 106115691389105) (lf 123710025212121)) (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (lf 89464347826477860678582280) (lf 99135754527527676485861384) (lf 1941739)) (node (node (lf 47830433718291) (lf 10469998620) (lf 47830433718291) (lf 47830433718291)) (lf 26941055115281) (lf 62127843418185) (lf 8120901689)) (node (node (lf 10404369013426501156891) (lf 131952670539816) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953443865) (lf 14564384921) (lf 3490067))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 8264866511433774596240) (lf 15772336214) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 680003) (lf 13134568226422340206628)) (node (node (lf 96217938927759) (lf 9664102416) (lf 96217938927759) (lf 96217938927759)) (lf 10994736881380318609442) (lf 1679555) (lf 69826438291503)) (node (node (lf 100615582834835) (lf 10604183582) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 132506252353737) (lf 8523604031)) (node (node (lf 85837127663781805736230924) (lf 983092) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685107355) (lf 14967070875) (lf 3359007)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 86441664369572614550765582) (lf 123158187999296) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 34638576148511) (lf 69825498701911)) (node (node (lf 79791760605864921497911300) (lf 3424615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 94569074278532) (lf 15772467302) (lf 94569074278532) (lf 94569074278532)) (lf 56629748359175) (lf 66527500755045)) (node (node (lf 5570207763) (lf 10201096216) (lf 5570207763) (lf 5570207763)) (lf 12684992677) (lf 15906480325) (lf 1085498367919587504)) (node (node (lf 1253401) (lf 15033720928) (lf 1253401) (lf 1253401)) (lf 93696104730989123407855654) (lf 47834326425623) (lf 8389533761))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 18144022437905) (lf 1597540) (lf 18144022437905) (lf 18144022437905)) (lf 140200686117023) (lf 140202699612375)) (node (node (lf 7379382255801213173892) (lf 3359091) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774343) (lf 1015928) (lf 127004935774343) (lf 127004935774343)) (lf 8486466157489704943750) (lf 62129453998121)) (node (node (lf 10182836931262867980292) (lf 92369446043676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879702671) (lf 14027448463) (lf 8523817079)) (node (node (lf 119307280490633) (lf 17046986878) (lf 119307280490633) (lf 119307280490633)) (lf 31339772813337) (lf 66526963769431) (lf 3457285))) (node (node (node (lf 2617319431) (lf 3490121) (lf 2617319431) (lf 2617319431)) (node (lf 123705863954577) (lf 13422592072) (lf 123705863954577) (lf 123705863954577)) (lf 106115557171361) (lf 123710025113761)) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (lf 128104447385737) (lf 114912455614601) (lf 62129722662989)) (node (node (lf 30238247673863) (lf 92369580261406) (lf 30238247673863) (lf 30238247673863)) (lf 91882494649641645491191824) (lf 62127843385361) (lf 8255135803)) (node (node (lf 120407194837147) (lf 12214255668) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 15101272265) (lf 3375385))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (node (lf 417827) (lf 139652339056726) (lf 417827) (lf 417827)) (lf 1613893) (lf 57731273252903)) (node (node (lf 783713206245908614) (lf 109960827043856) (lf 783713206245908614) (lf 783713206245908614)) (lf 1925293) (lf 1794255) (lf 132507192058063)) (node (node (lf 118208171548823) (lf 11275624488) (lf 118208171548823) (lf 118208171548823)) (lf 8855234388183685070992) (lf 8855446076609906966728) (lf 17114710238)) (node (node (lf 121506572230797) (lf 12214362166) (lf 121506572230797) (lf 121506572230797)) (lf 33539064504349) (lf 68725718605853) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 122606218076311) (lf 15772155968) (lf 122606218076311) (lf 122606218076311)) (lf 69823216672815) (lf 52232909938719)) (node (node (lf 110511187370119) (lf 3178861) (lf 110511187370119) (lf 110511187370119)) (node (lf 30239321546759) (lf 139653412798566) (lf 30239321546759) (lf 30239321546759)) (lf 98531217785703672605851654) (lf 62129454243913)) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 15906480269) (lf 1085497268139327664)) (node (node (lf 84628054252200188107210772) (lf 15436374118) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730988573316399126) (lf 103367511405016791359471638) (lf 8120967233))) (node (node (node (lf 78582687194285503361908741) (lf 3178821) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 53328528793617) (lf 1597547) (lf 53328528793617) (lf 53328528793617)) (lf 105015642808479) (lf 140202699579551)) (node (node (lf 15944059559941) (lf 3539315) (lf 15944059559941) (lf 15944059559941)) (lf 6715398561535624495238) (lf 57729259986953) (lf 128108608430249)) (node (node (lf 86321931657349) (lf 10469531676) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 16040845519) (lf 8523800679)) (node (node (lf 7969822190145161576596) (lf 11274838056) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136297) (lf 66526426882073) (lf 3522823))) (node (node (node (lf 4764917767) (lf 3293515) (lf 4764917767) (lf 4764917767)) (node (lf 106113677893777) (lf 131954818023496) (lf 106113677893777) (lf 106113677893777)) (lf 869299194305118384) (lf 1013431976714764448)) (node (node (lf 918828892453732493) (lf 3383707) (lf 918828892453732493) (lf 918828892453732493)) (lf 8560118009301034123428) (lf 8560262142083443769540) (lf 110016824881924623630434348)) (node (node (lf 47830836371475) (lf 10603749406) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783057) (lf 132506252353743) (lf 8389501021)) (node (node (lf 981871590655615122) (lf 13422362676) (lf 981871590655615122) (lf 981871590655615122)) (lf 105565532897432) (lf 1008925627905540248) (lf 3490073))) (node (node (node (lf 22541666164743) (lf 3375457) (lf 22541666164743) (lf 22541666164743)) (node (lf 1351717) (lf 15772418144) (lf 1351717) (lf 1351717)) (lf 11953940561512599404548) (lf 108203214755541699262988326)) (node (node (lf 44533509398541) (lf 131951059927056) (lf 44533509398541) (lf 44533509398541)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 140203773452495)) (node (node (lf 100615985488019) (lf 12215148598) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 5839151123) (lf 140203706269886)) (node (node (lf 8117414157133615939732) (lf 123157516910646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33538661785629) (lf 15101305051) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843104918) (lf 139650862661696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405495) (lf 140202833862875)) (node (node (lf 110510650499205) (lf 3211631) (lf 110510650499205) (lf 110510650499205)) (node (lf 56628540137479) (lf 1925240) (lf 56628540137479) (lf 56628540137479)) (lf 127008023060679) (lf 66528037642341)) (node (node (lf 15944596496403) (lf 15771828248) (lf 15944596496403) (lf 15944596496403)) (lf 4228259887) (lf 6376005711) (lf 974899)) (node (node (lf 88520954929301) (lf 1925283) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552431766) (lf 122609976533143) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 53328528777233) (lf 983107) (lf 53328528777233) (lf 53328528777233)) (lf 9371806279240076607646) (lf 1843297)) (node (node (lf 9887797121270329483268) (lf 3449251) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 22542605918217) (lf 99135164195684672269221896) (lf 128108541313192)) (node (node (lf 702645114753925252) (lf 123155772080156) (lf 702645114753925252) (lf 702645114753925252)) (lf 8781505959783715618958) (lf 1712209) (lf 7986798647)) (node (node (lf 1269787) (lf 123156577386536) (lf 1269787) (lf 1269787)) (lf 66524816023605) (lf 66526426767385) (lf 3244301))) (node (node (node (lf 10134560903) (lf 3539279) (lf 10134560903) (lf 10134560903)) (node (lf 123705863905425) (lf 123159664394326) (lf 123705863905425) (lf 123705863905425)) (lf 869298094524989600) (lf 6913040483)) (node (node (lf 43432789811215) (lf 85771570872336) (lf 43432789811215) (lf 43432789811215)) (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 130307833036972)) (node (node (lf 47832447049751) (lf 123155906297886) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833321) (lf 132505178579145) (lf 14020088513050138345532)) (node (node (lf 1286173) (lf 15435874356) (lf 1286173) (lf 1286173)) (lf 4228358203) (lf 6376087579) (lf 3391773))) (node (node (node (lf 22541666164741) (lf 3539297) (lf 22541666164741) (lf 22541666164741)) (node (lf 55528088969221) (lf 139653010145376) (lf 55528088969221) (lf 55528088969221)) (lf 13758931077) (lf 130857454854342)) (node (node (lf 6493974569610265067656) (lf 85772107743256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315267629) (lf 7315497029) (lf 1974385)) (node (node (lf 118209782210711) (lf 1597475) (lf 118209782210711) (lf 118209782210711)) (lf 11363464596172608782356) (lf 1810649) (lf 8523849793)) (node (node (lf 1302559) (lf 131953610063926) (lf 1302559) (lf 1302559)) (lf 106115557187741) (lf 15101304989) (lf 3457321))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 286725) (lf 286725)) (node (lf 52228882882575) (lf 13087801408) (lf 52228882882575) (lf 52228882882575)) (lf 35738356244535) (lf 53332690034775)) (node (node (lf 40134926016521) (lf 3539301) (lf 40134926016521) (lf 40134926016521)) (node (lf 94569275629730) (lf 1015908) (lf 94569275629730) (lf 94569275629730)) (lf 43435608825863) (lf 130857387475110)) (node (node (lf 7674638256168252833928) (lf 10200973336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686309) (lf 15906513101) (lf 132507192074417)) (node (node (lf 7896026202252887867526) (lf 14362001443) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34638441930791) (lf 120960776175764) (lf 8389599329))) (node (node (node (lf 1409359877) (lf 3522871) (lf 1409359877) (lf 1409359877)) (node (lf 18144022470673) (lf 15033172035) (lf 18144022470673) (lf 18144022470673)) (lf 140200686117047) (lf 140202833862863)) (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005338443943) (lf 16107110512) (lf 127005338443943) (lf 127005338443943)) (lf 7896134315035445444742) (lf 57731139051561)) (node (node (lf 29138736029701) (lf 86871887822876) (lf 29138736029701) (lf 29138736029701)) (lf 7449468943) (lf 14027448519) (lf 811059)) (node (node (lf 88520954912905) (lf 1015843) (lf 88520954912905) (lf 88520954912905)) (lf 1515577) (lf 122060220711062) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106113677910169) (lf 17047249022) (lf 106113677910169) (lf 106113677910169)) (lf 106115691389089) (lf 123710025212113)) (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (lf 89464347826477860678565896) (lf 114912455614661) (lf 1958123)) (node (node (lf 17044108140551) (lf 139648446742556) (lf 17044108140551) (lf 17044108140551)) (lf 35737416572945) (lf 44535388905489) (lf 13872496543862660726840)) (node (node (lf 10404369013426366930962) (lf 11275272232) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 66524816023593) (lf 123709622509769) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (node (lf 1335331) (lf 131955757547606) (lf 1335331) (lf 1335331)) (lf 811075) (lf 13134550210374361710628)) (node (node (lf 113810124972175) (lf 100065222246416) (lf 113810124972175) (lf 113810124972175)) (lf 1433773) (lf 1794253) (lf 110620845065368920025317422)) (node (node (lf 118207768879251) (lf 10604216350) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 123709085524113) (lf 69826438225983)) (node (node (lf 88521223397525) (lf 1015860) (lf 88521223397525) (lf 88521223397525)) (lf 12819325083) (lf 122060556427418) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 1106053) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 12885721152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 69823216705591) (lf 53332690001951)) (node (node (lf 84122371432583) (lf 3457383) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (lf 56630687948871) (lf 57731273498697)) (node (node (lf 1812127763) (lf 13087473688) (lf 1812127763) (lf 1812127763)) (lf 11611185293) (lf 13758931085) (lf 8892402629997261095088)) (node (node (lf 18143619768341) (lf 819235) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730989123407855638) (lf 103367511432038939215151174) (lf 8389402689))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 35736342749209) (lf 15435874371) (lf 35736342749209) (lf 35736342749209)) (lf 105015911309471) (lf 140202699612319)) (node (node (lf 7379454313395251101828) (lf 3391859) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059360903) (lf 17046683768) (lf 100617059360903) (lf 100617059360903)) (lf 1646665) (lf 66527500509225)) (node (node (lf 86321931657363) (lf 10469408796) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 14966972615) (lf 8121147495)) (node (node (lf 119309428007061) (lf 11274715176) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136309) (lf 53332287348761) (lf 3514795))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 123708011454623) (lf 126457259802696) (lf 123708011454623) (lf 123708011454623)) (lf 106115557105825) (lf 123709890896033)) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (lf 101716705222793) (lf 119310502125705) (lf 68726792429645)) (node (node (lf 47830433718279) (lf 10603626526) (lf 47830433718279) (lf 47830433718279)) (lf 106114751783081) (lf 101553901350691461298487312) (lf 8389615725)) (node (node (lf 120407060603027) (lf 12885426228) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719513) (lf 15101272217) (lf 3408153))) (node (node (node (lf 1122313) (lf 3178841) (lf 1122313) (lf 1122313)) (node (lf 811043) (lf 15033204832) (lf 811043) (lf 811043)) (lf 55530505183301) (lf 61029808136231)) (node (node (lf 927837190414786694) (lf 117657408552976) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433763) (lf 1925327) (lf 132507192058031)) (node (node (lf 100615582834823) (lf 426019) (lf 100615582834823) (lf 100615582834823)) (lf 3691421747) (lf 8265082710607389065360) (lf 17114710206)) (node (node (lf 121508719730843) (lf 13087719478) (lf 121508719730843) (lf 121508719730843)) (lf 68723570860085) (lf 68725987057741) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 131954281152576) (lf 105014031999119) (lf 105014031999119)) (lf 69823216672799) (lf 52232641437727)) (node (node (lf 110512261111943) (lf 3244397) (lf 110512261111943) (lf 110512261111943)) (node (lf 56628540153895) (lf 16107044971) (lf 56628540153895) (lf 56628540153895)) (lf 118211393167559) (lf 66527500755017)) (node (node (lf 10403111059) (lf 10201366552) (lf 10403111059) (lf 10403111059)) (lf 15906218125) (lf 8707854109071898083468) (lf 1007735)) (node (node (lf 84628054252196339615170568) (lf 876579) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015777091751) (lf 103367511432038939215052822) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 18143888220177) (lf 1925315) (lf 18143888220177) (lf 18143888220177)) (lf 140200551833775) (lf 140202699514015)) (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (lf 8486285992611741450374) (lf 48933703852101) (lf 132506789159081)) (node (node (lf 10537345173) (lf 13087506460) (lf 10537345173) (lf 10537345173)) (lf 12819226767) (lf 14966972559) (lf 8523800663)) (node (node (lf 7969822186296669536392) (lf 13087604776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136281) (lf 66526963769417) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3342667) (lf 4765048839) (lf 4765048839)) (node (lf 123705863938193) (lf 13422755912) (lf 123705863938193) (lf 123705863938193)) (lf 869299194305118368) (lf 1013431976714698912)) (node (node (lf 918828892453707908) (lf 3473791) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 132507057627309)) (node (node (lf 47832446984211) (lf 13087522846) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 123709085573265) (lf 8389500989)) (node (node (lf 981886983952629915) (lf 14362001460) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717040758936) (lf 1794139) (lf 3522841))) (node (node (node (lf 40133852209159) (lf 3408225) (lf 40133852209159) (lf 40133852209159)) (node (lf 29140078370853) (lf 131956428636256) (lf 29140078370853) (lf 29140078370853)) (lf 13758963909) (lf 108203214782563847118569510)) (node (node (lf 44533509529617) (lf 9664659472) (lf 44533509529617) (lf 44533509529617)) (lf 1417261) (lf 1679437) (lf 140203773452463)) (node (node (lf 118209782145171) (lf 12885426211) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 6107586579) (lf 8523849849)) (node (node (lf 8117414157133615939724) (lf 12214632502) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570810925) (lf 123709890977949) (lf 3375401)))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843104910) (lf 13422362691) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691405471) (lf 123710025195679)) (node (node (lf 92919001325701) (lf 3244399) (lf 92919001325701) (lf 92919001325701)) (node (lf 88858040197222780681601030) (lf 1015915) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 118210990497927) (lf 62129454227529)) (node (node (lf 29138736029715) (lf 131951596797976) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 7449747535) (lf 1007715)) (node (node (lf 84122774184073) (lf 16107044899) (lf 84122774184073) (lf 84122774184073)) (lf 104465954168998) (lf 122060287959238) (lf 3252619))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 53328528744465) (lf 1597560) (lf 53328528744465) (lf 53328528744465)) (lf 1581121) (lf 6510338129)) (node (node (lf 86321394720901) (lf 3473785) (lf 86321394720901) (lf 86321394720901)) (lf 89464347826477860678582308) (lf 99135754491495030974873608) (lf 893035)) (node (node (lf 1237015) (lf 126454307012636) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 53331750412361) (lf 7986667575)) (node (node (lf 17044376608787) (lf 11275108392) (lf 17044376608787) (lf 17044376608787)) (lf 31339638497305) (lf 12691792317210438467608) (lf 3457297))) (node (node (node (lf 11208302727) (lf 3178833) (lf 11208302727) (lf 11208302727)) (node (lf 123708011454617) (lf 14362116182) (lf 123708011454617) (lf 123708011454617)) (lf 1597507) (lf 59930430971941)) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (lf 368675) (lf 8560262142083443753096) (lf 1957999)) (node (node (lf 47832446984199) (lf 126454441230366) (lf 47832446984199) (lf 47832446984199)) (lf 106114751766673) (lf 132506252353741) (lf 2089087)) (node (node (lf 51131384569883) (lf 876596) (lf 51131384569883) (lf 51131384569883)) (lf 4094124083) (lf 104576584825608357357961242) (lf 3440925))) (node (node (node (lf 40133852209157) (lf 3375461) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528894341157) (lf 15435874404) (lf 55528894341157) (lf 55528894341157)) (lf 918844288368394372) (lf 130857454854310)) (node (node (lf 7674566190327676371080) (lf 86871619387416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094009381) (lf 7315496973) (lf 7584211025)) (node (node (lf 118209782145159) (lf 1335363) (lf 118209782145159) (lf 118209782145159)) (lf 11363446580124630417428) (lf 1810629) (lf 8523817073)) (node (node (lf 52231030448159) (lf 12214796342) (lf 52231030448159) (lf 52231030448159)) (lf 106115557073053) (lf 123709890863261) (lf 3506473))))) (node (node (node (node (node (lf 286727) (lf 3260715) (lf 286727) (lf 286727)) (node (lf 52231030431759) (lf 109964048269376) (lf 52231030431759) (lf 52231030431759)) (lf 35738356211759) (lf 53332690034719)) (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (node (lf 774711505958748292) (lf 17046683748) (lf 774711505958748292) (lf 774711505958748292)) (lf 56630687899719) (lf 1908841)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 14027432077) (lf 132507191877809)) (node (node (lf 7896026205551489900678) (lf 14362632278) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638307581975) (lf 1761367) (lf 8389599297))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 35736342749213) (lf 15033983072) (lf 35736342749213) (lf 35736342749213)) (lf 106115691307167) (lf 123710025097375)) (node (node (lf 110512261243017) (lf 3506545) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707719) (lf 16107143280) (lf 100616656707719) (lf 100616656707719)) (lf 8486430125394151096454) (lf 66528037642313)) (node (node (lf 29139004465157) (lf 10469269532) (lf 29139004465157) (lf 29139004465157)) (lf 11879702695) (lf 14966989007) (lf 679987)) (node (node (lf 101715631349909) (lf 1335420) (lf 101715631349909) (lf 101715631349909)) (lf 35737953558581) (lf 1777753) (lf 3391749))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 123705863954585) (lf 117661166649416) (lf 123705863954585) (lf 123705863954585)) (lf 106115691323553) (lf 123710025212065)) (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (lf 128104447402149) (lf 128106595147973) (lf 1941613)) (node (node (lf 30238650343447) (lf 10603487262) (lf 30238650343447) (lf 30238650343447)) (lf 62125695639569) (lf 53331750395921) (lf 8523849851)) (node (node (lf 87421711769747) (lf 11275305000) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023577) (lf 123709622509721) (lf 3277077))) (node (node (node (lf 11208417415) (lf 3473751) (lf 11208417415) (lf 11208417415)) (node (lf 303139) (lf 14362280022) (lf 303139) (lf 303139)) (lf 1614019) (lf 13134568226422339960868)) (node (node (lf 96217938911367) (lf 9664225296) (lf 96217938911367) (lf 96217938911367)) (lf 1417379) (lf 1925325) (lf 110621361578709332567638062)) (node (node (lf 87421443301511) (lf 139648580960286) (lf 87421443301511) (lf 87421443301511)) (lf 132503030800529) (lf 132505178546321) (lf 115457101795695841518534718)) (node (node (lf 103914654638235) (lf 17046683700) (lf 103914654638235) (lf 103914654638235)) (lf 104466222637210) (lf 1810525) (lf 3490079)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 88521357615255) (lf 126456722931776) (lf 88521357615255) (lf 88521357615255)) (lf 69823216705567) (lf 69825498701855)) (node (node (lf 92918464454791) (lf 3506535) (lf 92918464454791) (lf 92918464454791)) (node (lf 30239724216359) (lf 15436021862) (lf 30239724216359) (lf 30239724216359)) (lf 56630687883271) (lf 57731273498665)) (node (node (lf 82814444134824463330082835) (lf 109961363914776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906218149) (lf 15906611405) (lf 1085498367919390896)) (node (node (lf 84626873552489231146975240) (lf 1335396) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 93696104703966975552176150) (lf 103366625961301253300994070) (lf 8121098337))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 53328528793625) (lf 15436636262) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866551) (lf 140202699579599)) (node (node (lf 7379454317793297612932) (lf 3473779) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 127005875364007) (lf 17046683772) (lf 127005875364007) (lf 127005875364007)) (lf 48933166964805) (lf 132506789404873)) (node (node (lf 10268876947) (lf 100066027552796) (lf 10268876947) (lf 10268876947)) (lf 12819226791) (lf 16040714439) (lf 8121147479)) (node (node (lf 119307817394313) (lf 100066832859176) (lf 119307817394313) (lf 119307817394313)) (lf 35737953558569) (lf 66526426882121) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3195211) (lf 4764852231) (lf 4764852231)) (node (lf 106113677893785) (lf 13422649416) (lf 106113677893785) (lf 106113677893785)) (lf 106115288670369) (lf 1013431976714764496)) (node (node (lf 774704907479523460) (lf 3539325) (lf 774704907479523460) (lf 774704907479523460)) (lf 128105521160329) (lf 128106595147913) (lf 68726792429613)) (node (node (lf 47832447000599) (lf 100066161770526) (lf 47832447000599) (lf 47832447000599)) (lf 97318524493969) (lf 123709085573321) (lf 8389615677)) (node (node (lf 120409073901723) (lf 548916) (lf 120409073901723) (lf 120409073901723)) (lf 101717107875993) (lf 14564270233) (lf 3424537))) (node (node (node (lf 22541129293831) (lf 3359067) (lf 22541129293831) (lf 22541129293831)) (node (lf 1351843) (lf 126458870415456) (lf 1351843) (lf 1351843)) (lf 55530236715013) (lf 108203214782563847118798918)) (node (node (lf 927837191354310790) (lf 123154966773776) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532079) (lf 1794243) (lf 140203907735759)) (node (node (lf 118207768879239) (lf 1335348) (lf 118207768879239) (lf 118207768879239)) (lf 3959857203) (lf 8855378520966094717072) (lf 17114579134)) (node (node (lf 6936696433977169445004) (lf 109963377180726) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221977629) (lf 68725987057693) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 122606218043535) (lf 12885884992) (lf 122606218043535) (lf 122606218043535)) (lf 69823216607263) (lf 69825364418591)) (node (node (lf 84122371432581) (lf 3309933) (lf 84122371432581) (lf 84122371432581)) (node (lf 56627600613383) (lf 16108052592) (lf 56627600613383) (lf 56627600613383)) (lf 127007486189767) (lf 66527500754985)) (node (node (lf 84672462880915) (lf 126454038577176) (lf 84672462880915) (lf 84672462880915)) (lf 8707709976289488437388) (lf 1695823) (lf 974947)) (node (node (lf 84628054252200188107210760) (lf 1925155) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015777091735) (lf 103367511432038389123694614) (lf 3187075))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 35736342732825) (lf 16107044931) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833759) (lf 8265145767599913156766)) (node (node (lf 42333143965709) (lf 3375481) (lf 42333143965709) (lf 42333143965709)) (lf 8486322024707295297670) (lf 48933166948361) (lf 131957033582792)) (node (node (lf 10268876933) (lf 109961632350236) (lf 10268876933) (lf 10268876933)) (lf 16040583343) (lf 16040714383) (lf 8523800631)) (node (node (lf 7969822190145161576584) (lf 109962437656616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542185) (lf 53332287234073) (lf 3211529))) (node (node (node (lf 79187223900077411688054791) (lf 3391821) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 123708011454621) (lf 13422788680) (lf 123708011454621) (lf 123708011454621)) (lf 869299194305052832) (lf 1013431976446263456)) (node (node (lf 17043571204103) (lf 3539327) (lf 17043571204103) (lf 17043571204103)) (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 131957302051020)) (node (node (lf 30238650327047) (lf 109961766567966) (lf 30238650327047) (lf 30238650327047)) (lf 106114751766697) (lf 132505178595473) (lf 8389369917)) (node (node (lf 981886983818403986) (lf 15033172020) (lf 981886983818403986) (lf 981886983818403986)) (lf 105565532782744) (lf 6376104027) (lf 3244315))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 13745036271621) (lf 13745036271621)) (node (lf 29139809902597) (lf 15033368672) (lf 29139809902597) (lf 29139809902597)) (lf 112713432342661) (lf 128108608413863)) (node (node (lf 82209907429036952849072136) (lf 9664692240) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288703013) (lf 5436448837) (lf 8855513644349823500462)) (node (node (lf 100615985488007) (lf 12886237248) (lf 100615985488007) (lf 100615985488007)) (lf 33538661720085) (lf 12470404365078690807826) (lf 8523849841)) (node (node (lf 8117414155484147122316) (lf 126456051843126) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570810909) (lf 14832853149) (lf 3408169)))) (node (node (node (node (lf 873787397950718084) (lf 3408183) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8191210140627843072142) (lf 13423370312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200686117051) (lf 123710025162959)) (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (node (lf 88859811084653856798556166) (lf 1925244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127007083520135) (lf 62129454227497)) (node (node (lf 29139004465171) (lf 10201530392) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 6375989319) (lf 1007699)) (node (node (lf 88520954929289) (lf 16107462768) (lf 88520954929289) (lf 88520954929289)) (lf 104465954168982) (lf 999917878962077846) (lf 3260675))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 88521357631633) (lf 1015875) (lf 88521357631633) (lf 88521357631633)) (lf 96716463925156082222497824) (lf 6510288977)) (node (node (lf 95117487743109) (lf 3506553) (lf 95117487743109) (lf 95117487743109)) (lf 89464347790445215167578120) (lf 99135754527523827993837576) (lf 909419)) (node (node (lf 17044108140563) (lf 131951865233436) (lf 17044108140563) (lf 17044108140563)) (lf 26941189333009) (lf 44535523123217) (lf 8121032793)) (node (node (lf 32437673631771) (lf 126455112319016) (lf 32437673631771) (lf 32437673631771)) (lf 66524279119913) (lf 15101272279) (lf 3490065))) (node (node (node (lf 13355786375) (lf 3293521) (lf 13355786375) (lf 13355786375)) (node (lf 123708011454609) (lf 126458199326806) (lf 123708011454609) (lf 123708011454609)) (lf 565315) (lf 59930162274341)) (node (node (lf 96216999387271) (lf 10939924496) (lf 96216999387271) (lf 96216999387271)) (lf 385059) (lf 12175328519692063703106) (lf 62129856897071)) (node (node (lf 84023517438318590189256710) (lf 15771877406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607917) (lf 123709085556881) (lf 8523735135)) (node (node (lf 85837127663781805736280084) (lf 1925172) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94905178124558541550665754) (lf 14967087323) (lf 3490077))) (node (node (node (lf 40134925950981) (lf 3391845) (lf 40134925950981) (lf 40134925950981)) (node (lf 55528894275589) (lf 1925220) (lf 55528894275589) (lf 55528894275589)) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 7674638247921714299016) (lf 10200834072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315234853) (lf 100344827939109294114897932) (lf 111225344864161882050265136)) (node (node (lf 6715326495144419672198) (lf 1597603) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363464594523139899412) (lf 14832672917) (lf 8523817057)) (node (node (lf 17044242358287) (lf 12214829110) (lf 17044242358287) (lf 17044242358287)) (lf 105565801365676) (lf 14832738461) (lf 3522857))))) (node (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 86441664369572614550798358) (lf 117660629778496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211743) (lf 53332690001999)) (node (node (lf 79790579942186610048679940) (lf 3408231) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92370051022980) (lf 15435915366) (lf 92370051022980) (lf 92370051022980)) (lf 47833655336967) (lf 62129454243941)) (node (node (lf 1543675923) (lf 105563317338136) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 14832738501) (lf 1085498367919587536)) (node (node (lf 7896026205551422750854) (lf 15033172003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93694038668630720082395158) (lf 48934106488855) (lf 8389533793))) (node (node (node (lf 4630585349) (lf 3277119) (lf 4630585349) (lf 4630585349)) (node (lf 53328528793629) (lf 819267) (lf 53328528793629) (lf 53328528793629)) (lf 140200686117039) (lf 140202833862815)) (node (node (lf 6198790635083801870468) (lf 3539313) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 139654083887216) (lf 127005875314855) (lf 127005875314855)) (lf 8486466154191170060422) (lf 66528037642281)) (node (node (lf 10182728842672787832836) (lf 10940022812) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819243183) (lf 16040730831) (lf 13651140118577370775602)) (node (node (lf 101715094446217) (lf 17046683683) (lf 101715094446217) (lf 101715094446217)) (lf 31339772813353) (lf 53332287348809) (lf 3416479))) (node (node (node (lf 1543577607) (lf 3457353) (lf 1543577607) (lf 1543577607)) (node (lf 106113677910161) (lf 123158724870216) (lf 106113677910161) (lf 106113677910161)) (lf 106115557171377) (lf 123710025179297)) (node (node (lf 95118293049477) (lf 3391869) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824393) (lf 110514274869385) (lf 68727060930661)) (node (node (lf 47830836387863) (lf 10940039198) (lf 47830836387863) (lf 47830836387863)) (lf 91882494649641645491191848) (lf 53331750363153) (lf 8389615675)) (node (node (lf 102815008792731) (lf 139649252048936) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 119311441666201) (lf 3277079))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (node (lf 319523) (lf 14362312790) (lf 319523) (lf 319523)) (lf 1630403) (lf 1892455)) (node (node (lf 113811198828687) (lf 13087408144) (lf 113811198828687) (lf 113811198828687)) (lf 1532077) (lf 1695939) (lf 140203907735783)) (node (node (lf 100615985504407) (lf 11274616867) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607889) (lf 132506252353681) (lf 140203773386943)) (node (node (lf 103914386186381) (lf 105565330604086) (lf 103914386186381) (lf 103914386186381)) (lf 1548349) (lf 68725987057755) (lf 3522847)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 122606352326807) (lf 12885778496) (lf 122606352326807) (lf 122606352326807)) (lf 34638307647519) (lf 69825364451415)) (node (node (lf 92919001325703) (lf 3539303) (lf 92919001325703) (lf 92919001325703)) (node (lf 56628003282983) (lf 15436054630) (lf 56628003282983) (lf 56628003282983)) (lf 98530627489893313900199942) (lf 66528037642343)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 12684992653) (lf 14832738445) (lf 1085498367650955440)) (node (node (lf 84628054144109948558278664) (lf 15435874339) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93696104730989123407757334) (lf 103367511432038939215151126) (lf 8121098305))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 35736342749201) (lf 1925187) (lf 35736342749201) (lf 35736342749201)) (lf 140200551866527) (lf 122609976598687)) (node (node (lf 1155085) (lf 3506547) (lf 1155085) (lf 1155085)) (lf 127005875298439) (lf 40136939708425) (lf 132506789404841)) (node (node (lf 10537312403) (lf 105563585773596) (lf 10537312403) (lf 10537312403)) (lf 11745419407) (lf 13893165199) (lf 8121147447)) (node (node (lf 7969714099905612644488) (lf 105564391079976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772715033) (lf 48934106505241) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3244363) (lf 2617434119) (lf 2617434119)) (node (lf 123705863938201) (lf 15772221512) (lf 123705863938201) (lf 123705863938201)) (lf 7121298999747529801888) (lf 8302034753247350751392)) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (lf 6789194545579406164104) (lf 114912455598217) (lf 110016382146554406048989228)) (node (node (lf 30238650327059) (lf 105563719991326) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849705) (lf 132505178595529) (lf 68727732019261)) (node (node (lf 837756402579759250) (lf 1597492) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288604825) (lf 123709622395033) (lf 3473689))) (node (node (node (lf 40133315338247) (lf 3318163) (lf 40133315338247) (lf 40133315338247)) (node (lf 1368227) (lf 15033262176) (lf 1368227) (lf 1368227)) (lf 11953832472922519257092) (lf 108203214782563847118798886)) (node (node (lf 1187857) (lf 126453501706256) (lf 1187857) (lf 1187857)) (lf 1532067) (lf 1925339) (lf 140203907735727)) (node (node (lf 118209782161559) (lf 12214255651) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 6107619411) (lf 140203706269886)) (node (node (lf 8117288054694580748428) (lf 117659958689846) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311925) (lf 68725718491165) (lf 3227943)))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 7010483411371519295630) (lf 12885917760) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 96114251527134608856825886) (lf 123710025195735)) (node (node (lf 92918464454789) (lf 3342701) (lf 92918464454789) (lf 92918464454789)) (node (lf 56628540203047) (lf 983147) (lf 56628540203047) (lf 56628540203047)) (lf 113812943986823) (lf 57731273269289)) (node (node (lf 1220629) (lf 10201423896) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 5436465223) (lf 974931)) (node (node (lf 84628054252200188107194376) (lf 1335403) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015642742935) (lf 122610110881943) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 53328528777241) (lf 16107724912) (lf 53328528777241) (lf 53328528777241)) (lf 140200551768223) (lf 9371950412022486253726)) (node (node (lf 24740957888517) (lf 3408249) (lf 24740957888517) (lf 24740957888517)) (lf 1384489) (lf 99135754527527676485877828) (lf 131957033582760)) (node (node (lf 10537312389) (lf 117658213859356) (lf 10537312389) (lf 10537312389)) (lf 16040452239) (lf 8781650092566125265038) (lf 7986798679)) (node (node (lf 7969822190145161560200) (lf 117659019165736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542169) (lf 66526963769369) (lf 3178765))) (node (node (node (lf 9597689991) (lf 3440975) (lf 9597689991) (lf 9597689991)) (node (lf 106113677861009) (lf 139651399532616) (lf 106113677861009) (lf 106113677861009)) (lf 869299194036617376) (lf 1013430876934635680)) (node (node (lf 25840603766799) (lf 83572547584016) (lf 25840603766799) (lf 25840603766799)) (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 131957302050988)) (node (node (lf 47830836371463) (lf 117658348077086) (lf 47830836371463) (lf 47830836371463)) (lf 97318390276241) (lf 123709085556937) (lf 68726792364093)) (node (node (lf 981886983952621714) (lf 819252) (lf 981886983952621714) (lf 981886983952621714)) (lf 1531963) (lf 6376087635) (lf 3293467))) (node (node (node (lf 40133315338245) (lf 3514795) (lf 40133315338245) (lf 40133315338245)) (node (lf 55528894308389) (lf 15033401440) (lf 55528894308389) (lf 55528894308389)) (lf 13490495621) (lf 131407143297191)) (node (node (lf 82209907429036952849055752) (lf 139647641436176) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094042157) (lf 5436448781) (lf 9372022478413690945710)) (node (node (lf 118208171532423) (lf 548899) (lf 118208171532423) (lf 118208171532423)) (lf 11363464596172608782372) (lf 14832836805) (lf 8523849825)) (node (node (lf 8117414157133615890572) (lf 15772074038) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570745373) (lf 15101305037) (lf 3424553)))) (node (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 14362001475) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 140202833862871)) (node (node (lf 110512261111941) (lf 3342703) (lf 110512261111941) (lf 110512261111941)) (node (lf 88859811120685952352403462) (lf 17046683755) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 127008023109831) (lf 66527500738633)) (node (node (lf 15944596496389) (lf 10201563160) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 7449731143) (lf 1007667)) (node (node (lf 101715631349911) (lf 983075) (lf 101715631349911) (lf 101715631349911)) (lf 101167352037526) (lf 122060287959190) (lf 3293443))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (node (lf 106113677910173) (lf 1597564) (lf 106113677910173) (lf 106113677910173)) (lf 106115691421873) (lf 106389051217826615441096736)) (node (node (lf 112709673787525) (lf 3539321) (lf 112709673787525) (lf 112709673787525)) (lf 89464347826474012186542088) (lf 99135754527527676485877768) (lf 876643)) (node (node (lf 30238247673875) (lf 10469965852) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622097) (lf 53331750395977) (lf 8121032761)) (node (node (lf 50029859676187) (lf 15771959336) (lf 50029859676187) (lf 50029859676187)) (lf 66524279119897) (lf 14564384969) (lf 3358995))) (node (node (node (lf 10134610055) (lf 3342675) (lf 10134610055) (lf 10134610055)) (node (lf 7084274890716363292816) (lf 14362173526) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 581699) (lf 13134568226422340206660)) (node (node (lf 113809185431687) (lf 92368640737296) (lf 113809185431687) (lf 113809185431687)) (lf 483375) (lf 1695949) (lf 69826438291535)) (node (node (lf 87421443301523) (lf 131951999451166) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833297) (lf 132505178579089) (lf 8523735103)) (node (node (lf 85837127663781805736280076) (lf 16107044916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12819341499) (lf 14832853147) (lf 3522845))) (node (node (node (lf 22541666230281) (lf 3424613) (lf 22541666230281) (lf 22541666230281)) (node (lf 88255274378863047984037892) (lf 16107044964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 47834058006599) (lf 127558852591782)) (node (node (lf 7674638256168252850316) (lf 10939990040) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315365933) (lf 14027432133) (lf 132507192107241)) (node (node (lf 7895918115861830975622) (lf 13422362659) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464596172608667668) (lf 1810581) (lf 8523817025)) (node (node (lf 34636696870927) (lf 139650191573046) (lf 34636696870927) (lf 34636696870927)) (lf 103916332482716) (lf 1008927827197264028) (lf 3162411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2abe24285a70b15 0x2ac620e842705e1 0x163243ec8c910f9 0x21842c6c5930e2e) (w 0x6542c9c7c90f5e 0x2ace30585ab0e2f 0x2ad630585ab0b19 0x218255bc62d0b35)) (q (w 0x2ae6420886191a2 0x1f2455dc8d11035 0xdac0c8838b157b 0x231e46488c6957f) (w 0x78e0f18111039d 0x7bc0fb83e103ad 0x163c43087c89583 0x2042d781951587))) (q (q (w 0x1c64392858e958b 0x188c30c84f0958f 0x2b2e1b5838a9593 0x5a42cf4acd82b2) (w 0x233e46888ce959f 0x2b460af81650039 0x1672569c1590b21 0xde256ac61d0926)) (q (w 0xedc1f68ad78242 0x51c55a4ad98e4a 0x285c1258962956b 0x10941784adb94ee) (w 0x90c0da441b8836 0x2b7632c866c884b 0x1f6256fc5cd14a5 0x92c50a47d99192)))) (q (q (q (w 0x1f6a570ca7512c2 0x20aa571c8131172 0x230c426482b9192 0x28541e789c295cb) (w 0x96c121895895cf 0x2bae1e781b515d3 0x85a576c5610c99 0x172c4dc4aef8852)) (q (w 0x1ebc454872695e3 0x92c31386509153 0x172c2e68a4695e7 0x204e45c881295eb) (w 0x252c4f286310b3d 0x2bac5044af793a6 0x9144a74aeb9372 0x2bae0da8aeb04b6))) (q (q (w 0x219257cc4290ed9 0x203a57dc88b1146 0x2bfe1c48afd9576 0x279a580c4350739) (w 0x26b2581c9af079a 0x2c0e58183cb079e 0xdf2582c3ab06f5 0x21d2571c1e115c6)) (q (w 0x20ac408487590ee 0x2c044f3482b887a 0x12642d04b079432 0x2c2e573891c9613) (w 0x29e2577c24315dd 0x1672586ca570b9e 0x29aa587c61f0936 0x2aec4144b118d12))))) (q (q (q (q (w 0x20b4409837e9053 0xd541784b13887a 0x2c5e2398582962b 0xe2258cc36308b1) (w 0x158432b4b1b9036 0x2c161b58b04963b 0x21423d5c7ab0fb9 0x13743eec80710de)) (q (w 0x126c00e4b1f85c2 0x90c21484569643 0xb843d188089647 0xeac57f8b049013) (w 0x204446488b695ff 0xdac3978afe964b 0x2c9e214821c95ff 0x2aaa594c7230cc5))) (q (q (w 0x18c456747338e66 0x135c27f84d8959f 0x2cb646488109657 0x2cbe4d08a3b0039) (w 0x2992598c877102d 0x1682599ca530b8e 0xa841cc4b358936 0x2ce621682f0966f)) (q (w 0x2cee4ea825b1395 0x281a590c4671641 0xb6259eca5904b6 0x9345044b3f86c6) (w 0x9bc16a4b41849e 0x93c0d74b4384da 0x2d1e310859c968b 0x21ec5a4c8d11109)))) (q (q (q (w 0x201c1704b4b8ce2 0x9143138654900f 0xf7c1968438969b 0x2d462ef8650969f) (w 0x1c1a5a9c52d0ded 0xa9c1cf4b558a12 0x177428384f096af 0x2d6632a86570a56)) (q (w 0x19b25adc1cb0bc5 0x115a5aec7af110a 0x189c5934b5f86c6 0x1e9c40e4b278496) (w 0xeac1b588110716 0x723d3c72f160a 0x58c4a9c94712a6 0x255a5b0c16902da))) (q (q (w 0x2d844c28a2115a2 0x2d862f681e095a3 0x2d8e137839f12e1 0x725b2c30d0e11) (w 0xb5a5b3c16b02c2 0x27fa5b4c6b306c6 0x2c5a5b5ca4316ce 0x23243fa4b6d8bfa)) (q (w 0x4c40db4b6f9022 0x16543d6886896e3 0x2b9444c4b739046 0x22e44224ae589ba) (w 0x103420a82e0908b 0x2dde04188d696eb 0x2440188b30f31 0x2dee1b5837696f3)))))) (q (q (q (q (q (w 0x1e825bec36b0711 0x21dc43347a18f46 0xaea433c8210f47 0x10642294b7f84ee) (w 0x2e0e1f384549703 0x1c2429186d309e1 0x1c1a5c2c4670e1e 0x16325c3c70f060e)) (q (w 0x1cec5664b8990ce 0x1c1c5c386d8959b 0x219e433838c9717 0x2e360a6836b0b1a) (w 0x2122559c1471565 0x45c0fa484990ee 0x1f4e3d687d2971f 0x106a5c8c6c50e11))) (q (q (w 0x8fc22c845707f6 0x1e6c3cc80089727 0x1e6e3d78b1a8f33 0x2c6e196832508a1) (w 0x1c2438785030db1 0x2e5e0e38218972b 0x1ff25ccc07f0329 0x1eb441147fd8f5a)) (q (w 0x2e6e0e381f29047 0xb823d6c7ad1031 0x200c170481996f2 0x2de604284bc9007) (w 0x178a427c84f09b9 0x2e7e3158b9d8392 0x204640888c90f95 0x1fd2421c87d1085)))) (q (q (q (w 0x228c4234ba190fa 0x237a5d1c7cf108f 0x225d2c0850102 0x1fe23c9c7950f26) (w 0x1fe63e787959146 0x1daa433c8670b21 0x8b45594ba78846 0x1f3645c87cc9567)) (q (w 0xe1e1c78719070d 0xdea1c7c1471299 0x1ec0cb4ba99022 0x2eb61b5838c9757) (w 0xe325c6c73b1719 0x16425d7c5910e4a 0x48c0cb4bb18e4a 0x9dc35182be9767))) (q (q (w 0x1ebc40d838c976b 0x2ede0e281f08f5f 0xde25dcc0c101fd 0x3fa598c7d11662) (w 0x31c0fb4bbb86b6 0x7743ec87ca977b 0x2f065d18194977f 0x4525e1c0851769)) (q (w 0x1dc25e2c12f038a 0x25407d4bc7885e 0x3e428285689793 0x23443f94bcb8202) (w 0x2f3e0e481f0979b 0x6c2433c73b10cd 0xf841fe4bd1822e 0x2f5619780ea97a7))))) (q (q (q (q (w 0xde25ebc841096d 0xea45c64bd995fa 0x2f6e2348582971b 0x206e40d88d110f5) (w 0xdec5eec7230cc1 0x1c3c281870897bf 0x2f8e19780ec97c3 0x2f9600c801502fd)) (q (w 0x16bc24286150b19 0x1644390866c97cf 0x11641ad8ab097d3 0x152425f4beb88a6) (w 0x2fb62b0870c8a93 0x2c7a5f7c56309a5 0x2aa25f8c1bd037e 0x158435b4bf38eea))) (q (q (w 0x2dd25fac4d309ae 0x2d405984dd0fba 0x2dd62e18bf48fbb 0x2fd6006800b02fd) (w 0x114c195830506d1 0x18742cd4bf788ae 0x2fee30b859a97f3 0x2cba5fec1730b41)) (q (w 0x187c3b64bff82e6 0x1fc4744c018846 0xfec1784c03810a 0x189c3b64c0587f2) (w 0x2c1e583894e980f 0x2c1a419c8c31065 0x1162583c13b028e 0x2e8c0c74c0984aa)))) (q (q (q (w 0x1a41cf4ba3897e 0x1b8458f4c0b80ce 0x1c843384c0d8dbe 0x304602d81b4981f) (w 0x115c22c841f1809 0xbc46028b809827 0x2e06609835d06a6 0x176a60ac5570cad)) (q (w 0x22e443f45db837e 0x11641ae841a90ff 0x228c4454c1788a6 0x30662a886549117) (w 0x2d8a60dc6210ca9 0x187432a4c1d82de 0x17ec32b4c1f8aa2 0x185c2f986509843))) (q (q (w 0x309620c839a9847 0xaca442cbcd1109 0xe74137832502d6 0x2745b84bcd8736) (w 0x309e06b8bf096e3 0x6ec06a80d71031 0x88c1038209037a 0x168433a839e9853)) (q (w 0x220645188808ceb 0x30ae0da80330361 0x115a616c0370b05 0xd741784c2f864a) (w 0x114c22c8419083e 0x30ce60785909863 0x22d261ac7731241 0x247a61bc58d10c2))))))) (q (q (q (q (q (q (w 0x10641784c398ee6 0x30f60e383e49877 0x167a61fc4230735 0x29c26c4c418b7a) (w 0x31160e381f09887 0x292a623cc391241 0x2942624c6ab0d2a 0x19fa625ca63090a)) (q (w 0x10e42274c4d80ba 0x1e863d08008989f 0x7740f080b317e1 0x1dd45554c518446) (w 0x2fc41fb8c5098a7 0x82410380d901ae 0xfde11187db0fc6 0x2ac43f1c77313fd))) (q (q (w 0x107c617839a98ab 0x1a9c3508a7e985f 0x6d402d839e98af 0x316e157839e98b3) (w 0x31764fc815912bd 0x285262fc4850ce5 0x1b9c1594c618ef2 0x10b43b5839b0dde)) (q (w 0x10ce2198b38885b 0x1daa59cc7891429 0xcc41cd4c638db6 0x319e32c866e98cb) (w 0x167a634c49d09b1 0x2c0c34c6b8c3e 0xc941cc4c6d801a 0x31c632c867098df)))) (q (q (q (w 0x2f8c5e44c73890a 0x1db45648623017e 0x1cdc6394bc98736 0x23d41a28aa498e7) (w 0x31de2d78a5298eb 0x6060c280130301 0x616125841b08ad 0x3072444c8b91111)) (q (w 0x5ac1ce4c1d8702 0x108c1a982f1085a 0x16c00e442d860a 0xda42ae8bc898f3) (w 0x194182842d16ce 0x30bc22b839d1592 0x108c603876d187e 0x27943b989e29593))) (q (q (w 0xe8c15b8ac91793 0xf0c31c8b3b1396 0x2b261de89dd139e 0xe8c22984231791) (w 0xf0c31c8b3b1396 0x31e2564cac9077a 0x2eea63cc1b51856 0x126405580c50aba)) (q (w 0x2ff415984f117c6 0x16c30b861d05e2 0x108420c841f18f2 0x30ac1ce839f0b3e) (w 0x2eee2e2816f036a 0x31ee17182ed07fd 0x1c3420c831105e1 0x9dc5404c7d88ae))))) (q (q (q (q (w 0x32063f982bd18ff 0x77c3ee856f0bb5 0x1b2c614841517e2 0x232c3ed87590d9a) (w 0x21b415e87f71172 0x2a0446882770fc2 0xa2c5c586851902 0x31f419d843f0736)) (q (w 0xe8c2a886550a62 0x267c51c8a99152e 0x27841fa83b5142a 0x185428a893f0446) (w 0x30c463d8aa90e8a 0xed450a8a990746 0x2aa43ba8aa313c2 0xc14216836883bf))) (q (q (w 0x108c617845308ae 0x17c427881df1556 0x160c2f285f90bee 0x1ac04a803711e6) (w 0x7c2e58135036e 0x4ec0b38b6712c2 0x28ec54c83a3056e 0x27841da8a1504b6)) (q (w 0x31bc22b41df9592 0x31e41cf42bd883e 0x77c51d81b1025a 0xed450a83a304b6) (w 0x77e2e58ac913c2 0x12fa216c4230739 0x12142c545db9572 0x77c5dd8a648fb7)))) (q (q (q (w 0x27841da8a1504b6 0xe8c15b8a991476 0x20bc3f341df9592 0x27841d889c88fbb) (w 0xef41d389fa8fc3 0x77e0ef87e10fcf 0x1f8648183c713c1 0x1fde1de83bb1239)) (q (w 0x26820efc1df0fc2 0x77e0ef896d077a 0x2952399c72d0e65 0x1f863a187850d56) (w 0xe2c436c4010ed9 0x1e3c55248b98e3e 0x1a9c5284a3b8f0a 0x5644fe4ab98d56))) (q (q (w 0x10bc3b64ac992c6 0x1dec5564b6785e2 0xc2c1424bbb8f02 0x109c3b6403b8076) (w 0x2f8e0308be28617 0xea030c06117a9 0x1b0c37b403b84da 0x12a623384a88def)) (q (w 0x129237ac6c30de9 0x119c25144a588ce 0x11ee232847a8947 0xac256ac5c315a9) (w 0x9bc15a42b184de 0xace13782b2856b 0x1b52253c467094d 0x1b0436b46d58d82)))))) (q (q (q (q (q (w 0x1b6636086d88daf 0xa1a142c26d0509 0x9b4144428784da 0xa0e13682828513) (w 0x1b425a9c6c316a5 0x1aec36746d18d76 0xa6e133829a8d9f 0xa7214fc267053d)) (q (w 0x11842ba429d84ce 0x11c622e84708aeb 0x1242247c45f091d 0x1af4372449188be) (w 0x11be22e846e8dcb 0x9fa371c6bd0dc5 0x170c587427f84ca 0x2dae4d48b6a961f))) (q (q (w 0x2aba5eac68b18e5 0x51c5f34aaf8e6e 0x2d662328b5897cf 0x2c1a174c2e91709) (w 0xf0c3f04b07829a 0x1f8635e8c0c8787 0x315245cc7131171 0x1e7c0044b8593ee)) (q (w 0x1e5e3cb80088f3f 0xc2004c79d0011 0x1ea4018479d8f4a 0x1563d880548063) (w 0x4323d2c7bf0219 0x1ffc170410d8f82 0x1ec640082e08f53 0xf72170c80505c1)))) (q (q (q (w 0x212c26e43dd904a 0x1f0642684dc8f7f 0x13723ffc85109b9 0x215427e44dd90a6) (w 0x200642c852089fb 0x15d2290c8570a41 0x22ac393457590be 0x20964588726900b)) (q (w 0x1c9a425c8af0e4d 0x23443d24727915a 0x1e76464879c8f4b 0x13f21eec8c907b9) (w 0x232440244fd9192 0x1eee45187ba900b 0x1ef2018c8a30061 0x21dc3e847bd90ee))) (q (q (w 0x1f9643b87e48fa3 0x1f7a086c8770219 0x20bc02a47df905e 0x20be460883c80ab) (w 0x1efa3d4c8c10f51 0x230c3cb47bf9182 0x1ec646187b08f2f 0x1fa23e0c8c30f81)) (q (w 0x22cc3f747e99166 0x20d645988348fdf 0x20da41ec8b3107d 0x22740044837913a) (w 0xb8644e82e08013 0x20e23ebc86f0fad 0x21bc42e483990de 0x1e7e437879e907f))))) (q (q (q (q (w 0x723ffc86f0ffd 0x139c00e484d9466 0x1196232801c89cf 0x72428c9790039) (w 0x116c00e48539462 0x119e233801c88b7 0x72270c4e10039 0x26cc00e44ed89da)) (q (w 0x215e514801c90ab 0x7242cca1d0039 0x28fc00e485d9406 0x21be521801c90bf) (w 0x7243bca370039 0x27ac00e489d9442 0x22ae516801c9147 0x72456c90b0039))) (q (q (w 0x273c00e48af944a 0x22ce473801c9163 0x13c200ec9330039 0x25f4278401b8036) (w 0x4600884f09183 0x230200bc01709e1 0x266442644f19332 0x21461318850909b)) (q (w 0x116a429c99710a5 0x25a442a445b92f6 0x215e4c6885690ab 0x217242cc98110b1) (w 0x269442f485d92ea 0x21be4d4886e90bf 0x227243bc99d10ed 0x25c4451489d930a)))) (q (q (q (w 0x22ae4c888aa9147 0x22ba456c8ff1159 0x25b445848af9312 0x22ce46e88b29163) (w 0x2e1200ec9270039 0x9dc5ef48c192e2 0x5ac0b0885c9187 0x2b34414843c9193)) (q (w 0x9dc3324829880e 0x9dc594837691a3 0xfb41f7894091bb 0x1aac3508a4891cf) (w 0xdbc1b688189217 0xdfc1bc8275124f 0x2cb443e88dc9267 0x5c00d8b2e91bb))) (q (q (w 0x11924bcca990022 0x2cba4bec16b02c2 0x19fa4ccc16b02c2 0x188c00b49b3854e) (w 0xeac56649cf8c32 0x2c941bc49eb8826 0x2876219839c9407 0x28862b086b309b1)) (q (w 0x28964e8848513b1 0x1abc514c6e70e11 0x1e141dc89e2945b 0x121c3cc4a318e86) (w 0x28ce2c7858d0ae2 0x11ac05a854309f9 0x135a27ec6cb0bde 0x5840b5897d08ce)))))))) (q (q (q (q (q (q (q (w 0x277c34c89d68bdf 0x2a1434c8aa6946f 0x295c34f8a84947f 0x1a643528a489487) (w 0x27cc34f89ec970b 0x1e143bf8aac97bf 0x2a0c34c8aa4981b 0x1a2434c8a8a985f)) (q (w 0x31be2a8864c98ab 0x1a7c4eb4c738c46 0x1a7c52a4c7993a2 0x11a432f4c7d9506) (w 0x81c61382089903 0x20a2613c20901b2 0x2b32414c3ed074a 0xe94641c36b17b2))) (q (q (w 0x18c457c4c85880e 0x32262138456990f 0x114c1a8835b1875 0x1ddc5554c3b88b2) (w 0xa3c14a88189917 0xd6c1a882f0851f 0x323e09f8798991b 0x319a648c11f032d)) (q (w 0x99415d4c938526 0x32344794c9584ce 0x24b264bc9a11532 0xe2a64cc8e304a2) (w 0x326e09f837186e2 0x2a0264ec7951175 0x253234ec6a70d3a 0x2592353c9ff0852)))) (q (q (q (w 0x1a9e35384210846 0xe2a64fc62912f1 0x243e24ca18e4a 0x34e28580d29947) (w 0x19c2652c1450329 0x125c2694ca78526 0x32ae2498ab69953 0x217208cc1190f3d)) (q (w 0x32b600880170036 0x21ba657c2910719 0x32c65508011002e 0x3e2659c42908a9) (w 0x19844c54cb58182 0x323a65bc26504d6 0x2140ca4c8f8292 0x32ee0a2838a9973))) (q (q (w 0x209a65ec8cf0f91 0xb861ec841705c2 0x105e285803d08f5 0x17fa0bbc1771669) (w 0x5ec5ff48278bba 0x2ffe3c38aa8966b 0x32ca65fc6db0e19 0x1ea44054cc1847e)) (q (w 0x1efc42d4cc38692 0x331624c859a90b7 0x20ea663c2f90da1 0xb4664c46f0f42) (w 0x16fc2cf4ccb88ba 0x1982667c179199b 0xc641c446bf8d7e 0x334e1238cb299a3))))) (q (q (q (q (w 0x19c2094cca30251 0xc5c633405180a2 0x220445d431b8636 0x1cac32c87430cc2) (w 0x14602780509947 0x65466ac7d3117d 0x18c44b14cd78e86 0x1b9c3874cd9955a)) (q (w 0x337632c865e99b7 0xd2266fc085057d 0x108c2284349901a 0x331c404889699c3) (w 0x1b9c3b748098d76 0x1ab424c867899c7 0x159426a4ce58dce 0x31c63958c7089ab))) (q (q (w 0x1afa673c085097d 0x14ec25f46bf8d76 0x33ae020846499d3 0xafa676c5470981) (w 0x1e41614cef8056 0x16fc5844cf184f2 0x33d63958c6699e7 0x22f2667c631199d)) (q (w 0x8fc0eb4cf79092 0x33ae1368cea99f3 0x285a656ca111959 0x2be267dc7910f06) (w 0x2ab467ec96319b2 0x23dc1b38aa699ff 0x340e0a2838c9a03 0x3fa45dc88b1175)))) (q (q (q (w 0x119a2aac0e30aaa 0x22543674d058036 0x5c44e47ff8ffe 0x341e530801b0022) (w 0x167a684c0ed01f9 0x5ec2d04d0b966a 0x134a687c49b1a1b 0x25e42ac8d1188e6)) (q (w 0x166c2d0862900b2 0xafa689c49b1956 0x82268ac3a10516 0x1ce46494d178fca) (w 0x346e558876c9a33 0x1d6268ec8850581 0xbd417b86610e36 0x347e463887d05f2))) (q (q (w 0x34861ae8ab10ed5 0xafa691c46d0979 0x196414986631742 0x32fe3628cbe9743) (w 0x34961b3824708a9 0x1a34649851f0ce1 0x324e14987390cb2 0x348435686e717c1)) (q (w 0x16fc6624d278dce 0x34ae44386709a53 0x34b6356849909b1 0x34be2a7855912f1) (w 0x12f2698c7771551 0x208c4474d3388d2 0x34de21b876c9a6b 0x2af60ca8abd070d)))))) (q (q (q (q (q (w 0x32c23cdc79b0fe5 0x19c2658caa10036 0x196439c82931a3a 0x1f440c64d1d8d1a) (w 0x65269dc8211a73 0xd4c1784d3d8ff2 0x1da45504d3f86ba 0x1bcc3b74d418d86)) (q (w 0x351625085a09a87 0x11626a3c8730c7d 0x126c6824d4986ce 0x1ce46534d058926) (w 0x6c00b88769a97 0x11d426d4d4d952a 0x347619d8d1c9a9f 0xde26c803709a1))) (q (q (w 0x134a6a8c3350de9 0x1bb45c54d5380b2 0x355e06181f69aab 0x3e26acc6ef0ed5) (w 0x5144ab4d5b81b6 0x33b60408cec9abb 0x357e23586cb0cbd 0x35862db85b514a5)) (q (w 0xe326b1c8391129 0x200c3cf8c8f0532 0x145c3364d65900e 0x2264372451b8a36) (w 0x117425b8a1a9133 0x13fc4bc4d6788be 0x35ae314859a9ad3 0x35b637386ad0cf1)))) (q (q (q (w 0x128a6b2c7391ac9 0x35be033852b0b32 0x19526b8c135036d 0x35d63128d738a9a) (w 0x3b26bbc12d0361 0x12a26bcc53300be 0xee44d54d7b8a56 0x96c4d78d7d9386)) (q (w 0x36060b781b09aff 0x360e4d683ab1385 0x34826c2c69f1375 0x2f346c14d878dce) (w 0xe8c69f841d1356 0x25a46be89af1b0e 0xeac4d54d83937e 0x1742524d89935a))) (q (q (w 0x313602d8c4c9b17 0xe8c22b84231b11 0x360c3c089c09b13 0x35f44d78d7f1b12) (w 0x1dcc4e34d7d938a 0x35f64e289c31afa 0x27026bfc16f0b3d 0x27126c1c9bb0d32)) (q (w 0x26e46c4c9c30f06 0x19dc1594d7d9afa 0x213a6c6c0690662 0x5bc2d04d8f88fe) (w 0x364e29584a49b23 0x6d26cac5a10b3e 0x1a4c4de4d9782ca 0x1640db4d99936a))))) (q (q (q (q (w 0x18043b64d9b8362 0x2abe6078aae9b3b 0x3f219ac33518c9 0x9846bc817f00b2) (w 0x982107c20f0b2e 0xefc4e1459781fa 0x303e6be89011356 0xaca632c4850b19)) (q (w 0x52c3d04d7d80ca 0x213c26e8a330282 0x163457d866c9b3f 0x368e57d86709b43) (w 0x114c3b7832b1809 0xcae5c9823f0852 0x36961238c8d089d 0x2fa64308b4917d1))) (q (q (w 0xe64192c3250565 0x36a642084be9b4f 0x19326d5c5610e21 0x36be30e8dad8a9a) (w 0x170c6d8c5610ca9 0x99c13483889b67 0x36de0a685909b6b 0x159c25c808111c9)) (q (w 0x36e622e845f0a72 0x254403f82291949 0x34fc1b381c711ca 0x22d2652ca2f12f6) (w 0x96c3284dbb9576 0x36fe3e981909b7b 0x116a6e0c1210321 0x1bbc3b74dc38222)))) (q (q (q (w 0x370e09a8dc29b8b 0x19426e3c7831479 0x371c511825b0b96 0x37262f085df1472) (w 0x31ac125811302f9 0x177c2f085bd0ca2 0x373645a87429b97 0x22e44024dcf90c2)) (q (w 0x36dc43488631046 0x372c50f814d0b62 0x1784231846108be 0x27341b583b30e5e) (w 0x29044f48dc91212 0x193245cca390ee6 0x287a6e4c5610b86 0x22e451e4dcb9b6e))) (q (q (w 0x4dc23b85829173 0x374e6e38a229ba3 0x194a45cca391172 0x158450d4dd58ace) (w 0x37663c28a389baf 0x2b4e230845f15a5 0x28046edc7851479 0x22e651c88b91bbb)) (q (w 0x1da26efc6a10cc5 0x17045674de18dce 0x3260648ac0959f 0x28bc22d81d10022) (w 0x18742a6864e9583 0x37666ec8a3c9bc7 0x26c2560c01b1581 0x1ac04d84bd0d56))))))) (q (q (q (q (q (q (w 0x2b026f2c45d08be 0x195c63986270ab6 0x1dba560ca2f0ca2 0x37a63768de78c46) (w 0x37ae00d801108b5 0x96c6e94ded8aa2 0x37be08985790362 0x286a6f8c5f91ba5)) (q (w 0x6dc423809d1bca 0x61c2c8824310ca 0x1cbc230845f0276 0x37962c2845b13d2) (w 0x37ce126824303a1 0x286a6fac5790361 0x37940db85ad013a 0x37cc22d8df50af2))) (q (q (w 0x22e46ee8dc31bde 0x5a46f881d08af3 0x15e450f85c11856 0x370c6f7845b1be6) (w 0x12f22bcc8b91bba 0x379622e845f0d56 0x118c22e82771bbd 0x28f43b98a409bbf)) (q (w 0xddc3a68a3c9bdf 0x220c43d87ad1152 0x118451382771bbe 0xeac1b5872f08c6) (w 0xf3c4d889e9139a 0x289a2bccddd0af2 0x90c0d84ddf9bbe 0x2940d94df1879e)))) (q (q (q (w 0x118c22f8ca69be7 0x13fc2928dea994f 0x172c32b86510b06 0x370c6e98a2f04b6) (w 0x37b62ad8dec9b87 0x15e46ee88b91b85 0x370e6e78db68af3 0x29026fac6270edd)) (q (w 0x1e0c3b98a23180e 0x7540e883e3147a 0x1dba6fbc1370222 0x116a6fcc6ed0c66) (w 0x37de45c81111bee 0x2c24089821102f9 0x286c51585bf1a52 0x8462bc869f0d12))) (q (q (w 0x286c50f869f1b85 0x2b042d285c90b7a 0x288c52082550bf2 0x1e043c18773146a) (w 0xecc397846108be 0x372a560ca27147a 0x1d2c32f873d0422 0x205443088a91102)) (q (w 0x28f41fa8379101e 0x117c56089310242 0x22e4231845d08c2 0x15e448483b30e5e) (w 0x289c4e689e906d6 0x10041c542119bee 0x22e63c28a008af3 0x36e46eb42118422))))) (q (q (q (q (w 0x8461088a3c944f 0x287a560c6931455 0x154c32a4db98b7a 0x372e3d688829b87) (w 0x375e2cf852b0b41 0x118422f873b0b21 0x37ee1d4838a9bef 0xb0a6fec36b028a)) (q (w 0x127c55b4dff8fea 0x1ce434b8ca69c03 0x37b65178dec994f 0x2dca701c3e30ed9) (w 0x101c0ac8acd0e76 0x189c30f8951143e 0x3816300846108be 0x1652703c40108ad))) (q (q (w 0x3826230845f029a 0x2544705c4131bf9 0x208c7048a1f0c42 0xdac42588250f46) (w 0x1d1439a846308c2 0x954329484b8c02 0x8461088a389c13 0x167a706c2490ca9)) (q (w 0x2082707c59b00ce 0x1942d04e118fca 0x14942ad80169c27 0x385632886570bc2) (w 0x1db270bc0810329 0x2d426a8c7691aa2 0xe941bc4b518bc2 0xfb41bc4e1986d6)))) (q (q (q (w 0x38761fa83789c37 0x28e270fc6ab0e85 0x1bb43b74dc79b8e 0x388e2de86509c43) (w 0x38461038e110715 0x289c6b386a51469 0xde2513ca1b0a72 0x33dc6f24d6786d6)) (q (w 0x287a67bc6ab0e86 0x33dc2d285ad0b42 0x16404789b10762 0x3796397806b00ba) (w 0x1d14393888b194d 0x29041b58a2b1362 0x31ac4e684a1079e 0x287c0b685a1036a))) (q (q (w 0x118c23085a50b5a 0x1c9e6f2825b0e5e 0xde409983f51261 0x6bc08b89cd06d6) (w 0x5b46fb8a1e994f 0x172c6534df78276 0x22d43d688611bee 0xec43558743117e)) (q (w 0x3872653c25b0e5e 0x24c4712c36b0756 0x21a43d68133139a 0x6d40db8df7022e) (w 0x329c4d883cf0b96 0x1c9e12d8de50e4e 0x73c20083e108a5 0x6d409d81650716)))))) (q (q (q (q (q (w 0x377c4d84ca78026 0x2aec4408ca7079e 0xfd41bc880f102a 0x2734498836b0756) (w 0x96c39781170266 0x1c9c50d85cf0122 0x19442ab89ce994f 0x7442fc8ddf8cae)) (q (w 0x5943b98a4116a2 0x4c5178ca7035e 0x286c2e7809104b6 0x2bb451a47278e4e) (w 0x2bb62f085df0f02 0x28d400b85f71c29 0x92c51787811aea 0x28040098aed03a2))) (q (q (w 0x371c5118a3d1bb2 0x3852653c2111472 0x35d451a80170bf6 0x26c26f2ca2f0f02) (w 0x21a41b187d3194a 0x1e046db8455146a 0x1cbc230845f0b62 0xf8e1f183e10766)) (q (w 0x1674520884b1399 0xf8c50f849b161e 0x4c5768de503ae 0x167612a87271212) (w 0x290442585570c9d 0x378c6ef89cd002e 0x212e12a8a2f0bf2 0x28f2576c61f1b65)))) (q (q (q (w 0x24240c08b511096 0x329c2ce82550e4e 0x288c51e8dd91402 0x8444f48a391b8e) (w 0x6040e48de48303 0x37645008ca704aa 0x28e46e38a23147a 0x7ac66041818422)) (q (w 0x28d45208e151a7e 0x28bc4bd87810ee6 0x11520f5c1c70496 0x1dbc1f086550e0a) (w 0x29040ea86270852 0x1e043b98b51146a 0x756009824b03d6 0x1f3c4238a270c99))) (q (q (w 0x9744728081032a 0x8842f085df16a2 0x286c2dc893103a2 0x187c70141eb92a2) (w 0x287c2cec7731482 0x9545a881d707c6 0x7544a8814503d6 0x24241d980130302)) (q (w 0x28f46ec8a010e4e 0x28e41088dc71446 0xf8c6dc418193d2 0x178432381d103ae) (w 0x21043498b5c83ab 0x1b6c3738a271456 0x75c2ef87690ca6 0x286c231845f0b3a))))) (q (q (q (q (w 0x1dcc5208781146a 0x194c4238a2683d7 0x287c6db85f910ca 0x1cbc230845f03d6) (w 0x28f448481d50b4a 0x7ae2e482551472 0x29021f1cac10e85 0x73c17387731a36)) (q (w 0x28bc4bd81d503d6 0x75651c8909147a 0x1dbc45a86e707c5 0x290443086270852) (w 0x1e043b98db7146a 0x118422f85bd143e 0x286c2d283b30e5e 0x75451c89090b92))) (q (q (w 0x7ae2fc865283ab 0x280439381d50301 0x371c5118a3d1bb2 0x27a410880131472) (w 0x75631386528303 0x26c4515836319b5 0x1d0c34286ab0d26 0x218442388b5144e)) (q (w 0x36dc51a8a4110ca 0x16f450f87810ee6 0x1694397846108be 0x27a451e8a1b0766) (w 0x8466ed8a010b92 0x84610885cb1211 0x19321f1c0171bd9 0x9144a844638c3e)))) (q (q (q (w 0x117c6db8ad31212 0x1a843a1459d88c2 0x96c45c47058762 0x37aa425c9090e4f) (w 0x28bc1f148b9802e 0x239628083e38aa2 0x22e2382c72f0e09 0xc9c38648b9945e)) (q (w 0x289e3c08a3c9363 0x3772515c55b1841 0x18646f74ac184aa 0x28ac32b83e30ca2) (w 0x17e45138a351582 0x18642f14a2b8422 0x2b4e3b98a3c9583 0x2c3e0c08ac11bdd))) (q (q (w 0x242443481211b7d 0x254412d859d02b2 0x187c3138a01143e 0x195c326821f1c0a) (w 0x290463988b90ab6 0x8443978b0f15a6 0x24c44f489cd0756 0x4845ec459d9456)) (q (w 0x100448489511bfa 0x19543b787270496 0x280452086230dda 0x22e43c2877307ea) (w 0x17c42fb88e5147a 0xdac108872f0b3a 0x24c44e689e90756 0x149c3b7459d9456))))))))) (q (q (q (q (q (q (q (q (w 0x289c51a47278a4a 0x1da22cec59d1263 0x16c44254a2b8c3a 0x28ac3118655143e) (w 0x28d43b98a410dda 0x17dc51e88b9144e 0x2394498484b8be2 0x287a425c84b0be2)) (q (w 0x148c50d85ad0b36 0x212c32685250a9a 0x5645b989ea91cb 0x25445208a1f13d7) (w 0x180431286230c3a 0x1cbc230845f11ca 0x117c4f548e5939a 0x22e24f5c72f08c2))) (q (q (w 0x212c122861b182a 0x286c4f4821111ca 0x16742d889090b5a 0x22e412d8c14944f) (w 0x290470286191402 0x2424513895113d6 0xeac2d685b11436 0x167447289cd1096)) (q (w 0x22e630089e90422 0x22e450f861f1bdd 0x156c56083e29173 0x1dcc3c08a41146a) (w 0x60445c864d147a 0x606108859d1096 0x3832108c25b0ca9 0x211441643e38c4e)))) (q (q (q (w 0x6060c08a388b3b 0x40a416c3ef06ed 0x212e2af88458186 0x1ae245cc54f0e1d) (w 0x12942cd48e5856e 0x2942e681b692a3 0x28e40c08dd293d3 0x27ae09a81b28303)) (q (w 0x286e39685ad19ed 0x2f32513c56109b5 0x108c22b8d8706c6 0x25ec51e87731482) (w 0x6d2515c181145e 0x1d0a517c16b0122 0x28ac4984a35916e 0x24c60c0825b0796))) (q (q (w 0xe62515c31f0dc9 0x24c45004ad38846 0x28e46e38a230f0a 0x1746c84931947a) (w 0x2d7605281b4961f 0x28d61de887d1469 0xa7a5b9c61f0ed1 0x2642694c218fde)) (q (w 0x28543c48aa88133 0x3552653caa3194b 0xe3267bc4df0aa2 0xd2c58a4d55958e) (w 0x14b402e84a8962b 0x1a026dcc4d109b6 0xc7c14d46818dce 0x32ca6dfc66d0ce2))))) (q (q (q (q (w 0x6c4564dc78496 0x246648c8011002e 0x374e2a68557002d 0x376634986a51515) (w 0xe2a6edc3bf0e85 0x53439d8ddd958e 0x35326efc8611576 0x37026a6ca950022)) (q (w 0xcc1674de38442 0x249c1bc4de5807e 0x56c657827e924f 0x201c401879f0fd2) (w 0xcdc29a86f48fd3 0xb8c17683fc9bd7 0x994134882c87fb 0x37b666a8742905b))) (q (q (w 0x2bec2c64def8322 0x2aca57dc48517aa 0x19c26fbc085090a 0x9ac1338737090a) (w 0x383636386609c0b 0x99413383c719bd 0x1efc2b7848e99bf 0x263c33786710dbe)) (q (w 0x266c41886ad105e 0x198c36586c708de 0x20145a4898b196e 0x99c45b88b510fa) (w 0x994002800304d2 0x1a144c9897704d6 0x1625587450e52 0x261a3dfc773133d)))) (q (q (q (w 0x58442849778f06 0x33540cb499382d6 0x3856300876e99ab 0x30c2713c5610e15) (w 0x25cc4c3899b04b6 0x98c3c287830f02 0x444284e29932a 0x38ae31189cf0036)) (q (w 0xe32716cb0f0369 0x99c3a18e2f9b76 0x6c4284e3184d2 0xe32428c011002e) (w 0x1a544c74e33829a 0x385636d8e149c6b 0x267a71bc25b08ad 0x1e044cd4e398f0a))) (q (q (w 0x262c3638cb69c77 0x38fe3738b949c7b 0x1b92720c233032d 0xfd44924ae595ca) (w 0x9a408b813306fa 0x25ba721c96b04ca 0x27a44c98967074e 0x25ac1d18b710362)) (q (w 0x1b2c2374b718b9a 0x99400186630cc2 0x1a844cf4e4584d6 0x259c1e789e89c8f) (w 0x1f1441b8e451c8e 0x9345b8837b024e 0xfbc1fa8973124a 0x994003800304d2)))))) (q (q (q (q (q (w 0x390c0c4887d12d6 0x267a001c97f165a 0xeac4b740078e7e 0x160c23b8993133e) (w 0x261a39fc5cd12d6 0x1acc3c184db0c96 0x198c4cd899f08d2 0x17943ac80070d8e)) (q (w 0x2944f481b30e7e 0x262c463887d04d6 0xddc1d185cd1c86 0x9a4596826512d6) (w 0x259c1de899e800f 0x262c0018377000e 0x25ac132826912fe 0x108c5af4003965a))) (q (q (w 0x269c4cd825b000f 0x1e0c3b98781130e 0x25bc4b3897304d7 0x267c1d583bd0772) (w 0x128a325c3a312d6 0x259a39fc67b0a5a 0x1a94355899b1632 0x172c4bb47c59c62)) (q (w 0x16b43e2813b0362 0x1f164b9824d133e 0x3254200833b08a9 0x22fc41187fd1b6a) (w 0x259c2d686ab0e86 0x9343e283cf133e 0xf2c71447c592e6 0x1f144b7899f12e6)))) (q (q (q (w 0xddc1f383f5124a 0x390c001864b105a 0x9a44b58b2d04ca 0x25ac1db882c8007) (w 0x114419d8c948c97 0x1e044cd86b312ce 0x143fe89a70846 0x25cc3428743117e)) (q (w 0xefc1bb83e70c96 0x9a4596826512d6 0x20cc722898a800b 0x1d4c65b47c590fa) (w 0x2cb41df837710fa 0x267c4b5826504d2 0x2da2419c00311fa 0x259c15389b30996))) (q (q (w 0x262c34486a1131e 0x131c4d944cb8b06 0x263c4b382a716d2 0x132c4c586890d42) (w 0x132c2fc89768997 0x45c32589731066 0xefc1bd8121124a 0x25ac1328269165a)) (q (w 0x267c2d8897f000a 0x267c71d800311fa 0x132e34f898a800b 0xb5c626873f1365) (w 0x12ac71e899b06c6 0x1cfe153899f0996 0x1cfc3578e3d1335 0x337c7028967131e))))) (q (q (q (q (w 0x22fc45a87fd1692 0x161400284cb0e86 0x16c4325897310fa 0x23f4596899f077e) (w 0x262a002c96b0006 0x1f141a4473f8d42 0x21f416e82db1c7a 0xafc03f8c9519be)) (q (w 0x16c43a188bf0ffa 0x994133899f0e7e 0x141e489670746 0xc47e864b12e6) (w 0x16c47184005965a 0x267c0a6896b0752 0xb76265899e85b7 0x17242fc82550cad))) (q (q (w 0x261c4cd83498ac2 0x25fc4cf87830f02 0x48449282db05ba 0x144b783a906f6) (w 0xc47e864b12e6 0x2cb44b5826504d2 0x25ac1dc882c8007 0xb6e37688b8800b)) (q (w 0xe8c16ec74d06ed 0xc4b5826504d2 0x9a416e464b965a 0x2cb4001896b04ca) (w 0xb7614082d88007 0x25bc135c26b11f9 0xef41d583bf12ce 0x25cc4b5864b0006)))) (q (q (q (w 0xe596899f000a 0x267c2d8873f1bb5 0x164b583c912ce 0x14325ce3912e5) (w 0x25ba002c003116e 0x9a413380051c66 0x161d18003103a 0x25fc3a6c5611699)) (q (w 0x16942d689a7130e 0x1cfc3a187730f06 0x259c4cf87811336 0x5644a2864b079e) (w 0x9a4133896f071a 0xe8c00188b7103a 0x192a134c00511fa 0x1447e82690796))) (q (q (w 0x9a6265897e800b 0x1b9c4c786891315 0x361c71a89668997 0x269c265870f06c6) (w 0x98c3c289730ee6 0x261c2b08685132a 0x25ca131c2690f06 0xefc4b3896f04d6)) (q (w 0x25ac1de83ab0772 0x17c47154005800a 0x158432b86550bee 0x25cc47e897f04b6) (w 0x16942d885ad134e 0x1d0c4c387730f0a 0x265413180050f06 0x267c71d8003116e))))))) (q (q (q (q (q (q (w 0x161d587428007 0xdda131c5cf1639 0x2f6a134c8bf0f5a 0x149432b426b822e) (w 0x192e12d8dbd0997 0x1cfe2b085c90cad 0x267a001c0031345 0x6da001c0030e5a)) (q (w 0x21423e2c3cf0136 0x149c37b482d932a 0x1952419c7090e22 0x268a41bc2590ace) (w 0x105c2c148519c72 0xf2c5c0441783ee 0x1efe3df89a29173 0x383c3b486e70949))) (q (q (w 0x307c2ad882d1ad6 0x1714416cdb30caa 0x1e0c4c3861f04b6 0x21444b989a3133e) (w 0xc4c187bf134e 0x260c30f882c928b 0xc4c185bd0006 0x268c4bb87bf134e)) (q (w 0x187c4bb482d933e 0x1efc4d389a30eda 0xe4cf80031306 0x484492825512ed) (w 0x1004211896f15fe 0x25ac4cf826504ce 0x251447e882d0006 0x25cc3df89a71346)))) (q (q (q (w 0x267c4d18e3b10a2 0x99649889088007 0x31c210ac2151af1 0x1a2467a42678d12) (w 0x20b61b38cd28f7f 0x328a112c2251051 0x16d467648298d12 0x23f639d8db690a3)) (q (w 0x33da484c5c31b5d 0x16fc689492589d6 0x251639b8be89263 0x35524b3c68d1741) (w 0x191c107496b8e76 0x25be3468d18841f 0x83a4b9c4e51a4d 0x1a8453d420f8342))) (q (q (w 0x43c2d049778d2a 0x196413b866292ff 0xc08f81189307 0x47e6248d988233) (w 0x261e6018b771219 0x1cac3448a351305 0x263e31187689317 0xefc50149938de2)) (q (w 0x14440c49959bb6 0xddc18c83d9020e 0x2df41c682bb06f6 0xdac41187fd0f5a) (w 0xc6600182930e72 0xc6415d82f706ed 0xa4c1b587fd0f5a 0xc843cd82ba85ef))))) (q (q (q (q (w 0xa4c39c868d0636 0x41c3cf431992de 0x198c1c6802d00a2 0x2cb443e8abb06f6) (w 0x6041b587f50fe6 0x9dc39c86590702 0x14600182930d1a 0x1eb417b802306f5)) (q (w 0x41e1c0818106d6 0x9c25784f908dd 0x41c44186630cc2 0x201c41c8051057e) (w 0x1ce4149868d0ce2 0x9dc1b583190cb2 0x146001896f0d7a 0xbde3a485731049))) (q (q (w 0x13e4427883508dd 0xc6417b8cc88633 0x12bc27c82f900a2 0x41c44186630cc2) (w 0x1af464983810302 0xafc02582bb12de 0x1ce4149868d0ce2 0xdea17bc0030cb2)) (q (w 0x1c415f431984fa 0x14e425f44af852a 0x2aec430896a8ae7 0x15c40a085908e93) (w 0x1e6e39b84850b5e 0x20661bd8dcb0cc5 0x209639687371519 0x196441cc4850cd9)))) (q (q (q (w 0x266e0a6819292d7 0x2a944cfc773154d 0x19324d3cbbb1347 0xa6a4d9c5610b92) (w 0x5042c74a038092 0x2c6635089c6946b 0xe2a58ec78d154d 0x2da60a287431b76)) (q (w 0x2dc639b84850b21 0x1c8423586c90cbd 0x2f5469a838c8d93 0x1d2445a4b778e76) (w 0xec42d8814d0e0a 0x172c12d81b69743 0x2fa63b98cb097b7 0x2a64601c7731541))) (q (q (w 0x182c5344c71953a 0x18244b2460d8c1a 0x2a92306c60d12ae 0x314c5544c958f1a) (w 0x27fa65bcaa31947 0x2a8a664c7290e5e 0x1a7c5284cd397fe 0x32525c2cb8514fe)) (q (w 0x1dcc4b24c958f06 0x1e0c3be8aac99bf 0x33d66458aa899db 0x33de396872f13dd) (w 0x33dc4fd873b14c9 0x34663b98a789a27 0x248a693c78114e5 0x236211cc8db0472)))))) (q (q (q (q (q (w 0x8c611c82270462 0x8e62d485b31489 0x194a265c4cb0ca1 0x301a6aac55b0bf6) (w 0x21f44614c078852 0x366624c8bfa9af3 0x163a04cc4770131 0x6526d7c1470c22)) (q (w 0x30a26dac1470456 0xc5f84c298006 0xfde00183f697e3 0x1f82628c00318a1) (w 0xc49947e18006 0xa3e001828e9267 0x223c9c0030f25 0xc3cb40098006))) (q (q (w 0x1e8600187a08f2f 0x1e7a3ccc0030f31 0xc403479f8006 0x309e0018c26900f) (w 0x1ea2401c0031005 0xc3d847a98006 0x28ce0018a328f63 0x330a58fc003163d)) (q (w 0xc6654cc38006 0x4a600181289997 0xb82404c0031011 0xc64742e18006) (w 0x35960018d64991f 0x249a6cfc0031b3d 0xc3f449278006 0x1fa62ee86348007)))) (q (q (q (w 0x29926dbc5390e21 0x2cba702c91d0b82 0xa72098c12b0262 0x201a714c79f0fe2) (w 0x9dc4db4e2b8f3e 0x151c47a4e3194b6 0x1e4c3d94e3394aa 0x1e7c3f540898112)) (q (w 0x1fbc14d427f84fe 0x5c45747b39006 0x1fae538801b0022 0x302271ac7a109b9) (w 0xef470f4c09980a 0x38e612884549c3f 0x2d241c687230cdd 0x38ee45f88b51046))) (q (q (w 0x23ea71ecdbb0e85 0x108c2148905159a 0x5cc2cf4e438802 0x391e13b837a9c8b) (w 0xb42002c72f0009 0x248a724c2d7006a 0x2a42725c2290466 0x2654726c7290e56)) (q (w 0x96c2e286569c9f 0xc4c18881f69ca3 0xde4015827e9ca7 0x2f407c402b86ee) (w 0x115213fc095191a 0x213a72ac311060e 0x1dc272bc6070c06 0x1e0450b4e598866))))) (q (q (q (q (w 0x17342c1478f8f1e 0x134a72dc477026a 0x397623b85830066 0x1cec1d4814d0715) (w 0xd8c4df4e5f86d6 0x1a643508e61952a 0x1b0c2b087069cc7 0xa2c3414e658d82)) (q (w 0x39a63c187ea9ccf 0x2a6427784eb09ca 0x1ab47324e6b953a 0x22d400285ad149e) (w 0x187c5308acd1576 0x25744fb8d41077a 0xd8c2148423137e 0x1e043b98a951542))) (q (q (w 0x2a7454c84011cd6 0x39ac7318a7c9cd7 0x1dcc54e4e639532 0x2a72736caa11cd7) (w 0x39be1b18a950f02 0x19e2738c2770585 0x1b0c739c67b00d2 0x398e73189dc9ceb)) (q (w 0x1246427883d0921 0x20f63a18c9d0581 0x2bfc64ec27714f9 0x2bfe6cd81170526) (w 0x2bfc4fb84231cd9 0x39bc4df4aff8802 0x2a24222844115fe 0x35da57fc9dd1cc6)))) (q (q (q (w 0x43c0db4e7782c2 0xb040358e79836a 0xa4c5be881f0f2a 0xef434a8e7713ee) (w 0x2bfc4268e6f137e 0x1104200833b0e56 0x27747318a89088a 0x39ac54c484d9532)) (q (w 0x39ae04d8d7095ff 0x39aa638c42318e1 0x39ae4268441088a 0x2a6434a8c9d0575) (w 0xa4c1c5881f0f2a 0x1ce473589bf074e 0x4ec63889f706d6 0x100419d884d1856))) (q (q (w 0x398c54484450882 0xa4c5be484d93ba 0x172c7348a9c937f 0x213427784eb09ca) (w 0x1a3c34a8e60909b 0x21364268a9898e3 0x32761498145070d 0x1004730cdfd13b9)) (q (w 0x27dc7318a890e56 0x2464214895d0846 0x139427584ef109a 0x293c5768a949cd3) (w 0x16e43c08a711a0e 0x22d43a185b70b62 0x27dc1d98e691576 0x213448c84450846)))))))) (q (q (q (q (q (q (q (w 0x1cac27284eb09de 0x300c3428e631512 0x208c7304aed953a 0x27dc1d98743117e) (w 0x1004214842312ba 0x13ac277884d1232 0x398c544872b09ca 0x3502601ca9d1806)) (q (w 0x2a543ba8aa10c3e 0x29c46838a4f1cca 0x300c2db85b10b72 0x2a245768a9d18e2) (w 0x13bc42689191cc6 0x139654c84e509d6 0x1daa277c2290329 0x2e82272c6c309ca))) (q (q (w 0xa4c160484d8526 0x46c6654aed8762 0x13962728e6c9743 0xddc20582ff00a1) (w 0x2cb4398836b137e 0x19843f98b491576 0x196413b87f510fa 0x35f41ce4c038d1a)) (q (w 0x139454c4c718736 0x350609a8bda89cb 0x1f446f14d7d813a 0x9aa731c8171cc3) (w 0xa2c1cd4e698bca 0x195a736c2c11cd7 0x2dbc1bb4e6f84ba 0x39de13b836b0586)))) (q (q (q (w 0x39ee1c6872511f9 0x163a402c5711009 0x77c6074e7d82a6 0x30460328c109cff) (w 0x6ca6c0c3cb1b01 0x2a72740c163025a 0x328447e4e838f0a 0x22fc411814d1d0b)) (q (w 0x1982743c8b510c2 0x2dca17dc2fb05fe 0x3a0c50842ff8d86 0xdbc14744e589ca) (w 0x12145574b7386da 0x12340ad8c32955f 0x3a260b783989867 0x6ba745c0850585))) (q (q (w 0x384a746c5a11b16 0x2d245574e1380d2 0x139454c4aaf90c2 0x2dfc4428c6689cb) (w 0x3a3e4308b70910b 0x36fe6df879f0fe1 0x6d2748c1330361 0x2bf41bb408b8116)) (q (w 0x3a5613b83769d27 0x3a4a031c0630949 0x9dc7064e9384ee 0x1b0c5d34e0d8cb2) (w 0x3a6608d8d649d2f 0xdda74dc11b1c69 0x16f43274e9d86da 0x3a862fc8e9f8c42))))) (q (q (q (q (w 0x152a751c28f0ce1 0x5c45e2485b90b6 0xa542468266978b 0x3a962e4864e852b) (w 0x3a9e40182910f31 0x3aa60a0814b0f41 0x39ea755c3c908ad 0x39ee0a6804b0092)) (q (w 0x3ab614e87b10fd9 0x2a62755c4211d55 0x2572508ca111d06 0x25762008429159a) (w 0x2572741c5670e19 0x1b0c3b58a990756 0x293a4aece9713ee 0x1e042d68a9517da))) (q (q (w 0x257455d88b5000a 0x2a6427286c10d86 0x284474b89f7153a 0x2bfc5508a7113ba) (w 0xbfe17f8a6092bb 0x29c457f8aa112ba 0x2a547138a4e92bb 0x1b04361868f0d26)) (q (w 0x1a145388a9909ca 0x1a6453e44e592ba 0x16142518e65152a 0x39d454c8a7109d6) (w 0x1b0c2728a890cf2 0x2a8417f895d0d0a 0x12fa17fca7115fe 0x56c3cc44e58106)))) (q (q (q (w 0x1e4c3e1812689d7 0x1b0e14c8c328d83 0x257618e83210cdd 0x2a6417f87831539) (w 0x196408382be85ff 0x171c5ae410784ee 0x27de1268e9093bb 0x1cb411581471bdd)) (q (w 0x1e8424685909423 0x189c6ea4a4f9d52 0x29c621a876e94c3 0xa7a53ec6e70c4e) (w 0x2a2615f82c3062e 0x2a5611f825512b1 0x2a6613b83ed06fd 0x1ab454ec56109a1))) (q (q (w 0x2b4e1e58ad29543 0x10b257fcc211005 0x9bc178442d8796 0xe741cf8419083e) (w 0x8c6774b5d85fe 0x3086356868097db 0x200a619c7ed1511 0x1dcc50b433d867a)) (q (w 0x93c1314cef8efe 0x39961e581b09c4f 0x29e44ff8b0d04b6 0x10ca586c9211432) (w 0x39d617f842312ea 0xd0419e4e918742 0xd061f58e9c867b 0x23ea2a5c83f0a95)))))) (q (q (q (q (q (w 0x22e241fc9211b8e 0x250c4ff8aa7049a 0x22e617f89211352 0xe6a6d8c5cf1b61) (w 0xfc41bf4dc784de 0x54c2c84e9784e6 0x3abe373876a9d3b 0x19ca758c4230ed9)) (q (w 0xf2c61f4eb38526 0x3ade0b588ae9d6b 0x4360dd81510219 0xdc275cc16b10bd) (w 0xbfc558437182a6 0xbc617f82f09563 0x106a5acc2ff16b1 0xbfc5c9441b85fe))) (q (q (w 0x2e5617f8b949727 0x2e2a602c2ff1809 0xbfc6094b8b85fe 0x305e17f8c169827) (w 0x30c2219c2ff0865 0xbfc0c24c3185fe 0x2d9e17f8b66830b 0x4250ec2ff1439)) (q (w 0xbfc61d401185fe 0x2fae17f8bea9877 0x5a646c2ff1919 0xbfc00d401785fe) (w 0x273e17f89ce8037 0x346a690c2ff1a41 0xbfc69f4d1b85fe 0x361e17f8d869a7f)))) (q (q (q (w 0x34125c0c2ff1701 0xbfc6d24d0585fe 0xcae17f832a9b4b 0x374a58ac2ff1629) (w 0xbfc71f4dd385fe 0x302617f8c089c7f 0x9fa72cc2ff1cb1 0x58475b427f85fe)) (q (w 0x244412588fa85ff 0x96c49c4ae995d2 0x444584eb7849a 0x101620288069163) (w 0x217a75aceb51145 0x5c4554ebb8036 0x134275ec0110036 0xd8c7554ebf8d62))) (q (q (w 0x2943598a269d57 0x24e412589229d83 0x5c4584923952a 0xd545584ec38036) (w 0x2b32762c45308b2 0x3b2645f8ec79046 0x3c00a826f1d69 0x59c5804eb58032)) (q (w 0x39d673a876c9603 0x3b2e008801b10a9 0x3b365588b1508ad 0x116422984191629) (w 0x3b4621b8dc49d9f 0x3aea769c6590cc1 0x288275dc011002e 0x3b02510c5cf014a))))) (q (q (q (q (w 0x19643314ec18b9e 0x350e21b8d429dab 0x36aa76bc6db0edd 0x1b1c3324ed98d66) (w 0x9bc5f2839e8ccb 0x28461e28a109db7 0x3b3276ecab108ad 0x3b1676283f907f6)) (q (w 0x378a766c5390c99 0x8846f74edf828e 0x1cb41df8ee1828e 0x96c127892e9dc7) (w 0x3b960df84dc925f 0x12a2773c52d0ed1 0x7233bc0690cee 0x3ba6008801b002e))) (q (q (w 0x3bae2b086b30e1d 0xe7275cceb913f9 0x51c09d8b070d4e 0x154c2ae8eba960f) (w 0x5c7654eed91ea 0x3bbe20c82f09d97 0xe6a14ec31d0539 0x36e47754ef1854e)) (q (w 0x3bba779c3630d66 0xa241674eef883e 0x3bde2e78a2e9deb 0x265277cc5510ca5) (w 0xd2c6024efb87ce 0x6c277ececf1826 0x2cba77fc167048a 0x134a780c17502e2)))) (q (q (q (w 0x3bf2781c55708ea 0x5945974efd84aa 0x17cc4bc4f0582be 0x154c2ae89789e0f) (w 0x18642fd89789e13 0x368c47e4f0b8c46 0x3c362b386569b47 0x25e2787c62512f1)) (q (w 0x8ec4794f118c56 0x3c56047886e9e27 0x379278bc0690569 0xa5c3374de5856a) (w 0xc2422c46dd8dba 0x25e20c2c24b030a 0x211c25f4f198392 0x34de69b8b669e37))) (q (q (w 0x3c1a78ecde11519 0x188c4bc4f078bf6 0x18cc7884f1f8c32 0xfec3778b949e23) (w 0x20425f4f21980a 0x3c9604088e09e47 0x135c26d85230951 0x3ca62ab89789e4f)) (q (w 0x57e0b2815f10dd 0x119a0b2c8110321 0xc741704f2b9816 0x3b02796ce5f071a) (w 0x2d662b08a2116b2 0x25e2217c42f172d 0x10c41d04b978aa2 0x3b062ad86568863))))))) (q (q (q (q (q (q (w 0x1c42797c22911e5 0xf2477e4f318ab2 0x3cce11581909dfb 0x3b1279ac1c903dd) (w 0x301422c4ec584aa 0x1b146db4f37849a 0x9b413782d09b6f 0x12342458e349e73)) (q (w 0x3cf614c8e2a9e77 0xd5e1ab834d05e1 0x1a0a78ccf190431 0x100c2024f3f8946) (w 0x10162008b828807 0x6420e1c1c30415 0x51c799420b8f92 0x3cce5a482f69707))) (q (q (w 0x3d06148848710cd 0x220c43d87fd1e65 0xdac32c82770cc2 0x1c0e3818d209e67) (w 0x31c25ccc23b1731 0x20e258dc39b1636 0x20440c948398e6e 0x3d1612589489e87)) (q (w 0x2a8a7a3c6e90e1d 0x2cba7a4ca810d36 0x315c6c14f4b8122 0x2d0c58a82d698af) (w 0x2c6658c8a84962b 0x2d0e4c080a51685 0x360e4eb86a11355 0x2d0e47f83cf1685)))) (q (q (q (w 0xaf612181670579 0x2d60f080b518a1 0x2162628c14712c1 0x3d3600d8011002e) (w 0x29ea7a7c81106fd 0x359a7a8ca7f0d1e 0x153c7a34f538756 0x1b9c3748cb09e8f)) (q (w 0x3d5e3568a529eab 0x3b4a7a5c09d1e95 0x3d664408ed38d1a 0x3a8a7adc4011625) (w 0x2b32751c36f06da 0x1c40ca4f5d9576 0x1f6e39b87da9ebf 0x702218c2ad0861))) (q (q (w 0x9cc1bb41c18bb2 0x3d862f081d68bb3 0x3cfa7a0c15b1e81 0x39607380e5066e) (w 0x366201ec03d01a5 0x18a42d140d38b86 0x36662e08d7e81cf 0x1b224c1c68d1305)) (q (w 0x1704740469b8d36 0x29861248a608d93 0x3a821b8c73b06e1 0xbe44044e818482) (w 0x36be2b78dae9013 0x2bb24b5c73712d5 0xebc64e4aed8d2a 0x26fe39c89be993b))))) (q (q (q (q (w 0x3832750c7391d65 0x15c40864e0d8d0e 0x3b3e1e48ece821b 0x1b727b1c2551701) (w 0x9b40c246dd8e72 0x2d662e78b58830b 0x2aba028c3a700a1 0x3c13f4aaf8e6e)) (q (w 0x300e1d38c0284ff 0x1b0a743c73b1d0d 0x117c24846c38e76 0x28462d88a108923) (w 0x39279dc45f1e75 0x1cdc6d040e5865e 0x22163468884865f 0x3b8a6d0c73b1cf5))) (q (q (w 0xe045834e7b8242 0x3b8e3468f32960f 0x293a17bc27705ed 0x88c6134a4f8e6e) (w 0x367e2d78d9e984f 0x25aa001c73b0005 0xe9c4df496b8d16 0x1e1e48006937f)) (q (w 0x39ea13fc25704fd 0x1d6c5834e7b8b62 0xbde1d382f6960f 0x35d24cdc0851335) (w 0xa2c5574f33848a 0x3d9e04081969ecb 0xbda7accf591029 0x3a827b4cb490f2a)))) (q (q (q (w 0x3c3a7b5c3871a6a 0x34d43384f0f8c36 0x1ebe3d787c89edb 0x219a7b7c27506f5) (w 0x53439d8da30e46 0x3dc636d896e9b47 0x3dce1208f0f0ca5 0x18644e7801b1161)) (q (w 0x242c4da48b18c46 0x26ec34489bc939f 0x36144e749bb92ee 0x1a24548490b9216) (w 0x1a244ec49cf950a 0x2c445364d8593ae 0x263434489909623 0x1a7c3448a4a9eeb))) (q (q (w 0x29243498a7a9eef 0x1b9c33d4a499eee 0x3d4253dc26f1352 0x10cc1cd4c5598aa) (w 0x3dde30c8d4c9ea3 0x3de6528868f1495 0xdea561cac30321 0x3dee1b7814102ca)) (q (w 0x2b0e2b881411585 0x35e22c9c5930321 0xfc2c14d79965a 0x3dfe2b78b1e9efb) (w 0x7da7c0c2751511 0x8727c1c0bb026e 0x3e16312821d81c6 0x51c4a4807f11b5)))))) (q (q (q (q (q (w 0x3e2618682889f0f 0xbc27c5c2d11c92 0x3c6c3e74f8d864e 0xfa41f888069e37) (w 0xc642368b289f1f 0x1a6c4274b2984fa 0x1a6e2c78a330ade 0xde27c8c4ff08f5)) (q (w 0x158c26d4f9386da 0x3e5e2b88e289f2b 0x2cba5dbc12f176d 0x10447cb4f99825e) (w 0x21846ef87490b1e 0x5341c081810e76 0x31de2d88c768823 0x37527cbc2491ba9))) (q (q (w 0xd0c1614f9b84a6 0x3e7e13b8e8a9f3b 0x3e861df83b71429 0x3e8e03984870e2d) (w 0x3d7a619c7971865 0x52c7d14f5f8296 0x3e9614881289f47 0xe13b82730005)) (q (w 0x1d2420880530b19 0xa208c861029a 0xe1c0818106d6 0xe3a7d3cb5b0035) (w 0x138c31a438f829a 0x15bc2c7463589be 0x1b0613286c09f53 0x3eae3cc81571465)))) (q (q (q (w 0x22ba73ec5711cf9 0x32ba7d6c12d026a 0x45c2c14caf82b6 0x2374135837e9f5f) (w 0x474092879e84d7 0x2dbe5b7837e9f63 0x6c403581170586 0x3ec47c74fb3836a)) (q (w 0x3ec61b58e949f1f 0x332a7dac1250631 0x2c727dbc37f06de 0x4b443b4b1d8efa) (w 0x3eee14987489f73 0x222c723812505ed 0x207440f8b2d0f2a 0x3d4a7dec3a706d6))) (q (q (w 0x3efe1d581911022 0x1a541498e2f1bb5 0x3d4a7e0c3ab06d6 0x9dc4144fc3822e) (w 0xf3c2284fc58d8a 0x2b1c1bc4fc786c6 0x1f2c3e48b2d10c2 0x3b240024fc98322)) (q (w 0x5647dd4ec98756 0xea473088209f77 0x2aba730c1591cbe 0x30dc0024fcb8526) (w 0x5347e04c3782b2 0x5645c48acc9f9b 0x21846ee4b898826 0x1d0c45f88b51046))))) (q (q (q (q (w 0xec43508ddd8e5a 0x38ee71d87429f9f 0x294a5ccc14d1731 0x10e27e8c8f30102) (w 0x23ea21cc2e305ce 0x398247dc159029a 0x2fb47234e618826 0x3b4c44187fd0f5a)) (q (w 0xdac34682771dc6 0x4ec57d4ee38526 0x3f4e1cd839d0516 0x3f563e48861158d) (w 0x48411b81651c8d 0x3c6e78d819682cb 0x4847a7cf4f032d 0x1d241054fd787da))) (q (q (w 0x2f065e084be8417 0x219c1c687211ed9 0x368e6d1872510cf 0x291a7b6c5090b05) (w 0x372c1bf4fd98b5a 0x3f76298870c9fb7 0x36d27efc6191bc1 0x104c6ee4fe1810a)) (q (w 0x3b827f1c1590c2a 0x11b43314ee18b62 0x37e27f2c6a304f2 0x1d7c72f4df98852) (w 0x3fa61198e169fcf 0x24327f5c1211ea5 0x2e227f6c5b10b5a 0x51c7e44b898c2a)))) (q (q (q (w 0x1f6c39088389fdf 0x368e0a68da29073 0x3fc62e5825b0cad 0x3fce14984851b45) (w 0x3f32325c5cb0c95 0x37647bc4fcd8b62 0x3de609089429bb3 0x3a1c4a284011dad)) (q (w 0x36b27fac14d116a 0x43c09c4dad8b92 0x17242ab864c9fef 0x2f665ec8e5e9ff3) (w 0x36d20faccf903e9 0x266a67ccddf0f92 0x9dc7eb4ba99752 0x8921e0c2350782))) (q (q (w 0x1bdc3864fd78686 0xd1403f8dfe9ff7 0x33861e48ce09bff 0x3ff62a886250ca9) (w 0x3fce2d7873b1fe5 0x2aec430847d1d09 0x65414587c90cfa 0x2af60a6873b157a)) (q (w 0x1632742c6971fe5 0x22d47fa88610c02 0xa4c0834ff3829a 0x96c5ac41078ffa) (w 0x1b146408a2696b3 0x1b6c77587070596 0xb2e2b0865915ba 0x3f62640c4011c29)))))))))) (q (q (q (q (q (q (w 0x1afc0834fd98b52 0x20c7ce46bf84ee 0x3fd63628ed29f3b 0x1faa7ffc6ad1e8d) (w 0x90c22a500188e6 0x11842c550038852 0xf2c15e445f88be 0x95c1e58456857b)) (q (w 0x28cc0a88faa88c3 0x3a547db88dc82a3 0x1e47544fab84ee 0x324603c8c909d53) (w 0x391a7dbc0791765 0x4cc2c150059996 0x3ee609a8fb8a00f 0x37ca34dc47f0d35))) (q (q (w 0x54c2754df38b9a 0x1af44b58a8682a7 0x1f0418f889889d7 0x13ae275896b17aa) (w 0x1ed43cb85711d39 0x12dc25f8027010e 0x21e13284850d86 0x370235ec4851fe5)) (q (w 0x46c3d047b5829a 0x19a42c647c18246 0x282a334c8610e92 0x274274eca0d0d12) (w 0x2c52804c9d90d26 0x12145bc4c25984a 0x401e2e6900696f3 0x13427a2cf45135d)))) (q (q (q (w 0x3fca805c4db00ba 0xecc0c8500d944a 0x37ba807c5b1029a 0x2dc2808c3bf0242) (w 0x4b478a4ca19942 0x404e61581b51e2b 0x163280ac07b1a45 0x28d280bc14b091a)) (q (w 0x1e6c6df4a358ae2 0x180461b4dbf890a 0x19ae36d866b0ede 0x2d244a283850ce5) (w 0x19ce3118f76870b 0x3dde0a382210329 0x128a80cc41907c9 0x128e33c867b00d2))) (q (q (w 0x1e7a34dc69b0b19 0x294a08cc1191756 0x3a525d5ca750b4e 0x36fa80dce471f1e) (w 0x1e726dfc8611692 0x11b409280b100ee 0x170c2cd407784fa 0x108c757479d8c3e)) (q (w 0x407e30f8c40a03b 0x27aa810c61f1a51 0x16f42cd5023813a 0x335666a8742a04b) (w 0x1942813c1791881 0x2145e0502984aa 0x11441f28d3ea057 0x3a9e1468ea6a05b))))) (q (q (q (q (w 0x1b3a05cc4fb0171 0x1c842c544fb89f2 0x1292367c51b0a32 0x18be2cf85a10c5e) (w 0x40be15d8b7306ed 0x48c7538c8f0719 0x323e1d4836b0236 0x19ec33c80690561)) (q (w 0x382e39a8e0aa063 0xcaa5c8cb910eb1 0x7940e7432b8c4e 0x796106811307c2) (w 0x2412819c1451bdd 0x129281ac3bf0756 0xf2459b50379c1e 0xe8c7248e7e966f))) (q (q (w 0xf141d989e69c93 0x243c1df8a64a073 0x40f630c8eb0a077 0x166a81fc77b14d1) (w 0xc5c16150418926 0xc5e13b8085176a 0x1a94821c08119a9 0x411e296870ca08b)) (q (w 0x29a281dd03b19a9 0x170c82050498e52 0x378c46d50418c3a 0x1f4c6f78e4b11b2) (w 0x35ca825c743117e 0x13ba826c5c30c3a 0x3414550504f80fe 0x446a68ebd08ca)))) (q (q (q (w 0x3af62e180170036 0x1292828cdbb16f9 0x370a829c523002e 0x2c0be4dc38c3a) (w 0x2e7e2fa8b9ea0ab 0x1e1e554878714e9 0x19e6378849f0cf1 0x415e0bd817308c9)) (q (w 0x6427f5c3f51fd5 0x368a82cc1950046 0x123639d8299091a 0xe7282dc25d0201) (w 0xf2c7b1505d8842 0x17661f985d8a0bf 0x21c2830c4670b35 0x1b6c1975063955e))) (q (q (w 0x2dc42eb84eaa0cb 0x21f44308b491abe 0x2f043e587c90a32 0x199c2d78717032a) (w 0x1466242868b0cb2 0x175e12a8c0508a5 0x1f6a833c10f02fd 0x3aaa307c56f0c1e)) (q (w 0xdac5ec4eab8496 0x18b43148ec297b3 0x3ce61b18f38a0d3 0x1a0a835c7731349) (w 0x1de442e506d84de 0x41be00a800f0032 0x2692838c5c50ca9 0x54007885d0f0a)))))) (q (q (q (q (q (w 0x1e1442e50738032 0x41ce83989a0a0eb 0x5bc6cc8d930b41 0x120425b4d938b82) (w 0x18b427844b78a36 0x199c7ba451b8c52 0x41de34a87429b33 0x25a41e789dd0c5d)) (q (w 0x21f45a488570d7e 0x1d0c45f88b7116a 0x36642e082430e72 0x23fc8398667165e) (w 0xeac00a8019001e 0x6444e8ad1165e 0x251c47f8015001e 0x277670e801c8c5f))) (q (q (w 0x646f889f7022e 0x41cc1e78015001e 0x1e0c4c44ad191fe 0x25a456885cb1be3) (w 0x269447f836b0d7e 0x22dc43e88bf0f5a 0x36643a188b51692 0x4cc4ee4ad18e72)) (q (w 0x540078019022e 0x251c568898c93bb 0xeac4d04ad19342 0x21ba568cad11c3b) (w 0x1b6c30087630ede 0x216424289450b1a 0x1004149896913d2 0x21841c5838d13ba)))) (q (q (q (w 0x22fc45a88230f5a 0x645978743134a 0xdac39c8015001e 0x18bc568813b1c3a) (w 0x41cc47f89470486 0xa4c71747638d0a 0x2cbc42a89e98e86 0x643428763079e)) (q (w 0xdac39c8015001e 0x23fc568813b1c3a 0x36644f44763a0e6 0x641e78b2f10aa) (w 0x41cc47f8015001e 0x152445948558e72 0x12141b0806b133a 0x2d0c1688b151e72))) (q (q (w 0x21241c6829312d2 0x1d0c45f88bd1046 0x5400780191b32 0x41cc177826f04da) (w 0x1d8c4d088550e72 0xdac568813b1c3a 0x37cc4c042ef8c5e 0x27744b48945090a)) (q (w 0x10044d282930cd6 0x3b244378855071a 0x26140c38fe302b2 0x7e41b5838111fe) (w 0x22fc3d68823116a 0x640078d990e86 0x61e39c83ab002a 0xf3c0528bdb1be1))))) (q (q (q (w 0x260442b86bf12d2 0x23fc00a800f0032 0x21f46cc83ab20e6 0x19ae3c089a48c5f) (w 0x187c60f84a52049 0x21dc6f885c104b6 0x5400780190cd6 0x269447f866720e6)) (q (w 0x2d244d2862f0956 0x1d0c45f88b7116a 0x277439c83ab1b32 0x22fc3d6836b134a) (w 0x1ce41d58d990e86 0x26a20c3c8ff030e 0x2cbc177818720d6 0x61e00a8019001e))) (q (w 0x4094177c5230949 0x1da2317c0150956 0x26046d9904d0dea 0x96c30f86550c5e) (w 0x169483988ff05d6 0x64835886f1be2 0x26943338015001e 0x5d7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3456759799952352037430425803351889702669139972),(2,13872496536165005320245),(3,9408924951217222000800),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(21,419244492735331102007930362238493387800582),(24,128450877253388956818538501),(27,8560262142083443769477),(29,11275640973),(30,108313439338637),(40,886396201694690895436865437737),(42,130868802688602808906743815),(48,113260906021007),(49,1035941177416278159),(59,126034243265919892595023877),(67,267918647371185972463201348324302104863987761435312144),(68,178283314408939000453610389508),(69,65288783381669163635449991),(76,7969930299079226695813),(90,3166850113202627106908418604445470220431294481),(92,9887945740058032709636),(100,4462669916623847844076646281920645),(105,1040455223679312073),(114,8523359642336978264207),(115,1148538315932745878),(131,71951726636971403119225102427339792425),(134,129660504112334830194294803),(140,551303959176805587182643363222837224685574),(143,1035937876733272169),(148,19949194611137382822494212),(152,707149264137011320),(168,65969876167093161339265914265216999428),(169,14647106643980540108804),(175,9371662145907978174590),(178,16783471058410490938723294546621571094),(187,972895730502197383),(192,1491011),(194,8301904129064263000223),(195,6014102487173136031768),(224,10404391531424638009371),(225,389329884951174371177438964367626783047694),(234,9408852908468268695711),(239,15099961385),(241,837758051981418645),(242,103914654621847),(245,1013431975908999325),(250,36558191927280464109599749622318907532),(261,15620214017936376680060815445055422484),(263,37056632180424777868648959363538632844),(264,8302034751047790502041),(266,122607224676495),(270,67103020796430335752716433),(274,26296534901074886576562205),(280,711654512695975969),(284,963880279541031001),(305,8892344074403931488409),(306,548888),(307,13208413748962578186278),(308,13909115278344526905380),(309,567642167764628010654152241845177271263268),(319,58337533764408135539343493),(321,11544101029),(322,94569275629700),(323,11275640964),(324,11544076420),(327,2150190453584585897409895756611588),(330,108203325431501441642864647),(333,10846928735012546469894),(334,10847144917140509089798),(335,10847144912193109417990),(344,819750800968704134),(345,1035923583082487942),(346,1035927981531652230),(350,869295345141801113),(357,267919925215191409733354246167202346800037535083700294),(365,9408924972659309617328),(366,70124486732196270763475077),(368,311992928795602618697247981598),(372,72846562326915467196104877),(373,7932834104961735008280),(375,1035942826683719814),(376,102266259734690),(379,7261835529744121302002566739337220),(381,13134550210374361653293),(383,8264965587876461969504),(389,140202632290479),(395,6003850764737136226720432999702553),(396,93091014604860055328292869),(397,108203214755541699464142895),(402,1035925232349929606),(405,77077322904561673210945693),(407,2231322579063310946033274303594518),(410,131403989049519),(414,14610298719827592028177),(416,11363757331797856657444),(420,1085491218744877213),(427,837766848812695697),(440,11437373172956122243091),(450,68623788879107757350288349883804409911),(451,11437260579666835849238),(455,819741999438700567),(480,250090486701993780275893706760),(481,113646406286405058247008297),(494,126035017979635242799349786),(497,9408852906269245431953),(507,38365811920806453636391324482660539411576364630033),(510,12886450351),(513,14905446628856175190060),(514,869291495843684413),(520,562167573716861966080411251371149394911236),(523,66498889973067737440952468),(525,869299742987010207),(530,65289115531152180200521864),(534,1148524020133732502),(535,77077212197062438848536726),(536,1040432130981879958),(537,1148522920622260386),(540,1144019320927789214),(557,80273342496835),(559,12618104422856315822147),(560,7121298996998213673105),(561,9408852908468806017232),(562,887298196832829572),(563,896305396087570564),(567,1459208065542299652),(568,1459221259950268420),(573,112163609419908),(582,257522661258232974810745610247),(583,12027664488512367419398),(584,262474119257666047147497807878),(593,8781695141207252517064),(594,1035941177416278150),(595,1035945575462789254),(596,1035945575865442438),(599,732891939128536606404528775175),(603,59489605733910268203474826212166672452),(613,1013430876934627488),(618,72846340826363998915141768),(622,15053020595190753755202),(624,923326993851793540),(626,812120101089506725772310945809),(627,932334193106534532),(629,3992146471252161624255490651304732565120294978),(630,986377388634980484),(631,693273020434019437374643249160),(632,119860593524899),(637,13429734148748914237484),(638,126035128835749417312296977),(652,11510719343019384884565320064474029338107784118280),(653,1148540514956050595),(656,126941269766614630185615374),(676,812122821762932697843678453768),(677,122407871739043814562168848),(682,72845418376549429549342860),(697,99139628415845147576156168),(698,1837518131762454546),(700,93698798207825464135139350),(710,12617996333166656798742),(713,1906764406486890619787100750528532),(715,37222603058978762911321896711393214600),(718,2695489),(747,68009198652320438912565405),(748,93091900048575593386975273),(749,103669226351082535891025928),(759,4706053878899433496267874852995204),(774,1144031963700273247),(775,103367843513966311968006217),(794,1008928926440464542),(805,1013430876330533017),(818,107599010140684363212816420),(820,8376895164849698054275101964558358),(821,10939736177),(825,9408920465212465315952),(826,70428452361209932601024662),(827,1076477972511776935),(828,1148545463832207567),(832,9408924972660920205478),(845,32522225018673593348898117115195992547684008509444),(846,7584161833),(851,869299739899117598),(862,62645041573335752944782998421450973209),(864,1033125766064871882756),(865,886468435123296014099766763527),(868,968375085223272584),(871,59489889687644719326815724927789424710),(872,13429788193594314162220),(874,16108069068),(875,16108069036),(876,15906472108),(878,108203030288100962167349295),(881,13503521126143398363182),(882,13503584177088541343790),(890,1080995317645164718),(891,1144045712428351662),(897,9408924973208125710498),(898,13872496534515737878569),(907,1906764406486890619787100750528520),(915,140201759989950),(921,17046626391),(927,1085491220020011168),(932,1022566885453503851782761398294),(934,77077913344504814795743385),(963,15033368689),(967,12885893233),(969,1751936540138848260),(970,3481897),(971,1769950938648330244),(972,1787965337157812228),(973,12618036865012607426579),(974,1148541614467653830),(975,1823994134176776196),(976,1842008532686258180),(977,3514711),(978,124824616366432827151122451),(979,36572293687334791498874900),(980,1751958533056086060),(981,3514653),(982,3547445),(983,84931392511760914035556374),(984,1769972931565568044),(985,262460819745340580137078677510),(986,5679292592765584805315171336822809),(989,3481873),(990,3514641),(991,13208413752811003355174),(992,15089733919008555704326),(994,65289115463598735545761925),(998,3449113),(1000,3514649),(1001,3547417),(1003,3318043),(1004,3416349),(1005,103366958029716727928602697),(1006,3547423),(1007,3547421),(1008,314470321470415540720478142508),(1009,1144014369299832886),(1010,3514655),(1011,100059383767081),(1012,8265145769249180598430),(1013,1008926177124515936),(1015,3252519),(1019,83566709350441),(1020,2433305),(1022,3547433),(1023,2271899778577775274351287710793772),(1024,130568047225458517709733902),(1025,1783483730447679532),(1026,126035018231857714532073491),(1027,1819512527466643500),(1028,37480832969660160073408558),(1032,2531609),(1033,3449141),(1036,2109620692288900960889202582781972),(1037,2924855),(1041,3547447),(1042,15436013655),(1043,1008928926910218396),(1044,36573991003988746660413476),(1045,93391917921215851992055840),(1046,9408924951217557463185),(1047,3187015),(1049,76775681939149551442460846),(1050,3252549),(1051,8892344075504449691793),(1052,7261949422343466637973225424478281),(1054,2454463747326441660207795185958920),(1055,557131355285986018382833762328),(1057,2924873),(1058,62871706577752443885592712),(1059,3481929),(1060,3514697),(1061,72845344589573134576918664),(1062,299612623073582792313586130969),(1063,14610298737421724516418),(1064,99135754568056224505602065),(1065,80273342496875),(1067,80273342496868),(1068,900800198816596040),(1069,2271892347914856037619194541916176),(1070,864771401797632064),(1071,80273342496892),(1072,3383639),(1075,160630559239934251580816217814850313961494),(1078,17114579007),(1079,1143994578694602878),(1082,3514721),(1083,1080944183911415920),(1086,3416421),(1087,3449189),(1088,3481957),(1090,2393596711173106243296563449634854),(1092,3449191),(1093,3481959),(1100,14462814868921438027822),(1102,963850593599782998),(1105,819735405523927094),(1108,15237560108916392214578),(1109,1035908187637710950),(1110,684627416702812184),(1111,1008886589873487968),(1112,1148541615004549172),(1113,657604719426961424),(1116,76773910556256533804711960),(1117,3088743),(1120,58337718272391713299308598),(1121,7221300422609028972431230869250068),(1123,3416445),(1124,7084373967159050666048),(1127,3383679),(1128,107598382910851808959569961),(1134,1032473428561865710277509947433),(1138,128108541313065),(1139,85766269542453),(1149,711652309847171095),(1150,103366404595866019574505497),(1156,1013430876867518665),(1157,109962438058089),(1164,981897982155882520),(1169,869283245211238428),(1170,1148550411701723343),(1171,419245489656327940694835022079388746301444),(1175,1013398437112578076),(1176,9408924963313057587320),(1177,419245489656327940694835022079390155702278),(1186,1022571721747150195846537592854),(1192,69521425955105635424600198),(1193,711649014467035166),(1198,108203214755541699262930991),(1203,255046175978743031858834210824),(1205,13208364209366677250121),(1207,13208364209366676987945),(1209,77077913371520365246292130),(1211,126451958226985),(1212,119860593524856),(1214,7268841412844082880644),(1215,972895730300788883),(1217,13134545706772720951337),(1219,900803498021822473),(1221,36573806527533662142373929),(1223,140203706294479),(1225,140203236532431),(1226,2454463747326441678224943078383636),(1228,824242854582845560),(1229,5679292592766211999118377204523028),(1231,1144046255137038448),(1233,139654083846256),(1235,17047617657),(1240,8892402629995650343087),(1241,1085491220154384585),(1245,126455112474729),(1247,11437445230550093045801),(1255,1144040757646008425),(1269,7969822186296669438085),(1275,7969862735736215904406),(1281,10846928735012546469897),(1288,36573843357958767911313428),(1293,36573216105610968192851976),(1294,9408668240540165488790),(1296,8892344063958369771673),(1298,1035937871297044532),(1299,72846340934460285912645768),(1300,9408924974860010840240),(1301,13503584177088541343783),(1302,9408924974859943280809),(1303,65289410679070554162667655),(1304,13872496543862660726849),(1305,65969876167093161339265914265216925700),(1306,103367511432038939214684179),(1307,131949516365876),(1309,16107118657),(1311,1144046255204147305),(1313,1144024264971591785),(1316,126457259958377),(1319,67963718123630520544414784668303507460),(1328,9408924968811890991249),(1336,1148548761762848927),(1341,1085495069048594558),(1342,9408924972110761615519),(1348,49187399129987718734583325122975825926),(1354,869283249305419806),(1356,762601591975068479025706147860),(1358,72846340934460285912662212),(1360,72846304040972138493558980),(1367,1022569908321500267456127115302),(1368,1148524020670759074),(1369,29319661174406345270697992),(1370,12618009843414641926169),(1371,1148536666665377990),(1372,1080973869852729385),(1373,3383607),(1374,323987365606065701964321156655131144691720),(1375,19607897943394122334570776875350802452),(1376,1148541614803345562),(1377,2393557092557860778727296989298707),(1378,19608019699756604890786126845876289553),(1379,12617996333166656643094),(1380,819742001922236439),(1381,93696104730989123407880214),(1382,93694961032856553415680031),(1383,140202162249881),(1385,9408708772936409096342),(1386,1013428127551529110),(1387,93089501971846011145134105),(1388,11363568183911840456729),(1389,725147716170547230),(1390,108203214782563847118823494),(1391,119307280253000),(1392,725145517147291678),(1393,1866130252360779871084523250941964),(1394,2555860942180513008015369606545454),(1395,833250051756654632),(1396,869283245211238424),(1397,4381456082570165067537778129305630),(1398,89464975227449398050234376),(1399,77076142159802075190575246),(1400,977373488384573480),(1401,9408852908468805836959),(1402,119307280056392),(1403,7969669049061636210718),(1404,140202632290463),(1405,255046176938117856474140295190),(1406,2548021),(1407,262474118076966323544475885574),(1408,1148519072331456665),(1409,833250047998476328),(1410,11363739315200122454036),(1411,77075810226458299862294551),(1412,1040450275608436886),(1413,833231906056503320),(1414,5152103466074214239398076776628248),(1415,7969961814377993674887),(1416,1035951067718557792),(1417,1318510146938183532983522861252628),(1419,990910679036272788),(1420,1144006672785547369),(1421,69520355926840925075464360),(1422,139654083846241),(1423,262470492037476332793191841836),(1424,7933005284632488460420),(1425,9408708773486836048025),(1426,3088693),(1427,9408852893621573304462),(1428,7221300421399992346251369870688261),(1429,8560262140434176327816),(1430,3416373),(1431,80273342496888),(1432,10367340416192292995092),(1433,977365239832690760),(1434,968374535333118072),(1435,7121298996998146695318),(1436,105561505857649),(1437,725163659089150004),(1438,7895931627206777421888),(1439,72846340790327503502999688),(1440,725165861937872960),(1442,68010047053911997807755400),(1443,8302007728899599098006),(1444,3383655),(1445,107900983300638041969311782),(1446,9408852906269245431961),(1447,9371806280889343991966),(1448,1013430327178428571),(1449,1144045712428294318),(1450,8892402627796627202245),(1451,1040432681274646678),(1452,8892344063958034227353),(1453,999920078253432979),(1454,869295895434592406),(1455,8892199942722040438944),(1456,703187724824897537175839735820),(1457,101166009729078),(1458,8892402627794479456421),(1459,9408839372378203242655),(1460,20106967018098210301819223542295945241),(1461,9371635123209427206198),(1462,972890232944042132),(1463,10957636226550998532116),(1464,103366958002694580072947734),(1465,2150190453584401461496005454520324),(1466,569520428081633533429688893576),(1467,2089338279360887753966861708214294),(1468,6652887872659006132038855888805913),(1469,11363464596172743024676),(1470,93696104730989123407880230),(1471,732891939054749636707565772838),(1472,72844901903756807286030493),(1473,693273021577870709375000322068),(1474,131954818097257),(1475,1085498367650955437),(1476,314463369556566863255616004127),(1477,1085498367650955468),(1478,232759326963731764562383650841),(1479,8117414155484147056661),(1480,7707912408426216663415356075507772),(1481,7121271971551219277981),(1482,1085498367650693292),(1483,8892344073304957091960),(1484,5679314875989667099701046549880849),(1485,66497856896837421320347788),(1486,999920078253449373),(1487,140202430685341),(1488,22972247214602081519443974),(1489,17281748995341499459303909360840900616),(1490,756683907134595081),(1491,140203706032311),(1492,119793849991379067074883194032189142671380),(1493,1008916275747561559),(1494,93696104703966975753502742),(1495,56830784658962734433899193782315040790),(1496,103367511405016790554009622),(1497,693273020434118520414937350149),(1498,732891031327367257607480066056),(1499,8117414157133750182035),(1500,62870636653085369849487502),(1501,17046642801),(1502,66497856833787026402869381),(1503,84930433299070833855250452),(1504,17281748995341499459411999600389832712),(1505,732891031327367257607480066073),(1506,100615985537171),(1507,1148548761762881695),(1508,17046642740),(1509,4868332964281059952614886513688712),(1510,69520245219352135804977305),(1511,66499000599473590939918484),(1512,7969822190145161576469),(1513,105565801250971),(1514,13208332683068834390054),(1515,124523196739434889154707524),(1516,215420307399721715249061240852),(1517,8301904129062719357064),(1518,13134568226422339821604),(1519,900819989153259574),(1520,1085498367650930864),(1521,113260906135695),(1522,963859941059395735),(1523,103367843513964111937658905),(1524,9371927887426607882361),(1525,77076142290422957662797969),(1526,89464347826474012186419205),(1527,68010047252095123510665352),(1528,2150128559605231334346751075393563),(1529,8523808881),(1530,963857191877664901),(1531,594283459296003503592200994960),(1532,1013428677844263110),(1533,1013430327178879174),(1534,972895730301067411),(1535,8053989473),(1536,1148541614467588279),(1537,89767428043307229095829545),(1538,869298643609600157),(1539,140202833617055),(1540,68009198625294443101831325),(1541,109413756493959),(1542,17046642753),(1543,11274756136),(1544,7969822193993922060423),(1545,58337460022480482499559581),(1546,8302025743848334500000),(1547,72844901921771755551326367),(1548,8892344075504450134176),(1549,8302007728900270194847),(1550,968375087236669593),(1551,8892344072205848141984),(1552,9408924972109151125670),(1553,8302021240249377882269),(1554,70124818809623892112752776),(1555,389300641935232441916208542080267184160785),(1556,389300641935207681905832873525591345864708),(1557,7969822190145161576581),(1558,990910675210543237),(1559,131949717823593),(1560,72844901921771756960628896),(1561,3300651863796167059305211869282711465090924548),(1562,1143997876625416216),(1563,2454429081983027260147209089753119),(1564,83571407527960),(1565,58337607600940520094040209),(1566,855787295844065437),(1567,1148524020201087142),(1568,123709958054038),(1569,38551993393280761245843148327401603204),(1570,66497856896837421320347796),(1571,139648178266136),(1572,1035937873579024425),(1573,8855401035659521876039),(1574,127558852092039),(1575,42206903836746260348224330628091609246),(1576,711634717660880919),(1577,139646366318705),(1578,131956831363177),(1579,131952670613609),(1580,65288783485255803557036167),(1581,1040432681274491015),(1582,8855256897381701705751),(1583,886400735498763035596462563366),(1584,105561640116344),(1585,17114316911),(1586,103366958029716727928528918),(1587,108203214782563847118823462),(1588,70126220906302428157116551),(1589,1148541614534877334),(1590,963870386419851397),(1591,8892344075504718643407),(1592,8486358059002946240680),(1593,9408924968811891458255),(1594,1080943083728019497),(1595,109957136179225),(1596,109959283810356),(1597,12685009052),(1598,109959485268073),(1599,65974254772261),(1600,140195182403647),(1601,215420307399721715249061290004),(1602,26296534923593984560586772),(1603,140202162528415),(1604,9408708773486836179104),(1605,139646366318689),(1606,869296994543485073),(1607,4427119891651573693960647503465179189317148693),(1608,693273020434064477219677478917),(1609,13208332683068297371689),(1610,16107118689),(1611,869296994543140880),(1612,7121262956098378498064),(1613,93696104730989123407650835),(1614,93695551328666361425813529),(1615,9408843898520101027960),(1616,465557787926259858986539477640178370535446),(1617,17046634609),(1618,12885885041),(1619,16107700344),(1620,65289669037080275546341511),(1621,1148536666665377993),(1622,981897982156210240),(1623,767558490878600102642631122951),(1624,1144034165945630846),(1625,9408708775685859311775),(1626,53199119357155448965939336),(1627,17047617656),(1628,693273021061321334668216442902),(1629,767558489956262898957153460249),(1630,3137817),(1631,1085481871217647725),(1632,9408708775685859303581),(1633,277330607695589446404865884176),(1634,1040453574210543817),(1635,13429788193594314162225),(1636,139650191532151),(1637,2804229396311583113222),(1638,122060220735638),(1639,1148536115969843359),(1640,767558489734897463724165423142),(1641,16107110497),(1642,2454463747326441660198998019047432),(1643,2454463747326441660198998019063816),(1644,1004420922860339230),(1645,9408924972660920287408),(1646,13134568226422474448964),(1647,1144001175160299550),(1648,9408708775686329204905),(1649,1148550411634589886),(1650,1148550411634532553),(1651,812120101089506725772310945817),(1652,812120101421584151194838286344),(1653,108312969494662),(1654,17046642785),(1655,12885942393),(1656,732891939054749633958316810245),(1657,127008023060630),(1658,17046634593),(1659,117659958976631),(1660,15620214017939097021490442830711300104),(1661,12885893217),(1662,9408807857623084793886),(1663,968380031213469726),(1664,9371815281487770419216),(1665,767558489734897463723427094553),(1666,65894390187793823386845316),(1667,981902380337037398),(1668,4219251282054889266484086431613062),(1669,8191327264456334934136),(1670,972895730301067399),(1671,972895730502393991),(1672,7969930301278451712136),(1673,14362787959),(1674,6004063715209713628989395980025864),(1675,129660762420795607546511374),(1676,1144037459044016224),(1677,1148539963723579554),(1678,438261907473437279668800921608),(1679,126035128849273411609174061),(1680,9408924975956904779938),(1681,812120101569158100485777981445),(1682,8892199942722308792465),(1683,1080987064260829280),(1684,127008492937417),(1685,125732639139953822296227878),(1686,72846304000439192561197192),(1687,1085487370991116408),(1688,8523808865),(1689,99139185693987378546917384),(1690,2941239),(1691,1148539962314211487),(1692,129659360333134167904780296),(1693,93996048654502607250948104),(1694,89765988985562362099712008),(1695,1085473625552068770),(1696,8301904129062719258757),(1697,1148544913472086175),(1698,1040450275608019079),(1699,125731864331660682236395552),(1700,8892199941622528737425),(1701,108202698242201285109932073),(1702,1080983771162443888),(1703,70125667467949770584162437),(1704,1148549861811667150),(1705,65289669010057028514799751),(1706,8892344075503711551645),(1707,66498484090639526938181777),(1708,140203907334319),(1709,53198639737299335484866695),(1710,7895918079571503816727),(1711,107599010100150317097787465),(1712,109957673066521),(1713,2990405),(1714,28317776302989068642133190450579977017154502541316),(1715,11363464596172743024660),(1716,981899631557910648),(1717,1148538315999994054),(1718,1148550411634417862),(1719,122608969900183),(1720,7969822190145161461893),(1721,8302034751047723458720),(1722,8302007724501753921695),(1723,7969822190145161576595),(1724,1032474637598514405937420509204),(1725,1035950524204638342),(1726,8301940162809621061765),(1727,999917878961954969),(1728,65289927228437014676447380),(1729,92367097765940),(1730,126451958226996),(1731,9408924972108614082722),(1732,11275083816),(1733,1035941177416278153),(1734,131404995559591),(1735,980480550969046753614878007362),(1736,972895730301067417),(1737,8486470657789723353222),(1738,8486475169636828758150),(1739,65288783381672462371586183),(1741,7969822190145161560199),(1742,17114316895),(1743,3813588059840100953665745196412329075820142596),(1744,6937351633872806237982882082660359),(1745,19608222563468536569923854713726746649),(1746,477902286077402023408285507729),(1747,569509848836932696514374058118),(1748,124523196739434889154707464),(1749,8892393620598513279152),(1750,1013431976714690761),(1751,103367511418528140332621849),(1752,8892344075503443116185),(1753,8892344075504382976160),(1754,693273021577870709375000322056),(1755,1085495065357164625),(1756,591805464962424588981524570308),(1757,3088695),(1758,8302034753247350628505),(1759,37726326899145225320345661734525394021461258190852),(1760,693273020434118520415205924886),(1761,8302007728900203085969),(1762,1148550411030347951),(1763,104465954168995),(1764,8892344075504718635209),(1765,2924853),(1766,15200662117169748443192),(1767,12655011434997830320184),(1768,990910678767476869),(1769,1013429776953188487),(1770,8892344075504718184593),(1771,118761685901462),(1772,1080990367828877417),(1773,113643491687322916674248729),(1774,2454429081983027260142811110367254),(1775,1022566885453503855081363529753),(1776,140203907670238),(1777,693273020434118519865450110998),(1778,4665409825786960047547857780129925),(1779,1148548761964372158),(1780,1148550411231813822),(1781,131957436235919),(1782,10367615169857845919800),(1783,2454463747326441660198998019063828),(1786,1148548761964232863),(1787,255044967753976253774043537433),(1788,1148550410023739551),(1789,767558489956258394258014412822),(1790,93696104730988573517668377),(1791,1030000268677015493443380781073),(1792,1148544913069760719),(1793,140202632241307),(1794,119305065381912),(1795,869295894964731967),(1796,8302034753246813757597),(1797,11437553313092724842521),(1798,107599010140683813456879657),(1799,122060287959175),(1800,19608019637851744244579809760379093014),(1801,118761685573767),(1802,140200484135007),(1803,693273021061321329719944331281),(1804,11363487116369903132692),(1805,93089686439286748240650260),(1807,113643491687314119574593577),(1808,1148550411030487230),(1809,1013431976714756256),(1810,93091900341310668878880788),(1811,8892344074403931463833),(1812,252559716987521837668862312452),(1813,262463237744553761983627837444),(1814,534855083523314630902685024391),(1816,963862685005815845),(1817,900799098633592913),(1818,262470492037476332790507159556),(1819,8301904132363334844569),(1820,7121298999746992775313),(1821,20106967032958327989299375140134764566),(1822,11474419814280419016760),(1823,9408924972660920025260),(1824,693273020434010430175254290440),(1825,6288178384889771512600837054963736),(1826,999917878961954963),(1827,93091014604860055328464916),(1828,8560302656885554716729),(1829,711654505246302225),(1830,139653412757623),(1831,42207654119992843674162591006764245012),(1832,8302025743298779947161),(1833,8744747577974843482260),(1834,1067459227310989472),(1835,119687567288493311217205314),(1836,9408911456361258516642),(1837,120959769190533),(1838,8117540284314414530693),(1839,11437373172956055117849),(1840,314463369556499307610327195673),(1841,765073542712670575809599315990),(1842,65289115526649130328965268),(1843,130857387474983),(1844,118753497489429),(1845,104465954168871),(1846,6004063715513162569001918573912072),(1847,8302025743848535761041),(1848,732891939054749636707565772808),(1849,130857454854279),(1850,1148539963052490816),(1851,2109620680803662948188856632287240),(1852,7969822190145161552008),(1853,36573843357952170841579545),(1854,103367511432038939214929939),(1855,15100870713),(1856,1013428127618293917),(1857,8892402629996791070865),(1858,31133049917339089525612569),(1859,933433389199257004003780124697),(1860,7932955736791659626649),(1861,732891938021731965830582009881),(1862,4665489063924219245439207366377620),(1863,124825391300854247923982358),(1864,9408663730892821413952),(1865,93997708987587075187818537),(1866,93091014622876103306788905),(1867,93089354384378223936118804),(1868,231979223474086450316355096172058013672210891461009412),(1869,17614096554156082120614521895129235460),(1870,1035933475532513344),(1871,8302025743298779676831),(1872,108202919607636518030991401),(1873,32702415023542671729326757736682542253991788879876),(1874,8302034753246813823136),(1875,2150098843603716459575852614696964),(1876,123615875086324775648419849),(1877,8892344059559316627615),(1878,262474118076930293647676858374),(1879,140203907670206),(1880,140202632290487),(1881,886400735498763035595321565225),(1882,1148524018791555126),(1883,869283249036984348),(1884,5645383810372063952950),(1885,119860593524860),(1886,4564081967666118052877509807964262),(1887,69823436013043914066395305),(1888,8892344074404938490016),(1889,119860593524788),(1890,77077322904561673680732317),(1891,130869429986006400537894943),(1892,299612924825390811113144623135),(1893,981897982156013608),(1894,1013431976714764369),(1895,7121289989798489243808),(1896,1148550411030225055),(1897,13134568225872583925796),(1898,13134550211474074664996),(1899,140202632265839),(1900,8892393616748611764393),(1901,7896035226495378243736),(1902,77076142272404161777909920),(1903,693273021577830175329086578713),(1904,2454463747326404766710301112606740),(1905,32644797613768524266119209),(1906,1010191111469124477347149619227),(1907,140202632405191),(1908,981897982155915292),(1909,8892402623947866505385),(1910,1013429776952557584),(1911,869299743725289634),(1912,1040435979876753577),(1913,40047658884367738124248332023035863209),(1914,55617081730898943580110980),(1915,68009493773203469805756551),(1916,8892344075504718569632),(1917,3833675032246821769897355944075284),(1918,8301904128514037399709),(1919,68010047175525681025196180),(1920,824246153117728888),(1921,68010047270111171421732997),(1922,716156463525953656),(1923,1013431426018943096),(1924,1013429776952729720),(1925,9408852910118408527992),(1926,8892344074404938121361),(1927,1013432525396369528),(1928,1148540514217484408),(1929,648584323548848153),(1930,76773025234158532221239422),(1931,1035937327917416615),(1932,4503205024969083694547007855313016),(1933,17281748995341499459411999600389816328),(1934,1148550411029774438),(1935,1148541615004549240),(1936,631422266376334270451305169053),(1937,812120101089506725772310814737),(1938,648558482005630985),(1939,574473699433001609407595872390),(1940,8302016732800856170616),(1941,7342632904284024488068),(1942,1900388765847086308813239364379504958963490259595811823638),(1943,648584319253864473),(1944,8892393620597171101872),(1945,8302007724501753913497),(1946,66499000473372251483439244),(1947,58337459990954185596313753),(1949,262474421489161483201370275844),(1950,17614360195764928077432756408097587204),(1951,71939609626716073085943942),(1952,1785067471473855432441669295087623),(1953,93392766444402401131790344),(1954,8301791526421677801502),(1955,8892375605649040023728),(1956,131949449257033),(1957,905307647540011128),(1958,981897982156275784),(1959,1785000614852978234564148115701768),(1960,9408668240540165521570),(1961,11363739317949035880468),(1962,8892407130847169839230),(1963,1085495618804056136),(1964,11400574282943886073892),(1965,3874101184638529718682525918035988),(1966,124824800887933254664364063),(1967,693273021577830168732083888135),(1968,1004404982089474194),(1969,72846082535910472508784797),(1970,1022588948940079709260549382217),(1971,693273021061321329719944314897),(1972,8621046651157975999391358970568708),(1973,18278994567678179608431527191204118550),(1974,1067474072463057044),(1975,93089354384380972715114501),(1976,13208945173718607781929),(1977,68010194857576206630625400),(1978,126454776930409),(1979,693273021577830163234324422664),(1980,9371648620259111542805),(1981,1785067463615099645098992668409875),(1982,990910678431998085),(1983,2150150844642001512495154605703212),(1984,402943173672859391873706653453362273501189),(1985,8117414157133615865989),(1986,68009715161141307633746065),(1987,50780714243507894331039753),(1988,15906152580),(1989,8744801627218759721126),(1990,860289795288826018),(1991,262463237855265752723526688774),(1992,114912388489348),(1993,11363464597822077575188),(1994,70125999545369695016329352),(1995,8892344075504718176401),(1996,707147064107106424),(1997,8892344075504718160017),(1998,732891938021772502625274855441),(1999,6003850764737136226720433066811417),(2000,105556941905945),(2001,232759326963745275909612183559),(2002,1338775222962880103470760982626308),(2003,8191345273908451582099),(2004,103367511432040588549742614),(2005,567642165411583761957972186745389946576902),(2006,1008890439170834528),(2007,120960776175637),(2008,93091014622876103441031209),(2009,2408730955851024605776088851593680351941435428),(2010,93091014604860055328366597),(2011,693273020434118525363209576453),(2012,1080948033208762480),(2013,8376890210369236453171560085528607),(2014,93997782959210404992327709),(2015,2454389457624683023001919437324308),(2016,2454463747024210200803287043874838),(2017,11363865452274042462261),(2018,586820152427797783963521949737),(2019,8892199942722308874393),(2020,15620214017937585642841472216059789332),(2021,8376892688969730191000593328693289),(2022,299617156619161780678117629977),(2023,2454421654342791547861161648398358),(2024,900799098364567561),(2025,3854113441940431132054854849716297),(2026,10367493556174091345942),(2027,215421213909605466986906886161),(2028,1008916275814670423),(2029,13171245515396144726036),(2030,8892393615649570152624),(2031,1148550411634614491),(2032,5679292592766212039651323606720537),(2033,314473343821849064288222109727),(2034,13134536697924534214661),(2035,93696436993075874351194137),(2036,693273021061321328070676889617),(2037,93091900341310668878880793),(2038,900803496478711895),(2039,15620214017937585642841472216462467092),(2040,1013430876397641881),(2041,62645041573335752944782996772183531545),(2042,13135149190224514719780),(2043,702645114888167556),(2044,1013431976714674377),(2045,628946386445504106124769886382),(2046,8892344072205310886047),(2047,1085494517682479280),(2048,8265123243003834048608),(2049,9408708775685859303577),(2050,419244659091684385648993636306530573893638),(2051,990902432094724249),(2052,1035937873579024436),(2053,8560262142083443753095),(2054,4204037596156643437671938474796013791515934745),(2055,84629271876933286239608852),(2056,2454463747326441646688199405412374),(2057,5152266885041318994391277199597694),(2058,812120101569158100485778120709),(2059,103366958029716727928135687),(2060,869298094726373530),(2061,419245490366227132103114929496340761387014),(2062,1148550411634352311),(2063,140202833797270),(2064,1148544913673740489),(2065,7969898764532966408325),(2066,123709958054086),(2067,1013431976378949791),(2068,8302034753247350628509),(2069,17281748995341499459412004548661944342),(2070,72844901930781155305734298),(2071,230500001162905758394946421785990555766383351811047428),(2072,8781695141205104771240),(2073,20106967018098210080453778412495118356),(2074,819738703185780789),(2075,69521425955105635424600263),(2076,864791192133902361),(2077,2386386648028831624828318774184108831623249928),(2078,1148541614736023735),(2079,1144031961217376342),(2080,123709488226505),(2081,20106967018098210707647580517844549649),(2082,20106967040381131414784425466028785681),(2083,8892393607403165769904),(2084,1144031961217425494),(2085,1761971230809436281658335043222995610273759252),(2086,1013428127551529120),(2087,693273020434064476669653205009),(2088,113945612209534162084208678),(2089,8486484173537817460935),(2090,6715326495144419672197),(2091,7932987261437885997188),(2092,84628054252200188107210757),(2093,68009752068149049088393352),(2094,869295895434485910),(2095,72846082535909921343643801),(2096,67103352950414751847989380),(2097,874017103607254634468232208422),(2098,4847753417934376430722469719490582),(2099,7895918115861831000198),(2100,1148540514956050484),(2101,10939785337),(2102,130857387475107),(2103,105564056051837),(2104,8302034750498034417817),(2105,1573027),(2106,7084207323526202368121),(2107,113643491687322366918459433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520914,get4 s2520914 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520914 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c42fb854d09e1 0x3052317c6510caa 0x186427886bf8bee 0x26a2317c62f0c46) (w 0x260412d862f0ee6 0x26142d485ad1312 0x41cc47f89a505d6 0x61e4d081870b4a)) (q (w 0x3ad44d4906b165d 0x540078019030e 0x61e4b6907311fe 0x41c2175c25b0c5d) (w 0xf2c60e462f8c3e 0x21561d58aca8ec7 0x11ba47fc17d0b45 0x2f7418c49dd9076))) (q (q (w 0x27a613e8b2d10fa 0xdac4078f691029 0x48c08d8e2a9597 0x391c2ec829107d6) (w 0x1eb418b8bb516f6 0x9dc4cb897b0ffa 0x160a4bdc36b010a 0x92c60d49978bf2)) (q (w 0x166c0be82ef15a3 0x14043284b158b3e 0x2f7630e90249687 0x185c60ec5f10ca1) (w 0x3c3358b2e9b33 0x13c2335c0150032 0x1dba6f8c5f70be2 0x129458a852d0846)))) (q (q (q (w 0x18848134b158c3e 0x17140b48b469be7 0x38763b9885e968f 0x217a6fdc36b1bf5) (w 0x265a715cb2f0f02 0xf2c62c49978b96 0x383a62cc16b04b6 0x185c7074e2f8c3a)) (q (w 0x1c4c38e85909d6b 0x3ce63bc8aa88e27 0x1e5a737c5671cdd 0x397c0944f698236) (w 0x4a61c0818106e2 0x409e6a680111c55 0x374e2ab8dd30036 0x1ec03987371b7d))) (q (q (w 0x41ae69e82c29b7f 0xb8c181830d1065 0x41c61258d749067 0x2ea25d6c2931759) (w 0x1047be4ba986d6 0x40c29480f89efb 0x301283dc25120f3 0x1214433507d86a2)) (q (w 0x6c283fc73b0526 0x57e0af81b51e2a 0x57c09a8035036d 0xc24627415f848a) (w 0x2a9a627c2e305ce 0x196440c88330d0e 0x9c42348a850512 0xa643d781949e2b))))) (q (q (q (q (w 0x103c71447af80e6 0x420e1fa8aaca103 0x4ec679883316b9 0xdfc40b87d11bc6) (w 0x48413883c92106 0x398a419c6b312ca 0x4841df8b05028a 0x29a43068fee9cc7)) (q (w 0x259409090831066 0x1c6452190108c1b 0x378c3e58b2d06f6 0x20ce1388121077e) (w 0x2064330846b0da1 0x1d0c38c87150f06 0x9c41798a851486 0x46444a8b5d14ae))) (q (q (w 0x2cb444087d1116e 0x420c1bf8815102e 0x20cc09d813d0286 0x27fc1e4860d14ae) (w 0x16dc58e86f91cc6 0x4841df82711482 0x4ec5ae411992ca 0xa9c37b460d9bc6)) (q (w 0x295c8208eeb0736 0x18342d885b914d2 0x26a4777845118f6 0xd8c1e481d9077e) (w 0x295c2dc8f6683b3 0x116412e88f71db2 0xd8c0ec830d0612 0x205c3e883c912ca)))) (q (q (q (w 0x29e455683f506fe 0xefc13881210232 0x3c5454841d9934e 0x15845138d2d0082) (w 0x63403589a70d66 0x16e43e88a6914ae 0x398c40b85a50b62 0x27fc1b58b05028a)) (q (w 0x259408c8a7903b2 0x10609083bf04e2 0x414a08cc7831559 0x194432a85f10bee) (w 0x18363c18a7883b3 0x1c560428d3d1769 0x20ce2fe85f50021 0x4244ac49f17f1))) (q (q (w 0x3df42fb8b1d8be2 0x16f444a828717f3 0x269a69ec11914f2 0x1ae4181830d0e16) (w 0x410414185230a5a 0xa1c5fc861d0b36 0x29e235ccd3d0b7a 0x1ae635c81198232)) (q (w 0x1c2e04285b919a9 0x167a35cc6b91555 0x16e46ed4d3d8c2e 0x250c02089e49e2b) (w 0x96c12582551242 0x17dc7604f67843e 0x3b046cc8cb09d83 0x29e47b39053983e)))))) (q (q (q (q (q (w 0x269c3c287831432 0x1ae65568aab0d72 0xe6a7b3cc0d1431 0x16f408c50839dde) (w 0x399235ccaab0d72 0x44c0f65013a026 0xfd41bf5085821e 0x177c0eb50878242)) (q (w 0x250c10f8040a113 0x3aac77e84570083 0xa0c4d483c906c6 0x27944d483091dde) (w 0x422e58c8dda8507 0x9c48438b2d116e 0xefc2d88aad0e5a 0x64c0a386a6a11b))) (q (q (w 0x22fc18187d308aa 0xfc0428e1f050a 0x9540fb8a57022e 0x42344a185f90692) (w 0x16c439689c70076 0xee4f283bf0702 0x3aac77e80411d9d 0x269c53c82830076)) (q (w 0x279455689a90f06 0xee35c8aab14d2 0x1e0c53c85c917f1 0x1061b18aad1e8e) (w 0xc343c18ed914f1 0x273c1b180410512 0x1a145568a43147e 0x335c0fd858c8083)))) (q (q (q (w 0x35947148da100a6 0x48c1f983eb05c2 0x2c145bd831d0236 0x1eb44308e5f071a) (w 0x376c45f88b51046 0xadc4f2836b0082 0x1cb41388a41153e 0x53421d85b1155a)) (q (w 0x27fc1d986b914d2 0x3a9a020caab0076 0x46c091828387d6 0xe345828b7b0bb2) (w 0xdac1d988230f5a 0xa1445f908a850b 0x9c45208a9f13ca 0x5342d88aad0e5a))) (q (q (w 0x147424842e1938e 0x14762e48a268923 0x27fc02082e114d1 0xee55586b90076) (w 0x20c43d483730f25 0x1aac745404188de 0x2aac01d8f6685c3 0x7bc5e981f68077)) (q (w 0x20c66068aaa86e7 0x404a3e2c03f0f89 0x273e1e789ff16d6 0xe041448303189d) (w 0x96c0af87c5139e 0x20c450c83cf0b96 0x2ab4306803b1242 0x464555415f9556))))) (q (q (q (q (w 0x189460c89a68233 0x6bc5ed83cb18da 0x172c143803517f2 0xfc143430384b6) (w 0x28640af81190606 0x1ae401d89211062 0x31644ff403b9556 0xfe45f87ad1ea6)) (q (w 0x17c42be8ca91961 0x295c048856104c6 0x3b0458c87430b5a 0xfd401f8781154e) (w 0x4b4099886f1286 0x39fc2e5811713ca 0xfe12d8aad0e5a 0xa4c08ccfbd0719))) (q (q (w 0x4ec5b5815f86d6 0xa4c0ac8118850f 0x2a441438b0d06d6 0x14c44b28b8b0d5a) (w 0x36c42f88cb11e66 0x16b452b856104c6 0x2a1458c87431d82 0x62431c8781154e)) (q (w 0x1cb473f89c70b96 0x46612d843b155a 0xa1e0c48b6b1619 0xc0e1b58e951509) (w 0x271c31c84ab050e 0x13d423842879cfe 0x2ab41fa830288e3 0x2dac7324303938e)))) (q (q (q (w 0x172c32b460d93fe 0x160c7c885f90d73 0x1eb418189430bf2 0x16b43558005117e) (w 0x183473f89c70956 0xc0e2e5825b007e 0xa1a306c349134d 0xfd408c88bf0f5a)) (q (w 0xc0c52b860d1286 0x279401f843b155a 0xf2c716403f9ece 0x96c82989a68233) (w 0xfc5348c0d1432 0x16d465c403f8b96 0xc0e24c8aa0850f 0x19644c182931695))) (q (q (w 0x11b4565460d8d1a 0x1ce41b58e950c1a 0x1f1609989968c1b 0x2b32418c5f91d49) (w 0x3cc24cbc407074a 0x16bc5bc49cf8da6 0x137c27485fe947f 0x341424980108bff)) (q (w 0x138c2fd80c8954f 0x2c6619b80ec8193 0x3b0a5a5cbf70ed5 0x9647864b6b8bee) (w 0x2f4e005813896f3 0x3b0a5fbc2511a91 0x185c5fcc5510ab6 0x2daa627c6510cae))))))) (q (q (q (q (q (q (w 0x313c2f88c4f183e 0x31662fc9028989f 0x313a654c3550511 0xd4c37b4c4f8b7a) (w 0x12846864cb18e0e 0x341660284549973 0x3cda686c7270ca9 0x2bda644c24d1912)) (q (w 0x1c4257bc13b028a 0xae43314cb19962 0xfec3758b949a93 0xd4c6024da1980a) (w 0x2e4e5c9823f182e 0x304e609907d1875 0x313a2bcc57908a9 0x3b0a627c9d51676))) (q (q (w 0x225418180d308e6 0x38b663c85bd1b0a 0x2792752c78313c5 0x11cc755d0690efa) (w 0x3afe24c8d291d7e 0x34a475f85591d55 0x31e451b8d851b06 0x34a42df8c789a53)) (q (w 0x27547168a369a53 0x40dc6b54a379a52 0x14d629a8b189a53 0x2c6603d80730f31) (w 0x160c27f84cf08f5 0x35fe2e38d7e9b07 0x38b62a680d31d85 0x3aae4ef878113c5)))) (q (q (q (w 0x2fe275fc78113bd 0x2752755ceab0be2 0x3aae4f18eab0f06 0x2782767c523156d) (w 0x158c1f14eab9d56 0x38e61b38e3887c7 0x32a616b8ca905a9 0x3aae32a8eab0ca1)) (q (w 0x3a0a77ec173073d 0x1dcc4f04e8386ce 0x4d46164f0d93c6 0x3cce3c289ca985b) (w 0x277a79bc61f1d55 0x1e143c18781189e 0xd9c0814c4f93c2 0x313c4f14f4784ae))) (q (q (w 0x2d160998b44989f 0x2e72809c7e115b9 0x4c5e94b9d8bea 0x3cd62fa8f3497a7) (w 0x3e9270bc23b1c2d 0x3fa64dc3871936 0x30140f840db81b6 0x32346028b9a9f4b)) (q (w 0x321c4f24b9b86a2 0x16f479b50299e1a 0x252a829cf0d13ca 0x414c4ea822d2052) (w 0x40a66278903043e 0x160c6f084ff0ad9 0x16e40408ba3022e 0x11f448189d105de))))) (q (q (q (q (w 0x414e47085390a46 0x155c71685611aa1 0x1934291825d20a6 0x40947558e0f0276) (w 0x313c2de8c6b0c3e 0x278451b8f0d13ca 0x108c0be4e2da052 0xccc07650298852)) (q (w 0x414e3c289e28667 0x3cca5b5c5f116d5 0x16dc4ea8b6b1c5a 0x16946558c4f1206) (w 0x27844f18f0d13ca 0x27442dc89e09e67 0x313e62789031e66 0x3da25b4c5b716d1))) (q (q (w 0x5a42124f338246 0x145e28b86ce82d3 0x1b3e1ef83051f19 0x375c2d084cd1b15) (w 0xe8403082169b17 0x1ccc8244061838e 0x243c09089369ed3 0x3fa44704f8d93a6)) (q (w 0x246a824c12113a2 0x358c23850698f02 0xbc17e865d09f6 0x13ae33384ea85fb) (w 0x144a237c02708dd 0x1e6227dc479017e 0x2cba6b1c13d0286 0x38ac43b507d8ee6)))) (q (q (q (w 0x422e335899c90ef 0x29947f685b91489 0x94c0f5508d98ee 0x1e3c51d8a12a11f) (w 0x1e0453b4a3b994e 0x2a8a849ca732123 0x1e0453350958f0e 0x4d4273509794c6)) (q (w 0x17dc76544e7825a 0x173481150998be2 0x1e263c48aa2a047 0x426e239855909b5) (w 0x1cec0258049175d 0x22d443088bf1046 0x12e12e8dc28093 0x2e625d7c1211c81))) (q (q (w 0x3d7c3cc4b99875e 0x37c46de4c919922 0x26042d989890c3e 0x1b9c8368ce5093e) (w 0x6445681871322 0x19ac4ce8015001e 0x31ac4c4449f8b4a 0x127c0c485b72052)) (q (w 0x127e2d280150032 0x5146e1cdfb12d9 0x339471ecf751c7a 0xecc397866b133a) (w 0x22fc4118dc299cb 0xecc39786930e86 0x88464d4dc3828a 0x21240ca8193202a)))))) (q (q (q (q (q (w 0x25ec04288230fa6 0x1d0c4b488bf117a 0x41b434f86af08fa 0x26444c68a7b0dce) (w 0x33944d289811b86 0x1cbc335899d0eb6 0x3a1a4bdc1450766 0x1a7c341874308fa)) (q (w 0x370c4c8898d0dce 0x1cbc335899d04de 0x1ab453d4c9b8766 0x38f4672c66b133a) (w 0x25ec4c28c9b10b2 0x3c00c875b0766 0x105a4bdc72f002a 0x146c64dc24d0bfa))) (q (q (w 0xf9c1fa859f003a 0x2dec4d281170276 0x1eb42e08b050716 0x22fc44e82771046) (w 0x1abc3a18ec912d2 0x33941b583ab0d0a 0x26444c6896d14f6 0x1d6c4bd88ad030e)) (q (w 0x3c00c81810802 0x251c335899d002a 0x2ac44b8872f0852 0xbac456451b8846) (w 0x16a42d888591312 0x169424f89850b5a 0x6400780150a36 0x28ac56e42eb9562)))) (q (q (q (w 0x4a224fc72b04ce 0x403c1c3905900a6 0x1f4c411814d1d0e 0xa741c64129917e) (w 0x17dc4bc451b8716 0x71c10d466b8be2 0x25ee7ec8baa928f 0x2cda05cc3010171)) (q (w 0x6248464301883e 0x9fe173827e931b 0x3e124cec3a71dc5 0x17dc7fc4a2b8492) (w 0x2cde39d8e7c94f7 0x18ba5d5c3af1d09 0x5e482e462f84b6 0xc0e2e183029b87))) (q (q (w 0x3f325a2c5cb1689 0x1cec6574e3d8e76 0xed61da8a98995f 0x32254cc72b20ed) (w 0x1a5c51f40c9801a 0xb861e382e0947f 0x385a08cc16b0231 0x16ac5cc4e178b6a)) (q (w 0xbde1b582f69733 0x39da1d7c3af1335 0x1ce47e0499b874e 0x1ed61d487b49c83) (w 0x3af25ecc3a917b1 0xeec18b4e7789e2 0x145e39b8516862f 0x2e6a306c3a70c19))))) (q (q (q (q (w 0x117c5194b9b84a2 0x5961dd81649467 0x3dea73ec72d1dc1 0x1ce471d4e858236) (w 0x54622f81509c77 0x82a6d1c7371b45 0x1ce41c2420b829a 0x3a1e34b907e870b)) (q (w 0x219a746cdd71d19 0x1a3408348678e6e 0x328639c8ca0820f 0x10275ec5b92089) (w 0x5243d7404188ba 0x1ebe0428dbe88bb 0xa05ac2230169 0x2cb47d54003874e))) (q (q (w 0x129e58a84a69b7f 0x412a22fc45f0d35 0x1cdc043469b877e 0xb2e35982ca810f) (w 0x3b258ac12f162d 0xca608180fb0652 0x3b8652a8693151d 0x3b8e54786891505)) (q (w 0x247a7bac56119b5 0xf241684f7ba0d2 0x96c6d84f8586c6 0x18e449186529f57) (w 0x3eac2ee82629f83 0x10cc3b64fcd84b6 0x248416d89189ff3 0x2a0c35089c4a01f)))) (q (q (q (w 0x2d565aa8b8aa053 0x2a92822cd8719b5 0x228a352ca550d4a 0x29b26c8c4671b22) (w 0x144a825ca6b1306 0x1982065c0cb0da6 0xea41bc505d85ea 0x1bd472c506986d6)) (q (w 0x2b2176c2e705da 0xaea72cc00d0026 0xfd456b42bb99a2 0x58c0b688ae95af) (w 0xf6c1ec838a99a3 0x154c2ae8f4c87b3 0x9c011881887b7 0x300c5bd82bf1596))) (q (q (w 0x9dc32c836b0526 0x206630f8e0e804f 0x1cec47e84910b1d 0x2d0c60d4491829a) (w 0x5ec1d048fd8c42 0xe346658d489597 0x124439287210212 0x4260428071029a)) (q (w 0x307201fc03f1241 0x34e440b44918c36 0x194428086549687 0xe7c33a82b29807) (w 0x166a33ac5991816 0x20447a4c1ba06e 0x2142d78cf8983b 0x1a8c7384cf9880e)))))))) (q (q (q (q (q (q (q (w 0x391c09182f69a73 0x222c3ca881d165a 0x2ea26a4c38d103e 0xb8c33a4ba98b5e) (w 0x374233ac5a116ba 0x17cc2f14e718bf2 0x8ec47a41c98392 0x41b611b9010a06f)) (q (w 0x221614987391109 0x115a16ec09f05b9 0x23d283bc363079e 0x108c5a54b999732) (w 0x18ae315876c9697 0x29da83fc1611d71 0x1ab4254508d99f6 0x41fe83f89fca13b))) (q (q (w 0x2c12023c0470091 0x1261d58b7b1f1e 0x3e3e0b6816310bd 0x309284fc6d90e19) (w 0x3aa40cb4c25854e 0x144436c4ea98322 0x15c29a50a18626 0x3aaa851c0ff0206)) (q (w 0xf4a458cec11162 0x429622a8beb0846 0x429e4f1878113c1 0x367c854c7211fc9) (w 0x33a623f8ce8a157 0x1a8c13c8e67057d 0x21845d8838a84f3 0x160a5d8c73b1576)))) (q (q (q (w 0xcd46384e6788f2 0x353e04f8d4e866b 0x42b626f86ed1715 0x1cfa857c6ab19cd) (w 0x2f244f050b18496 0x414e82989e0a167 0x9e2691c07d1a45 0x9e6691807d08fa)) (q (w 0x277c829901d1395 0x272a691d0b3214e 0x151c27250a7a0a6 0x289481289d289cb) (w 0x313c4e950b388fa 0x416479d4c4f8b62 0x8b455a8147146a 0x348c6c250b58c16))) (q (q (w 0x51c2c650b793c2 0x274c4a58a252173 0x16e4300861f0c4e 0x2d2a85dc9e113a2) (w 0x30525a5cec51826 0x3aac3118ec316d6 0x19047104c158b92 0x1e044ef88b116d6)) (q (w 0x278c3b989e50846 0x388682989cb13c2 0x19143b786ed16d5 0x1dcc4f284231c42) (w 0x272c4f1878113be 0x144a710c9e120a6 0x251476188411a66 0xc3c36d86ed0102))))) (q (q (q (q (w 0x1dbc4e890b30622 0x348c4ec89b31cea 0x40f45fc90b70846 0xd8c670825d11c2) (w 0x1dcc4f2878113be 0x51c4f085b113c6 0x240c7108e2d13a6 0x272c125894b04b6)) (q (w 0x1acc6dc4d33a0a6 0x1b6c1978a2508e6 0x19643b589d313b2 0x188c3238ec313ae) (w 0x16c40a38d330c02 0x348c4ec8e2d13a6 0x40f45fc90b70846 0x1e044ef877313ca))) (q (q (w 0x240c71089e113c6 0x272c125894b04b6 0x51c66b4a25a0a6 0x1fc71689d30b62) (w 0x238451289ab1cfe 0x92c12e89031296 0x2764395821f04b6 0x414c4e590b71a46)) (q (w 0x42ea470ce2113c2 0x240c45a8c1510c2 0x16942e58e7f0e86 0x238432b8653000e) (w 0x40f485b8bf91c42 0x1dcc3c089e513be 0x348c4ec872b13c6 0x238682989cb13c2)))) (q (q (q (w 0x23844a5cea513a9 0x252c4f048e193c2 0xd8c3578cda9297 0x252c2e588b09357) (w 0x187c6ef89d29163 0x252c47089c90c02 0xecc804900c9397 0x276447089c913c2)) (q (w 0x276662789e093ab 0x24ac82087d32091 0x9745b588bf1bde 0x1d0c57b821f04aa) (w 0x28dc2de8f371c5a 0xecc4a5872f0b0a 0x276447089c913c2 0x1bb44c7492b93ca))) (q (q (w 0x277e4a58b6b131f 0x9743428f2519ad 0x348438789d1043e 0x1bb43118dad0ca6) (w 0x429c397896d0aa2 0x27244f083b31296 0x27524e8c9d911c2 0x27644a589b31bc2)) (q (w 0xa7408489d6944b 0x15bc27987ed1e76 0x16342c78ec30f2e 0x18644e58b370e92) (w 0x41640238a250c02 0x27344ed8def19ae 0x5344ef89d11296 0x208c853892b13a6)))))) (q (q (q (q (q (w 0x22dc43e88bf0fa6 0xecc3a188b510c2 0x272439789e513b2 0x3b72023c9e111c2) (w 0x1c344d586d307a6 0x3f7c3738bf91d86 0x87c39f89d51b0e 0x1cbc4b68743008e)) (q (w 0x27641d981891296 0x5344f089df13a2 0x2724853892b13a6 0x2782023c9e511c2) (w 0x25cc6c2410998f2 0x4244d986191d86 0x25b44ef89d1008e 0x27244e9814d1296))) (q (q (w 0x429c4f2892b11c2 0x2f22023cf0d13c2 0x11c4818b3b1162 0x18e44f090a70876) (w 0x13fc2c140479296 0x2041148cd68213 0x189c1208830853b 0x27840238ebe9163)) (q (w 0x23862748d50808f 0x18a023c04713c5 0x13c455340638a5e 0x208c3fe82ba8a5f) (w 0x37e453142bb851a 0x341c3b9878114d2 0x425a481c5f714ce 0x195c3258d070ab6)))) (q (q (q (w 0x24ae3118c188c97 0x1dcc3c08a6914c6 0x192c2fb8a671a0e 0x29a43b98a668c97) (w 0x17c45a88ac11297 0x169411c8a590c96 0x2b0481f8a628473 0x192c7e685f116a2)) (q (w 0x29643c18a668c97 0x8e42d2864b12db 0x281c3c28a668473 0x29a211cc2390c97) (w 0x299c68387730c46 0x3b0439f86550be2 0x29644c685a50ac2 0x425c11c890f0b6e))) (q (q (w 0x10a465d89568473 0x1bb468349c98802 0x27363118ef89397 0x1c343698ab10ed5) (w 0x156c4c286e71b0e 0xe8c5af8e7e93a3 0x27562048e9893a7 0x37f47a9836b12ba)) (q (w 0x11544f7827b07ce 0x297c1b18007008e 0x1a2432c872b143e 0x275e718804692bb) (w 0x172c017890f12ba 0x1eb443e8b490cbe 0x22fc45b88b51046 0x2ac44e987431052))))) (q (q (q (q (w 0x1cac4c286c50da6 0xbe52d86890cb2 0x39fc52d89d71051 0x1e6419e88ea92bb) (w 0x48c25780c3205e 0xdfc289890f1f1a 0x11a42e5836f06da 0x11c4c58e951c62)) (q (w 0x1eb44ae87530d9a 0x39fc54c88bf0ffa 0x1a2450f8a5f136e 0x274452e802f14b6) (w 0x195c329862712ae 0x299c3c28a070ab6 0x24da4aec239212e 0x243c60287ad1fd6))) (q (q (w 0x1483b8455117e 0x1c344f786ef0ece 0x25741b18007008e 0x274452e8689005e) (w 0x194c32b862712ae 0x425c11c89850ab6 0x296c5338785140e 0x11543808f20805f)) (q (w 0x3fac4e489370ede 0x1c061d5836b130a 0x1c044aec5cb121d 0x1445f88230f5a) (w 0x194411c8363008e 0x281c81e8cf713de 0x29743448a670f0a 0x18643298a5b1fbe)))) (q (q (q (w 0x425c01789cd1a0e 0x324c18d8ae48e03 0x2d241608d5f12de 0x22dc45a87fd10fa) (w 0x2a641498083117e 0x291438089b71cfe 0x23ac2b086590d12 0x194c52e89ef19ee)) (q (w 0x18647ef903d1baa 0xbc4e68d070ba6 0x1be411c8a1f14be 0x1e14503875b212e) (w 0x341a017ca5b14ce 0x154428082c18be2 0x2b5c4ae86548ba7 0x17e468389370c46))) (q (q (w 0x22fc3d685f70be2 0x1a241b580050756 0x1c52e804713de 0x1c0653385d31356) (w 0x108c4878e6313dd 0x1bb432a876f0b96 0x341c49b89570c46 0x17dc2f885f91206)) (q (w 0xbc38085d31c62 0x299c3c28a0714b6 0xbe0238239212e 0xb6c3b7841d1a7d) (w 0x255a11cc6230dda 0x174e2008429193a 0x1c061e58bcd08ad 0x17c4481c6191b79))))))) (q (q (q (q (q (q (w 0x32746dd8a9892bb 0x274682880049393 0xbe4a5802f12d9 0x2cb44b6cfeb008d) (w 0x5141d981910f96 0x1584356904493af 0x1fc69d85d293b3 0x26ca2e9c42313de)) (q (w 0x1bb43b386d30582 0x174c4db8eeb1db2 0x275c4c689d914ba 0x974475878114c6) (w 0xecc4c28ab1088a 0x29a421189ef028a 0x24dc12589570ee6 0x2cf44878a5904aa))) (q (q (w 0x87c533843b0f06 0x10ec59e8f8d005e 0x299c3c18a5904aa 0x17c44e542c1805e) (w 0x174e4d98a7b0ede 0x188c2c184731a0d 0x24de2e986190c8a 0x24da4e5c5a5131a)) (q (w 0x1a4c14e49378b92 0x272c49b8a4513af 0x298c3b98a69022e 0xb0412e88eb0f02) (w 0x255c0a283b30e56 0x2cf44878a590496 0xbc21d8a670f06 0x29144c689d6926f)))) (q (q (q (w 0x275e0a283b30e56 0x87c6f7868914b5 0x24dc0a283b30e56 0x243c52c824b12ae) (w 0xbc21d8783167a 0x158477949db94ce 0x19bc649889893bf 0x1c8c17a8a5b0f62)) (q (w 0x2bb415f8409081e 0x2d243ca8c9d1a06 0x6343e487cf1576 0x277c4db807f0526) (w 0x18643118d0708e6 0x276c2d2873d0ba6 0xecc0a2893713ae 0x1dcc534821f14be))) (q (q (w 0x2cf4487878114c6 0x23ac12589570876 0x299c3c18a5904ba 0x1cac33382c1005e) (w 0x134c72e80a68cdf 0x11cc4ef8bd30952 0x174c32286231a0e 0x97412a85a51396)) (q (w 0xbc21d8b3d121e 0x27bc81e86670582 0x15843b98a690cde 0x1e04531878314b2) (w 0x3e3466a45d394ce 0x26dc73f807f0d2a 0x277a3d8c72b121e 0x341c7fc85090c8e))))) (q (q (q (q (w 0x1acc67082db0622 0x174c3d883631db2 0x10ec59e821f130a 0x23ac12a878114c6) (w 0x40f4333802f04ba 0x1dcc534866f13de 0x174e533878314b2 0x2040238f8d2075)) (q (w 0x174c522898d0d26 0x243c12a821f0e56 0x974475843b167a 0xbc533878314b2) (w 0xbc7578a5c805f 0x1e045348a630582 0xde2017ca670ee6 0xb061b583ed1056))) (q (q (w 0x341a017c02f0c95 0x37b22e9c6190c46 0x38bc00b464b8e5e 0x16c466b466f9d6a) (w 0x20ae2de8d988f63 0x251a44cc5f5179d 0x23ae646835b0836 0x399a487c62d193d)) (q (w 0x5b46a249378bee 0x255e0488d96928f 0x26163398d731a99 0x35224e5c62911c1) (w 0x151431f49d78526 0x27862238da093b7 0x278e56b8811175d 0xad24f2c2290319)))) (q (q (q (w 0x104c5ec4a07865a 0x1b147ac9086943f 0xea439c89d6944b 0x186c0e449d786d6) (w 0x186e4d38aa28393 0x272c53d8cab1a99 0x16dc5318a730c3e 0x2a9a51bc5a50b62)) (q (w 0x187c3ce89cb14f6 0x2c8252dd08b14e6 0x296a52fc62916b6 0x158c4784a69992a) (w 0x8cc3008ae58caa 0x26547df8669043e 0x4847f583f5101e 0x5341b583ab0e5e))) (q (q (w 0x19442ab867295db 0x24f412a85f90cae 0x325453985c915da 0x2a9451b8a6914c6) (w 0x2a8c5288a8b0c36 0x1cbc13b8284946f 0x29a664a8aa2850b 0x370410f823315c9)) (q (w 0x24f47f588170fa2 0x2b962e483ab18b2 0x9547df83f51279 0x160c32b8117043e) (w 0x19cc2ab84730bee 0x5342d885c915ca 0x29cc552902114c6 0x28dc5288aa314d2)))))) (q (q (q (q (q (w 0x3cf251bcaa3134e 0x1cbc42a838d063a 0x167a572c36b0756 0x17c46de4aed8c52) (w 0x17c448189a295ef 0x261259dc91b0b9e 0x268c4c2ca730d7e 0x29cc12d85cf1676)) (q (w 0x2a8c51b891b14d2 0x17dc58b49a394a2 0x2d442f88ac0946f 0x26164d38639130a) (w 0x11a24bc49709a1 0x29a453949a39346 0x28bc7dc8e6494d3 0x14cc10b4a2f8b9a))) (q (q (w 0x315c3a142178432 0x257c1258984962f 0x1f4c2e485b11dbe 0x201259dc047117e) (w 0x9544c2480586de 0x2cee2e48b3b127a 0x2cf6034805b09a5 0x1cb42d88b3b162d)) (q (w 0x269a58bc2b71546 0x136a59dc173203e 0x397401984990d6e 0x170c2ab85f7126e) (w 0x296c4d34b5188ee 0x18e45a88d4d01a6 0x2cec43b82b71546 0x170c55190411a1e)))) (q (q (q (w 0x5ec0b9887694b7 0x2c5c52d8a629677 0x30044cf4a5b93f2 0x108c4d3499f954a) (w 0x2c5c1e4839c962f 0x3014150839a96b7 0xf2412a85f903e2 0x2dae73d804696bf)) (q (w 0x3bc462a8b5f127a 0xf24845810f0226 0x2d6c4cf8a63162e 0xa941cd499f9382) (w 0x2c5c1e4899f10ee 0x5c443b499f9382 0x2d6c4cf895f02ea 0x17244c2499f9382))) (q (q (w 0x30044d349858496 0xf243588c24962f 0x24f462a8e7a96b7 0x298c02385c91ce2) (w 0x26144af8b5b162e 0x296c4e0899f013e 0x21da4c2c9f91546 0x3bdc5178d7d02c2)) (q (w 0x11a4cfc25b0796 0x246c4c28a2f877e 0x268c4fc8a69133e 0x1b6248dcaa314a2) (w 0x1acc6d58d4f05ba 0xe8c73f82dd86c6 0xf2416e49858ac2 0x187c7fc42dd8ac2))))) (q (q (q (q (w 0x3c0c0198936933f 0x187430b85990022 0x1b624d1cb5d0b86 0x1ab419a4a518a1a) (w 0x15842258dab0e1a 0x1ab424c8036866b 0x410437b870e94b7 0x2d4c5ee4a638ac2)) (q (w 0x187429b4a698dee 0x17c432644938926 0x1b4c24980110c2e 0x107c0748a690e1a) (w 0x9742228eef0846 0x2b440058c311636 0xb742b08a5b001e 0x29a438645378b86))) (q (q (w 0x107c21f831114d3 0x31c221fc5611dde 0xcd422b4b1786a6 0x29444d18dc8866b) (w 0x2c5c19a49a38622 0x3c58d89a3087e 0xb742b08a5b1802 0x10fc29b43358b86)) (q (w 0x296c0078c01066a 0x1c3219ac5610b86 0x195c37b80110a1a 0x11042218ad51a7a) (w 0x170c52d8395083e 0x124c58e43958ac2 0x143472a825d01d2 0x170c568800b14a2)))) (q (q (q (w 0x1b4c1f282f081d3 0x954224801103a2 0x372448486570c2e 0x3c00686ff01d2) (w 0x170c19a839515a2 0x296c5318a690ac2 0x42074c5610b86 0x308c60f86570bf6)) (q (w 0x29ec58e43e584aa 0x221c133443f8c8a 0x271c54284419af2 0x2a0a224c9bb1522) (w 0xa2c22044938882 0xe428983a10d8a 0x397449b847d0b32 0x2a3c4a08a830242))) (q (q (w 0x11d42e1891f138a 0xa2c1d044419376 0x112623e85990892 0x14de2e187731cba) (w 0x24da322c117126d 0x14dc36285130072 0x11d46e484410c8a 0x11062b085c314b6)) (q (w 0x271c54281211af1 0x4229bc9211286 0x10fc6e486170882 0x11c1e582dd130a) (w 0x170c1f28c7b08aa 0xcd41ca80e90ac2 0x185c2fb801081d3 0x3a422686550cae))))))))) (q (q (q (q (q (q (q (q (w 0x15842e19041066a 0x40f453d801081d3 0x3a682080e90c3e 0xcd6396872b14b9) (w 0x3c0a1cac35d139d 0x173c04e8a27213a 0xf9623a84df0016 0x397431b89730951)) (q (w 0x172453d85f72162 0x3c2b084df09c6 0x4221fc0e90016 0x1106211903d1bd2) (w 0x12a401986ad144d 0x442f88e5d0b06 0x11dc2e4800b0ac2 0x125624a8aa088eb))) (q (q (w 0x1916222844d1b4d 0x14dc37fc77312c5 0x1d0c34d88b7028e 0x11c4a58c470b62) (w 0x1b641868043022e 0x1a1426686c52142 0x2fd4322870f0e1a 0x3eac32a824b04ba)) (q (w 0x2c2b08d7b0a5a 0x261473884411ed2 0x11dc23a849505ba 0x1dcc58644958b92) (w 0x392c46c44cd923e 0x14de0a38f77032a 0x1f4c29b86ff12c9 0x1ac2d88743117e)))) (q (q (q (w 0xe0421d8bf5099a 0xbc0198f690c72 0x134c342809d20e2 0x11d424a80370132) (w 0x17247388477130a 0x195a04cc4410ac2 0x262220c6550bba 0x26648d80e9087e)) (q (w 0x1f4c074cedf008d 0x2a641f188bf12a6 0x22ac0c485b1014e 0x246412d8700887f) (w 0x277c2698ecb087e 0x3ba44ec846508ce 0x37a427880170036 0x10fe2b08423207a))) (q (q (w 0xd2421f8be91d75 0x3ddc66f44758b92 0x1dcc4a144958b62 0x22fc3e98495099b) (w 0x125639685b10e86 0x12544b180e91281 0x1ac3a188bf0fa6 0x158426884d30d0a)) (q (w 0x16c439683490b92 0x19546ba852b0af6 0x3a62e485610e7e 0x1f4c0c88f8719a9) (w 0x1cb42d88743117e 0x51c8278928892b 0x11c090892311b2 0x1d0c45f87d3092a))))) (q (q (q (q (w 0x16c439686850d66 0x1641cc452b843e 0x1ba44dd405b80b6 0x11c09084951716) (w 0x14ac10f84cd0ac2 0x18e41a4824b04ba 0x14de2bd89b2892b 0x3bac7ff85311b72)) (q (w 0x18e4295849506c6 0x17241a4843f0ac2 0x125612e824b08ea 0x3ffc0238ee31cf5) (w 0x1a6e1a4894106c6 0x250434d902916d5 0x10ec074849515b6 0x17241a4843f0c72))) (q (q (w 0x96c61c40e988ea 0x3bdc2738e64892b 0x247c4d2907f0796 0xe0401f84950ee6) (w 0x30e4807403f8b92 0xfc1b186b316b2 0xd2421f847501d2 0xa9c7c2403f8b92)) (q (w 0x1b64171830d0dee 0xd8c3598eeb1db2 0xabc6c68c4281d3 0x1256266894088eb) (w 0x311c2d885930242 0x289c2c081150276 0x127427680a7008e 0x1b64172867f08fa)))) (q (q (q (w 0x1804220821f0692 0x2e2c23a89b30bc2 0x17c473784e901d2 0x3a62b085c91f9a) (w 0x113480c8edb1a7d 0x10fc0748dab0896 0x17242208fcd0692 0x26cc2f090b10ac2)) (q (w 0xb8c36c40e98be2 0x2e2c07486f71962 0x17241a4843f0ac2 0x14ac62340e989d2) (w 0x11048588e6f01d2 0x10fc01f8fcd0be2 0xd242e485610c72 0xfe04c891b005e))) (q (q (w 0x1b641888ce11869 0x2d6402383bf123e 0xfc73f83631db2 0x119c268403f9236) (w 0x3a60bd817320ae 0x5cc5fe8d3d154d 0x2b5400b443f8b86 0x112e2e1817b1d6a)) (q (w 0x187c226c77310dd 0x10fc830885f08eb 0x3722225c44b0b86 0x13c46f884e78c2e) (w 0xfc22584eda082 0x160a01fc0991236 0xd242fb84730272 0x112e2e180190ec6)))))) (q (q (q (q (q (w 0x1c3436287730891 0x191422183a11b1a 0x11c5fe8a270cea 0x13840538117021e) (w 0x343c30f8e6f0b06 0x29ec2fb86bf08e6 0x199c22585c30ac2 0x170c68744499cfe)) (q (w 0x34fc3698ffa8a57 0x137c20c8eef083e 0x26ec24989c4883f 0x160c08b84490cce) (w 0x1c3426286c50a1a 0x39fc1928d8d17c2 0xe841458bfd08fa 0x107c1ce83cb008e))) (q (q (w 0x5cc2b085c318d6 0x112c333852b09c2 0x31ac20f839d0792 0x199c29584e102e6) (w 0xc9622585c30ac2 0x1acc1ca80e916b9 0x3a62e185610792 0x31ac224c7731521)) (q (w 0x124e2e186ad151e 0xe544cf8449151d 0x170c584844b0926 0x5ec0b984e08893) (w 0xc9622583250892 0x3fda224c5c9146d 0xd2435f844904b6 0xd9c82d444b8b92)))) (q (q (q (w 0xe5450e86f68927 0x1acc5ab83011dd6 0xc0626f83c906c6 0xe841598331174d) (w 0x2f4c00c830112e6 0x96c31b84230272 0x17dc35f84492162 0x112c2e4834914f6)) (q (w 0xfc26f84e3064a 0x295a01fc91b0132 0x29245b540998ee6 0x96c12a890d126a) (w 0x42940918efa8603 0x16344748f3b06ce 0x413c6d78ac7146a 0x22fc45a87d310c2))) (q (q (w 0x51c4da811f1532 0x18dc48683bf000e 0x16942e580470c02 0x292c1808ec10ca6) (w 0x29143968a4d1302 0x156c27184f309be 0x295a003c9550bee 0x1c52a8773203a)) (q (w 0x194c3138098800f 0x156c52a80070496 0x1e48d803f0bee 0x3d32180c4230131) (w 0xc0404c903d1bd2 0xfc48d800714aa 0x3b044158f4c800f 0x262180c5bd183e))))) (q (q (q (q (w 0xc9652a8f4d207a 0x391481284a70131 0x19bc192861d112a 0xc0412d85bd14aa) (w 0x193430f80988603 0x16f4180855b0bee 0xfc52a891b000e 0xfe253859a800f)) (q (w 0x26615580dd0671 0xd4c69f8c051889 0x13e45d040dd847e 0x3b5427c846e8557) (w 0x13e466543019052 0xcc60918e9a864b 0x38aa225c6190ed9 0x2d2a253cf83176e))) (q (q (w 0x2cb413544c584aa 0x8b4143426b84ee 0x2502295ca5512c6 0x12b42ca45818242) (w 0x191684481ec8b2b 0x1b6233acb651729 0x180c7d4469b8622 0x1bfe6e586648c07)) (q (w 0x399a1d7c5af075d 0x1632380c0111066 0x21da0adc15b090e 0x1bc46f3489582da) (w 0x1bc4291868291d3 0x225644a859e9233 0x1eb415d8caf2035 0xdac1c081811046)))) (q (q (q (w 0xfcc141494b84ee 0xddc141c3810302 0x22540b1859e933f 0x7d60fa81f6912b) (w 0x2dea4d1cc4d18d1 0x5346ae49df84e2 0x6c00b9026946f 0x296e23e8682948b)) (q (w 0xc6252ec1450a55 0xc6603d8bb31022 0x298e41087d10325 0xe3218cc1230631) (w 0x2cb455d8e470316 0xdac5da87f50fe6 0x391a0c5c0850752 0xea455f4a699e86))) (q (q (w 0x48c03c8a689543 0x1eb44cf838c957f 0x29a24cfc36b1046 0x46c1414a69810a) (w 0x5141168a690e2a 0x3ec2586c3a906d6 0xa1c3e58b0d165a 0xdac0a2822d157e)) (q (w 0x35e46ff4b0d8752 0x6444089068962f 0x8040e048118752 0xc51985710f4a) (w 0x323c3eb8ba904ea 0xe040c08803100e 0xa3472f88610b5e 0x53439d8abb071a))))))) (q (q (q (q (q (q (w 0x2b5a0e0c3a906d6 0x2042100c1211e86 0x62c38a428d8442 0x213c2ea87590506) (w 0x3d042c8879908fe 0x1984235871b0e42 0x220c466845f11a2 0x9dc08d899f10d2)) (q (w 0x6043638a69157e 0x1cec1d4836b0702 0x62e35485af029a 0xdac56b85d90381) (w 0x10045ec41c18752 0x166c7738c1a8507 0x3c9a2b8c61f08bf 0x3ff4765459188ee))) (q (q (w 0x25247a284911d82 0x100464145d58876 0x32ac30f8d508e37 0x1b7469a8d028f4b) (w 0x2db236ec739052e 0xd9c42247d78266 0x16fc58a484584a2 0x20cc72d48d18bfa)) (q (w 0x2cea4cfc5c11956 0x28ce66685bf1ba2 0x87255fcd3f1981 0x48c0c9421d8c66) (w 0x1e044e24b1580f6 0x2cee3119098963b 0x40ca5a5c6550cae 0x2c744e14b538e5e)))) (q (q (q (w 0x1cb40a3829c963b 0x194c242857296af 0x37e46719099137a 0x25247a286270852) (w 0x1d0c45e884916ae 0x27044e3843b181e 0x26dc39685a5163a 0x237c4e189b90b7a)) (q (w 0x36245788901174a 0x7b47bb89288ae7 0x10a418881d71292 0x25a46078ab1083a) (w 0x15c05680330ed6 0x40c07f806b1cb2 0x3f7c3738e832142 0x9742b38af11202))) (q (q (w 0x1f4c4da857306ce 0x27044858743117e 0x1cb460789c7163a 0x36244dc85bd136e) (w 0x42e20ebc5a51386 0x298432989490c02 0x26b42118de92132 0x75c4de84851fe6)) (q (w 0x22d42b3825d10c2 0x1cb448587430ae6 0x16f457889b71202 0x26e44e18c0f0b4a) (w 0x2c744e089c71b12 0x2cec32a41d7936a 0x26e42b3825d1cde 0x2c744e089c71b12))))) (q (q (q (q (w 0x3b2c30c865083db 0x3b045a585512132 0x1cbc0a2829c883b 0x3f7c4d6811f0ae7) (w 0x237c2ea8c0f207a 0x96c48085b903da 0x2c744e081d7083a 0x26d46c489b9138e)) (q (w 0x242c5ab49499386 0x237c2ea8c0f136e 0x96c48085b903da 0x2c744e081d7083a) (w 0x26d46c489b9138e 0x1b9c174490b9386 0x1cbc14e8685023e 0x346c09d89ad06ba))) (q (q (w 0x187c80f859b1802 0x24042dc89491216 0x7b446f841d04b6 0x25a460781d70baa) (w 0x271c6c489b91386 0x47e4da8b1d1382 0x271c12d85cf0839 0x26e458e89c1023e)) (q (w 0x17245a541d79b12 0x410484c41ed8ac2 0x11a20ec61f1b92 0x1a1420085d59d92) (w 0x8e62d882391bd2 0x112408b89bb1cf9 0x42644d986191d96 0x24a420e89b70472)))) (q (q (q (w 0x24040f68f4504aa 0x276400389ad03ae 0x2c744e0811f0956 0x303c4e38d891372) (w 0x47e4e1843b12d2 0x226479a83fb019d 0x3faa067c4e3047e 0xbba0ebcdfd15fa)) (q (w 0x3045dc80f900ba 0x1ab47ba406380c6 0x7b630e8c6e81f3 0x1e143b9811f135d) (w 0x1daa08fc9c3138a 0x34da11cc6ef1362 0x18a4694441d8c62 0x4d449b489989d2))) (q (q (w 0x10d431548df8b96 0x242e09d8ac69203 0x18ba494c3f5008d 0x43c63549499d9e) (w 0x26b62e2889892d3 0x201a109c2130665 0x1f1c0ae8409081e 0xdfa004c0090f3e)) (q (w 0x2045d7415d84e6 0x17d42fe8a448667 0x26be531838c8f8f 0x34324d8c1231edd) (w 0x2f624dac6230846 0x48438d49b78242 0x29941d4876d07ea 0x130c3ce89fb008e)))))) (q (q (q (q (q (w 0x25e42c1864d207a 0x172462c893f0cd6 0x2d2261c4491e3e 0x41a420788170f56) (w 0x11c1fa812117b2 0x41045328eb113f6 0x316449f8a39152e 0x23cc6d685e50a2a)) (q (w 0x130c2a6865504ba 0x3c7c2e48c0712c2 0x2aa448e8a3b0892 0x130e2a68dd2816b) (w 0x74a2a6c277162d 0x34c470471b8bbe 0x187c32a8db30986 0x308c794865691c3))) (q (q (w 0x26e682685c31e0e 0x26ee50a8fa11705 0xe2a4dec5ab2169 0x1f9c1b586631036) (w 0x1874335466384ee 0x27066e88f989037 0x17ce30c85f31f35 0x2aa24e2c5bf1955)) (q (w 0x187c4d94a638f16 0x2a0c3b98a8095e3 0x138258bcaf1150a 0x342258ecdd1025e) (w 0x97c1ab8b3b85c6 0x193c1768b510dae 0x1dcc50c861f15e2 0xcc01c84990a26)))) (q (q (q (w 0x41046f988df1cba 0x285c2398a150aae 0x343c2248975163a 0x1dcc50c4b4b8b86) (w 0x285c5a584e112d2 0x11246878a1512ea 0x9ac69549698b86 0x39fc1d0868d0516)) (q (w 0x246c074841f1386 0x2a3432c87310eea 0x12ac1fa87731502 0x3460080470aae) (w 0x126423e810f0032 0x3a622485c312fe 0x1dee554877b000d 0x1a074c4ab01d2))) (q (q (w 0x12ac0748aab1776 0x125449f40e99802 0x3a660088d101d2 0x12565978e71127d) (w 0x25043b98c011285 0x12540038e2b1ce2 0x12562e18d0f0956 0x2d2e2558781000d)) (q (w 0x2ab25abcc011555 0x2d2e5ab8b4b1802 0x170c72e8bfb0985 0x2d2c255877a96af) (w 0x1dec3b98b4a8ef7 0x1fd420f8d1496b3 0x1fc13b826b0022 0x270c34286170b32))))) (q (q (q (q (w 0xb74513864d11e6 0x246c2b08e6f130a 0x410425584990eea 0x2a044d08b4b0eb6) (w 0x11c1fa8e5b123a 0x160c019877b092a 0x343c5ac8b2f08ee 0x15845ab42dd8b86)) (q (w 0x2d6459782dd1cba 0x10fa16ec5c31a1e 0x3a616e801901d2 0x303416ecf391555) (w 0x391421f861f12d2 0x107e07485c30032 0x97c17183071a11 0x187c578864f0dae))) (q (q (w 0xe4289877f155a 0x217c58e8e5b0066 0x41046878df3134a 0x11cc2248557083e) (w 0x10fe07489690b86 0x13ec1ab8b3b0dad 0x97c17680330072 0x193c845887716a2)) (q (w 0x40845788a331afe 0x170c6878df30c3e 0x155c20f80e92082 0x1e1421f42ed8892) (w 0xbb416e80e912d2 0x2aaa16ec0e912d2 0x97c32842ed8ef2 0x4430b864d0ac6)))) (q (q (q (w 0x170c6f98e711cb6 0x3a616e80e92082 0x2cba16ec4ed08c9 0x2bc443783579c3a) (w 0x170c68780e910ee 0x1be452240e9883e 0x1e04545441f9cee 0x2a3454784e7087f)) (q (w 0x1dcc54740d381a6 0x2a4457887a4892b 0x107a24ac5c3092a 0x2a32069c90901a6) (w 0x16443b441f892a 0x12645ab810f09a6 0x112420f830319e6 0x170c069855708e6))) (q (q (w 0x126c6a985a081a7 0xc1c1e88de48607 0x3a7c36b824b05c6 0xe45a8817d0a26) (w 0x3a408788771cb6 0xc0c22480d30cce 0xf462e1855708e6 0x407c30d89a71945)) (q (w 0x222c80943d187a2 0x207c13d81bf037a 0x51411087a71c22 0x247c4a084131c16) (w 0x1a24395877312c6 0xa2c7c5441f86d6 0xd8c68182cb1962 0x2aec5a488810d66)))))))) (q (q (q (q (q (q (w 0x28644078815138e 0x5143c28feb13ae 0x2ab449089651286 0x1cac333836b083e) (w 0x1f8c4fe42cb8d12 0x60481a82cb083f 0x4b40c384668597 0x21ba24ac1891cb6)) (q (w 0x11246e8812f1c3a 0x170c2ab84730606 0x1382273c3d115e2 0x62472d812d030e) (w 0x168472e8ff689db 0xb2c3108a7a89f7 0x137c07484fb08fa 0x2bc408b804709e6))) (q (q (w 0xc0c27683d1162e 0x11242e1855708e6 0x2852165c4e701a6 0x382c3bc89612162) (w 0xdac56b880f1576 0x27ec4e0893f0752 0xb2c554891d1556 0xf44578804701d2)) (q (w 0x155c239830309da 0xb2e06984490b86 0xb2e165860114f5 0x3fdc10685e30021) (w 0x194416590411882 0x34f429785a0841b 0x170c820866f02fa 0xf4616580e90607)))) (q (q (q (w 0x43c56a8d3d0035 0x832273c2cb0b86 0x170c27383d10c42 0x28840cd8b74841b) (w 0x125443b84650b42 0xb2c33385c30cde 0x6240c3812d1cb6 0x158474040d381a6)) (q (w 0x4bc337830310ee 0x170c069820d1ba2 0x21da069c2cb01d2 0x19bc2c1847705ba) (w 0x34e2e182cb01a6 0x185c2cf81130bc5 0xb2c82080d30036 0x123c6a540d38b86))) (q (q (w 0x17c4820801a81d3 0x3b620cdc0d30bee 0x246c509420d86c6 0x119c3ce8be88597) (w 0x5c6f880111d76 0x17dc0cd90410cd6 0x3552069c0d30be2 0x1c8c6a5419b8482)) (q (w 0x22d44118b490712 0xbe482e42dd917e 0xc0e314876885f3 0xe261b583ab0719) (w 0xf4650a869f1415 0x123e2fb85f11959 0xb76149873905b9 0x2d242008ed71d41))))) (q (q (q (q (w 0x32d216ec8b505ba 0x125617388f3192e 0xb9c1fd864503ed 0x13b6598819089cf) (w 0xa4614881550719 0x187c31785011b79 0x14be1a9845089f7 0xbda2abcc6d1855)) (q (w 0xdac7238983005a 0xbde0178a64805b 0x1cbc18f832113a1 0x3f1c58d431f8756) (w 0xaac76a43218796 0x19643448661160a 0x186e21d8a3a8557 0x27c2322c7851411))) (q (q (w 0x33bc7b3464f9d62 0x1b5e6458a748cdf 0x125e00b854f092d 0x125e24b85592015) (w 0x1dee6768d1914ed 0x1dfe1c78a3713dd 0x1dba3cec64514ed 0x40dc48f47a59562)) (q (w 0x242611489588fc7 0x1daa48dc14d1021 0x48448d49698866 0x19524c2c23707ea) (w 0x3d7c3e049c39e3e 0x36bc4de49c79d52 0x17f46ab49bd8b56 0x1ece02987b29427)))) (q (q (q (w 0x2c123dcc7b90171 0x415250cc005164a 0x31945324a21801a 0xf3c08f4a2794a6) (w 0x1ac04181b51467 0x2b5630b8978946f 0x25544af8ebd11b5 0x236e1d9872f16a6)) (q (w 0x27724aac4851d65 0x102456649dd8f42 0xf3e1e78b3e95e3 0x2c1609180791e9d) (w 0x3ac2131c25904c5 0xb6408f4b178fd2 0x2c6e34f885685b3 0x7420c3c1871321))) (q (q (w 0x352a0e8c6310c52 0x34d41c84b259a6a 0x2ccc59085a08723 0x2cbc0b689a114a6) (w 0x58c0b68b2e9663 0x22e12b808a9667 0x18d4292c5250ad5 0x61a2b5c7690e1a)) (q (w 0x90c4ab463599ca 0x23e047811e9677 0x9fc081852901d9 0x25412b82e306b6) (w 0x17ec2ad8e50812b 0xd6e08c8d9284ff 0x27c4294c60d14d5 0x9dc5b78d388bf7)))))) (q (q (q (q (q (w 0x2d2e3908d4a967f 0x1d8e45187631b21 0x27f44fd878313e1 0x6d412d85a11e56) (w 0x1b243b1801502da 0x47c1b182ce8ec7 0x2864552827104ee 0x295454185b30f1a)) (q (w 0x15d25a8c0470f06 0x77445487a1037e 0x1d442bac74b029e 0x3b5433087a708da) (w 0xb3c3b582710802 0x2b7453983630db6 0x22043d58781023e 0x205440b85fb1692))) (q (q (w 0xfd432c8a79101e 0x3adc53587731c4a 0x29dc5368a4715d2 0x9943978a4916a2) (w 0x11c1b583810312 0x19822fdc25b043e 0x22043d583f70aea 0x205c40980b10802)) (q (w 0x2b8c816880f102a 0xb3c138830906fa 0x1ad427983631dea 0x2aac654890f03a2) (w 0x1a2c3068777023e 0xfd42f687390cb2 0x23cc53a8a811552 0x24fc5468b3112c2)))) (q (q (q (w 0x11f459085fb152e 0x383c70985a10c02 0x1b242c2818904ca 0x11c3b1836b02d2) (w 0x27dc4a38045002a 0x6d412d821f0116 0x22e0b681b3022e 0x47a0b4c4ad0c7d)) (q (w 0x12b466e41d185aa 0x20245bf42d58ce2 0x3adc0a785788aeb 0x3304488812712b2) (w 0x200c49c87c3191e 0x29bc1a083f50f52 0xdac72382771446 0xaec2ec8fb107ce))) (q (q (w 0x1ff43d6884904f2 0x387c45f88bd1046 0x1aac1d5836b0e5e 0x422093c27714ea) (w 0x9e6369870d0a02 0x251c7d6876b05d6 0x16e470089110fd6 0x361c1818a750b4a)) (q (w 0x1faa2bcc6e71312 0x26ac35785030cf2 0xc0c4c48d87145a 0x18b46f045fb8dce) (w 0x27c409380468f4f 0x5bc13041278846 0x3aba3e1c457073a 0x25cc5238579024e))))) (q (q (q (q (w 0x47c53587a70fd6 0x1b9c2fd830314ee 0x1752093c9891b0e 0x100453a85ad0d3e) (w 0x49c52c842912b2 0x24e22bcc42313e2 0x75c114820b171e 0xeac53b8a590e5a)) (q (w 0xf3e05283ce8bab 0x308414585d51222 0x20843d1858d08fa 0x3f3c08f804710aa) (w 0x25640ac84010e5a 0x428421189f114b2 0x1b9c384830d0d36 0x15944768a7505d6))) (q (q (w 0x1fa430086ad19b6 0x37842f081270852 0x25cc6c38fff0fd6 0x17564c48579148e) (w 0x16c448883cf2061 0x1ab4384830d0baa 0x361c3738579148e 0x109c53a82eb1312)) (q (w 0x29ac211812714b2 0x1d22093c6e70ed6 0xf2c74443cf82b2 0x196464980e88af3) (w 0x56468b882081d3 0x25222eac60b159a 0x1e1453b45fb8b8a 0xf6a409ca750f4f)))) (q (q (w 0x8ac48e43db8ac6 0x8d448e422b92c2 0x4ec2d04235927e 0x37f46dd8f148ac7) (w 0x33244ff8a571293 0x3e6c3c089f893ef 0x7cc0fb81111ec2 0x32642fc83fb0182)) (q (w 0x39ec14e892d11c6 0xb9c4f681f9028e 0x2f7c4fe89ef1182 0x241467b85c9206a) (w 0x4462d289fb0b96 0x96c48184910871 0xf9c5f10b96 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,13872496536165005320245),(3,8301904128510815764552),(4,144294014114227627264418196650797851262980),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,2576123542325499870564838168502313),(21,419244492735331102007930362238493387800582),(22,59490174111854413818046196602341072937),(23,14362288214),(24,128450877253388956818538501),(27,8560262142083443769477),(29,17047003262),(30,108313439338637),(31,347126234128327920552983898231282475352198),(32,2150123606636259076194563082207236),(35,52),(36,51177732271744540592822693277680771078),(37,8302007728900203356305),(40,886396201694690895436865437737),(42,130868802688602808906743815),(45,855785096552194183),(48,4178646852091206847815849136537744),(49,569512871704852527901645709457),(59,126034243265919892595023877),(67,32704913009175648984887211630271354934821810012176),(68,178283314408939000453610389508),(69,534855083855360523979652653188),(71,84121834545192),(74,477897147035715376582063341701),(76,71938096854073946101915783),(90,77077876451008417751007352),(92,1207024624592855044),(100,68009641239055924328562821),(101,72845898136035275568423069),(103,66195809783272061550067844),(105,15101255881),(109,62870636594538024132509831),(110,596753596976872535763031662740),(114,8523359642336978264207),(115,1148538315932745878),(116,59489565134428437494847398675124396038),(124,9408924972110761762992),(131,8783169755489636329807197258555433),(132,990910679304741012),(134,129660504112334830194294803),(136,4564079491483328353310138503176223),(140,65289927228437014676447367),(143,1376296),(147,9408924972110694588512),(148,62642323690829945701165248857747193881),(152,707149264137011320),(168,8052963399303364421297108674666500),(169,14647106643980540108804),(173,103366625961301252696891399),(174,93089501971846010809688084),(175,2393579379406433126695166317666326),(178,2048763556934763688188181169250326),(180,7139648369266160675184218175217696),(187,972895730502197383),(192,1491011),(194,8301904129064263000223),(195,15436374040),(197,20771479608898340068388040859938267161),(205,8892344075503711543453),(224,562197647966791730944219014152751562432537),(225,389329884951174371177438964367626783047694),(228,123709756268701),(232,8560118003803140194344),(234,9408852908468268695711),(235,2535600817611565187643751281172505),(236,69521536662592224799285408),(239,15099961385),(241,837758051981418645),(242,103914654621847),(245,1013431975908999325),(246,8892344074404938571983),(249,68010157896526919519019161),(250,4462669912998103529001676059066508),(256,2535519094830290084594336280002568),(261,1906764406486374106452736260382740),(262,8892393616748611903657),(263,37056632180424777868648959363538632844),(264,8302034751047790502041),(265,927846536733384838),(266,122607224676495),(267,7637807818416556556438),(270,77076658808251026444042385),(274,26296534901074886576562205),(277,711652312061845537),(280,711654512695975969),(282,702645112807104545),(284,1148550411970019503),(305,8892344074403931431057),(306,548888),(307,13208413748962578186278),(308,13909115278344526905380),(309,8458309563625863770960817893580841),(316,72846562254850724789067924),(319,72846082635001209854075033),(321,57729417890313586323169300),(322,589389831148933593887071727187271079895062),(323,693275741144415467583859531798),(324,11544076420),(326,1785000614550746757140843417747476),(327,2150190453584585897409895756611588),(328,767558489734897463723628421127),(330,108203325431501441642864647),(333,10846928735012546469894),(334,20106967018098210707647579968088752145),(335,10847144912193109417990),(341,484613268227680699450930671332025167978502),(344,819750800968704134),(345,1035923583082487942),(346,1035927981531652230),(349,8782575543664582236356120462827556),(350,869295345141801113),(352,1318510145729220819880745998983188),(357,131948912115776),(362,487343502470188068151151203598615534182438),(364,8560118009300698333224),(365,9408924972659309617328),(366,7647099837095935669056811355791401),(368,89464975092337560468619289),(372,72846562326915467196104877),(373,1148524020670759033),(374,139646366318657),(375,1035942826683719814),(376,102266259734690),(379,1753174),(380,13134550210374361554989),(381,13134550210374361653293),(382,504463087085592613),(383,8264965587876461969504),(384,484615926683674745768288019299519674220553),(385,140203706245335),(389,140202632290479),(395,732891939054826197901163962393),(396,2048741269480695421768562722938885),(397,108203214755541699464142895),(399,36574101688949639504896047),(400,72846267003354508474900633),(402,4021714505176413519878),(404,515045321926098099812703469702),(405,77077322904561673210945693),(407,2231322579063310946033274303594518),(408,2150158270771006118239077379776518),(409,693273021061321341265084882961),(410,126458199482487),(414,14610298719827592028177),(416,11363757331797856657444),(420,1085491218744877213),(427,80273342496895),(429,569517707998534894164766883993),(440,11437373172956122243091),(441,66498004403236016451911820),(450,8376907544552654404374835960995895),(451,11437260579666835849238),(452,93696215663654594907783190),(455,819741999438700567),(456,108505446021267780706549782),(458,8892375591354986143917),(471,84628017435285879810891796),(474,93091014645392451370721300),(480,250090486701993780275893706760),(481,113646406286405058247008297),(487,1022566885453503851782761398303),(488,105560163295296),(492,93696104726487173115076630),(493,1013429776952729672),(494,126035017979635242799349786),(497,9408852906268775669905),(498,72846082630497610763542661),(507,38365811920806453636391324482660539411576364630033),(510,12886450351),(513,14905446628856175190060),(514,869291495843684413),(520,562167573716861966080411251371149394911236),(523,66498889973067737440952468),(525,869299742987010207),(526,1148536114023514271),(527,139650191532086),(530,65289115531152180200521864),(534,1148524020133732502),(535,77077212197062438848536726),(536,1040432130981879958),(537,1148522920622260386),(540,1144019320927789214),(543,1080990362795712614),(544,1013430327178821792),(548,123708817088660),(549,140202833830078),(550,9371603588666186768505),(557,80273342496835),(558,19608202243916197124102777795615334407),(559,9408875427566454497480),(560,7121298996998213673105),(561,9408852908468806017232),(562,887298196832829572),(563,896305396087570564),(567,1459208065542299657),(568,1459221260285812740),(570,557140423225622190197937512569),(573,112163609419908),(582,257522661258232974810745610247),(583,1013431426019229760),(584,1013430327178428575),(585,72846082603469412171366536),(586,477897147109520365625875038224),(587,72846340902935088521052295),(591,60819442221795472521859221434713882694),(593,8781695141207252517064),(594,1035941177416278150),(595,544750442702763470776028938353),(596,1035945575865442438),(599,732891939128536606404528775175),(603,59489605733910268203474826212166672452),(609,1080987620258488521),(610,631421963886624947013768462493),(613,1013430876934627488),(614,1144000075648671772),(618,72846340826363998915141768),(622,15053020595190753755202),(624,923326993851793540),(626,812120101421584147896101838865),(627,477897147109524877472645136524),(629,487305287043602413890328299680920874065986),(630,1785000614852978297614542898905108),(631,693273020434019437374643249160),(632,119860593524899),(637,77077323008161509956657305),(638,126035128835749417312296977),(651,886468435123296014099766976591),(652,11510719343019384884565320064474029338107784118280),(653,51513548157273642612160143723340152838),(654,8892375602350102446216),(656,126941269766614630185615374),(658,8265145762651439693968),(660,4543514795882980173971638251331625),(661,5679569912795326975003275311652886),(663,8892199942722308997295),(666,131402243891334),(667,1085491220154228933),(676,812122821762932697843678453768),(677,122407871739043814562168848),(678,18777536198221186699750477172664598545),(682,72845418376549429549342860),(683,534854781291855223646099546245),(689,118761685827607),(693,42374031015689467089684520612398350480),(696,9408875429215721939144),(697,2454429080169084988783217644609553),(698,27039163089288626107046631369584296689944263729190),(700,7932969250889076621465),(704,702629715147694101),(710,12617996333166656798742),(712,574473699433001609403569324165),(713,1906764406486890619787100750528532),(714,6936876266711183307981994496401430),(715,37222603058978762911321896711393214600),(718,2695489),(745,9408852910117939150934),(746,1967609151861464174380842211336206),(747,68009198652320438912565405),(748,93091900048575593386975273),(749,103669226351082535891025928),(759,4706053878899433496267874852995204),(761,9408924968811823866001),(765,9408852905719422787737),(767,123160135065756),(769,103367511445551387431854102),(774,255046176163273525740431646761),(775,103367843513966311968006217),(781,1966145),(789,140202430939295),(791,9408852905719489896601),(794,110511858368536),(802,1008911878036856928),(805,10367615162160190521399),(807,9408848405967145795638),(817,247745171341001721199363033276366453022742),(818,107599010140684363212816420),(820,8376895164849698054275101964558358),(821,123709890871416),(823,17047224441),(825,9408920465212465315952),(826,1085498367650693285),(827,1076477972511776935),(828,1148545463832207567),(832,9408924972660920205478),(845,15906472125),(846,7584161833),(850,1080973870054187113),(851,869299739899117598),(860,1013430876397371545),(862,62645041573335752944782998421450973209),(863,1013428677173125280),(864,1033125766064871882756),(865,886468435123296014099766763527),(868,968375085223272584),(871,105016045478050),(872,13429788193594314162220),(874,16108069068),(875,139653010137208),(876,15906472108),(878,18777455066105985320142322010513727513),(881,13503521126143398363182),(882,13503584177088541343790),(890,1080995317645164718),(891,1144045712428351662),(895,93394131760212470410018852),(896,8043753306917111496837),(897,9408924973208125710498),(898,13872496534515737878569),(901,2454463747325888257881735004626964),(905,12618126937555850543126),(906,16783288479585856895087536728673820694),(907,1906764406486890619787100750528520),(909,995397782834741403),(915,140201759989950),(921,17046626391),(927,1085491220020011168),(932,1022566885453503851782761398294),(934,77077913344504814795743385),(945,534855083855360523979652628534),(957,17047486585),(959,963870386418819095),(963,15033368689),(964,131949784924225),(967,12885893233),(969,1751936540138848260),(970,3481897),(971,1769950938648330244),(972,1787965337157812228),(973,12618036865012607426579),(974,123158188204128),(975,1823994134176776196),(976,1842008532686258180),(977,3514711),(978,9408911456361929605282),(979,123153423269953),(980,1751958533056086060),(981,3514653),(982,3547445),(983,68623504908040331697814292930874253321),(984,2454463747326404766710850599960584),(985,262464748901864310168371920935),(986,693273021577825671729526317081),(988,1783485376896278532),(989,3481873),(990,3514641),(991,13208413752811003355174),(992,15089733919008555704326),(993,37222745077944715480262301968288153744),(994,123708212748441),(995,131956228079773),(998,3449113),(1000,3514649),(1001,3547417),(1003,972890232944042137),(1004,3416349),(1005,103366958029716727928602697),(1006,3547423),(1007,3547421),(1008,314470321470415540720478142508),(1009,684626316519809057),(1010,3514655),(1011,100059383767081),(1012,8265145769249180598430),(1013,1008926177124515936),(1015,3252519),(1019,83566709350441),(1020,2433305),(1022,3547433),(1023,2271899778577775274351287710793772),(1024,130568047225458517709733902),(1025,1783483730447679532),(1026,126035018231857714532098067),(1027,1819512527466643500),(1028,37480832969660160073408558),(1032,217895582830901704302031716372),(1033,15033172033),(1036,1148541614534877319),(1037,1013432526537678968),(1041,3547447),(1042,15436013655),(1043,1008928926910218396),(1044,36573991003988746660413476),(1045,123709756727456),(1046,9408924951217557463185),(1047,3187015),(1048,8302034746649273958557),(1049,121509860581509),(1050,3252549),(1051,8892344075504449691793),(1052,7261949422343466637973225424478281),(1054,2454463747326441660207795185958920),(1055,557131355285986018382833762328),(1057,2924873),(1058,72845455400660107969831048),(1059,3481929),(1060,3514697),(1061,72845344589573134576918664),(1062,299612623073582792313586130969),(1063,14610298737421724516418),(1064,99135754568056224505602065),(1065,80273342496875),(1066,93696215663658443332821014),(1067,80273342496868),(1068,900800198816596040),(1069,2271892347914856037619194541916176),(1070,864771401797632064),(1071,80273342496892),(1072,3383639),(1075,17282053251296826103403107055718154262),(1078,17114579007),(1079,1143994578694602878),(1082,3514721),(1083,131951194325124),(1086,3416421),(1087,3449189),(1088,3481957),(1090,272377942209133271887645114409),(1092,3449191),(1093,3481959),(1098,8855437073259546484868),(1100,9408875425917187055816),(1102,963850593599782998),(1105,819735405523927094),(1108,15237560108916392214578),(1109,1035908187637710950),(1110,684627416702812184),(1111,1008886589873487968),(1112,9408852901870729158813),(1113,657604719426961424),(1116,76773910556256533804711960),(1117,3088743),(1121,7221300422609028972431230869250068),(1123,3416445),(1124,7084373967159050666048),(1127,3383679),(1128,968386633316671635),(1133,326704306148972828503783697270711190233108),(1134,1032473428561865710277509947433),(1135,123708816695429),(1136,9408852906269715538080),(1138,128108541313065),(1139,85766269542453),(1140,1148544913673674942),(1141,4503172830366779974592985813885070),(1149,711652309847171095),(1150,8302007728900068868255),(1151,549710364511243523566135820422),(1152,140202430881951),(1153,77077323026178108227592345),(1156,8264852966541776592913),(1157,12618253041644019048499),(1159,1148540514956050552),(1164,1148544912599933094),(1165,217903743264660562530653118484),(1169,869283245211238428),(1170,1148550411701723343),(1171,419245489656327940694835022079388746301444),(1172,8389107741),(1173,9408924968811622949024),(1175,1013398437112578076),(1176,9408924963313057587320),(1177,419245489656327940694835022079390155702278),(1179,1013428677172691077),(1186,1022571721747150195846537592854),(1187,1040450275608043655),(1188,2454463747325888284911030759579673),(1189,589388667770196186271525506231580714410013),(1192,69521425955105635424600198),(1193,711649014467035166),(1194,7261394825205866787606221319233577),(1195,65289410679057909711839367),(1198,9408852907919050023065),(1203,255046175978743031858834210824),(1204,1148548759145513122),(1205,13208364209366677250121),(1206,11363757365882649813017),(1207,13208364209366676987945),(1209,77077913371520365246292130),(1211,126451958226985),(1212,119860593524856),(1213,123158724812887),(1214,7268841412844082880644),(1215,972895730300788883),(1217,13134545706772720951337),(1218,309514329519489523862856769561),(1219,900803498021822473),(1221,36573806527533662142373929),(1222,117661166673945),(1223,140203907621071),(1225,140203236532431),(1226,2454463747326441678224943078383636),(1227,11437373174605322559519),(1228,824242854582845560),(1229,257522055762161382530610438152),(1230,3984960646211910934569),(1231,9408807862023211917445),(1233,8560329700476370624647),(1235,17047617657),(1237,9408924972109620846761),(1238,77077507516136843392909465),(1239,19607897928538539447156311339269521416),(1240,93089354384380972715155461),(1241,1085491220154384585),(1242,77077323008157111104757920),(1243,26296424243129542303260697),(1244,8302003217600840179832),(1245,5679550094268574911968946466005012),(1246,465552803321283097726092622139776674553881),(1247,11437445230550093045801),(1248,66498889977554293899706488),(1249,77077323008157661598580856),(1250,140202162643145),(1251,67962460577096589955951836202591846425),(1252,2454426604288600589653046907363353),(1253,1148549861811642583),(1254,9408924968811891384480),(1255,8892375591354986004653),(1256,2454463747326441687233791936340006),(1257,8892344059559786315833),(1258,1900373798699716207797228286260268517270243774782756790276),(1259,31133566345106709893292054),(1260,77077913371531360362569890),(1261,871539107576435633693263134737),(1262,22972247214609227875139588),(1263,11363937476332707307573),(1264,596757225156356001691671478429),(1265,2535519094830290084594336279961608),(1266,693263348105098293408602136584),(1268,1032474637598514405937420337157),(1269,7969822186296669438085),(1275,42207045798740069226557418783818113049),(1281,10846928735012546469897),(1283,1035932929870848134),(1288,36573843357958767911313428),(1289,7564011834922329342097),(1292,36573843362456871457030164),(1293,36573216105610968192851976),(1294,9408668240540165488790),(1295,314463066328920223972717699092),(1296,819742003801809029),(1298,39380914931374764729585933161221824537),(1299,846815671781787608762110640150),(1300,9408924974860010840240),(1301,8301967182756440096913),(1303,8120639513),(1304,13872496543862660726849),(1305,106115288473640),(1306,103367511432038939214684179),(1307,534848433545727921412416610313),(1309,1966272),(1311,99135717629532080812924953),(1313,1144024264971591785),(1314,131956026753228),(1316,126457259958377),(1319,67963718123630520544414784668303507460),(1320,15906611372),(1325,130857387212871),(1326,46527036725619318579226839050715652121),(1327,5172559208745083154613084496306308),(1328,9408924968811890991249),(1329,8053858369),(1332,16783288479585856895128070774117810196),(1336,1148548761762848927),(1341,123709957972169),(1342,9408924972110761615519),(1348,49187399129987718734583325122975825926),(1354,869283249305419806),(1356,13872496535615249514537),(1358,72846340934460285912662212),(1360,2393542229418190921537392270819348),(1363,8043748802220925706402),(1367,1022569908321500267456127115302),(1368,1148524020670759074),(1369,29319661174406345270697992),(1370,12618009843414641926169),(1371,1148536666665377990),(1372,1080973869852729385),(1373,3383607),(1374,323987365606065701964321156655131144691720),(1375,631422264937465713053616300189),(1376,1148541614803345562),(1377,2393557092557860778727296989298707),(1378,19608019699756604890786126845876289553),(1379,12617996333166656643094),(1380,819742001922236439),(1381,968378385771577479),(1382,93694961032856553415680031),(1383,140202162249881),(1384,8302007728900270465183),(1385,9408708772936409096342),(1386,8302039254097527931000),(1387,93091900048575593386844185),(1388,11363568183911840456729),(1389,725147716170547230),(1390,108203214782563847118823494),(1391,119307280253000),(1392,725145517147291678),(1394,3456780220052196516919280683034774613589639172),(1395,833250051756654632),(1396,869283245211238424),(1397,4381456082570165067537778129305630),(1398,1148538315999994006),(1399,77076142159802075190575246),(1400,93694961019345754533568543),(1401,9408852908468805836959),(1402,119307280056392),(1403,8302034752697594814617),(1404,140202632290463),(1405,255046176938117856474140295190),(1406,2548021),(1407,262474118076966323544475885574),(1408,1148519072331456665),(1409,833250047998476328),(1410,1785000614852978257084345745612805),(1411,77075810226458299862294551),(1412,1040450275608436886),(1413,833231906056503320),(1414,170158797780176938802504859635158383583257),(1415,7969961814377993674887),(1416,1035951067718557792),(1417,1318510146938183532983522861252628),(1418,693273021061321341264816422917),(1419,631417128035867123594867171486),(1420,14647043593583743614985),(1421,5387052824449145184329),(1422,544758906843896893748045586566),(1423,262470492037476332793191841836),(1424,7933005284632488460420),(1425,9408708773486836048025),(1426,93997819861729392307134505),(1427,9408852893621573304462),(1428,7221300421399992346251369870688261),(1429,8560262140434176327816),(1430,3416373),(1431,80273342496888),(1433,968358042658701432),(1434,968374535333118072),(1435,12617996333166656675859),(1436,105561505857649),(1437,65289410719603500497707143),(1438,7969930299079092658311),(1439,2048704127350507946611672023728136),(1440,725165861937872960),(1441,93391585744695292663595016),(1442,1013396238090027144),(1443,1013428126947205273),(1444,3383655),(1445,108202698242193038772723753),(1446,9408852906269245431961),(1447,9371806280889343991966),(1449,2454429080168457794968467508764692),(1450,1085498367650955461),(1454,869295895434592406),(1456,703187724824897537175839735820),(1457,101166009729078),(1459,9408839372378203242655),(1460,20106967018100930384913356457939034137),(1462,972890232944042132),(1464,103366958002694580072947734),(1465,2150190453584401461496005454520324),(1467,2089338279360887753966861708214294),(1468,8892344074404938064017),(1469,11363464596172743024676),(1470,93696104730989123407880230),(1471,732891939054749636707565772838),(1472,72844901903756807286030493),(1474,131954818097257),(1475,1085498367650955437),(1476,314463369556566863255616004127),(1477,1085498367650955468),(1478,232759326963731764562383650841),(1479,8117414155484147056661),(1480,7707912408426216663415356075507772),(1481,8892199939422029078685),(1482,1085498367650693292),(1483,8892344073304957091960),(1484,693289947904548507870069858329),(1485,544751954487240799467821211788),(1486,122060488827037),(1487,140202430685341),(1489,17281748995341499459303909360840900616),(1491,140203706032311),(1493,3800421132487614603289),(1494,767558491468895913001538101270),(1496,1022565072027804383796517068822),(1498,732891031327367257607480066056),(1500,62870636653085369849487502),(1501,17046642801),(1502,66497856833787026402869381),(1503,84930433299070833855250452),(1504,17281748995341499459411999600389832712),(1505,732891031327367257607480066073),(1506,100615985537171),(1507,1148548761762881695),(1509,4868332964281059952614886513688712),(1512,7969822190145161576469),(1513,85772108734599),(1514,13208332683068834390054),(1515,124523196739434889154707524),(1516,26296424243129542303227924),(1517,8301904129062719357064),(1520,1085498367650930864),(1521,113260906135695),(1522,963859941059395735),(1523,103367843513964111937658905),(1525,77076142290422957662797969),(1526,89464347826474012186419205),(1527,68010047252095123510665352),(1528,2150128559605231334346751075393563),(1529,8523808881),(1530,963857191877664901),(1531,8892199941622528712849),(1535,8053989473),(1536,1148541614467588279),(1537,1013431976446238880),(1538,869298643609600157),(1539,140202833617055),(1540,68009198625294443101831325),(1541,109413756493959),(1544,7969822193993922060423),(1545,58337460022472785783922833),(1547,72844901921771755551326367),(1549,8486502191785355886792),(1550,648586520961425417),(1551,8892344072205848141984),(1553,8302021240249377882269),(1555,389300641935232441916208542080267184160785),(1556,389300641935207681905832873525591345864708),(1557,7969822190145161576581),(1558,990910675546087557),(1559,131949717823593),(1560,72844901921771756960628896),(1561,3300651863796167059305211869282711465090924548),(1563,2454429081983027260147209089753119),(1565,58337607600940520094040209),(1566,855787295844065437),(1567,1148524020201087142),(1568,123709958054038),(1571,139648178266136),(1572,1035937873579024425),(1573,8855401035659521876039),(1574,127558852092039),(1576,711634717660880919),(1577,139646366318705),(1580,1013431976446140573),(1581,1040432681274491015),(1582,8855256897381701705751),(1583,886400735498763035596462563366),(1584,105561640116344),(1585,17114316911),(1586,103366958029716727928528918),(1587,108203214782563847118823462),(1590,963870386419851397),(1593,9408924968811891458255),(1594,1080943083728019497),(1595,109957136179225),(1597,12685009052),(1598,109959485268073),(1599,65974254772261),(1600,140195182403647),(1602,26296534923593984560586772),(1603,140202162528415),(1604,77076142272404161106780313),(1605,139646366318689),(1608,540414923435370218672915406966763999666194),(1610,16107118689),(1613,534852061799106456078158864532),(1616,56830784621824533255351299632825557014),(1618,12885885041),(1619,16107700344),(1621,1148536666665377993),(1622,981897982156210240),(1624,628946386445513125418786996417),(1625,9408708775685859311775),(1627,17047617656),(1628,1040450275608289415),(1630,3137817),(1631,1085481871217647725),(1632,9408708775685859303581),(1633,277330607695589446404865884176),(1634,1040453574210543817),(1635,13429788193594314162225),(1636,139650191532151),(1637,2804229396311583113222),(1638,122060220735638),(1639,1148536115969843359),(1640,8265109703064537825376),(1641,16107110497),(1642,2454463747326441660198998019047432),(1643,2454463747326441660198998019063816),(1644,1004420922860339230),(1645,9408924972660920287408),(1649,1148550411634589886),(1651,812120101089506725772310945817),(1652,812120101421584155593287475208),(1653,108312969494662),(1655,12885942393),(1656,732891939054749633958316810245),(1657,127008023060630),(1658,17046634593),(1660,1906761926375387212947257202827289),(1661,12885893217),(1662,9408807857623084793886),(1663,968380031213469726),(1664,9371815281487770419216),(1665,767558489734897463723427094553),(1666,58337681351883070110957725),(1669,8191327264456334934136),(1671,972895730502393991),(1672,7969930301278451712136),(1673,14362787959),(1677,1148539963723579554),(1678,438261907473437279668800921608),(1679,126035128849273411609174061),(1680,9408924975956904779938),(1682,8892199942722308792465),(1683,1080987064260829280),(1686,72846304000439192561197192),(1687,1085487370991116408),(1688,8523808865),(1690,2941239),(1692,732891031327367257607949852680),(1695,1085473625552068770),(1696,8301904129062719258757),(1697,1148544913472086175),(1699,125731864331660682236395552),(1701,108202698242201285109932073),(1706,8892344075503711551645),(1708,140203907334319),(1709,53198639737299335484866695),(1711,107599010100150317097787465),(1712,109957673066521),(1713,14647012049144898576388),(1714,28317776302989068642133190450579977017154502541316),(1715,11363464596172743024660),(1716,981899631557910648),(1717,1148538315999994054),(1718,1148550411634417862),(1719,122608969900183),(1720,7969822190145161461893),(1722,8302007724501753921695),(1723,7969822190145161576595),(1725,1035950524204638342),(1728,65289927228437014676447380),(1729,8117540284860613075076),(1731,9408924972108614082722),(1733,8597218685024631701641),(1735,980480550969046753614878007362),(1736,534855082711522775972787028022),(1737,8486470657789723353222),(1738,8486475169636828758150),(1741,7969822190145161560199),(1742,17114316895),(1743,3813588059840100953665745196412329075820142596),(1745,2109625641027444592700574591664153),(1746,477902286077402023408285507729),(1748,124523196739434889154707464),(1749,8892393620598513279152),(1751,103367511418528140332621849),(1752,8892344075503443116185),(1754,693273021577870709375000322056),(1755,1085495065357164625),(1756,591805464962424588981524570308),(1758,8302034753247350628505),(1759,69288118900974379831655920396889563142),(1761,968380035106267295),(1762,1148550411030347951),(1763,104465954168995),(1766,15200662117169748443192),(1767,12655011434997830320184),(1768,990910678767476869),(1771,118761685901462),(1772,1080990367828877417),(1773,113643491687322916674248729),(1774,2454429081983027260142811110367254),(1775,1022566885453503855081363529753),(1776,140203907670238),(1777,693273020434118519865450110998),(1780,1148550411231813822),(1781,131957436235919),(1782,10367615169857845919800),(1783,2454463747326441660198998019063828),(1784,123709890871459),(1786,1148548761964232863),(1787,255044967753976253774043537433),(1788,1148550410023739551),(1789,93696104730988573517619222),(1790,93696104730988573517668377),(1792,1148544913069760719),(1793,140202632241307),(1794,119305065381912),(1795,869295894964731967),(1796,8302034753246813757597),(1797,11437553313092724842521),(1798,107599010140683813456879657),(1799,122060287959175),(1800,19608019637851744244579809760379093014),(1801,118761685573767),(1802,140200484135007),(1803,84628386370167902683971601),(1804,11363487116369903132692),(1805,93089686439286748240650260),(1807,113643491687314119574593577),(1809,1013431976714756256),(1811,8892344074403931463833),(1812,252559716987521837668862312452),(1813,80273342496881),(1817,900799098633592913),(1818,262470492037476332790507159556),(1819,8301904132363334844569),(1820,8892199942722308776081),(1821,2454443940286366640565195148410902),(1822,36573806464465124410597401),(1823,9408924972660920025260),(1824,299612622593791787319033012246),(1825,6288178384889771512600837054963736),(1826,999917878961954963),(1827,93091014604860055328464916),(1828,8560302656885554716729),(1829,711654505246302225),(1830,139653412757623),(1831,42207654119992843674162591006764245012),(1833,8744747577974843482260),(1835,119687567288493311217205314),(1837,120959769190533),(1839,11437373172956055117849),(1840,314463369556499307610327195673),(1841,299608087904474107049022824473),(1842,65289115526649130328965268),(1844,118753497489429),(1845,104465954168871),(1846,6004063715513162569001918573912072),(1847,8892344074404938391697),(1849,130857454854279),(1852,7969822190145161552008),(1853,36573843357952170841579545),(1857,8892402629996791210129),(1858,217903743117077593395873128467),(1859,2089306092919866334079714331009046),(1861,732891938021731965830582009881),(1862,569517707998534876020811677844),(1863,124825391300854247923982358),(1864,9408663730892821413952),(1865,93997708987587075187818537),(1866,93091014622876103306788905),(1867,93089354384378223936118804),(1870,1035933475532513344),(1873,32702415023542671729326757736682542253991788879876),(1875,2150098843603716459575852614696964),(1878,262474118076930293647676858374),(1879,140203907670206),(1880,140202632290487),(1884,5645383810372063952950),(1885,119860593524860),(1888,1085491219751608480),(1891,130869429986006400537894943),(1892,299612924825390811113144623135),(1894,1013431976714764369),(1896,1148550411030225055),(1897,13134568225872583925796),(1898,13134550211474074664996),(1903,693273021577830175329086578713),(1904,1035937873780482153),(1905,126452159684713),(1906,1010191111469124477347149619227),(1910,1013429776952557584),(1911,869299743725289634),(1918,968375087236694163),(1919,68010047175525681025196180),(1920,824246153117728888),(1922,716156463525953656),(1924,1013429776952729720),(1925,9408852910118408527992),(1927,1013432525396369528),(1928,1148540514217484408),(1929,648584323548848153),(1930,113643491687322915667615769),(1931,1035937327917416615),(1932,4503205024969083694547007855313016),(1933,17281748995341499459411999600389816328),(1934,1148550411029774438),(1935,1148541615004549240),(1936,631422266376334270451305169053),(1937,812120101089506725772310814737),(1939,574473699433001609407595872390),(1941,7342632904284024488068),(1942,1900388765847086308813239364379504958963490259595811823638),(1943,648584319253864473),(1944,8892393620597171101872),(1945,14499438108649850052614),(1948,8523808833),(1949,262474421489161483201370275844),(1951,71939609626716073085943942),(1953,93392766444402401131790344),(1955,72845455346594921403482248),(1956,131949449257033),(1957,905307647540011128),(1959,1785000614852978234564148115701768),(1960,9408668240540165521570),(1962,8892407130847169839230),(1963,1085495618804056136),(1965,3874101184638529718682525918035988),(1966,124824800887933254664364063),(1968,1004404982089474194),(1969,72846082535910472508784797),(1970,1022588948940079709260549382217),(1972,139652339015799),(1973,18278994567678179608431527191204118550),(1974,1067474072463057044),(1976,13208945173718607781929),(1977,68010194857576206630625400),(1980,9371648620259111542805),(1981,131951596871704),(1982,120960775921797),(1983,2150150844642001512495154605703212),(1984,402943173672859391873706653453362273501189),(1985,8117414157133615865989),(1988,15906152580),(1991,968358042658701436),(1992,114912388489348),(1993,11363464597822077575188),(1994,70125999545369695016329352),(1995,8892344075504718176401),(1997,8892344075504718160017),(1998,732891938021772502625274855441),(1999,6003850764737136226720433066811417),(2001,232759326963745275909612183559),(2002,544751954376560335575319789716),(2003,8191345273908451582099),(2006,1008890439170834528),(2007,120960776175637),(2008,93091014622876103441031209),(2009,2408730955851024605776088851593680351941435428),(2010,93091014604860055328366597),(2011,693273020434118525363209576453),(2013,8376890210369236453171560085528607),(2014,93997782959210404992327709),(2015,2454389457624683023001919437324308),(2016,68010268698597898301194268),(2017,11363865452274042462261),(2018,586820152427797783963521949737),(2020,15620214017937585642841472216059789332),(2021,8376892688969730191000593328693289),(2022,8892344073854175944857),(2023,2454421654342791547861161648398358),(2024,900799098364567561),(2025,3854113441940431132054854849716297),(2026,10367493556174091345942),(2027,215421213909605466986906886161),(2028,1008916275814670423),(2029,13171245515396144726036),(2030,8892393615649570152624),(2031,1148550411634614491),(2032,5679292592766212039651323606720537),(2033,314473343821849064288222109727),(2034,13134536697924534214661),(2035,93696436993075874351194137),(2036,693273021061321328070676889617),(2037,93091900341310668878880793),(2038,900803496478711895),(2039,15620214017937585642841472216462467092),(2040,1013430876397641881),(2041,62645041573335752944782996772183531545),(2042,13135149190224514719780),(2043,702645114888167556),(2044,1148539963052490914),(2047,1085494517682479280),(2048,8265123243003834048608),(2049,9408708775685859303577),(2050,419244659091684385648993636306530573893638),(2051,990902432094724249),(2053,8560262142083443753095),(2056,2454463747326441646688199405412374),(2058,812120101569158100485778120709),(2059,103366958029716727928135687),(2062,1148550411634352311),(2063,140202833797270),(2065,905324690440110213),(2066,123709958054086),(2069,17281748995341499459412004548661944342),(2074,819738703185780789),(2076,864791192133902361),(2078,1148541614736023735),(2081,20106967018098210707647580517844549649),(2083,8892393607403165769904),(2085,107602884456835000595554345),(2087,693273020434064476669653205009),(2092,84628054252200188107210757),(2095,72846082535909921343643801),(2096,67103352950414751847989380),(2097,874017103607254634468232208422),(2098,4847753417934376430722469719490582),(2099,7895918115861831000198),(2100,11363464595622852763668),(2101,17281748935912820717339926705188552712),(2102,2454463747326773845719058007400470),(2103,105564056051837),(2105,1573027),(2106,7084207323526202368121),(2108,7637744768020833730696),(2109,62569032400989367489888392),(2110,657599221734563965),(2112,16948995741288587545664319651470950404),(2113,7121271975400181121186),(2114,6936696433976968110220),(2115,93091900048575592447320089),(2117,1966243),(2118,123158188228729),(2119,1013431975908974737),(2120,123153423409248),(2121,131956428709984),(2122,16107962488),(2125,8892375597402568597640),(2127,8892402614602218995884),(2128,1941645),(2129,72240992360230262313984140),(2132,13134536689678197006341),(2133,2182529575755485577027502940111568248130742826763838365721),(2134,1148550411701584079),(2135,812125239024240087946303447065),(2136,8892344074403931758751),(2140,103366625961301252495368217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520914 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x286409f81490649 0x9dc4ce8e411316 0x4fe35080470b6e 0x1c1445f8285008d) (w 0x116c42985b110ae 0x268444e814d023e 0x11d4326414988ca 0x11ec59785f70b7a)) (q (w 0x11944d280d31f22 0xc968398464850b 0x2cbc4a283b31b99 0x1c3434584850db6) (w 0x5344d583631156 0x1cec43b85af0292 0x75223ac285113a 0x3a445f281d58496))) (q (q (w 0x3fc4456847512e2 0xd5c4d483250876 0x142442c885710be 0xb94283847309fe) (w 0xc96142846504de 0x11d619284ab08f5 0x11d44c086d90419 0x22b474888a30292)) (q (w 0x21dc0ea8ff102fe 0xa14232826f05ca 0x52642f843b064a 0x1bb432a8445213d) (w 0x15dc6f886231bd2 0xc9423282e50292 0x158423d414990ee 0x52643b83250292)))) (q (q (q (w 0x217c0a4907d10dd 0x13c20a4c46520de 0x15ec4d98c730c32 0x1724192846510ee) (w 0x21bc0a489a4841b 0x1194192847b041a 0x8363c188ae8293 0x11944d28b2f0292)) (q (w 0xa16359811e8293 0x130a109c05f0425 0x6442f42e58ac2 0x11163be8d30864b) (w 0x2ffa232c61f0ba5 0x1cbc42a44758f1a 0x141e2e7874c8987 0x124a2bbc1370e01))) (q (q (w 0x172435f44938ace 0x174e1d38fb08af7 0x3312359c55f1089 0x170c47046bf8c5a) (w 0x13ee2e284fa8b87 0x14ba1c4c72f0711 0x109c6ac452f884e 0x1d362d78fa28e03)) (q (w 0x304a18bc6a3062d 0x169c674484584a2 0x21562dc90ae8b4f 0x2f0a442c3a71109) (w 0xee470d48c18776 0x238e1dd89b091c3 0x2524b8c3bb1f6d 0x16dc83640958016))))) (q (q (q (q (w 0xeb61d68cf89353 0x1ffa4d5c6971f95 0x1cbc4e846bb8d76 0x8f611e84a68fff) (w 0x75a253c23f11d5 0xe9c08341d78e5e 0x117639c845c820f 0x18238ac3bb0e29)) (q (w 0x1a2424f40618856 0x9e34680268857 0xb0224fc72d0f61 0xecc5a942c1874a) (w 0x23ae1dd8a688f63 0xb22b9c5b90ae5 0xeec4e3402d874e 0x1c2e1e3870a9363))) (q (q (w 0x2da2001c2750005 0x16c409449c78e5e 0xa762dc829c8253 0x252a4e8c5b51619) (w 0x1cdc4de473b8e76 0x2613280089297 0x26f61c08b631439 0x47a1aac355023d)) (q (w 0xa0408f435986b2 0xd2e1a5811e8503 0x47a1b0c361023d 0x1abc08f436386c6) (w 0x1ac6358811e8d5f 0x47a1e4c3c9023d 0xd3c08f436586ca 0xd361a6811e869f)))) (q (q (q (w 0x47a163c2c7023d 0x28c08f40a18142 0x296052811e8147 0x47a04dc09b023d) (w 0x23408f4097812e 0x24e049811e811b 0x47a1e6c3cd023d 0xa8408f42cd859a)) (q (w 0xa8e151811e8543 0x47a154c2a9023d 0x27c08f42a7854e 0xb26164811e813f) (w 0x47a162c2c5023d 0xb4408f42a5854a 0xb3e167811e85a3 0x47a16bc2d7023d))) (q (q (w 0xadc158411f85a6 0xace15b82b28563 0x1ada169c2b706d1 0xadc0554369856e) (w 0x29e15b80a68157 0xf52056c2b70159 0xadc1e943d5856e 0xf4e1c08662856f)) (q (w 0x217a331c78510bd 0xd8c16b46b78f06 0xa1405184d4945b 0x29414284d689ab) (w 0x68c0d282d894d3 0x28cc35782d095c7 0x9b41379073030e 0x1e14597426d8312)))))) (q (q (q (q (q (w 0x22fc3d68b7a84df 0xddc3a78804961b 0x22745ea8b73051e 0xd0445186cd1b26) (w 0x9dc7f2802d1052 0x217c429845b077a 0x21f4395866710b2 0x108c190474f8cb2)) (q (w 0x2cc65198c88900b 0x1adc4574b5186c6 0x115c1ef83fe96a7 0x2d5e3e2825b08b2) (w 0x9b6839836304d9 0x41d2534c5cd14d1 0x2d6642f887706c6 0x3b2445184230899))) (q (q (w 0x11325adc40110be 0x16b45ad89530852 0x11948124b5b90be 0x36445a383810872) (w 0x2d5c22b8b5b113a 0x198c42e8a3304b6 0x1adc45785cb16b2 0x138453488590d3e)) (q (w 0x21dc42b826d08ce 0x96c10644678292 0x13c483044e190be 0x13ec60f882b08ca) (w 0x83443b889d0b82 0x138442f844d10be 0x1386350885688cb 0x119642f846520e9)))) (q (q (q (w 0x21ba278d07510bd 0x228c3b988ab203a 0x1ff43d6873b0e9e 0x16b43a188bf116e) (w 0x13841de88530956 0x215c232872d08ce 0x1f1400e887709e2 0xe223a7c85f0292)) (q (w 0x254c45581590526 0x21bc31a8b4d13b2 0x3f3417288a30ee6 0x172c3a78859000e) (w 0x62443b885f1c56 0x2aec23384f108ca 0x83642f820d1692 0x228c00e83f516f5))) (q (q (w 0x16b445780070f8a 0x203c45a87430f06 0x13c442b8277041a 0xef427084650e5a) (w 0x217c0a48e2b08ce 0xe62106cb2f008e 0x2cba232c2a70792 0x198c59744678d6e)) (q (w 0x13c630f8de089c3 0x119c457835710de 0x187c01f435790ee 0xd5c22685bd01a6) (w 0x119c45784e110ba 0xfe597885f041a 0xd5e4a98c070899 0x215c34f8cd50452))))) (q (q (q (q (w 0x20459783bf0e5a 0x216445981170b5e 0x17e41a48e6f0b06 0x217c10688ad0292) (w 0x113643b803f113a 0x119e0a382211f91 0x1dcc437862712a6 0x180401f889d0b62)) (q (w 0xfd410688ad0242 0x7459783bf10be 0x113610688ad089a 0x1a4c32a83db1165) (w 0x246c4ca821f0466 0x3ac445588a306d6 0x16c43b9886f1bc2 0xfd42f88b2f0e5a))) (q (q (w 0x4e400e85830242 0x21dc42f844d18b2 0x227410688ad0292 0x9bc42e4139807e) (w 0x115a09cc85f0272 0x9be1b181498792 0xdfc45182770842 0x834456887720d2)) (q (w 0x108472f88a287b7 0x227410688ad0802 0x3e7c1b1444d807e 0xf6c1f384550676) (w 0x22b41df88770d3e 0x11343d687fd041a 0x217412588571046 0x172442c8b2f0cc6)))) (q (q (q (w 0x338c45543db8272 0x21bc34986270852 0xf6c45f87731bb6 0x834456887710be) (w 0x217401f889d0e5a 0x172442c8b2f0cc6 0x376a1edc1390b4a 0x83445688591636)) (q (w 0x113601f889d0e5a 0x40c29a80c1213d 0x1acc1b185670926 0x8a403580851166) (w 0x6440c9801d043e 0x113445f87d31dbe 0x21741ed8953028e 0xfc44e88770cc6))) (q (q (w 0xefc2e488590b4a 0x8344568139165e 0x11fc6af8d9e87b7 0x18042c790b90e42) (w 0x36bc14e88b31f36 0x21dc429845b028e 0x83445683bf10be 0x1a7c01f889d0e5a)) (q (w 0xcec69c8362807f 0x215c01f835688b7 0x74091885910be 0x83445683db0242) (w 0x22d443088b710fa 0x16942e48b2f089a 0x2cbc42f90750272 0x3fac75888a2807f))))))) (q (q (q (q (q (q (w 0x21bc22688bf0f5a 0x743c2877310ba 0x2cbc01f85f90c82 0x22b409c85a50b92) (w 0x2cbc5a9885f041a 0x227a01fc047003b 0x13ac215856f149e 0x1e6c2428b490b62)) (q (w 0x172454e413990c2 0x1c321abc9250952 0x32041c343dba142 0x534149896f109a) (w 0x92c21089d2870f 0xd9c1ed85548857 0x3fa475d88f50dd2 0x194c4a085f70be2))) (q (q (w 0x25021edc21f03d6 0x3aec47a8fe90392 0xf6c2a8855b0ace 0x2a3c4b18a1714ee) (w 0x1efa0e4c3b30b72 0x1cac54187431176 0x11362e48bee87b7 0xd8c270c28505b1)) (q (w 0x9c4541804704ee 0x27f414583ce8aab 0xd8c14283c9023e 0x16bc13b80468b5f) (w 0x33ec18082710aaa 0x405c51a87a11076 0x335c6f7806b0046 0x51c51e822d0c16)))) (q (q (q (w 0x218445b887d1506 0x16c45178743116a 0x1cdc52a86671dc6 0x185432581c88603) (w 0x2aa451785b10c02 0x37b20e4ca67029a 0x2c5471445558e5a 0xdea2d7c053090a)) (q (w 0x960918193004a 0x11d439381eb14ed 0x3aec3198df9154a 0x2a6c7148f3b09e6) (w 0x8fc51e802514ce 0x9dc5414633973e 0x2ab44b186330c6b 0x2a6c403840b0812))) (q (q (w 0x22fc3d680250f3e 0x16c4517872d1bb6 0x102e2008a3d14ce 0x285a319c27b1505) (w 0x2a6c6ee84030816 0x943198a3d0f3e 0x15bc45f87ad158e 0x21842c68a350b1e)) (q (w 0x15543968ddb116a 0x100e53385b1145e 0x1fb420186350535 0x9451a8a3d0f2e) (w 0x1eb445a8861158e 0x15543968ddb117e 0x250453385b1145e 0x13e4330429b8242))))) (q (q (q (q (w 0x2a6c79d8a831daa 0xbec541440394ce 0x100c14f83d91006 0x21f44118a9b06ee) (w 0x15bc390858d116e 0x1e5c3f687990b1e 0x2b1c0128a35147a 0x22fc3d688b510c2)) (q (w 0x28bc2aa872d1bb6 0x280a14fca670b62 0x64c4ca83d90572 0xa7c319829b100e) (w 0x1fb43cf88231536 0x9451a8a3d0f2e 0x1eb445a8861158e 0x15543968ddb117e))) (q (q (w 0xa6e53385b1145e 0x29da14fc3c91459 0x11dc14f8cfb0a3a 0xc3451442b9806a) (w 0x19bc003877a87b3 0xa241ac84ab07b2 0x3b8c6178c7d0572 0xae654186990d42)) (q (w 0xf2433780f92119 0x1a846178c7d05a2 0xae615c8ee31506 0xd8c33786e712d1) (w 0x30bc15c89a506b2 0xae654186a11dc6 0x2b72201c2a5007d 0xd3c178440b8dbe)))) (q (q (q (w 0xfbc70c434f86b2 0x2c2e685908a3b 0x29414284d88aab 0x263424290b88b23) (w 0x2b52319ca5314ca 0xf2461f46418c3a 0x3f442a44663854e 0x1e922a4ca5311e6)) (q (w 0x251455586010db6 0x26840a38be72172 0x36a34cc861090a 0x31ec15940db9736) (w 0x189c62887168d3f 0x10ec65346b78c02 0x40c02b80fe8dd3 0x1e5e09b8f008e9f))) (q (q (w 0x27bc4fa8c6513d9 0x172c1f384168f4b 0x3992426c1330bf2 0x26c6a04853825a) (w 0x6d40b5803e90af 0x58442948599cf2 0x216402d803e90a7 0x2164047803e90bb)) (q (w 0x403e8f8090bf 0xfa000c7ef02a2 0x360461581190256 0x1f60b783cb049a) (w 0x27aa08cc12f007d 0xd6a095c16f0136 0x247c53b89fd04b6 0x21be047808a8fdf)))))) (q (q (q (q (q (w 0xe62095cd930256 0xfa44ec2a502f6 0x1d6c3bd489f825a 0x2dcc0278c329147) (w 0x391c594819306de 0x21f43d687d304ee 0x1ff44608085116e 0x33c44ee404f917e)) (q (w 0x160a455c6a105c2 0x4662df8d0f0232 0xdbe08d836f06f5 0x22bc2ee810f0b05) (w 0x153c049809f0fd6 0x22b626884d70ab2 0x29e44e28d6b0fd5 0x22ce24c84730ee6))) (q (q (w 0x1fac01985dd0b05 0x153c2b28059014e 0x134426b88ad0ab2 0x33cc66284991166) (w 0x5144eb40a78d5a 0x343c0bb89f112b2 0x1e145d38a0882ef 0x2b744f886db0ef6)) (q (w 0xfd413588871a96 0x4bc4bf893908fa 0x15fc0238177115e 0x29c53686590e56) (w 0x16942d88a5914ee 0x16e45238a6b0312 0x108c0a440a78b6e 0x1e1450483630293)))) (q (q (q (w 0x136c051826102ef 0x2bb43188aa70ab2 0x29642d28a771312 0x16e452381890b62) (w 0x25fc3bd85b713e2 0x22bc08c810f1c8a 0x16c452c85a50b06 0x16dc4f885b9148e)) (q (w 0x4664198dd0821f 0x1fac53982851655 0x2c840498d6b0f02 0x271408c8989115e) (w 0x16e452385b114b2 0x29ca26bc5a50b6e 0x29ac3508781014e 0x4645b688d109ae))) (q (q (w 0x291c2d88a59138a 0x297a053c5a50b72 0x271408c8d6b0bea 0x1fac0538a7689af) (w 0x271402384d7077e 0x16c42dc8a59148e 0x1faa053c5a51312 0x153e4c484d7138a)) (q (w 0x19c0d787851681 0x29cc0938a0880cf 0x12a42bfc7810f0a 0x153c53b84c700ce) (w 0x2db43f585f5200e 0x1c047d240678266 0x349c3c28a091682 0x21b20e5c9890396))))) (q (q (q (q (w 0x7c44f883d30bc2 0x301409d897d1466 0x1c040d78d9b0cb2 0x29cc5048b4114da) (w 0x26243c087850afe 0xaa433f43d388d2 0x1cb41e98a6a8cff 0x401c0e588af0122)) (q (w 0x29dc02387eb0bea 0x4cc5b6854f14b2 0x19fc58843d38232 0x22bc1e986850d42) (w 0x29dc53580670396 0x2db43f585f50232 0x28cc0db40678266 0x2943c28a091682))) (q (q (w 0xe2208cca770266 0x412c14988831046 0xf2c5c041cb94da 0xe2457e85d287a7) (w 0x267414981590ea6 0x37e44ac83d313e2 0x15fc536878114e6 0x4643c28a091682)) (q (w 0x29dc52c8a6b1312 0x19c0998b6d0a9e 0x24442d2804700cf 0x31c2734119814e) (w 0x1b6c2008f6a8a9f 0xec414983030eda 0x5bc53689f10d2a 0x18a423e84990276)))) (q (q (q (w 0x117a33fcd6b15da 0x18b652c862d1c02 0x1fac44c81270c89 0x18b652c8a770c5a) (w 0x1e142bf8b411d19 0x137c2bb8cd114ee 0x2964316813309c6 0x3f642d290931222)) (q (w 0x1faa053c0a70232 0x2bb44c48aa7156e 0xe342c38d4a8233 0xa4c39b8abb1692) (w 0x29e0538a748b0f 0x12b42d0813b0395 0x296453a852908fa 0x1694255866712f6))) (q (q (w 0x384c569879c8397 0x72c4f8816f1b26 0x199c4bd8a5914ea 0x29da0e5c5a50956) (w 0x49c849452987ea 0x29b4316c7a71412 0x24e453a85290396 0x18b453a41cb814e)) (q (w 0x125c25484d08e6f 0x1e9e3f584730ab2 0x259c4f8897d15a5 0x11a4377806b0566) (w 0x13445aa803709b2 0xde5368a6b1312 0x1cec4f885ef0859 0x11dc267904b1106)))))))) (q (q (q (q (q (q (q (w 0x1a34537898908d2 0x130a267ca6b14da 0x4ec20089f11f7a 0x22bc08a876d1d62) (w 0x160c04e85df0bba 0x12a401b84cf1e4e 0x28241de82771f5a 0x1e0453987a70f0a)) (q (w 0x29ac53b8a6d14b2 0x174c2c3880e899f 0x161e346865906d6 0x9ac36d88870f7d) (w 0x2b4c2ee876b0516 0x2c04885ef1d62 0x1a344c487a7099e 0x1e0453983bd07ea))) (q (q (w 0x29b43c28a090846 0x42b2048ca6b14ee 0x27c421180910e4e 0x1e145398a090b0e) (w 0x296453583bd0f02 0x72c523873714da 0x24e453b83f50b4a 0x1c42048ca75014e)) (q (w 0x10b428689f11a3a 0x11f403585990b06 0xdc26d8d1b1f5a 0x28242ac8395092e) (w 0x29dc3c0878514e6 0x271433f87eb08e6 0x29b453a83bd0122 0x291c53582770e6e)))) (q (q (q (w 0xde2d289890396 0xa444078b4901d1 0x2461b585d31f7a 0xf2c6c590230ec5) (w 0x20bc04889f102de 0x282425585bb10d6 0x6242d2878511ca 0x1cac2c283bd0d0a)) (q (w 0x14a401b8a6b14da 0x2b3c4ac80a71272 0x24653b857f14ee 0x3a672d82ff0859) (w 0x2c8c07485ff162d 0x161c4f883cb0e06 0x15fc5048a7314da 0xfd453587850f02))) (q (q (w 0x24452c8fd914ee 0x29c49c8989077a 0xe6a01bca75006e 0xdc02340918566) (w 0x3a605282d8806f 0x72e24e82a90cf9 0x5ae0b582a515a5 0x2df217fd09314e9)) (q (w 0x27c463383ab1a6a 0x1c2420084230db6 0xa2c184830d08a2 0x155416b82d90512) (w 0xd8c1428a6d1622 0x29453582ff024e 0x11c52c897b0e5a 0x282453a80371466))))) (q (q (q (q (w 0x5b408c449d9026 0xbac21382b5072a 0x133e0938a750846 0x1f0c595849b0569) (w 0x31ec68d86290fd6 0x114422b830904ae 0xb6c16b82d9099e 0x49c4c480a5050a)) (q (w 0x126e51983631646 0x2b72267ce130569 0x220476a84ad18c6 0x29ac40788151692) (w 0x133c167827116f6 0x1cac1b1845118f6 0x24e42948a6d0d26 0x291c09589f10756))) (q (q (w 0xdc51980a70936 0x11c09385a5093a 0x16ee4098a0914ea 0xb3c140808b115d) (w 0x16ec1758427099e 0x126c09583630d92 0xdc5198a75014e 0x282409385a5093a)) (q (w 0x33446ca412b9026 0x126c095809b011e 0xdc05385a5024e 0x424c24e88131412) (w 0x424453a403794ea 0x10a40eb89588257 0x1db453b89f10802 0x426c3f586291d62)))) (q (q (q (w 0x11c0958a73050a 0x282453a89111272 0x462095ca47138a 0x41a409d810f0a1a) (w 0x223c3e987ad031a 0x1c4438786db15ba 0x1ac23e84c70992 0x23b41198093013e)) (q (w 0x291c53582850146 0x14a4090872b0b72 0xefc2d280a71272 0x22b2087c0371222) (w 0x35ac2d0859b2002 0x11a0ebc285138a 0x29b458881d7021e 0x1694539812706c6))) (q (q (w 0x244453a85b9148e 0x16e40959091006e 0x244405385a514ea 0xa3a087ca09006e) (w 0x63401481bd0216 0x1d4411081e103ba 0x27c46678a7712b2 0x3b4c76a82f90526)) (q (w 0x1f443d582c3057e 0x205440b87951102 0x29ac13b865906fe 0x29cc0938a6d12ee) (w 0xeec09085292122 0x282453a8a6f1446 0x3b4a095c04700d6 0x2d244408add197e)))))) (q (q (q (q (q (w 0x9dc1bf880f102a 0x426c2ac8a6b0e06 0x1a54848898914e6 0x1684536847d0e56) (w 0x4ac1e381191612 0x282453a85290242 0x29ac4eb864e8233 0x282424c859914da)) (q (w 0x349a08cc1190276 0x1fac6888a770ab2 0x4ac02381191ad6 0x46649c89c514ea) (w 0x46452385b914e9 0x244405385a5021e 0x29d2053c813006e 0x24440538a590b62))) (q (q (w 0x3dc41424037806e 0x1dea053c7110e1a 0x29d201bca75006e 0x28cc575410f9146) (w 0x1b4c3864119811e 0x2c587808a8257 0xb4535408b8796 0x2c519886e805b)) (q (w 0xbe659289be83af 0xb5c0e883550511 0x35c442c43bb8aaa 0xe461c88c66893b) (w 0x3bf41ce832d0565 0xeac023417382e6 0xa9c35782d6865b 0x43c3168a78898f)))) (q (q (q (w 0x1efc53544c994ea 0x36742c644cf94ea 0x252294c42d0276 0x318c2674095817a) (w 0xa142aa85ee817b 0x2942e682ff0366 0x5ac7d68a331312 0x8f63e3823c82d7)) (q (w 0x29e2267c3eb1f25 0x27c22ccc10f085a 0x1ff409d8599005a 0x22dc43e88bf0f5a) (w 0xef454c88b51692 0x13245368037008e 0x2d2405e402d94ea 0x43c53c8423116a))) (q (q (w 0x208c0168bad13e2 0xef401b8a99117e 0x1cb402384c914da 0xf2c2118e6b14ea) (w 0x208c0168bad13e2 0xdc1de8a99117e 0x43c53c8a750e5a 0xb62648a6d008e)) (q (w 0x28cc0878c3f14f1 0xa141dd40bd805a 0xeee51980a505fe 0x10041c28e150b19) (w 0x43c53c872d0716 0x22fc411836b065a 0x29d400288b510c2 0x29b42428047006e))))) (q (q (q (q (w 0xd8c59145998992 0x25643c08a3314e6 0xeec523859902b2 0x161453b80bd13e2) (w 0x13240878a7914ea 0x28b205ec28b005a 0x1a3c5238a73014a 0xa2c05e86850d26)) (q (w 0x28cc2648a6d14ea 0x2c4453a40bd805a 0x9c413443bb8992 0xcb41b5800507ea) (w 0xa144f8893905b2 0xbfc0b5806706c6 0x291c05283bb15ea 0x29d42c28a77006e))) (q (q (w 0x1324023810f14f2 0x14a2016c02d1466 0x22d400289f10846 0x2f544468b490f46) (w 0x121405e803714d6 0x1324536802d0d26 0x29d4023810f14f2 0x19e0b0842c805b)) (q (w 0x29d453b802d0c89 0x2f60468d5a805b 0xdfa087c2a5073d 0x1e6c58c416b9e86) (w 0x1b3413d866084d3 0x19841ba875885ff 0x1c8438e887d118e 0x1dec2bf8b108777)))) (q (q (q (w 0x4ec1d044c994ee 0x15fe29190468a53 0x330a2ccc28b0ffd 0x3a9c5bf82bf00da) (w 0xfc41f48049023a 0x174c13b8e470576 0xdac3d68fb50ffa 0xd8c51982ce80db)) (q (w 0xe345d6809b0516 0x11c1b5813b19a2 0x126c0eb8d948577 0x29ac60285d3071b) (w 0x49c4c485c10e02 0x9c415d804707ce 0x22fc41187ad06ee 0xdc196836b000a))) (q (q (w 0xf9c0938a6d0e56 0x5bc21642bb808e 0xaee15d89f1065b 0xf241f4c27714d5) (w 0xfc6211837f073a 0x24e424dc7011809 0x16ee1f881210b37 0x166a2eec3e71312)) (q (w 0x4ec0bc89591bc6 0x22fc3e987ad0bba 0xdc4c483bf1bb6 0x24440938a6d0e56) (w 0x166a0bcc0470576 0x22fc3d680471fd6 0x5e44f883b30e86 0xdc4c482bb1222))))))) (q (q (q (q (q (q (w 0x49c536872b14ee 0xfcc4ef811e82f3 0x46c0358d65050a 0x1ec466b8409148e) (w 0x23b410f8a95053a 0xa2c18e8e3908aa 0xe24012840106c6 0x29bc5118dfb1c82)) (q (w 0x24e43e988230e56 0x1445f87ad15ae 0xaee1b583ab006e 0xaec0a28c8712b1) (w 0x28622cdc12714da 0x1764004827517da 0xeac1b58293137e 0x22fc3d687fd1046))) (q (q (w 0x260a78155000a 0x29bc643895916a2 0x49c53680371312 0xe320a7c9110b0a) (w 0x170456789590012 0x29b4537813b029e 0x244401b8585024e 0xd8c51984508013)) (q (w 0x242618bad0802 0x22fc411859b1222 0x1cac01b80050756 0x26023812714da) (w 0x3d445ae80650565 0x1144297836306ba 0x38e4476414f8846 0x49c38082b282ab)))) (q (q (q (w 0x14a62949010871b 0x413a2cdc4230741 0x23b42cd89590276 0x14a449c8c871c72) (w 0x376c45f87d3077e 0x244401b8a6d0e56 0x11c0a783c9071a 0x108c4c48127100a)) (q (w 0x23b420e8908871b 0x87c22a836706ba 0x108c56545299312 0xa2c1f482be8b37) (w 0x1ff41df807f0b36 0x376c45f814f0792 0xdc536872b008e 0x262409388051222))) (q (q (w 0xfd409083f08b37 0x376c45f87ad077e 0xdc0938a6d0e56 0x38e42cd88ec8bbb) (w 0xe340bd85dd1272 0x201448880470a52 0x5e400489f10846 0x2afa004c12714ee)) (q (w 0x25644918df900c2 0x23b403f8cd7028e 0xdc2ee89391c72 0xefc2118a6d0e56) (w 0xf240168911008e 0x5e64c48127029e 0x8cc4ac8c3d1271 0xd9c69f88ed0452))))) (q (q (q (q (w 0x108c4c4821f08aa 0x24e403f815482f7 0x5e409d901119ae 0x53c1df83c902f6) (w 0xdc4c48423008e 0x24440938a6d0e56 0xaec0234155805a 0x29b40aa89f1029a)) (q (w 0x5560168911024e 0xa14790896d1271 0x291c535838706c6 0x208c3d68b49090a) (w 0x1d0c45f88b51fe6 0x1cac01b89890766 0xb4488812714da 0x291a0bcca7702aa))) (q (q (w 0xddc242827109c2 0x127c563858d00d6 0x346c50e86010276 0xefc1e483631312) (w 0x22d443088bf0f5a 0x49c536872b1bb6 0x5ee0168911006e 0x484808813b07e1)) (q (w 0x1eb40bd83fb1272 0x11c1df8ddb117e 0x1cac01b8177043e 0xb4488812714da) (w 0x5e44f8815507ce 0x424c53b800914b2 0x421a0bbc77b0992 0x5541fd893907d2)))) (q (q (q (w 0x29b454c88bf0f5a 0x24441e38037024e 0x3a54535417b805a 0x16ea15dc037158e) (w 0x346c30082bb0276 0x5541f3898902f6 0x22d443088bf0f5a 0xdc0938a6d1532)) (q (w 0x29640168911078e 0x5e44f88177008e 0x29dc3bd800914b2 0x263ce90930992) (w 0xb600780150649 0x53a01bc7ad0ba5 0xa0416c41278792 0x55668d83631466))) (q (q (w 0x22fc45a8b49020d 0x25cc1818016820f 0xef47e241778dce 0xa145478a830e1a) (w 0x2f8401681770ab2 0x22720bbc303002e 0x247a0bcc4230792 0xb5c1388a330556)) (q (w 0x54c44d417b823e 0x147c0bb86e505ee 0xe2413386db063e 0x3ed40bd828b07b6) (w 0x208c3d6887d1692 0x1445f88b7116a 0x11451e836b0756 0xa1416d80930956)))))) (q (q (q (q (q (w 0x54e541868906c6 0x24c14282a5053d 0x247c0eb802e82ef 0x1e0c2d285b70b52) (w 0xa2c681426799f6 0x247c660817b12c6 0x3c8441187ad10fa 0x250445f88b71662)) (q (w 0xb43448153000a 0xa142558363008a 0xdac3978a830126 0x24e0bb89fd0756) (w 0x54e14286e70395 0x54c5478093008d 0x23d42008e388127 0x33044b185731bfa))) (q (q (w 0x2dec09083e71282 0x22fc3d688231432 0x54e349872b0e86 0x1ec46fe840f13a9) (w 0x9f413d8cff045a 0x1af40a98823005e 0x247c4fe88bf06d6 0x11c51983c90e86)) (q (w 0xd8c54d8a3d0746 0x24c52a86930e56 0x1df43c68cfb04ce 0x9ec572417b8f06) (w 0x37f40a9811b0812 0xecc3958a9b147a 0x208c02381cb828a 0x1d0c66b8023117e)))) (q (q (q (w 0xecc11681450f62 0x8e349872b06c6 0x8c48f85c103ad 0xa22011c17913fa) (w 0xa9402d82cf0612 0x30dc4fe8423024e 0xbdc02384850c16 0xd8c005802d0046)) (q (w 0x24c52a86930cce 0x410c47a40239506 0x87c1238a2f0242 0x11c22b891f1282) (w 0x258c2148b231726 0x1a4c541817b0046 0x29541b1802d0e56 0x1e3467d82670126))) (q (q (w 0x47a011c7830efa 0x1c24340830d00ba 0x1b9c35782a91c7e 0x1e0c1b18023151e) (w 0x1b9c739402399f6 0x27f45648fce80b7 0x1dac02ec4010846 0x2a0c37382f70c16)) (q (w 0x16c3568a550b66 0x51438a409383f2 0x170448f8047045a 0xa2c1578e1313fa) (w 0x128434185b31506 0x1ab452a86e70126 0xf9c2e9405b80b6 0x24e48f80472006))))) (q (q (q (q (w 0x16c4b184290ed5 0x41c023405b8dce 0x238a0bcca9b0e0a 0x2244404879306da) (w 0xdbc4558cc70636 0x1eb45a4842d123e 0x13cc45f88b50ffa 0x262c00b8a991052)) (q (w 0x24040ba83bd04ee 0x28f40bc89fd008e 0x2a0c34a872b008a 0x33fc6fc82f70b52) (w 0x33ec3c6877d12c6 0x2b4a0bac0230f06 0x27f475c88b51eca 0x247c0238c371c3e))) (q (q (w 0x182c2d986950e56 0x28bc6fb417b890a 0x2a620bdc2f702f6 0x2c840838a550b66) (w 0x5b404585a113fa 0x11c48f83bd0b82 0x2c0098a9b005a 0x22ac44b8cc682db)) (q (w 0x13e44b8836f0f42 0x20a43e987fd0f5a 0x262c54c8277117e 0x16dc1e38047045a) (w 0x5b60228a3d02da 0x247c4fe8eb90859 0x5ec2d4830102f2 0x5d4541816d05ee)))) (q (q (q (w 0x2c011805b151e 0x33ec3c1878d0026 0x242c74a40238012 0x218445f87ad085a) (w 0x2a0c1de8a99116a 0x3eec4fe880507ce 0x2a6445a86670c16 0x2b4a02dc5a9077a)) (q (w 0x5b60b382bd0566 0x5b44fe81791505 0x16a4333805b12c6 0x400c300805c80b7) (w 0x1c24188876b1bc2 0x1b9c3568a831c7e 0x11520b6c02d1b0e 0xf9c126860b00ba))) (q (q (w 0x24c74a894112c6 0x16a454d836b0e76 0x1eb402383bd123e 0x17480e89fc80bb) (w 0x1aac70f8a83117e 0x2a3c6c3816d14aa 0xb448f804700b6 0x14aa02dc5a90e5a)) (q (w 0x3abc21184291592 0x1cb43a188bf0fa6 0x12ac3558a2f0b52 0x3f942d3813880bb) (w 0x22d445e887d1092 0x2a0c3a18659116e 0x28bc2d4872d147a 0x3aec27980850d56))))))))) (q (q (q (q (q (q (q (q (w 0x258c3538df90c56 0x1745478bab1bee 0x1e3417b805b145e 0x1e0c3be8cfb0046) (w 0xdb4723405d8012 0x22ac665831b1012 0x262c279882906de 0x24040238ebb04ee)) (q (w 0xa544b189fd1bf2 0x1ff451e830102f2 0x22d45a488bf0f5a 0x1a842d4872d0e86) (w 0x2e644fe40939506 0x1ab45c5901d0aca 0x24c54786e712e6 0x1a843a188bf0fa6))) (q (q (w 0x28bc02e8a551506 0xbdc39685a900b6 0x8c67d802d0f1a 0x3aea02dc0090f06) (w 0xb437389730606 0x391c18d804080bb 0x332c455897105f6 0x12bc1b7822d1b7e)) (q (w 0x1eb443e8b4912c6 0x13e466787d30ffa 0x27f445f88b7116a 0x4fc54c898b1052) (w 0x28f41e3804704ee 0x1cac3508a551536 0x27f2020ca830cb2 0xef454c8107065a)))) (q (q (q (w 0x2a3c0208047123e 0x29544e28a8300ba 0x4ec5d640419536 0x22fc4fe8d951046) (w 0xef470f8d930b82 0x1cac2558047123e 0x7e452e4093951e 0x12ac45f87d319fe)) (q (w 0x2a3c54c8093078e 0xe82083c093078e 0x14ac09d87010566 0x33f209fc423078e) (w 0x22fc3e9813f03f2 0xf1c08389fd1532 0x24e2558a8f0126 0x335a083c28b0e29))) (q (q (w 0x4fe1d8872f045a 0x33640b6c42919c5 0x21409f417592c6 0x1b4541413f8d56) (w 0x22fc70085771282 0x247c00285c11f1e 0x28f409d813f008e 0xec439786ab1536)) (q (w 0x45c64d417982ea 0x174c723894107ce 0x1eb475d8a8300da 0xdac2e088bf1bae) (w 0x28f4023891f000a 0x5ee1d8872f1536 0x5e40bd8145027d 0xc0c80e89fd02ea))))) (q (q (q (q (w 0x12ac35580930dce 0x1ff42ba40418082 0xbe44478409081e 0x3aec23e84f31a96) (w 0xa4c32c8aed0b42 0x3ef44a04093933a 0x4ec7c78389133e 0x258c4e282930126)) (q (w 0x1f434f4093959e 0x27f421188050af2 0x2a0c02e8a8f0126 0x11c48f8a55138a) (w 0x16dc2d9873d0e82 0x1df402d80410b4a 0x33ec3c1878d0f22 0x1ec2020c0230012))) (q (q (w 0x22fc411822d0396 0x54c13e872b1e2a 0xbc67e85b7077e 0x16dc67d877d0d7a) (w 0x1e0c52a8f15077e 0x4ec1ce405b8e56 0xa841cd405d9352 0x301402e89408127)) (q (w 0x108c1e48093024e 0x2a3c395805b13fa 0x1a1435782851506 0x33ec1b18783005a) (w 0x2504771805c80b7 0x24c5478c050e56 0x108c1e4901d029e 0x33f4017405d805a)))) (q (q (q (w 0x1e0c3be814d028a 0x3c844a0413f99f6 0xf9c10f8fbf0242 0x54e016845108ae) (w 0xb5c16c83d9140d 0x8b43e8819500d6 0x10a46fd89631042 0xd8c0a9840105d6)) (q (w 0x27f439783bf0b6e 0x3ffc00d415380ba 0x31f477184e70bea 0x1c245f083131ca6) (w 0x5d43738ee282eb 0x45c09089c71282 0x10a42218aa112c6 0x16dc1b1840105d6))) (q (q (w 0x27f41b5872f077e 0xaac541417580ba 0x47c47a82710102 0x1eb443e8c051c72) (w 0x22dc4a0806b0532 0x26a466b8e3b117e 0x2a3c15a8ee31bb6 0xb436d86ef0dce)) (q (w 0x1cbc1df85b706c6 0x5d43b5805d13fa 0x30143778be082eb 0x37e45cf882d1d76) (w 0x1f8c116894112c6 0x4fc0a98175046e 0xb402d805d13fa 0x8c020818906c6)))))) (q (q (q (q (q (w 0x11c004878319f6 0x17663d852e80b7 0xa1416486c90ad5 0x114459187670e12) (w 0x28cc1b1845904ae 0x17047c7859e827f 0x354596804882a7 0x2b342ea881d01ae)) (q (w 0xfc09f815305ee 0x28f4138830d0502 0x2c8c4b182271536 0x10040168b311282) (w 0x116412b88f505d6 0x114421189fd0756 0x3b8a06bca3306c6 0x258c2d48ec91bc2))) (q (q (w 0x1abc503413f93fa 0x54c04d8155059e 0x28cc591813f005e 0x10043c1802d06c6) (w 0x1c3209fccfb0846 0x54e36983150a0a 0x3a634280e918f9 0xb6438780a50a49)) (q (w 0x3b246ca802e82eb 0xb3c2d981ad033a 0x1abc1428a0714aa 0x1d9c0a980e902ea) (w 0xbac4fe80d7027e 0x114412b84010846 0x258c023802308b2 0x16c48f8a331646)))) (q (q (q (w 0x1e0c67d804106c6 0x3e3c6ca40d78012 0x12fc242802f0b82 0x27f400288bd1092) (w 0x28401f8e3300ce 0x2a3c67d806b0136 0x3a63c18a550b66 0x12142348aaf17ad)) (q (w 0xbdc09a80430c16 0x11846c9803f1c66 0xa2c15a842300ce 0x29542d980e9059e) (w 0x1a143578285151e 0x28cc02e8b2312c6 0x1e0c01683631662 0x3b8c074404399f6))) (q (q (w 0xb6438480a50dce 0x1e0c188830f0086 0x4fe67d8a3306c6 0x26c0ce8115007d) (w 0x28720a9c2d915c6 0x4d415a85830342 0xf428780cd059e 0xa1402180e901a2)) (q (w 0x95c0a986850d5e 0xbac178845707c2 0x2cc4519805d027e 0x33ec3c1802d06c6) (w 0xeac5868004807b 0x3d442d989fd0087 0x1a1414282c514aa 0x160a066c271005a))))) (q (q (q (q (w 0x1bb40d081990fd2 0x346c4b48a1d19d6 0x2c8c033901d1b26 0xb5a068c3631466) (w 0x115c06880e9056a 0x3abc77183e7019a 0xd8c5988a3300ba 0xf418482eb005a)) (q (w 0x10402d8047123e 0x1e0c67d80d70046 0x209c0aa40d18012 0x2941448f7d2136) (w 0xc2406680d10b9a 0x8c06b83e7007a 0xd8c48f8b311466 0x16c023802d0082))) (q (q (w 0x8e0048cfb0f06 0x1a84382806d117d 0x8c3bd403d877a 0x1061428f308047) (w 0x2600480231929 0x1c1c38688e5069d 0x187c40c89508047 0x16f4069857080b7)) (q (w 0x19ba036c66f0012 0x2a0c4b586db0ed2 0x16b451888b51692 0x1b401783351dc2) (w 0x3363c28a8f14aa 0x25042348faf11c1 0x3b04275824f096e 0x1c942b784f30bee)))) (q (q (q (w 0x188c30c858b1d76 0x2a0c32c80cd0c02 0x1eb44308b491092 0x28c445f88b5117a) (w 0x3b8402385ad090a 0x28ec3c28a8f14aa 0xbc677866f0f1e 0x242e5806d066a)) (q (w 0x160a066c18904ca 0x78c00680d19f22 0x32b42f18e03039e 0x193412782450ab6) (w 0x19bc51d8c730ca2 0x1da206bc0090b96 0x4fe24780e98dda 0x243378a3b01ae))) (q (q (w 0x1d9c1ce40d7819a 0x287417386d30046 0x23240c481871606 0x9ac45b415393ce) (w 0x30dc0a981df1c3e 0x16b450b833507ea 0x1a4c036802f090a 0x253c3008a05141a)) (q (w 0x24bc2ad88df0c4e 0x32b450585cb1d82 0x35c3118619091e 0x3340048a3b0cde) (w 0x307425f40cd808e 0x1d0a06bc5390ace 0xcd433781538d7a 0x1e14547806d005e))))))) (q (q (q (q (q (q (w 0x29c44b14155878a 0x1ebc4b58db50db6 0x22fc45a87d31692 0x19bc54187430cb2) (w 0x28f40368335005e 0x5544fe83c5151e 0x373c85c41558f0a 0x554300862712c6)) (q (w 0x3b8448f8485078a 0x243c28a8f14aa 0x3347f683350cde 0x54a0aac06d005e) (w 0x54e34989e72072 0x405425f85170271 0x2d243d788491abe 0x22d445e887d10c2))) (q (q (w 0x19643498485116e 0x4e46ed80468273 0x2804677878f1416 0x285c0a983810d26) (w 0x5545028a0d120e 0xbc19a80cd1fda 0x3aea066c66f00da 0x26cc53d85f101d2)) (q (w 0x3343c280090cde 0x3d6c1cc41539476 0x2cf44fe82770686 0x426c01f8c85050a) (w 0x4b41dc88e711ea 0x389c0cc81a3034a 0x247c023826307ca 0x11cc08b821f1422)))) (q (q (q (w 0x3aec2fb84490af6 0x189c311861912c6 0x1e147718a8302a6 0x1724036802f0cde) (w 0x28ec06680090ac2 0x54c09f89b282a7 0x2451d80cd0cde 0x172424b8356827f)) (q (w 0x22dc3a9826a82ab 0x240ef8a991052 0x3cac4f3417584ee 0x4b41fa84d30b0e) (w 0xf9449781a3034a 0xbc0ba85b1120e 0x25d450b85610b92 0x1cfc5058e9d141a))) (q (q (w 0xa140ef8449091e 0x54c656847302aa 0x1b409f86190c46 0x2451d80cd0cde) (w 0x19bc6f0806d808e 0x1b9c25140cd9476 0x1b406686230c3e 0x4fe51d80090cde)) (q (w 0x23d20a9c5cb16f1 0x11c0a982771f3a 0x1f4c3fe8fe1123e 0x1abc0ef83c3117e) (w 0x31f454185f7027e 0x258c75d872d0b5a 0x187c3138623005e 0x1b47ef8a55019a))))) (q (q (q (q (w 0x1e1451d80090cde 0x11c1608940827f 0x268c08b8b1d043e 0x17242fb84490af6) (w 0x100431189fd1d76 0xcec757876912d2 0x158435680f9170e 0x3f7c3c2802d027e)) (q (w 0x1b451d86e70012 0x1abc251402d8cde 0x334311861f0dce 0x28ec004866f00da) (w 0x11c1fa826a827f 0x123c2e58ec1125e 0x1d0c45b8a0b195a 0x188c1e8813f03be))) (q (q (w 0x1cb40368a3b1fbe 0x187c01785ad142e 0x2814004866f019a 0x11fc8554153805a) (w 0x51c6d790b90b1e 0x21f44308153120e 0x77c3a188b7116a 0x16b450584f3027e)) (q (w 0x253c1e88cad0e5a 0x187c3138623005e 0x3f7c50280cd0c02 0x28ec004866f00da) (w 0x3360168a0f1402 0x136c33d82b1058d 0xc9c2e48b551346 0x3e45c38eaf12d2)))) (q (q (q (w 0x25d406685610d5a 0x19bc03686e7005a 0x2952016c0091476 0xb421d82cb0f02) (w 0x272c27d8a4480db 0x27f44e48962819b 0x252207cca8f123e 0x247c4fe89630e56)) (q (w 0x97446d413f951e 0xb4004821f0496 0x346c214809482a7 0x2254522856d0896) (w 0x17ec2e2862f09f6 0x33204ac61f2116 0x100465040cd8bf6 0x291451b87270276))) (q (q (w 0x14e42f88087097e 0x62432a86511806 0x21e242825b0b96 0x18043138ac90b19) (w 0x21845a48849010e 0x22fc45a88bd1046 0x27f424283ab000a 0x33401785ad151e)) (q (w 0x556004802d134e 0x18043138c5d0b19 0x21845a48849010e 0x22fc45a88bd1046) (w 0x27e462583ab000a 0x16b40aa87811516 0xb400480cd005e 0x21e6ec806d134e)))))) (q (q (q (q (q (w 0x55600485bd0ae1 0x1af44fe4175934e 0x1af44fc4179951e 0x376c0bc87811516) (w 0x16e40ba802f066a 0x269c0438f7b206a 0x21e0238dd900da 0x335c07c872b087d)) (q (w 0x87c2dc80850802 0x7647bd8ad10ede 0x16c09d85230a5a 0x16f480f9025019a) (w 0x1b44d3802d0c3e 0x2404381df1bb2 0xb743138ac8819b 0x2a3c4fe8485175a))) (q (q (w 0x3e645f882303be 0x2eb416e862718b9 0x1e0454589f91896 0x387c45f882301f2) (w 0x33401783350b5a 0x77c6ec806d134e 0x21e0238009010e 0x40943b7852d00b5)) (q (w 0x2172066c61f0b7a 0x172c12d885700ce 0x115a07cc3c90846 0xccc56d88f506c2) (w 0x2431c89411cf6 0xefc2d6802d0876 0x1c945838b7082eb 0x1e04545893d15ae)))) (q (q (q (w 0x1f4c3d6886102ea 0xefc6ed88bf116a 0x13142d684230876 0x24016908b0792) (w 0x3e47bd8047134e 0xbc01689a70012 0x237c52240f9866a 0x96c03389b510ba)) (q (w 0x40f421185cb0796 0x1bec56e8a8282eb 0x2a94547848510aa 0x22f442488b51692) (w 0x2a2c09c8a7e82f3 0x387c50d81790f02 0x16b419a83810eb6 0x3dec04281df005e))) (q (q (w 0x108c06680f902ea 0x21c00489a7005a 0x21e023806d1bb2 0x8cc32a882b1dd9) (w 0x1cbc090901102a6 0x316435289fd1282 0x407c09d861f0b7a 0x269c04a8f7b0b72)) (q (w 0x3e60368009005a 0xfd40908b851329 0x27e449e872f06d6 0x16f462c80f90f02) (w 0x2547bd85b90c3e 0x1b4004802d134e 0x4220a9c04701f3 0x17dc1bc8ff1022e))))) (q (q (q (q (w 0x112c2298a4507ce 0x5e612d85cb11d2 0x10042148ac90985 0x5e20bdc9fd005a) (w 0x56c14d41799466 0x397c18e88b510c2 0x22fc411814d0712 0x36740c3c5ad000a)) (q (w 0x1eb40bd81791ef6 0xeac1b588bf1046 0x2435289fd000a 0x16b404389a7005a) (w 0x6660368153005e 0x3ab425880b701ed 0x16343a182231c52 0x103c49e8b3702b6))) (q (q (w 0x1eec45b84c315e2 0x1f143a48abb10c2 0x31744af833b11e2 0x18044078815165a) (w 0x115c29c855d09fe 0x3fc46de817915e6 0xb42e58a3304b6 0x2a4c2d681810cce)) (q (w 0x17dc4fc836b0756 0x269c474844b148a 0x16bc2c640b78012 0xc743b68601146a) (w 0x1f4c4308e5f0712 0x16b445f88b51046 0x3de0a689a70756 0x3dec07b8b851bb5)))) (q (q (q (w 0x344c0c08087016e 0x1b40a9802f0b5a 0x2de0cc878113f2 0x3de519825b08b1) (w 0x10a44af8b851d91 0x1e044fc80b70802 0x16b44d3802d0332 0x11c0368153005e)) (q (w 0x20c00182c2816f 0x31d447a8af1081e 0x2b244b18ddd166e 0x3fc457986010aba) (w 0x269c01685cb1b7a 0x27f454d85ad03be 0x258a0a9c0090bee 0x4840fd89410656))) (q (q (w 0x61c0a68e5f19ae 0x3dec15b8085075e 0x23a42258a4502a6 0x422c01689fd02f6) (w 0x208c00481df134e 0x218445f87fd0fa6 0x16b46898e1f116a 0x11fc7bf4153805e)) (q (w 0x16342c78af1081e 0x180462e895f1bba 0xb42e58dbd15e6 0x2a4c2d68181134e) (w 0x242fb84f313f2 0x24f4195895e82f3 0x397c0e08feb0812 0xb40048f7b056e)))))))) (q (q (q (w 0x27e454989a72116 0x10042cc417b8f02 0x17c452288e91232 0x5e43398dbd0caa) (w 0x17640bd85cb04b6 0x54c3c089f906d6 0x22d441187ad10c2 0x344c2d68e1f117e)) (q (w 0x1b401680f9005e 0x240ef89a7010e 0x291205bc0b71572 0x11a07cc8e90896) (w 0x3ac401640b7816e 0x46c790b882a7 0x189c4b181799b5e 0x2454d81530c02))) (q (q (w 0xefc50d84f30702 0x218445f87fd010a 0x16e43968e1f116a 0xb475889a682f7) (w 0x189c0bc895e8333 0x1e0454981990c02 0x22d43fe886102f6 0x21450d8e1f117e)) (q (w 0x199c1df86631572 0x3dec2dc84f30702 0xbc396806d02ea 0x21c21180f91802) (w 0x2401689a7016e 0x6d808e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2433858860716830873660475713498223913382414170676835721247),(1,51509734987502575441508606129801043986),(2,13872496536165005320245),(3,8301904128510815764552),(4,1835129),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496821),(17,596759038729719508005109055650),(18,6247675430945148609106063938207749),(19,314467903544854216182614892585),(21,419244492735331102007930362238493387800582),(22,1572985),(23,14362288214),(24,128450877253388956818538501),(27,15975335264383876374569),(29,17047003262),(30,1349355716399631509514961704964986635674787869),(31,9798992004),(32,8892393605753495486504),(33,36573843362459620370456612),(35,52),(36,51177732271744540592822693277680771078),(37,8302007728900203356305),(39,282114575652283761137998356021494425994891016844550164),(40,886396201694690895436865437737),(42,130868802688602808906743815),(45,77077507516135194125517000),(46,9408924951217289158812),(48,510087820219872651512143593616),(49,569512871704852527901645709457),(51,1148524020133732499),(54,16107765881),(59,126034243265919892595023877),(62,7969961819877565243545),(68,178283314408939000453610389508),(69,7969961819877565210759),(70,79723788034088),(71,84121834545192),(72,69520245219352135603372073),(73,855785096552505384),(74,77077876451016117553995929),(75,79723788017704),(76,71938096854073946101915783),(77,84121834528808),(79,110510113595432),(80,84122371432488),(81,110510650499112),(82,110511187370024),(83,7261699396540531673183690857160759),(85,7379346223155702169641),(86,7379382251952721133609),(90,77077876451008417751007352),(92,1207024624592855044),(94,53198639737299335484858408),(100,68009641239055924328562821),(101,72845898136035275568423069),(102,9408875429215654707390),(103,66195809783272061550067844),(104,8117540284864102826116),(105,15101255881),(107,54503236445032219469385201862664831001),(109,36557989103176568615828316027817656455),(110,596753596976872535763031662740),(114,8523359642336978264207),(115,1148538315932745878),(116,140203907596495),(123,8301904131263286157352),(124,9408920468511134417086),(131,3387412494296826102484646412623894),(132,990910679304741012),(134,129660504112334830194294803),(135,828762946817548328),(136,4564079491483328353310138503176223),(140,4381478365490872199879126686171166),(143,8560081975006121230376),(147,631422266302547293607180910632),(148,7646768028362611036969781707374617),(149,8892402614602286104749),(152,707149264137011320),(156,34438037446718197745222640991097409193473724563481),(159,38218996668599192120664657173940781109),(164,9408708772937080242216),(167,631422266302547293607248191650),(168,8052963399303364421297108674666500),(169,140202632208505),(170,1148544363246715001),(173,103366625961301252696891399),(174,93089501971846010809688084),(175,2393579379406433126695166317666326),(178,2048763556934763688188181169250326),(180,7139648369266160675184218175217696),(181,1785000614852978234560299623677960),(182,9408924972110560370847),(185,69521167556555819269013545),(186,9408920465210451878041),(187,8892235973168259457064),(192,1491011),(194,8301904129064263000223),(195,35559364205650277454061154366631878681),(197,20771479608898340068388040859938267161),(205,8892344075503711543453),(224,562197647966791730944219014152751562432537),(225,389329884951174371177438964367626783047694),(228,22016254764917015521513720315581318532680644829209),(232,8560118003803140194344),(234,9408852908468268966047),(235,7969961819875551797288),(239,15099961385),(242,103914654621847),(245,1013431975908999325),(246,8892344074404938571983),(249,68010157896526919519019161),(250,4462669912998103529001676059066508),(256,2535519094830290084594336280002568),(261,1906764406486374106452736260382740),(262,84122438516868),(263,37056632180424777868648959363538632844),(264,8302034751047790502041),(265,113262516691087),(266,122607224676495),(267,7637807818416556556438),(270,77076658808251026444042385),(274,26296534901074886576562205),(277,711652312061845537),(280,711654512695975969),(282,702645112807104545),(284,1148550411970019503),(286,594273485473384615731014975601),(306,548888),(308,983027758150590121552694681609),(309,8458309563625863770960817893580841),(310,132502091145256),(311,8892199942721973256232),(316,72846562254850724789067924),(319,72846082635001209854075033),(320,95118829854760),(321,57729417890313586323169300),(322,132506789158952),(323,693275741144415467583859531798),(324,11544076420),(326,1785000614550746757140843417747476),(327,2150190453584585897409895756611588),(328,767558489734897463723628421127),(334,2454463747325888257876236976701457),(335,72846340790326953545629736),(336,100617059360808),(337,127005338427432),(338,100616522227752),(339,127005875298344),(346,1035927981531652230),(347,101717040627753),(348,8560113500200828346473),(357,131948912115776),(358,128105520898088),(359,6789194543930004275240),(360,8560118009300832780328),(361,8855234388183684874281),(362,487343502470188068151151203598615534182438),(363,8560118009300832550952),(364,8560118009300698333224),(365,9408924972659309617328),(368,89464975092337560468619289),(370,123709689569481),(372,72846562326915467196104877),(373,1148524020670759033),(374,139646366318657),(375,1035942826683719814),(376,102266259734690),(382,504463087085592613),(383,107599010100150317097590829),(385,140203706245335),(389,140202632290479),(395,89464237222577361268318233),(396,2048741269480695421768562722938885),(400,72846267003354508474900633),(404,515045321926098099812703469702),(406,1148536115432972441),(407,2231322579063310946033274303594518),(408,2150158270771006118239077379776518),(409,693273021061321341265084882961),(410,126458199482487),(414,14610298719827592028177),(416,11363757331797856657444),(420,1085491218744877213),(421,106114751782952),(422,97318524297256),(426,106114751766568),(428,132503030833192),(429,569517707998534894164766883993),(432,106114751537192),(433,132504104607784),(434,132503030603816),(436,131957033582633),(440,11437373172956122243091),(441,66498004403236016451911820),(450,8376907544552654404374835960995895),(452,11437526291494960676886),(455,819741999438700567),(456,19608344260406572546813518523194982422),(458,8892375591354986143917),(470,232759024215745508842280312857),(471,84628017435285879810891796),(474,93091014645392451370721300),(477,8458074322377402419131193340895253),(480,250090486701993780275893706760),(484,106115288719400),(486,101717107744808),(487,1022566885453503851782761398303),(489,72844901899241662652326041),(490,105565532651561),(494,126035017979635242799349786),(497,9408852906268775669905),(498,72846082630497610763542661),(507,38365811920806453636391324482660539411576364630033),(510,12886450351),(513,824250550828695592),(514,869291495843684413),(517,886403455877005073692398051398),(520,562167573716861966080411251371149394911236),(523,66498889973067737440952468),(525,869299742987010207),(526,1148536114023514271),(527,139650191532086),(530,65289115531152180200521864),(533,8892344059559316545593),(534,1148524020133732502),(535,77077212197062438848536726),(536,1040432130981879958),(537,1148522920622260386),(540,1144019320927789214),(544,1013430327178821792),(546,1040481),(548,123708817088660),(549,140202833830078),(550,8301940165559205372040),(557,6004189988117031397492536916746248),(558,2089306088687998771623656480251911),(559,9408875427566454497480),(560,7121298996998213673105),(561,9408852908468806017232),(562,8523265061247782141992),(563,15620214017937585642841471666572435476),(567,1459208065542299657),(568,1459221260285812740),(570,925793),(573,112163609419908),(582,257522661258232974810745610247),(584,1013430327178428575),(585,8892344059556766269576),(586,477897147109520365625875038224),(589,9408924951217624596637),(590,7969822202790015082632),(594,1035941177416278150),(595,549703714644382320567417708686),(596,1035945575865442438),(610,631421963886624947013768462493),(611,72846303856306410151280680),(613,1013430876934627488),(614,1144000075648671772),(615,11363757331797856657428),(618,8892235975917911023656),(619,77077101647232625173348509),(622,15053020595190753755202),(626,812120101421584147896101838865),(627,477897147109524877472645136524),(629,487305287043602413890328299680920874065986),(630,1785000614852978297614542898905108),(631,693273020434019437374643249160),(632,1148550411634614487),(637,9408852905719288570009),(638,126035128835749417312296977),(643,9408924968810615922841),(651,886468435123296014099766976591),(652,11510719343019384884565320064474029338107784118280),(653,51513548157273642612160143723340152838),(654,11363757335096324431892),(656,126941269766614630185615374),(666,131402243891334),(667,1085491220154228933),(676,6653125569539219284832937056976921),(677,122407871739043814562168848),(678,18777536198221186699750477172664598545),(679,477897147109524877472645136517),(682,70126184003803229971349637),(683,534854781291855223646099546245),(689,118761685827607),(696,9408875429215721939144),(697,299612924271848873463508049937),(699,981903479848280197),(701,123708817088672),(703,1085497266461532336),(704,702629715147694101),(707,2089338279965867190623188763975721),(710,12617996333166656798742),(712,72845750562080487002808360),(713,1906764406486890619787100750528532),(714,6936876266711183307981994496401430),(715,37222603058978762911321896711393214600),(718,2695489),(723,99135754568063921825587208),(737,1148541614467653792),(745,11363649245956488470569),(747,68009198652320438912565405),(748,93091900048575593386975273),(749,103669226351082535891025928),(761,9408924968811823866001),(765,9408852905719422787737),(769,103367511445551387431854102),(774,255046176163273525740431646761),(775,103367843513966311968006217),(781,1966145),(789,140202430939295),(793,846815671781787608762110173209),(794,68173278027813),(800,1013432526134935672),(805,10367615162160190521399),(817,1148544911525994536),(818,107599010140684363212816420),(820,8376895164849698054275101964558358),(821,123709890871416),(826,1085498367650693285),(827,1076477972511776935),(828,1148545463832207567),(832,9408924972660920205478),(844,562178541267660241610316195631656933253145),(845,15906472125),(846,7584161833),(851,869299739899117598),(855,132506789404712),(856,128108608430120),(857,8892253987565024190600),(859,347125403320013157314896595233616481689608),(860,1013430876397371545),(861,277331515718263861816842534956),(862,62645041573335752944782998421450973209),(863,9408879927867479810249),(864,1033125766064871882756),(865,886468435123296014099766763527),(871,105016045478050),(872,13429788193594314162220),(874,16108069068),(875,139653010137208),(876,15906472108),(878,18777455066105985320142322010513727513),(881,13503521126143398363182),(884,16107110465),(890,1080995317645164718),(891,1144045712428351662),(895,93394131760212470410018852),(896,140203907358895),(901,299617156655992210732762734612),(905,12618126937555850543126),(907,1906764406486890619787100750528520),(909,995397782834741403),(915,140201759989950),(921,17046626391),(932,1022566885453503851782761398294),(934,28412966823206172338888711),(935,7674638256168252833927),(959,963870386418819095),(963,15033368689),(964,131949784924225),(969,1751936540138848260),(970,3481897),(971,6752224489640245239928),(972,1787965337157812228),(975,1823994134176776196),(976,1842008532686258180),(977,3514711),(978,6937153601551853426635373338345494),(980,1751958533056086060),(981,3514653),(982,3547445),(985,262464748901864310168371920935),(986,693273021577825671729526317081),(988,1783485376896278532),(989,3481873),(990,3514641),(992,15089733919008555704326),(994,123708212748441),(995,131956228079773),(998,3449113),(1000,3514649),(1001,3547417),(1003,972890232944042137),(1004,3416349),(1005,103366958029716727928602697),(1006,3547423),(1007,3547421),(1008,314470321470415540720478142508),(1010,3514655),(1011,100059383767081),(1012,8265145769249180598430),(1015,4665489063923997852965330424872984),(1019,83566709350441),(1020,2433305),(1022,3547433),(1024,130568047225458517709733902),(1025,1783483730447679532),(1027,1819512527466643500),(1032,217895582830901704302031716372),(1037,1013432526537678968),(1041,3547447),(1042,15436013655),(1045,123709756727456),(1046,9408924951217557463185),(1048,8302034746649273958557),(1050,3252549),(1051,8892344075504449691793),(1052,7261949422343466637973225424478281),(1054,2454463747326441660207795185958920),(1055,557131355285986018382833762328),(1057,2924873),(1058,7121271975399509958801),(1059,3481929),(1060,3514697),(1061,72845344589573134576918664),(1062,8301935641066239893565),(1063,14610298737421724516418),(1064,99135754568056224505602065),(1065,7969862735186661417107),(1066,99136381680793537099407385),(1067,8301904129062719234088),(1069,2271892347914856037619194541916176),(1070,534847527736942039470343078020),(1071,534845714311215542738971820072),(1072,3383639),(1075,17282053251296826103403107055718154262),(1082,3514721),(1083,131951194325124),(1086,3416421),(1087,3449189),(1088,3481957),(1090,33249260523575288963399721),(1092,3449191),(1093,3481959),(1100,9408875425917187055816),(1103,84122639843460),(1108,15237560108916392214578),(1112,9408852901870729158813),(1116,76773910556256533804711960),(1120,89464237222577360865640473),(1121,7221300422609028972431230869250068),(1123,3416445),(1127,3383679),(1134,1032473428561865710277509947433),(1135,123708816695429),(1137,11363433067675876794373),(1138,128108541313065),(1140,1148544913673674942),(1141,2048741269480584727788373311406100),(1149,711652309847171095),(1150,8302007728900068868255),(1151,549710364511243523566135820422),(1152,140202430881951),(1153,77077323026178108227592345),(1159,1148540514956050552),(1165,217903743264660562530653118484),(1170,1148550411701723343),(1171,419245489656327940694835022079388746301444),(1172,8389107741),(1173,9408924968811622949024),(1176,9408924963313057587320),(1177,419245489656327940694835022079390155702278),(1179,1013428677172691077),(1186,1022571721747150195846537592854),(1187,1040450275608043655),(1189,56830176156968597781772357289642287129),(1194,7261394825205866787606221319233577),(1195,65289410679057909711839367),(1198,9408852907919050023065),(1205,13208364209366677250121),(1209,77077913371520365246292130),(1211,126451958226985),(1212,119860593524856),(1213,123158724812887),(1217,13134545706772720951337),(1218,309514329519489523862856769561),(1219,900803498021822473),(1222,117661166673945),(1223,140203907621071),(1225,140203236532431),(1227,11437373174605322559519),(1228,824242854582845560),(1229,257522055762161382530610438152),(1230,3984960646211910934569),(1235,17047617657),(1237,1022569605868670920266206339113),(1238,77077507516136843392909465),(1239,19607897928538539447156311339269521416),(1240,8296198800915111078605751807377433),(1241,1085491220154384585),(1243,26296424243129542303260697),(1244,8302003217600840179832),(1245,5679550094268574911968946466005012),(1246,1148519072331563158),(1247,11437445230550093045801),(1248,66498889977554293899706488),(1249,77077323008157661598580856),(1250,140202162643145),(1254,9408924968811891384480),(1255,8892375591354986004653),(1256,20771337619650504671431755893536186393),(1259,31133566345106709893292054),(1260,77077913371531360362569890),(1261,871539107576435633693263134737),(1264,596757225156356001691671478429),(1265,2535519094830290084594336279961608),(1266,693263348105098293408602136584),(1268,1032474637598514405937420337157),(1275,42207045798740069226557418783818113049),(1289,7564011834922329342097),(1294,9408668240540165488790),(1295,314463066328920223972717699092),(1296,819742003801809029),(1298,39380914931374764729585933161221824537),(1299,846815671781787608762110640150),(1301,8301967182756440096913),(1305,106115288473640),(1306,103367511432038939214684179),(1309,1966272),(1311,99135717629532080812924953),(1313,1144024264971591785),(1314,131956026753228),(1316,126457259958377),(1320,15906611372),(1325,130857387212871),(1328,9408924968811890991249),(1329,8053858369),(1332,8892235975917911089192),(1341,123709957972169),(1342,9408924972110761615519),(1348,49187399129987718734583325122975825926),(1360,2393542229418190921537392270819348),(1368,1148524020670759074),(1369,29319661174406345270697992),(1370,12618009843414641926169),(1373,3383607),(1374,323987365606065701964321156655131144691720),(1376,1148541614803345562),(1377,2393557092557860778727296989298707),(1378,19608019699756604890786126845876289553),(1379,12617996333166656643094),(1382,93694961032856553415680031),(1383,140202162249881),(1385,9408708772936409096342),(1387,93091900048575593386844185),(1388,11363568183911840456729),(1389,725147716170547230),(1390,108203214782563847118823494),(1391,119307280253000),(1392,725145517147291678),(1395,833250051756654632),(1396,869283245211238424),(1399,77076142159802075190575246),(1400,93694961019345754533568543),(1401,9408852908468805836959),(1403,8302034752697594814617),(1404,140202632290463),(1405,255046176938117856474140295190),(1407,262474118076966323544475885574),(1408,1148519072331456665),(1410,1785000614852978257084345745612805),(1411,77075810226458299862294551),(1413,833231906056503320),(1417,1318510146938183532983522861252628),(1418,693273021061321341264816422917),(1423,262470492037476332793191841836),(1425,9408708773486836048025),(1427,9408852893621573304462),(1430,3416373),(1431,80273342496888),(1432,77076142236367667170844712),(1433,968358042658701432),(1434,968374535333118072),(1435,12617996333166656675859),(1436,105561505857649),(1437,65289410719603500497707143),(1438,7969930299079092658311),(1439,2048704127350507946611672023728136),(1441,93391585744695292663595016),(1442,1013396238090027144),(1444,3383655),(1445,108202698242193038772723753),(1446,9408852906269245431961),(1447,9371806280889343991966),(1450,1085498367650955461),(1454,869295895434592406),(1456,703187724824897537175839735820),(1459,9408839372378203242655),(1462,972890232944042132),(1467,2089338279360887753966861708214294),(1468,8892344074404938064017),(1469,11363464596172743024676),(1476,314463369556566863255616004127),(1477,1085498367650955468),(1478,232759326963731764562383650841),(1479,8117414155484147056661),(1480,7707912408426216663415356075507772),(1481,8892199939422029078685),(1482,1085498367650693292),(1483,8892344073304957091960),(1486,122060488827037),(1487,140202430685341),(1489,17281748995341499459303909360840900616),(1493,3800421132487614603289),(1494,767558491468895913001538101270),(1496,1022565072027804383796517068822),(1498,732891031327367257607480066056),(1500,62870636653085369849487502),(1501,17046642801),(1502,66497856833787026402869381),(1503,84930433299070833855250452),(1504,17281748995341499459411999600389832712),(1506,100615985537171),(1507,1148548761762881695),(1509,4868332964281059952614886513688712),(1512,7969822190145161576469),(1513,85772108734599),(1514,13208332683068834390054),(1516,26296424243129542303227924),(1517,8301904129062719357064),(1520,1085498367650930864),(1521,113260906135695),(1523,103367843513964111937658905),(1525,77076142290422957662797969),(1528,2150128559605231334346751075393563),(1529,8523808881),(1530,963857191877664901),(1531,8892199941622528712849),(1535,8053989473),(1536,1148541614467588279),(1538,869298643609600157),(1539,140202833617055),(1540,68009198625294443101831325),(1541,109413756493959),(1544,7969822193993922060423),(1547,72844901921771755551326367),(1549,8486502191785355886792),(1551,8892344072205848141984),(1553,8302021240249377882269),(1555,389300641935232441916208542080267184160785),(1556,389300641935207681905832873525591345864708),(1558,990910675546087557),(1559,131949717823593),(1560,72844901921771756960628896),(1561,3300651863796167059305211869282711465090924548),(1565,58337607600940520094040209),(1567,1148524020201087142),(1568,123709958054038),(1571,139648178266136),(1572,1035937873579024425),(1574,127558852092039),(1577,139646366318705),(1580,1013431976446140573),(1581,1040432681274491015),(1583,886400735498763035596462563366),(1584,105561640116344),(1585,17114316911),(1586,103366958029716727928528918),(1587,108203214782563847118823462),(1590,963870386419851397),(1593,9408924968811891458255),(1595,109957136179225),(1597,12685009052),(1598,109959485268073),(1599,65974254772261),(1602,26296534923593984560586772),(1603,140202162528415),(1604,77076142272404161106780313),(1605,139646366318689),(1608,540414923435370218672915406966763999666194),(1618,12885885041),(1619,16107700344),(1621,1148536666665377993),(1624,628946386445513125418786996417),(1625,9408708775685859311775),(1627,17047617656),(1628,1040450275608289415),(1630,3137817),(1632,9408708775685859303581),(1633,277330607695589446404865884176),(1636,139650191532151),(1638,122060220735638),(1639,1148536115969843359),(1641,16107110497),(1642,2454463747326441660198998019047432),(1643,2454463747326441660198998019063816),(1645,9408924972660920287408),(1649,1148550411634589886),(1651,812120101089506725772310945817),(1657,127008023060630),(1658,17046634593),(1664,9371815281487770419216),(1665,767558489734897463723427094553),(1666,58337681351883070110957725),(1669,8191327264456334934136),(1673,14362787959),(1677,1148539963723579554),(1679,126035128849273411609174061),(1680,9408924975956904779938),(1682,8892199942722308792465),(1686,72846304000439192561197192),(1687,1085487370991116408),(1688,8523808865),(1690,2941239),(1692,732891031327367257607949852680),(1695,1085473625552068770),(1696,8301904129062719258757),(1697,1148544913472086175),(1699,125731864331660682236395552),(1701,108202698242201285109932073),(1706,8892344075503711551645),(1708,140203907334319),(1711,107599010100150317097787465),(1712,109957673066521),(1713,14647012049144898576388),(1714,28317776302989068642133190450579977017154502541316),(1715,11363464596172743024660),(1716,981899631557910648),(1717,1148538315999994054),(1718,1148550411634417862),(1719,122608969900183),(1722,8302007724501753921695),(1723,7969822190145161576595),(1725,1035950524204638342),(1728,65289927228437014676447380),(1729,8117540284860613075076),(1731,9408924972108614082722),(1738,8486475169636828758150),(1743,3813588059840100953665745196412329075820142596),(1745,2109625641027444592700574591664153),(1746,477902286077402023408285507729),(1748,124523196739434889154707464),(1749,8892393620598513279152),(1751,103367511418528140332621849),(1752,8892344075503443116185),(1754,693273021577870709375000322056),(1755,1085495065357164625),(1756,591805464962424588981524570308),(1758,8302034753247350628505),(1759,69288118900974379831655920396889563142),(1761,968380035106267295),(1762,1148550411030347951),(1763,104465954168995),(1773,113643491687322916674248729),(1774,2454429081983027260142811110367254),(1775,1022566885453503855081363529753),(1776,140203907670238),(1780,1148550411231813822),(1781,131957436235919),(1786,1148548761964232863),(1787,255044967753976253774043537433),(1788,1148550410023739551),(1790,93696104730988573517668377),(1792,1148544913069760719),(1794,119305065381912),(1795,869295894964731967),(1796,8302034753246813757597),(1797,11437553313092724842521),(1798,107599010140683813456879657),(1799,122060287959175),(1800,19608019637851744244579809760379093014),(1803,84628386370167902683971601),(1807,113643491687314119574593577),(1809,1013431976714756256),(1811,8892344074403931463833),(1818,262470492037476332790507159556),(1819,8301904132363334844569),(1820,8892199942722308776081),(1822,36573806464465124410597401),(1823,9408924972660920025260),(1825,6288178384889771512600837054963736),(1827,93091014604860055328464916),(1828,8560302656885554716729),(1829,711654505246302225),(1830,139653412757623),(1831,42207654119992843674162591006764245012),(1833,8744747577974843482260),(1835,119687567288493311217205314),(1837,120959769190533),(1839,11437373172956055117849),(1840,314463369556499307610327195673),(1841,299608087904474107049022824473),(1844,118753497489429),(1846,6004063715513162569001918573912072),(1847,8892344074404938391697),(1853,36573843357952170841579545),(1857,8892402629996791210129),(1858,217903743117077593395873128467),(1859,2089306092919866334079714331009046),(1861,732891938021731965830582009881),(1862,569517707998534876020811677844),(1863,124825391300854247923982358),(1865,93997708987587075187818537),(1866,93091014622876103306788905),(1867,93089354384378223936118804),(1873,32702415023542671729326757736682542253991788879876),(1875,2150098843603716459575852614696964),(1879,140203907670206),(1880,140202632290487),(1888,1085491219751608480),(1891,130869429986006400537894943),(1892,299612924825390811113144623135),(1894,1013431976714764369),(1896,1148550411030225055),(1897,13134568225872583925796),(1898,13134550211474074664996),(1903,693273021577830175329086578713),(1906,1010191111469124477347149619227),(1911,869299743725289634),(1919,68010047175525681025196180),(1922,716156463525953656),(1924,1013429776952729720),(1925,9408852910118408527992),(1927,1013432525396369528),(1928,1148540514217484408),(1929,648584323548848153),(1931,1035937327917416615),(1932,4503205024969083694547007855313016),(1933,17281748995341499459411999600389816328),(1934,1148550411029774438),(1935,1148541615004549240),(1936,631422266376334270451305169053),(1937,812120101089506725772310814737),(1942,1900388765847086308813239364379504958963490259595811823638),(1943,648584319253864473),(1945,14499438108649850052614),(1948,8523808833),(1949,262474421489161483201370275844),(1951,71939609626716073085943942),(1955,72845455346594921403482248),(1956,131949449257033),(1957,905307647540011128),(1959,1785000614852978234564148115701768),(1960,9408668240540165521570),(1962,8892407130847169839230),(1963,1085495618804056136),(1966,124824800887933254664364063),(1968,1004404982089474194),(1969,72846082535910472508784797),(1972,139652339015799),(1974,1067474072463057044),(1977,68010194857576206630625400),(1980,9371648620259111542805),(1981,131951596871704),(1982,120960775921797),(1985,8117414157133615865989),(1988,15906152580),(1992,114912388489348),(1994,70125999545369695016329352),(1995,8892344075504718176401),(1997,8892344075504718160017),(2003,8191345273908451582099),(2009,2408730955851024605776088851593680351941435428),(2013,8376890210369236453171560085528607),(2014,93997782959210404992327709),(2016,68010268698597898301194268),(2017,11363865452274042462261),(2020,15620214017937585642841472216059789332),(2024,900799098364567561),(2025,3854113441940431132054854849716297),(2026,10367493556174091345942),(2027,215421213909605466986906886161),(2029,13171245515396144726036),(2030,8892393615649570152624),(2031,1148550411634614491),(2032,5679292592766212039651323606720537),(2033,314473343821849064288222109727),(2035,93696436993075874351194137),(2037,93091900341310668878880793),(2038,900803496478711895),(2039,15620214017937585642841472216462467092),(2040,1013430876397641881),(2042,13135149190224514719780),(2043,702645114888167556),(2044,1148539963052490914),(2047,1085494517682479280),(2050,419244659091684385648993636306530573893638),(2053,8560262142083443753095),(2056,2454463747326441646688199405412374),(2058,812120101569158100485778120709),(2059,103366958029716727928135687),(2062,1148550411634352311),(2063,140202833797270),(2065,905324690440110213),(2066,123709958054086),(2069,17281748995341499459412004548661944342),(2074,819738703185780789),(2078,1148541614736023735),(2087,693273020434064476669653205009),(2092,84628054252200188107210757),(2095,72846082535909921343643801),(2097,874017103607254634468232208422),(2098,4847753417934376430722469719490582),(2099,7895918115861831000198),(2100,11363464595622852763668),(2101,17281748935912820717339926705188552712),(2108,7637744768020833730696),(2109,62569032400989367489888392),(2112,16948995741288587545664319651470950404),(2113,7121271975400181121186),(2114,6936696433976968110220),(2115,93091900048575592447320089),(2119,1013431975908974737),(2122,16107962488),(2125,8892375597402568597640),(2128,1941645),(2129,72240992360230262313984140),(2132,13134536689678197006341),(2136,8892344074403931758751),(2140,103366625961301252495368217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520914 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72043ca331c6d 0x2de008801b002e 0x2da0bcc2551aa9 0x5ee27d85fb135a) (w 0x2a3c48a8feb1275 0x1bb4472870e8333 0x24ac05b419d8aa2 0x3b041ef83ff03e6)) (q (w 0x9b464480f7010e 0x172c0238a3304b6 0x4e44f941a186c6 0x27f448289ed13ea) (w 0x1d0c0c0875b0df2 0x40d401781399fda 0x24016806d0342 0xaa0d1c155066a))) (q (q (w 0x7341f383ff05e6 0xdc447d883f173e 0x25ac1c28945159a 0xdac3ad890d090a) (w 0xae5a488610d86 0x24d40d6c2551a09 0x1af452a89811fd6 0x3fb401683630056)) (q (w 0x22fc3d68823116a 0x1b6c6e285f11582 0x37a405b86190ede 0x662015c00900da) (w 0x37140158991035a 0xb41b180b70c32 0x1eb4004806d1bd2 0x3fac49a402b917e)))) (q (q (q (w 0x25142428a55121a 0x243b781790db6 0x72e7f6806d005a 0x293448680251e75) (w 0x16342c784850ade 0x1f4c0e58601166e 0x22d443088bf0f5a 0x13cc1b58fed0e86)) (q (w 0x3c84166884a804b 0x15cc22b845511de 0x24540cc895b04aa 0x23ec0128a4b1322) (w 0xac2fb855b03aa 0x1d0c45f87ad0346 0x3fb41b183350302 0x68481a8155005e))) (q (q (w 0x2924004802d00da 0x180462c892c804b 0x1a9c3d281111cf6 0x21847218e5f071e) (w 0x1d0c45f88b51046 0x3fb419a875b0012 0x100481a8155005e 0x13ba015c02d0852)) (q (w 0x24544ad88ef0102 0x292401541119496 0xb403681a1004a 0x2da012c0470012) (w 0x172c12d8ec112ba 0xb403681390347 0x940ef8c49005e 0x4e60aa83350012))))) (q (q (q (q (w 0x72e48a89551219 0x7045cf840912b5 0x2a3c5438a4b0332 0x1b6c0e58e3d1cbe) (w 0x1eb441186190ede 0x1d0c45a8b49117e 0x1b46f481a31fda 0x240ef8c49005a)) (q (w 0x256c57881c08333 0x2a3c5438a4b122a 0x156c0ea88fb175a 0x4e40cc80b70bee) (w 0x22fc45a88230f5a 0x37a40d18fed0e86 0xcd4017806d005a 0x312400481df02aa))) (q (q (w 0x6740d140b7804a 0x2dc175802b06ba 0x3124036802d0012 0xfa012c047004a) (w 0x4600d80170022 0xd8c66d8be10aa2 0x5e3738fdf0d5e 0x84200dc55b0255)) (q (w 0x264c008402b8b96 0x3abc175835d0036 0x240128fdf0dce 0x72012c06d005a) (w 0x1e8205bc00f002a 0x1dc26e84bd00de 0x221c30886131082 0x121462f8fd3128a)))) (q (q (q (w 0x23e446b8ae91226 0x1be1328917122a 0x404466b808111b1 0x5fc082806f077e) (w 0xa942c1846900df 0x2fd47a88ff70516 0xbc31c8a1d0276 0x108c1e48dc7066a)) (q (w 0x24016825d043e 0xa2c152806e820b 0x11a41ce8c3f0276 0x414369830f0a26) (w 0x13cc37c80070c72 0xcd4017855b03aa 0x97410f8dc71ec6 0x68c1e481530c8e))) (q (q (w 0x108c6f480110bee 0x318c004802d207a 0xf2422884571492 0x33401781a31fda) (w 0x108c0368de9008e 0x1be004802d004a 0x256a05bc019016d 0x6b448a893b1cf6)) (q (w 0x2436d86ef1072 0x18043b580b7005a 0x22d44308b491d62 0x1c0378c491c3e) (w 0xcd42fb81d50df2 0x33401781a31fda 0x37a4008855b008e 0x94211806d207a)))))) (q (q (q (q (q (w 0x442037c009005a 0xa2c41c83a10276 0x18043e988611692 0x1b6c45f88b5107a) (w 0x312470f89871ff2 0xd9c1ae8d2103be 0x2dc037833b06c6 0x75401783351fda)) (q (w 0x11c2fb80cd0346 0x442ad86f9000e 0x9481e84231bd2 0x3abc0368009005a) (w 0x1b401680250846 0x295c3b98a54804b 0x104c4df406f804a 0x2ab454789fd12c6))) (q (q (w 0xf9c69288f4820b 0x484727833312c6 0x247c4a08e0b06d6 0x1b40168aad13fa) (w 0x22fc3e9882300de 0x947268a490e86 0x3fac4a14111a06a 0x4443b989ff1242)) (q (w 0x29243a188bf0f5a 0x44681a80251c9a 0x2a3c48f848501ad 0x23dc2428f2281af) (w 0x35c3b98a911242 0x3e6c2de8539005e 0x4442fc8c591c12 0x243a188bd1092)))) (q (q (q (w 0x3934037806d005a 0x35e81a8a49004a 0x185c095cec10021 0x27f209cc5bd0c3a) (w 0x5346324153830e 0x54c3b989ff1522 0x18044308139005e 0x44406b88b504aa)) (q (w 0x21c62385b91bb6 0x94726806f0012 0xb403683631492 0x15442f8801082a7) (w 0x96c0158ec10ca2 0x307c008402b8b96 0x16f412588fd0922 0x1dcc4fb896482ab))) (q (q (w 0x311c524806f027e 0x1dcc353413f804a 0x5540178e5f13fa 0x22fc411813f03f2) (w 0x2462385b91bb6 0x3934037806d005a 0x4fe2008a49004a 0x4ec3d68fc30361)) (q (w 0xeac0028ddd117e 0x4fc2dc80d682ff 0xb4004802b188e 0x35e037802500da) (w 0x2a3c4df875f1071 0x2d2c3ed4199955a 0x6643b98a91090a 0x22d441188611692))))) (q (q (q (q (w 0x942d68005117e 0x311a0ccca4900de 0x95412d81110b72 0x54c0cc802f0272) (w 0x1bc036802d0012 0x35c3008025083e 0x3dc1f3817e8223 0x16b40cc83631466)) (q (w 0x172c12d8139005e 0x18040888401027e 0x1b4016800901ae 0x9420f8a4900de) (w 0x2c04840d7808e 0xf2c22b885d06c6 0x215c42f409190a6 0x172c12d88530796))) (q (q (w 0x55c5e889328223 0x20e42c686e10276 0x22d43d688611692 0x4440ef8e1f117e) (w 0x3bbc21082f312c6 0x31ec2d684850122 0x30c4300802f07ce 0x96c1e9802b0fde)) (q (w 0x18e448f85cb0796 0x1bc036802d0012 0x35c1c08a491c9a 0x28f40128aad016e) (w 0x8a09cca8f1536 0x1084188830f2146 0x30ec22b84191dde 0xccc47a825d0ace)))) (q (q (q (w 0xd8c1e48f631282 0x20ac0954023816e 0x1c2a095c5bd183e 0x2410f82550b02) (w 0x9d4238413f805a 0x20d407982e11a72 0x1374427885b1362 0x28fc42a84f50a2e)) (q (w 0x4ac01784850c1e 0x21240118085027e 0x1f4c3fe88611692 0x376c45f88b5117a) (w 0x2a3c09c85b9077e 0x18e45568a3d1536 0x1b437c802d0012 0x29240128e4d00de))) (q (q (w 0x2f441bc402381ae 0x1f6c2c687250276 0x22fc45a87ad10c2 0xbc2d684851c3e) (w 0x4441ad860103be 0xf2c12d802b1252 0x2449088b90b96 0x1bc03686f9005a)) (q (w 0x2a4406b83811c9a 0x3ce01280230ee6 0x115c0178e7b0d4d 0xccc47b825d0256) (w 0xd8c1e48f631286 0xe04036802d0012 0x8c3b980b701ae 0x376c45f87d3077e))))))) (q (q (q (q (q (q (w 0x1bc07985b91492 0x367a06bc0251c9a 0x1f6c392856f11c6 0x1c7c17e87588273) (w 0x250c1fa8ad7210e 0x180432981eb0bca 0x13d429c85170272 0xbc2428a3f10aa)) (q (w 0x1b437c80090256 0x1dcc5488a9f1482 0x22fc3d683bf0046 0x2d2443088b7118e) (w 0x376c45e8849116a 0x1bc07985b91492 0x54e06b80251c9a 0x87c12a8f790e15))) (q (q (w 0x1dcc07980d702a6 0x1bc01680090046 0x11c52480251c9a 0x100463e817e8047) (w 0x44404383e7083e 0x941b18a3301ee 0x16b401586010b96 0xb412d812b005e)) (q (w 0x35e037800900da 0x3ce24886250021 0xcec6a0806b1cd9 0xf2c0ef845710ba) (w 0x19820a9c25b10a6 0x3a5423587230da2 0xbcc541827711ba 0x30c41f381531dde)))) (q (q (q (w 0x44fe88930796 0x218407989631fc6 0x22d43fe87ad10fa 0x1aac70f88bf116e) (w 0xbc2d680d703be 0xac0958ec10c02 0x1be455685cb0e52 0x8c333806f00da)) (q (w 0x94623825b016e 0x42000c009005a 0x96c60f8c2304fe 0xb445a7808681af) (w 0xd8c51980f70222 0xac76080f30d5e 0x250a0abc25b0b96 0xc0218049109a))) (q (q (w 0x2bc40ad8b37081e 0x1aac0ef8a9f1d92 0x218445f87ad1046 0xe2d68e1f116a) (w 0x17c43218f550e19 0x1b3c1888a8504d6 0x54c1fa8c311dde 0xc4ff88b90796)) (q (w 0x387c45f88b70ffa 0x25940ab81df0d56 0xbc7b480f30b5a 0x4ac760803b0c02) (w 0x43b985cb0056 0x241328c4704b6 0x9403686f9005a 0x605b802300de))))) (q (q (q (q (w 0x724094864b0f69 0x18e40c380050ec2 0x1b4016843b0012 0x1bc2dc80230cce) (w 0xbc0128aad077e 0x4ac63e80038002 0x2a82002c06d0012 0x25040a284130242)) (q (w 0x1410f825515b6 0xb421d80090c72 0x1ca403780010b72 0x3352002c025155a) (w 0x61409089630442 0xb4415c806b1282 0xf2415384c71ec6 0x1abc1b1800513fa))) (q (q (w 0x8c036802d0012 0xefc03785b9016e 0x9455687290002 0x121c31a8c32800b) (w 0x185485c8b15146a 0xefc0118667028e 0x1f4c0178085147a 0x22d443088bf0ffa)) (q (w 0x4ac00185b91c3e 0x2ab43948001027e 0x1aac004806d004a 0xce2021c06f000a) (w 0x6b437582ad01ca 0x2a0a024c421016e 0x25040908e97009e 0x4ac54d8a3d0092)))) (q (q (q (w 0x3964fe88bf0f5a 0x258c072845b1505 0x22fc00187fd0086 0x21409f8e1f0256) (w 0x2ab439480050d56 0x94036802d0012 0xefc03785b90046 0x278422a40038002)) (q (w 0x2b5c200894308ae 0x2dc41187ad1cbe 0x161b583630d5e 0x2aec08f828b0711) (w 0x3fac100880f00d6 0x376a021c36b077e 0xbc00288bf1486 0x1bc2dc80090256))) (q (q (w 0xc3b98001077e 0x3324016806d0046 0x278a002c025083e 0x9744a188f70102) (w 0x107c1b5800504aa 0x16e4012802d0012 0x1dcc00083bf00de 0x8847a740058006)) (q (w 0x6141fa812112ca 0xb44035894304e2 0xf24153829f1ec6 0x243578363000a) (w 0x8c012806d005a 0xefc03785b9016e 0x1600187730002 0x15cc4fb8d011c0d)))))) (q (q (q (q (q (w 0x250c12a8b9312ca 0xdac45f87ad15ae 0x332420f82b71c3e 0x1b437c802d0012) (w 0x16e40c480b7004a 0xc3b98001077e 0x39603780050d56 0x121c61982771509)) (q (w 0x23dc7cd86010b1a 0x2c540c9829d0236 0x1242fc8965028e 0xefc0118667005a) (w 0x1aac00187731482 0xbc0728381010a 0x218445f87fd0fa6 0x4ac7b48e1f116a))) (q (q (w 0x16e4012800900da 0x8e002806f0002 0x48474b804f1509 0x22fc3d680231286) (w 0x240958f691c3e 0x29041df85b900da 0x940018773153e 0x403780050d56)) (q (w 0x2592011c0e50702 0xa742fc811701ba 0xccc09d89430326 0x22fc14587d30742) (w 0x4ac7b48e1f107a 0xcec1ae8d011dde 0x1be401680090046 0x16e405b802500da)))) (q (q (q (w 0x1aac0018773077e 0x40378005010a 0x1c6466a402381ca 0x250c47b812113c6) (w 0x8c10f825504ba 0x1dcc00286ab010a 0x42dc83bf0006 0x1bc012802d0012)) (q (w 0x17c41724001808e 0xe2e486550ca2 0xc31186190021 0x400480058af6) (w 0x110429880108047 0x1c3c2e4857b0006 0x1584016828506c6 0x960008009134e))) (q (q (w 0x4145478fbd1505 0x161c01e404f9282 0x2a7c5428a9107ea 0x1ab40278773099a) (w 0x3cc00885311716 0xc1a4802f0882 0x9406985c90af6 0x604664841f0756)) (q (w 0x269c5dd8561000e 0xb421d80090046 0x39ea011c0010956 0x1e044b18941185e) (w 0x12ac21d82cb1ef6 0x8c12d824b04aa 0x4069802f005a 0x18644d940258012))))) (q (q (q (q (w 0x36e423980110be2 0xa141b182db0e1e 0x1724012856113b2 0x4016800901a6) (w 0x39ec496403d816e 0x244a027c905129a 0x1b647c891502be 0x16c471e90111275)) (q (w 0x25dc02788fb00da 0x1be44ec872d000e 0x77c0698025005e 0x2dc00084ab007a) (w 0x96c1258255043e 0x96004802d0046 0x2ab44b18e611281 0xa141b18042807b))) (q (q (w 0xec4a1877f134e 0xbc2d8803d0ee6 0x2eec003841f01a6 0x96c62380010956) (w 0x2401182550496 0x398c13b8025005a 0x1dcc4b28943150a 0x34c01785b1007a)) (q (w 0x2eec6238007083e 0x954125825b004a 0x12ac01680090046 0x18da000c0470002) (w 0x11045c580f30a62 0x72003cec10caa 0xb62004c08f0136 0x100a011c307061a)))) (q (q (q (w 0x2912012c39f0502 0x1d3c08080c301be 0x15742a98a44805b 0x3e9c47f402d805a) (w 0xbe27484e3094a 0xee6f4862b0021 0x640078015007d 0x287401282d8801f)) (q (w 0x49c0498c04802b 0xd2c2eb40198846 0x4201ec25508ae 0x10a420e862b139e) (w 0x5bc00a404385b6 0x561e480a500ce 0x15a2027c2ff1ac9 0x40c83c83150a06))) (q (q (w 0x19e4008406d8182 0x2f84037c6e70606 0x23e1b186e70d5e 0x24e37386270ed1) (w 0x10dc070834d0671 0x25205bc6f30546 0xca204ac25b0b86 0x108c23040df815a)) (q (w 0x3961458a5a81c3 0x3ce04285a70271 0x416046809710ed 0x25c0f781c50039) (w 0x212c2fe80c3011a 0x1645e5401d86ca 0x13c422f405980be 0x83202fc5bd01a6)))))))) (q (q (q (q (q (q (q (w 0x8e4602408d826a 0x9342c184170a12 0x4cc084800f0266 0x29484d41098bfa) (w 0xa9c3404129850a 0x2a343438a80827f 0x4b44a38b2e82a7 0x27045b6897882af)) (q (w 0x16fc4988cab09ae 0x3f6c4c1415f801e 0x1a8c540417f84ee 0xde01b88828303) (w 0x6162a9855d0021 0x1e246398de100b5 0x3ce4555861f1552 0x29d42de80d30bca))) (q (q (w 0x2ec597405b94c6 0x4141299079005a 0x40c0618010805b 0x4141298f09005a) (w 0x27340cd8010805b 0x93c09541878482 0x447ef88988333 0x118c63985610ab6)) (q (w 0x5761f9815c833b 0x68e24084890661 0x384459681db06f1 0x382c0a28413103a) (w 0x716090836b0e6a 0x106a0e4cd3114e9 0x2e4c4f08455177a 0x36a0e5c00f047e)))) (q (q (q (w 0x3c11f855f0186 0xfe47b081ee81b7 0x341288f830176 0x1d547a740bb826e) (w 0x49c01781f4839b 0x346c17383fb018e 0x2c006808f190e 0x68c408400b801e)) (q (w 0x5143aa85471782 0x1c04602812713f6 0x2c05d88f31fa2 0x17ac51c8a97026e) (w 0x25841168d610bce 0x2a04345891d190e 0x17b449f815f14a6 0x2a342f28a751552))) (q (q (w 0x7245559095011e 0x2e007805b142a 0x2a841f5840f163d 0x51426e87c11022) (w 0x25e410980e6801b 0x1acc0318e39092a 0x1ac0408fd104a2 0x145429d84811782)) (q (w 0x51439c845d001a 0xfec09389fb06d6 0xd8c51c8a9705e6 0x23c5468d6114a6) (w 0x3c6438961045a 0x1f041f98810805f 0x360a284dd001a 0x20603586b31fa1))))) (q (q (q (q (w 0x34240853b1781 0xdac0a2873908ba 0x2cd450e40c7845a 0x20406389fb0792) (w 0x2c0178d1b121e 0x179c2f58a39152e 0x321c4b0891d1ac2 0x57c5298a810d16)) (q (w 0x29d455485ed127e 0x42540478a8d0bca 0x16c50a81c91556 0x644fd400b801e) (w 0x23c00583a30752 0x247402d8a15212a 0x29d455485ed127e 0x2e00781c91556))) (q (q (w 0x2a044e88eb113f5 0x57c529891d152e 0x2a32017cc8712c2 0x210c67340c79d5e) (w 0x1d4406381a31da6 0x27440e689fb0846 0x28e454b8a8104ee 0x2146b085e70bd6)) (q (w 0x8b42f2815f14a6 0x16c50a8c8712c2 0x2b2063c5ed127e 0x1acc06180ff00ae) (w 0x23cc12883670176 0x243c06385390a8e 0x16c50a8c87005e 0x1fdc669815f14a6)))) (q (q (q (w 0x17b449f891d0016 0x29d455481c91556 0x361c5f0402f8bca 0x1a5c54686e700de) (w 0x57c529802f0d0a 0x724555800b19a6 0x285455485ed127e 0x3c02d85e514ea)) (q (w 0x28847fb80d08017 0x407c6008af30c9a 0x187c2f280d30b7a 0xbe005805b142a) (w 0x187c01782551c45 0x16c50a85e5196e 0xf24228402f8016 0x73c0f2817d0832))) (q (q (w 0x310470785e30226 0x19340f6855b12f2 0x17942de81550256 0x16c50a83630016) (w 0xf247b14057805e 0x954095406f801e 0x28540058057015b 0x1eca02bc02f00b6)) (q (w 0x319c56e8765082a 0xdb45a488cf0fc2 0x65c4f1827b0f92 0xfd409087451e9e) (w 0xbfa05dc7310442 0xf5c3e587e110fa 0x4ec1ff818d018f 0x6c7778b5d08a2)))))) (q (q (q (q (q (w 0x3c32c84f30db6 0x197c2568adc81a3 0x1f2c3e4887d1692 0x1682073c68b0cb2) (w 0x4ec093cd951816 0x1d4406880e7031a 0x7144fd83c90176 0x18041b18a39152e)) (q (w 0x8842f4812109e6 0x3f44479862112c2 0x2aa449f85bd1cde 0x1cc448e84ab0bca) (w 0x2a04546868b1556 0xbc00580570c82 0x63a05dc05b142a 0x114409d83ff018e))) (q (q (w 0x1b6c00d8eef16ba 0x6e007865909e6 0x1d9414584010735 0x1f245a488cf18ce) (w 0x1d1400d818f0e62 0x6ec02687a08037 0x2d2410382090ce2 0x220c43d875f0fba)) (q (w 0x1b7c3f084dd05fe 0x1482026c6590e62 0x12b420a8b1f01b2 0xbfc32f87650966) (w 0x222c444887d11a6 0x6c0268c67110e 0xa2c15082f107ae 0x144c16786c50da6)))) (q (q (q (w 0x11e449b80390066 0x4ec59a801f1efa 0xe8c1d489fb024e 0x1cc432c868b0176) (w 0xd8c51c8a97151a 0x13cc3008aab0e8a 0x4843208a810ab6 0x18844b082210bd2)) (q (w 0x39bc7e888f300ae 0x2854554893f0b7a 0x2c2f2802f00b6 0x6e007891d0956) (w 0x3c1e482a72105 0x27ec1d481c4809b 0x1abc38886d3009a 0x247449f82210036))) (q (q (w 0x2aac02d8a1506c6 0x156c31089610c02 0x2c01780570c82 0x16c50a802f015a) (w 0x187c02f401b8016 0xbc005801b009b 0x9dc5128cb08037 0x306c3248a8111ca)) (q (w 0x1fdc554891d151a 0x7b40ce812b127e 0x9ac3e540578b7a 0x4ec540818d0d46) (w 0x294c04287f71882 0x16f448e893f0242 0x2c4236803080bf 0x63409e81431866))))) (q (q (q (q (w 0x421c3e587f5102a 0x604540827704d6 0x199c02f8601038a 0x87c55588f300ae) (w 0x4ac0ce8e6f12c2 0x4841fa85bd02aa 0x2aa451c85e5127e 0x294c00d80850fee)) (q (w 0x16c50a802f01a6 0xbc056891d0016 0x2e005805b142a 0x6dc0d881630011) (w 0x6e005805b15ce 0x26744c18757006d 0x396c5998cf2805f 0x30143808c8a8063))) (q (q (w 0xbc5468031082e 0x2a0400d87871546 0x1f42c189fb08d2 0x24fc7028133049a) (w 0x161453a8aa90bda 0x285400581890bca 0x227a017c00f00b6 0x6c2e281d710ae)) (q (w 0xbc12d85c515ce 0x6e02d8a150016 0x27ec013c0271501 0x5ec546835b1556) (w 0x96c2e2813502ae 0x34c1fa801b03be 0x16c50a800b1552 0x4ac5514031805e)))) (q (q (q (w 0x9dc40a88810cca 0xdac5408e950d46 0x36042c189fb08d2 0xfd40698a530062) (w 0x2aa412d85c50bca 0x77c02d8a150016 0x35a018c02f0036 0x9dc37f40378b8a)) (q (w 0xf9c3548a811d2a 0x1f1420b8a5308d2 0x96c2f2813301a6 0xdac00d81df1552) (w 0x2a8c2e2807d13f6 0xbc018893f006e 0x2e005805b142a 0x1b4c12380411fa1))) (q (q (w 0x18ac0dc89790432 0x18c42148df9083a 0x1eac4b0819703ba 0x205c09d81450fa2) (w 0x1ddc56b84ed1556 0xd8c0058aa907ea 0xdac49f8121046e 0x22200dc00f0752)) (q (w 0x6340108d650166 0xa5c14c84090376 0x37f40ee81e1028a 0x1f443d589611a06) (w 0x203c40b80431576 0xfd43bb8ad71556 0x35842da82851552 0xdac1d487390036))))))) (q (q (q (q (q (q (w 0xd8c51c8a970016 0x3c49f8121046e 0x861e48dc28037 0x8542af80bf01f9) (w 0x25c758802f921e 0x174130839d166a 0x1ddc55581490846 0x2aa41e483630042)) (q (w 0x29d4546801b13f6 0x33d200dd095123a 0x29d400d8021811e 0x17d4008401ba12a) (w 0xb345f040318bfa 0x321c64540418d66 0x200a021caa914ea 0x18fa02bc3eb07e6))) (q (q (w 0x3f442a380f5040a 0x16e479822d14a6 0x271426b85fd0021 0x17e00785bf02be) (w 0x1ea4405834700b6 0x103c3dd88791c72 0xfcc3e787d30802 0x64455083e707d6)) (q (w 0x10ec54b800b1022 0x51411683a90df2 0x2aac0478a8d0e72 0x15c5bd407d8eee) (w 0x16c207834705ea 0x2aec3dd88791bfa 0x1f243e787d3165a 0x2a5c4798e170f96)))) (q (q (q (w 0x16e52981450752 0x37143778041121d 0xd8c71c8457180a 0x168a020c00f04a2) (w 0x284c273890f210a 0x2ac41fd80c100c6 0x203402d82510082 0x294c22e8f330f32)) (q (w 0x45c091811b00be 0x10ec51c800b00fa 0xea41b583630df2 0x23c5468739045a) (w 0x3c4b087771556 0x10402f8d608083 0x247402187771556 0x2aa400d909514ea))) (q (q (w 0xf2404780188083 0x1044fd8c8b001e 0x29d484a801b1552 0x645318a148033) (w 0x31fc843401994ea 0x1f2c5968aa90037 0x8dc5298085032e 0x13cc23740418242)) (q (w 0x2a34487883b1306 0x42c6968ccd0f42 0x6440ee85650276 0x22043e887ab11e6) (w 0x205c035807f00e2 0x421c7a78b05102a 0x2c2df8a8104ee 0xfd425581211472))))) (q (q (q (q (w 0x10455487771556 0x8dc84a80190fee 0x10648e893f14ea 0xd7436980a71519) (w 0x338c4fd8d2f12f2 0x333c318862b083a 0x10e0078a810852 0x358c0fe833d01e9)) (q (w 0x6f403f80b1031a 0xafc014828e80b7 0x1964346817f05fe 0x63409d8cf3151a) (w 0x2a0413b8a39152e 0x1edc05c8ed28053 0x1c46968793151a 0x1594014806b00f2))) (q (q (w 0x6f40dd805b11e6 0x7740f0804312c2 0x1e5444087d10f56 0x205c6558b490f76) (w 0x421c555880f102a 0x285455483f50eee 0x1fdc51c8a970016 0x24fc0908237212a)) (q (w 0x2a0413b863d0b4a 0x247453a80411ac2 0xa653a8a630032 0x1a8c7a787531185) (w 0x2cb443e8a8104ee 0x35843fb81970f96 0x8b400c8a53010a 0x1ddc5558c8712c2)))) (q (q (q (w 0x12fa020ca75123a 0x200c2a3879900a6 0x34e44608d1f1986 0x1e544238341062e) (w 0x2143e587cf165a 0x18fa021c6a304ee 0x1ef443a80f50406 0x14e2a38d390ff6)) (q (w 0x18fc23586050345 0x21d46198851097e 0x205440b8795108e 0x151c029833d0682) (w 0x9dc08d822d010a 0x358c0a189d10d46 0x126c71c40538246 0x10c143805311e6))) (q (q (w 0x2a044e889fb0846 0x8b402081230236 0x1ddc5558c8712c2 0x28e454b800b1552) (w 0x425437c80190fee 0x29d46b08a530052 0x298c0078a15123a 0x17c67a401994ea)) (q (w 0xa484a804194ea 0x3c2432b40198032 0x16f4025882b0cd6 0x108c066402984ba) (w 0x2d0c6b340438cc6 0x12e1fa81210752 0x4ec025804313f5 0x3f4480f8c071c96)))))) (q (q (q (q (q (w 0x1dd40148aab11e6 0x2a8c00c8aa9123a 0x16f462c4043927e 0x10c3ba8aab0c3e) (w 0x2a8c00c8a151552 0x12c60089fa8087 0x316409d893f1c96 0x23cc30f8c87203e)) (q (w 0x16f43ba80291556 0x21455180191552 0x2854021891d14a6 0x14e0078ab08087) (w 0x301202fc00f05e1 0x3c60b4063801e 0x1e6007843280e3 0x2d9a03ec00f1861))) (q (q (w 0x3c61d408f801e 0x29e0078bea812f 0x346a05cc00f12e5 0x3c69f40bb801e) (w 0x31e0078d86817f 0x3022066c00f1b49 0x3c77740d1801e 0x39e0078f2081af)) (q (w 0x322207ac00f20bd 0x3c42240fd801e 0x4de00786ce8217 0x2e4a09ec00f1ff1) (w 0x3c06e4143801e 0x55e00784a681bb 0x27820afc00f13b1 0x3c262417d801e)))) (q (q (q (w 0x56007801482ff 0xf20a7c00f029d 0x3c0d6403d801e 0x68e0078b30833b) (w 0x3d420d6c00f07a5 0x1fc4f2400f801e 0x5160a2804a838b 0x10e00c80d30085)) (q (w 0x4aa026c04d1555 0x10c31c8e0b15c2 0xdac56b880f1576 0x24741d480191552) (w 0x7360218019009a 0x10c0e680ad127d 0x3922056c019142a 0x1c420e6c6af054e))) (q (q (w 0x76609386d30d5e 0x15fc25d866b1d99 0x1d64362865d0cb6 0x2cb4463884706fe) (w 0x63454087cb0f9e 0x3104812813b08fa 0x48452983630016 0x27ec037893f07ea)) (q (w 0x87c2de8aa9015a 0x10c0148fd10256 0x76e48e8019142a 0x78e241853d1001) (w 0x7fc0598bf1124e 0x7740f0875f082a 0x1f64596807707ee 0x6343e587d30f9a))))) (q (q (q (q (w 0x2d720f2c3f50242 0x2a040f2813b03b2 0x1804320864909e6 0x87c4798fd103b6) (w 0x554095802912c2 0x28e454b800b0b7a 0xf245298363123a 0x2b44fd806f127e)) (q (w 0x285455487450086 0x14d474141d98032 0xc3c188874f01fe 0x25c22b842101ae) (w 0x19b204bc56704ba 0x1f745a48c290eba 0x114446688c50802 0x294434d875905e6))) (q (q (w 0x193426f857f0d8a 0x129439886590d16 0x7345408a8d05de 0x342c09d847d003e) (w 0x2a5c62090251c1e 0x1bc49f8a531472 0xd8c1e4809711e6 0x10ac4b08aa90e8a)) (q (w 0x78c3cf40ff8b7a 0x6ec059880717e2 0x1d7c206841503fe 0x1dc1fb81dd03c2) (w 0x1f2c3e987cd0fb2 0x21fc16a41db87ea 0x1d6446288cb1692 0x144c16786c50516)))) (q (q (q (w 0x24dc23c80390066 0x19643458b351efa 0x2c54681270e62 0x1d1449f83f514a6) (w 0x2a2019c0190b7a 0x16f42638cb9039a 0x4ec0ed818e8073 0x2a0401c81270066)) (q (w 0x206c320864909e6 0x16f409580ff0c02 0x294c51c8a970016 0x3f4455483f50242) (w 0xf2404b88f30466 0x2474037893f06c6 0x27ec0ec842b12c2 0x6450a8043015a))) (q (q (w 0x34c0218019009a 0x3c402d40338032 0x1f443d581dd03c2 0x421c40a88170f76) (w 0x4840428277167e 0x23cc49f8a8107ea 0xa44b0821f04aa 0x2a5c00581550256)) (q (w 0x10c554891d1472 0xcc3fb8019142a 0xa600c80d314a6 0x1de401440338c36) (w 0xcc5548019009a 0xa609680088033 0xce1b583a71c8d 0x640c485851c09))))))))) (q (q (q (q (q (q (q (w 0x2aa404a8c528073 0x645518043942a 0x3b52026d0950c36 0x220443a8add02d2) (w 0x203c40a88171692 0x1ce41c8405b8d16 0x81c06c8ee4812b 0xbfc44187dd0412)) (q (w 0xa5c3cf87a1100e 0x19641b580950532 0x1e7c06a8054812b 0x18fc25a8807095a) (w 0x21f443a8ed505fe 0x319c4478887111a 0x47404a840f0706 0x1b6c02d837d16f6))) (q (q (w 0x143402f870d07ae 0x9c414085470a02 0x11e416788f30b06 0x7c09a802f09e6) (w 0x1a2c300890f0012 0x4ec0b18b330cb2 0x365454082b508be 0x2b9c1b181d700ba)) (q (w 0x294c51c8a970016 0x27ec546873906d6 0x16140c48e05142a 0x89c0268aa907ea) (w 0x2aac00c8acf12c2 0x7e49f8a750392 0x3ef423e85631759 0x7c3f38a810c1a)))) (q (q (q (w 0x16147028aa907ea 0x294c49f80190312 0x7e4fd8a8d0e72 0x29d450a80210099) (w 0x2cc0588ea68043 0x69c2868f6c805f 0x95c2af81030e1a 0x20c0178bb480ab)) (q (w 0x1c341888052805f 0x157c02a845708b2 0x6f401788f304ae 0x2d840ee80af0376) (w 0x20543ca8a39152e 0xfd42e988170f56 0xbe11387771556 0x45c757827900a5))) (q (q (w 0xc0c4b08011005e 0x1b9c0638acf1c02 0x381454087771556 0x640c4800b0b0a) (w 0x2aa453a804d127e 0x27ec00f80210fce 0x1b5a005ca1514a6 0x2c00c8aa9065a)) (q (w 0x96c095400b942a 0x13400c8a150016 0x2aaa008ca630017 0x2c55487790ae2) (w 0x640088a750b8a 0x460088a74803f 0x13c45558f390015 0x2e0268011003e))))) (q (q (q (q (w 0x5402e89310569 0xd8c05282d719ea 0x1340c48b0b050a 0x4650a80190016) (w 0x1f9c55483f5004d 0x44546893f13f6 0x2cba00acaab14ea 0x171c045902302e6)) (q (w 0x2c00a83cb02de 0x29d40088a150032 0x10244438050802b 0x1b344df82911b7e) (w 0x3ef434683f50d96 0x2a044b08aa9133a 0x12ac49f8019159e 0x1f9c39c836b0016))) (q (q (w 0x4400a832d13f6 0x2a3453a8019142a 0x29d2008ca7514c6 0x12646b6801599ea) (w 0x34c005804d0022 0x153c05d400b8016 0x3a3448781631666 0x321c12681330212)) (q (w 0x28546988aab0072 0x4254531800b0032 0x104005401194ea 0x32da008d0950022) (w 0x2c008817b006e 0x440cc8a3b0032 0x4406980190016 0x42418189788023)))) (q (q (q (w 0x322c2e086e71c02 0x2aa400c800b0022 0x7e53a9095142a 0x7c010ca6314e9) (w 0x2a8c00c8043003f 0x6400f81990c36 0x1f5c4bc401f8016 0x2c00a86bf1ad6)) (q (w 0x7c24c80190b8e 0x93c4dc40118022 0x7c00c80110016 0x460518f948017) (w 0x23cc7e88233031d 0x23cc7e884ee802b 0x45c0fb87d10182 0x2f644b083fb1042))) (q (q (w 0x100421480531cbe 0xea41b58f2c8033 0xdd4745401f829a 0x2143e987fd0326) (w 0x194c2258184804f 0x2f647e8821f0802 0x263409082011022 0x29940a683a906d6)) (q (w 0x263400c402f8016 0x2c532814d0752 0x24fc12a876d0033 0x484146402f805e) (w 0xe63008eb0806f 0x484603846712c1 0x106005898d14ca 0x29940a38c7f02d5)))))) (q (q (q (q (q (w 0x1fe461940438016 0x136042874d032a 0x1bc40fb850b12f1 0x160c6a1877100c6) (w 0x15611f8b9f0852 0x23a449f8401136d 0x2c532866b0bf2 0x1bc402c823c80b7)) (q (w 0x1b402f8771085e 0x9c41b080b700d6 0xdac1bd83af0326 0x8fc214814d0752) (w 0xadc082907a80b3 0x55c066811303d2 0x8740718bc70436 0x45c02a87c70de2))) (q (q (w 0x1f4470b88f300b2 0x8fc40e8821165a 0x182c4b0801f0852 0x2a8c54b8a750ba2) (w 0x26345298a150eb6 0x5341d48d13196e 0x2c532891d13f6 0xfd449f83f307ce)) (q (w 0xc5200fc6011552 0x157406082710daa 0x8a459688f306f6 0x2a844b08355103a) (w 0x100421480531cbe 0xea41b58d130eda 0x2c53289fb029a 0x70202ac5f91c12)))) (q (q (q (w 0xebc3e587c9165a 0x2c5328a9700aa 0x1f44277405593f6 0x30441088f31fa2) (w 0x10a40298e5f12c2 0x7dc28280f90802 0x9547048055022e 0x32dc300801f0bf2)) (q (w 0xea44c68a53142a 0x299448e89fb029a 0x24fc1f583e70016 0x3200fcaa907ea) (w 0x1d3435b856f08fe 0x23cc7e88229158a 0x26345298a971472 0x27ec0a683a91a26))) (q (q (w 0x189c4b0800b14ca 0xb202ccf1f09e6 0x284c09782b706c2 0x186478f8059014e) (w 0xb612a8cb7123a 0x25840608f2f1c21 0x3e4200842900a6 0x7c40fb81b90a0a)) (q (w 0xb402a8e09022e 0x13202ac5f904aa 0x46c1ba8a131e5e 0xba036c1170246) (w 0x2474300801f00b6 0x2a345548a15196e 0x27ec551847514ea 0xa8c3a78f3e803f))))) (q (q (q (q (w 0x18c0c586f306a2 0x24fc01680c31502 0x258412e8f09006e 0x188c30c8f1f00b2) (w 0x2a5c02d802f0c4e 0x26345298cb71546 0x299448e89fb029a 0x15449f402d8016)) (q (w 0xb41f383f507d6 0x294c50a8cb7003e 0x29d45468aa9131a 0xdac6898aa308ea) (w 0x24744fd814d0752 0x26200fc00b14ca 0x18c22380df0de6 0x23cc7848a130186))) (q (q (w 0x2a0413b804d0452 0x45c091811b0192 0x301c4b081470086 0x10449f817f04aa) (w 0x2c4c68a651472 0x40f42118381151a 0x247404287f7196e 0xb65298aa30d52)) (q (w 0x2c4c688eb1501 0x21a4563806d14a6 0x258419d8147004e 0x24fc12a8c0708aa) (w 0xe401683e707ea 0x28e433187f70d52 0xe0448e898d14a6 0x2a3421180f911d2)))) (q (q (q (w 0x299423a8a75196e 0x285400f8aa30016 0x79c63d401f9552 0x60c22a8549017a) (w 0x86c1a588410226 0x37ac37a8945164e 0x7546fa87270db6 0x26344b08ae10852)) (q (w 0x2a8c34884850cce 0x24744fd8bab029a 0x2c532801f14a6 0x9e50a8cb714ea) (w 0x1c9c22a83610ad9 0x25144078ad6805b 0x37d42fc86db127e 0x32dc4b080270852))) (q (q (w 0x1214554898d142a 0xdac529801f0d22 0x24744fd814d0752 0x2c532847514ea) (w 0xc2c37a402f9546 0x7ac00c87270ede 0xdc49f82550bf2 0x29940a68667131a)) (q (w 0x9a425f40198016 0x2ec441088410f46 0x150401684011cbe 0x2c7c12a81eb09e6) (w 0xfac1f98057127e 0x184c00c83e707ea 0x28e4300802f0c22 0x2aa450a8cb7152e))))))) (q (q (q (q (q (q (w 0x368c14b8bab029a 0x24741d48485131a 0x27ec00f8a530d22 0x2c532847514ea) (w 0x189c01340199546 0x24fc2fc8cb712c2 0x289c43487ad15ae 0x263400f814d0032)) (q (w 0xdac554891d0752 0x299423a8a7513f6 0x2a02013caa30016 0x2bc4401802d84f6) (w 0x2dec08d8799004e 0x94422a83e720d2 0x1524200893f06c2 0x211c72f8b1515ae))) (q (q (w 0x219441187d30f5a 0x28e400c8a2710d2 0xdac5548a15152e 0xa5c2468bab029a) (w 0x2994242898d1b46 0x1a4448e83a90016 0x27ec00f8a531546 0xe8c81583c88033)) (q (w 0xbe7588a14804f 0x32da020cd391501 0xe6a017c019005e 0x2f54706828b0792) (w 0x219443e888b1502 0x189c4b0863310c6 0x247484a802f0c02 0x7c0058a651552)))) (q (q (q (w 0x642118a531546 0xa0a00cca15196e 0x45c49f80f907ea 0x2d42e48c5914f6) (w 0x29945548019123a 0x7e50a8cb70016 0x1ac03f86b109b5 0x97449f88f30096)) (q (w 0x1724239821f04aa 0x2c532814d000a 0x7c30c8f1f05ca 0x24744fd8cd314ea) (w 0x2aa400c8a15196e 0x1b1c2a6401f951a 0x1a7408b87f711e6 0x2d4331825d1502))) (q (q (w 0x64551891d000a 0x29d400f8a8d1552 0x7e50a8cb719a6 0x2aec440810d009d) (w 0x203c40a88170812 0x12c56b8bd900ea 0x1b7449f88f307ea 0x2b8412a825d022e)) (q (w 0x29d400280b5043e 0x54c540865908ea 0x28545518a971472 0x5341d4836b0cce) (w 0x2c532801f1552 0xbe48e8cb70032 0x11cc26883690791 0x3ac478f8d7b073a))))) (q (q (q (q (w 0x92c12a8bd320ce 0x1405a85c905ca 0x2c6698a75207a 0x108c00f86670032) (w 0x32dc01789fb142a 0x1c9474740198dd2 0x26ec276801f8f92 0x51c1f783b70876)) (q (w 0x41a2017c00b14ca 0x1f245968bb1080a 0x10e1d481930f96 0x12e26f85511ee5) (w 0x156c7878b9d12f1 0x5400f8200809b 0x26345298a651fa2 0x64a027c1210016))) (q (q (w 0xf240428201003e 0x4840278367012e 0x2634529801914ca 0x1f8200fc91d0016) (w 0x57430784bf0a86 0x21844a28847099e 0x1f2c3e487cf165a 0x1a5c04284850326)) (q (w 0x2e5432c906480ab 0x3f043008a8111ca 0x24fc2fc848503f2 0x15e5298a8d0d2e) (w 0x37422a83fb009a 0x28e44798055022e 0x2c4c68a5314ca 0x12c5548a8d123a)))) (q (q (q (w 0x15600c893f0bf2 0x159c69283fb00ad 0x24fc037805506ce 0x27ec2158421003e) (w 0x1d84334838480ab 0x2b5c5ec880f0ebe 0xea41b5812107ea 0x2047878f9a80af)) (q (w 0x3f9c19740599fa2 0x21a432c868b1046 0x3f043008a271502 0x29d4242898d03f2) (w 0x2994529891d088a 0x17e4025804d0016 0x263400c8057127e 0x29d45298485123a))) (q (q (w 0x1540058a65088a 0x2aac2228a7515c2 0x26340fc8a150032 0x29945468aa9123a) (w 0x19ac530404d8016 0x13c48d823714ea 0x64532812107ea 0x24741d4800b131a)) (q (w 0x1c5c00e8f12809f 0x37d4300811714ea 0x2043778ed10086 0x2e7c660897900c6) (w 0xd8c027893f047e 0x24744c683a91756 0x294c0058a65090a 0x7621480191bf2)))))) (q (q (q (q (q (w 0x2cc30386bb0eb1 0x7843018a270e26 0x1f6446388610d16 0x151c3e587c91746) (w 0x28e44798fd1002a 0x294c5328485131a 0x9a027c2370bda 0xe8c34b85930c76)) (q (w 0xd9c12384570292 0x263437c8237009e 0x294c0058a65090a 0x24044bc84f30852) (w 0x247409080191bf2 0x156c0ea402787ea 0x3c4a027cdf90cd6 0x1804597871701b6))) (q (q (w 0x2be404085770746 0x24fc0a18bc50062 0x13c53a85d1004e 0x744fd890112f2) (w 0x1214554804d1bf2 0x645328a8d104a 0x2c4c68a53142a 0xadc357401d923a)) (q (w 0x31c0a18cc101ce 0x261449f84451556 0x24744c6801913f6 0x9e0058a651552) (w 0x9c026d01d19e9 0x9e00e8a150032 0x203c03d87610821 0xfd456b820117b2)))) (q (q (q (w 0x672027c3a906d6 0x2aec3758e5f0802 0x11f414587c90cfa 0x16402189af0326) (w 0x1abc027893f0bf2 0x199c4c68a5306c6 0x344c00c8a651552 0x27ec1d4836b0016)) (q (w 0x50c49f404f923a 0x6404282b70402 0xdac005898d14a6 0x15648e89fb0752) (w 0x15e35783630395 0x5e47cd80cf12f1 0x7da02cc5f90096 0x156c0be87112142))) (q (q (w 0x17e402b80591e1e 0x45c090893f0286 0x643578363123a 0x5c0278aaa80af) (w 0x64554805500ae 0x2aa400d891c809f 0x18202ac7cb165a 0x2fc06e804b0f2e)) (q (w 0x2c02485f906ce 0x48402a81928093 0x9bc0428049127e 0x2b8402784210856) (w 0x6400e802714ea 0x263452981f9142a 0x113a00ec91d0016 0x2aaa013c23f00c6))))) (q (q (w 0xf245548777160e 0x247400e814d13f6 0x13e0058a65142a 0x21844238e5701e5) (w 0x1f243e78799165a 0x65c13a853f0f96 0xfd411b8f4f1e36 0x15634b8085090a)) (q (w 0x23cc2a3823b1e35 0x15dc4bc8b2f01b6 0x33d46fc862b0062 0x28e402a893f178a) (w 0x10844c68019152e 0x299424286390ba2 0x247404287f70016 0x2aca530d2e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,123709957939360),(2,140202833682592),(3,628946386297907639935540265120),(4,689131016530862120),(5,14429388853),(6,93546884545815113971362315587717988171233438927626246),(7,1148519072331563174),(8,70125999545369695016329256),(10,5679569908563938991852242396692500),(11,9408924972110761697320),(12,131951596863541),(13,762608847559128014908805062681),(14,60452157729960016726106134),(15,2509106092799569309833657997151853733078081558),(16,15033368641),(17,8744801627218558124072),(18,55617339989817375044288552),(19,58337681387912967446847645),(20,689132665798303784),(21,1085491220154163353),(22,65974254805029),(23,170161123969712094158111664821676636577812),(24,14832746653),(25,11363649243207575085076),(27,217895582830901703752544362518),(28,140200686051423),(29,9408924968810817503391),(30,8301904132363334688808),(31,9798992004),(32,732896773725010427096529707016),(33,2152261497030862457002638900987623890546229256),(35,52),(36,328070587734200363399286241891378806063157),(37,72846082657520305220853880),(38,8892371081157080449121),(39,495224076123832475162941759528),(40,886396201694690895436865437737),(41,140200686117036),(42,1226140869156203670317378858081136920049470263132285976582),(46,9408924951217289158812),(47,12483674284),(48,510087820219872651512143593616),(49,106115557081245),(51,1148524020133732499),(55,8892344059559316529192),(56,8892199941622528737439),(59,126034243265919892595023877),(60,140200551833772),(62,8892199941622528925856),(64,596749063763375452778200768521),(67,8301904132362797785128),(68,178283314408939000453610389508),(70,84122639941766),(71,1148539962448511135),(72,4888630232187239405284714670719129),(73,1148550411634614431),(75,72846082535910472508899473),(77,84121834528808),(79,110510113595432),(80,84122371432488),(82,110511187370024),(83,9408708775686396182673),(85,7379346223155702169641),(92,9408924972109419585729),(93,140202632290476),(95,132504104681649),(99,1148550411634352305),(101,72845898136035275568423069),(104,8301904129064263073949),(107,106115691372716),(110,72845898068465885511917716),(112,9408708772937080184977),(114,130857386434599),(115,77077913376017366998450333),(116,140203907596495),(122,8892344059559316529305),(123,8301904131263286157352),(126,9408708773486836031641),(131,3387412494296826102484646412623894),(133,869295895434469521),(134,129660504112334830194294803),(135,828762946817548328),(136,1013416031312617512),(140,4381478365490872199879126686171166),(143,8560081975006121230376),(148,8892303533760947888168),(152,707149264137011320),(155,12819341489),(156,2096684383646493147323694311648269997965868267778139824153),(158,140202632208556),(159,77077913376038258323415080),(161,1085473625417703581),(162,309501634506863773921598185480),(164,9408708772937080242216),(167,77077913367010167676666039),(168,8052963399303364421297108674666500),(173,103366625961301252696891399),(175,9408924972110761763009),(178,2048763556934763688188181169250326),(182,9408924972110560370847),(186,9408920465210451878041),(187,8892235973168259457064),(188,8892344075503711821981),(190,72846340961469238487752861),(192,65977744695337),(194,123709689569425),(195,631422266118210474853813969053),(205,8892344075503711543453),(206,8301904132362797957277),(208,77077913344492169136906280),(209,9408708769087514419240),(214,8892199938872139030681),(225,389329884951174371177438964367626783047694),(226,693263348474060198129959075857),(230,596756922703495126003273375784),(232,8560118003803140194344),(239,15099961385),(245,1013431975908999325),(261,1906764406486374106452736260382740),(263,37056632180424777868648959363538632844),(267,7637807818416556556438),(270,77076658808251026444042385),(274,26296534901074886576562205),(277,711652312061845537),(280,711654512695975969),(282,702645112807104545),(309,8458309563625863770960817893580841),(311,8892199942721973256232),(320,95118829854760),(322,132506789158952),(324,11544076420),(327,2150190453584585897409895756611588),(335,72846340790326953545629736),(336,100617059360808),(339,127005875298344),(346,1035927981531652230),(347,101717040627753),(359,6789194543930004275240),(360,8560118009300832780328),(361,8855234388183684874281),(363,8560118009300832550952),(364,8560118009300698333224),(365,9408924972659309617328),(372,72846562326915467196104877),(374,139646366318657),(383,107599010100150317097590829),(395,89464237222577361268318233),(396,2048741269480695421768562722938885),(400,72846267003354508474900633),(409,693273021061321341265084882961),(416,11363757331797856657444),(420,1085491218744877213),(421,106114751782952),(426,106114751766568),(428,132503030833192),(433,132504104607784),(434,132503030603816),(441,66498004403236016451911820),(458,8892375591354986143917),(470,232759024215745508842280312857),(474,93091014645392451370721300),(477,8458074322377402419131193340895253),(480,250090486701993780275893706760),(484,106115288719400),(486,101717107744808),(487,1022566885453503851782761398303),(490,105565532651561),(494,126035017979635242799349786),(497,9408852906268775669905),(498,72846082630497610763542661),(510,12886450351),(517,886403455877005073692398051398),(530,65289115531152180200521864),(533,8892344059559316545593),(534,1148524020133732502),(536,1040432130981879958),(540,1144019320927789214),(546,1040481),(548,123708817088660),(550,8301940165559205372040),(557,6004189988117031397492536916746248),(562,8523265061247782141992),(573,112163609419908),(584,1013430327178428575),(585,8892344059556766269576),(590,7969822202790015082632),(596,1035945575865442438),(611,72846303856306410151280680),(613,1013430876934627488),(618,8892235975917911023656),(626,812120101421584147896101838865),(629,487305287043602413890328299680920874065986),(638,126035128835749417312296977),(643,9408924968810615922841),(652,11510719343019384884565320064474029338107784118280),(653,51513548157273642612160143723340152838),(654,11363757335096324431892),(667,1085491220154228933),(677,122407871739043814562168848),(682,70126184003803229971349637),(683,534854781291855223646099546245),(707,2089338279965867190623188763975721),(710,12617996333166656798742),(712,72845750562080487002808360),(714,6936876266711183307981994496401430),(715,37222603058978762911321896711393214600),(718,2695489),(745,11363649245956488470569),(748,93091900048575593386975273),(749,103669226351082535891025928),(761,9408924968811823866001),(774,255046176163273525740431646761),(789,140202430939295),(793,846815671781787608762110173209),(817,1148544911525994536),(820,8376895164849698054275101964558358),(821,123709890871416),(826,1085498367650693285),(827,1076477972511776935),(832,9408924972660920205478),(844,562178541267660241610316195631656933253145),(845,15906472125),(855,132506789404712),(859,347125403320013157314896595233616481689608),(860,1013430876397371545),(864,1033125766064871882756),(865,886468435123296014099766763527),(876,15906472108),(881,13503521126143398363182),(884,16107110465),(891,1144045712428351662),(896,140203907358895),(907,1906764406486890619787100750528520),(909,995397782834741403),(921,17046626391),(932,1022566885453503851782761398294),(934,28412966823206172338888711),(935,7674638256168252833927),(970,3481897),(975,1823994134176776196),(977,3514711),(981,3514653),(982,3547445),(988,1783485376896278532),(994,123708212748441),(1000,3514649),(1001,3547417),(1005,103366958029716727928602697),(1006,3547423),(1007,3547421),(1010,3514655),(1011,100059383767081),(1012,8265145769249180598430),(1019,83566709350441),(1022,3547433),(1027,1819512527466643500),(1041,3547447),(1042,15436013655),(1046,9408924951217557463185),(1048,8302034746649273958557),(1051,8892344075504449691793),(1059,3481929),(1061,72845344589573134576918664),(1065,7969862735186661417107),(1067,8301904129062719234088),(1072,3383639),(1075,17282053251296826103403107055718154262),(1082,3514721),(1086,3416421),(1088,3481957),(1090,33249260523575288963399721),(1093,3481959),(1108,15237560108916392214578),(1112,9408852901870729158813),(1123,3416445),(1134,1032473428561865710277509947433),(1135,123708816695429),(1137,11363433067675876794373),(1138,128108541313065),(1153,77077323026178108227592345),(1165,217903743264660562530653118484),(1170,1148550411701723343),(1189,56830176156968597781772357289642287129),(1195,65289410679057909711839367),(1205,13208364209366677250121),(1212,119860593524856),(1213,123158724812887),(1217,13134545706772720951337),(1218,309514329519489523862856769561),(1222,117661166673945),(1223,140203907621071),(1227,11437373174605322559519),(1228,824242854582845560),(1229,257522055762161382530610438152),(1230,3984960646211910934569),(1237,1022569605868670920266206339113),(1241,1085491220154384585),(1245,5679550094268574911968946466005012),(1246,1148519072331563158),(1248,66498889977554293899706488),(1249,77077323008157661598580856),(1254,9408924968811891384480),(1259,31133566345106709893292054),(1261,871539107576435633693263134737),(1265,2535519094830290084594336279961608),(1268,1032474637598514405937420337157),(1295,314463066328920223972717699092),(1299,846815671781787608762110640150),(1301,8301967182756440096913),(1306,103367511432038939214684179),(1328,9408924968811890991249),(1329,8053858369),(1332,8892235975917911089192),(1342,9408924972110761615519),(1348,49187399129987718734583325122975825926),(1360,2393542229418190921537392270819348),(1369,29319661174406345270697992),(1370,12618009843414641926169),(1373,3383607),(1374,323987365606065701964321156655131144691720),(1377,2393557092557860778727296989298707),(1379,12617996333166656643094),(1382,93694961032856553415680031),(1385,9408708772936409096342),(1387,93091900048575593386844185),(1388,11363568183911840456729),(1391,119307280253000),(1392,725145517147291678),(1395,833250051756654632),(1399,77076142159802075190575246),(1400,93694961019345754533568543),(1403,8302034752697594814617),(1404,140202632290463),(1405,255046176938117856474140295190),(1407,262474118076966323544475885574),(1408,1148519072331456665),(1410,1785000614852978257084345745612805),(1417,1318510146938183532983522861252628),(1418,693273021061321341264816422917),(1423,262470492037476332793191841836),(1425,9408708773486836048025),(1430,3416373),(1431,80273342496888),(1435,12617996333166656675859),(1436,105561505857649),(1437,65289410719603500497707143),(1438,7969930299079092658311),(1442,1013396238090027144),(1444,3383655),(1446,9408852906269245431961),(1450,1085498367650955461),(1456,703187724824897537175839735820),(1467,2089338279360887753966861708214294),(1468,8892344074404938064017),(1469,11363464596172743024676),(1476,314463369556566863255616004127),(1478,232759326963731764562383650841),(1479,8117414155484147056661),(1480,7707912408426216663415356075507772),(1483,8892344073304957091960),(1487,140202430685341),(1493,3800421132487614603289),(1494,767558491468895913001538101270),(1498,732891031327367257607480066056),(1500,62870636653085369849487502),(1503,84930433299070833855250452),(1506,100615985537171),(1513,85772108734599),(1517,8301904129062719357064),(1520,1085498367650930864),(1521,113260906135695),(1523,103367843513964111937658905),(1528,2150128559605231334346751075393563),(1529,8523808881),(1531,8892199941622528712849),(1535,8053989473),(1539,140202833617055),(1544,7969822193993922060423),(1555,389300641935232441916208542080267184160785),(1556,389300641935207681905832873525591345864708),(1558,990910675546087557),(1561,3300651863796167059305211869282711465090924548),(1574,127558852092039),(1581,1040432681274491015),(1584,105561640116344),(1590,963870386419851397),(1595,109957136179225),(1597,12685009052),(1599,65974254772261),(1602,26296534923593984560586772),(1605,139646366318689),(1608,540414923435370218672915406966763999666194),(1618,12885885041),(1619,16107700344),(1624,628946386445513125418786996417),(1625,9408708775685859311775),(1627,17047617656),(1630,3137817),(1633,277330607695589446404865884176),(1641,16107110497),(1645,9408924972660920287408),(1649,1148550411634589886),(1658,17046634593),(1673,14362787959),(1682,8892199942722308792465),(1687,1085487370991116408),(1688,8523808865),(1690,2941239),(1692,732891031327367257607949852680),(1699,125731864331660682236395552),(1701,108202698242201285109932073),(1706,8892344075503711551645),(1708,140203907334319),(1711,107599010100150317097787465),(1714,28317776302989068642133190450579977017154502541316),(1716,981899631557910648),(1719,122608969900183),(1722,8302007724501753921695),(1723,7969822190145161576595),(1725,1035950524204638342),(1729,8117540284860613075076),(1743,3813588059840100953665745196412329075820142596),(1748,124523196739434889154707464),(1749,8892393620598513279152),(1751,103367511418528140332621849),(1752,8892344075503443116185),(1754,693273021577870709375000322056),(1755,1085495065357164625),(1756,591805464962424588981524570308),(1758,8302034753247350628505),(1775,1022566885453503855081363529753),(1776,140203907670238),(1780,1148550411231813822),(1787,255044967753976253774043537433),(1788,1148550410023739551),(1797,11437553313092724842521),(1811,8892344074403931463833),(1818,262470492037476332790507159556),(1820,8892199942722308776081),(1823,9408924972660920025260),(1833,8744747577974843482260),(1837,120959769190533),(1839,11437373172956055117849),(1844,118753497489429),(1847,8892344074404938391697),(1858,217903743117077593395873128467),(1859,2089306092919866334079714331009046),(1865,93997708987587075187818537),(1866,93091014622876103306788905),(1873,32702415023542671729326757736682542253991788879876),(1879,140203907670206),(1888,1085491219751608480),(1891,130869429986006400537894943),(1897,13134568225872583925796),(1903,693273021577830175329086578713),(1919,68010047175525681025196180),(1922,716156463525953656),(1924,1013429776952729720),(1925,9408852910118408527992),(1927,1013432525396369528),(1928,1148540514217484408),(1931,1035937327917416615),(1932,4503205024969083694547007855313016),(1934,1148550411029774438),(1935,1148541615004549240),(1945,14499438108649850052614),(1948,8523808833),(1955,72845455346594921403482248),(1956,131949449257033),(1957,905307647540011128),(1959,1785000614852978234564148115701768),(1963,1085495618804056136),(1966,124824800887933254664364063),(1988,15906152580),(1992,114912388489348),(1995,8892344075504718176401),(1997,8892344075504718160017),(2009,2408730955851024605776088851593680351941435428),(2013,8376890210369236453171560085528607),(2014,93997782959210404992327709),(2020,15620214017937585642841472216059789332),(2024,900799098364567561),(2026,10367493556174091345942),(2027,215421213909605466986906886161),(2030,8892393615649570152624),(2031,1148550411634614491),(2032,5679292592766212039651323606720537),(2039,15620214017937585642841472216462467092),(2040,1013430876397641881),(2042,13135149190224514719780),(2047,1085494517682479280),(2050,419244659091684385648993636306530573893638),(2053,8560262142083443753095),(2058,812120101569158100485778120709),(2059,103366958029716727928135687),(2062,1148550411634352311),(2078,1148541614736023735),(2087,693273020434064476669653205009),(2092,84628054252200188107210757),(2097,874017103607254634468232208422),(2101,17281748935912820717339926705188552712),(2112,16948995741288587545664319651470950404),(2115,93091900048575592447320089),(2119,1013431975908974737),(2128,1941645),(2132,13134536689678197006341),(2136,8892344074403931758751),(2140,103366625961301252495368217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2520914 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37422a88e501cd 0x8fc67a8df90062 0x15408b8121127e 0x20942108019123a) (w 0x2aa4546800b14ca 0x27ec0a0814b009e 0x299448e801d029a 0x3d3a027c00b142a)) (q (w 0xfd411b805598fe 0x2c554898d0242 0x247452980850fee 0x1154218806280af) (w 0x18202cc23f0842 0xd9c05f81c7042e 0x16402dc23f0842 0x13c2328057127e))) (q (q (w 0x27ec210813b0032 0x299448e801d029a 0x3a8a027ca150016 0x1c8c13a82731692) (w 0xccc4f18f4f0f92 0x48434b80850466 0x298437b405787ea 0x34944728c7b17c2)) (q (w 0x19ac7cb8f0f06ce 0x24fc02b88f31456 0x24744c68a971472 0x12144128aa90032) (w 0x294c0058a65151a 0x1660bc8f1880af 0x21845a4840b0271 0x1984441887b0f5a)))) (q (q (q (w 0x196413b8cb10d8a 0x13cc2ad8a8111ca 0x18043138f0f1556 0x15c2fc804b00b2) (w 0x2a3441284850d2e 0x294c5328a971472 0x6448e800b131a 0x8cc5df83328097)) (q (w 0x194c47981b90bca 0x15443128a2b042e 0x15e48e81210032 0x484479823300a9) (w 0x152a02ac3f5123a 0x40543f884c108fe 0x211c6198a8908da 0x1a8c84388150f2a))) (q (q (w 0x3c3c2798a8104ee 0x19ac02a80ef1f2e 0x12449f83f500ae 0x9bc042804b0cce) (w 0x29d4570842b1552 0x6437c8a39009e 0x4ec4c68a5303f2 0x27ec21081410296)) (q (w 0x299448e801d029a 0x2aa200eca150016 0x29942d589fb130a 0x39c64540498016) (w 0x12e554801908aa 0x2aa402584291915 0x2474024893f047e 0x28541b1801d050a))))) (q (q (q (q (w 0x275c54040498032 0x24744fd814d0092 0x126546800b14ca 0x15842e48005000d) (w 0x2c00c8285000f 0x2cb456b893e8097 0x2eb415b881d0286 0x29d45708aa90096)) (q (w 0x285400c8a8d0092 0xdac689801d03f2 0x24744fd814d0752 0x322a024c00b14ca) (w 0x2aa40a1817d1966 0x12ac7ab8363047e 0x27ec4c2893f0032 0x299448e85ab1552))) (q (q (w 0xadc0a1404b8016 0x16ac4c2893f0096 0x2aa400c891d13f6 0x1a025c00b14ca) (w 0x3d5c0258a7515c2 0x285400c800b0092 0x1e00e84ab03f2 0x126150809f053d)) (q (w 0x23c2688171041d 0xe542398511137a 0x12a469789790e22 0x1ddc5558df90c56) (w 0x9bc2288aa918f6 0xd8c14284210016 0x6450a81770792 0xfa025c007003a)))) (q (q (q (w 0x12c5e280270092 0xf241b182850842 0x7450a801902ee 0x1ee45b04027800e) (w 0x1eac03f8ed31922 0x3d3c58288810fa2 0x421c1fa8815102e 0x9dc11b8e850242)) (q (w 0x299451c8aa90b56 0x2a343fb891d0016 0x4ec835403f804e 0x23cc11d807f00b6) (w 0x2aaa024c33b06ce 0x115469880631ab2 0x24742d584210092 0x1a343fb800b14ca))) (q (q (w 0x6411f8a8104ee 0x2854540803f127e 0x1340138a8d000e 0x1e00c8a15000e) (w 0x42c42e48d750cd5 0x740038a7515c2 0x1e50a801903f2 0x6ec27b853b1c69)) (q (w 0x7740f0863f037e 0x1ec55483f50bda 0x28e4090818f00e6 0x8b42d58147152e) (w 0x1c4b0860b123a 0x2dea00ec00b14ca 0x359455483f3005a 0x64458a82970236)))))) (q (q (q (q (q (w 0xdac1d48af1171a 0x16ac0a38a971472 0x2584305891d045a 0x2c5328485000e) (w 0x18fc73484b8804f 0x23cc7e88547031e 0xf24085402d94a6 0x7449f802713f6)) (q (w 0x1fdc6fb401d942a 0x211c438802d003a 0x208c3e987ad0fbe 0x18cc434886510c2) (w 0x16ac0a38a8d090a 0x2584305891d045a 0x17445298a65000e 0x420200ec00b0c72))) (q (q (w 0x51c550820b1586 0xea4305822d0b56 0x11fc2f5800c804f 0x21d455a8daf0c7e) (w 0x1fb428d88210f46 0x14e418c80271e66 0x1d345558cdb1502 0x344c1b583a90eee)) (q (w 0x51c54b8a3913f6 0x182c48e822d0b56 0x199c529800712c2 0xd8c0058a651552) (w 0x7400c86af142a 0x9c3318cf4804f 0x2a02013c01d142a 0x2aac3738683020e)))) (q (q (q (w 0x214559847d088a 0x294c00e80270fee 0x8b42d581470032 0x29940038961123a) (w 0x48c4f4401d8016 0x122c0068d650d96 0x36bc51a829705fe 0x19a45788ab50d86)) (q (w 0x2aec4308b49079e 0x51c3e587c910fa 0xdac305822d0b56 0x351a006c6590752) (w 0x1b2c04483bb0a8a 0x252c361858f0bd6 0x182c4308b490cd2 0x64408d9059032a))) (q (q (w 0x51c1d485ab001a 0x276c0444027845a 0x182c4a590170bd6 0x16ac0a39059032a) (w 0x9ec5bd402d845a 0x397c2078d6507e6 0xb4434882315e2 0x46c013880f10e2)) (q (w 0x2aa4006819120b2 0x28e41b583a91502 0x8b42d58147152e 0x12ac0038961123a) (w 0x29944128a8d003a 0x108c555400d8016 0x18fa013c44508a2 0xfd42f687591b6e))))) (q (q (q (q (w 0x9c0738aaa805b 0xb449f803f888a 0x218443c858f0e3a 0x1f2c3e487d3118e) (w 0x247411685ab028e 0xd8c14289610c16 0x28541e48a65104a 0x7400689fb1552)) (q (w 0xb60058019000e 0xc2426a84770511 0x1ac0a482d904c2 0x1ddc0c78aab004e) (w 0x16ac0a3893f0242 0x29944b0891d045a 0x28541e48363050a 0x2c00386391552))) (q (q (w 0x11f401f8019003a 0xa144b0891d156a 0x28541e48a6506c6 0x2c003800d13f6) (w 0x9e00c801d005a 0x14e414f8be30b2d 0x1ac16d8149015e 0x63c55581e10c7e)) (q (w 0x4843bb83f50bda 0x8b42d58147127e 0x29944b0860b123a 0x2aa450a8363050a) (w 0x640038639003a 0x1f7c438803f0016 0xb4013886910c2 0x28541e48363050a)))) (q (q (q (w 0x6400e800d13f6 0x17845c78aa0801b 0xc4c7578de10802 0x39c4bc87090062) (w 0x2e437382db1c7e 0x1ddc4c28aab127e 0x16ac0a389fb1a26 0x1c4b0891d045a)) (q (w 0x28541b1801d050a 0x29940068aa90032 0x407464540278016 0x640068aa9004e) (w 0x3f5476f400d942a 0x182c2d5814702ca 0x2b1c3659004804f 0x21844c18ed3202e))) (q (q (w 0x1f2c3e48b2d10fa 0xcdc031402d84ee 0x35c1b38e390e1a 0x40c08080c12142) (w 0x23cc2b2836704a2 0xb40ca904f00d6 0x3a14013893f1552 0x2a044eb827713f6)) (q (w 0x51c50a8019151a 0x182c48e822d0b56 0x2c532800712c2 0x343fb801d0956) (w 0x100403f8abc804f 0x39c5fb845111e6 0x2aac49f80c70dce 0x27ec15b8777130a))))))) (q (q (q (q (q (q (w 0x247411685ab142a 0x343fb800712c2 0x6400e84ab1eae 0x2c53280271552) (w 0x285400c8027009a 0x761fa8036801b 0x3f44013c5191501 0x17e437c8a391f36)) (q (w 0x294c2428b890032 0x51c00e893f0752 0x1c4b0800b14ca 0x3453a891d1552) (w 0x3c7c04086b6805b 0x2e245558019005a 0x24fc1d48a53090a 0x2c5328147003a))) (q (q (w 0x29d4554800712c2 0xb648e8a15001a 0x46c17f8af11ac9 0x1a2c411887d0246) (w 0x218c14b80430cb2 0x2e340408a8110d2 0x7ac3008f1f0c66 0x2aac1b58a971472)) (q (w 0xea452984851712 0x51c00e893f04aa 0x2854554800b14ca 0xb411488f30ace) (w 0x29d40038961123a 0x2aaa016c019001a 0x21845f38a270072 0x24fc09080150f92)))) (q (q (q (w 0x27ec1e4806f012e 0x25840a38a8d005a 0x24740058a65000e 0xd8c529800d14ea) (w 0x70a00ac019142a 0x226c37182df0646 0x28d43b281510faa 0x1e8c46a8b151b5e)) (q (w 0x208441187c90fca 0x104c705847f1bbe 0x51c1d48b89003a 0x2a2016c6150e8a) (w 0x25c1688035189a 0x27ec1e482a7098e 0x1abc5558733005a 0xd8c00a8667002e))) (q (q (w 0x1be448e800b14ca 0x2aa400c800712c2 0x294c50a800d14ea 0x31c21380d0802b) (w 0x2a3449f8aab1d5e 0xadc5d5801d005a 0x51c37c89fb1a26 0x2c532800712c2)) (q (w 0x29d45548019123a 0x545298a15001a 0xbfc1a0828e802f 0x2a0432c827715f6) (w 0x21f458a81930236 0x21a443187d30f5a 0x2a5c51c861517ce 0x2aa45298697010a))))) (q (q (q (q (w 0x25840a380150fee 0x24740058a65000e 0x108c380819c805b 0x24fc00c802d1556) (w 0x2aa400b8a8d003e 0x25840a380150fee 0x24740058a65000e 0x7e0068a75142a)) (q (w 0x23cc34c87c9209d 0x1a5c00f836706ba 0x51c50a8019151a 0x2c532800712c2) (w 0x543fb8a53123a 0x2a043518d5e803f 0x163c4718d9f0e42 0x21f44308ac71b5e))) (q (q (w 0x1f2c3e4847f165a 0x2a5c51c81950e2e 0x2143fb8aa9028e 0x1ccc48e8a53002a) (w 0x1c4b08aab0c2a 0x2bfa016c00b14ca 0x2ed418b84870bb2 0x1e541a0858d158e)) (q (w 0x1f243e78b2d10c2 0xd613b80850f96 0x163c6cf87211abd 0x1fcc43e88611b5e) (w 0x11fc2438c330fea 0xde3518085028e 0x330c2ec872305fd 0x21f418b8d390682)))) (q (q (q (w 0x21a443187fd0f5a 0x64c08d80372172 0x9dc3518035162a 0x185401682291502) (w 0x2a5c51c8aab0e66 0x25840a380190df2 0x2aa40058a65000e 0x294c00a80850fee)) (q (w 0x199c00b8381123a 0x7c00c901d003e 0x2a0200aca15002e 0xd2449f4017806a) (w 0x51c00c801d003f 0x2c532800712c2 0x3453a8aa9123a 0x1d92016c015142a))) (q (q (w 0x1ac200818f197a 0x1b6434d802308a2 0x18542e48db908e6 0x209455481470e8a) (w 0x36ac1e4800b14ca 0x1584142870f0db6 0x8840908363002a 0x27ec00c806f127e)) (q (w 0x3453a8a15005a 0xd648e800712c2 0x142405d864709a1 0x53c25489790622) (w 0x2aac81e82db0292 0xf240bb8dab006a 0x2854005828506c6 0x3453a80150ac2)))))) (q (q (q (q (q (w 0xb601689fb0032 0x3b7c3e58b2d0035 0x258448e800b14ca 0xb43fb8aa9000e) (w 0x3453a8019003e 0xb4200dc015142a 0xf2415381cd1f12 0x741fa89fb1f92)) (q (w 0x24740a381210442 0x57c55586151552 0x2c532800712c2 0x6c7ab83631b56) (w 0x3453a80150956 0x285400f8019142a 0x540068a750032 0x8841fa8fc8803b))) (q (q (w 0x7c016c1470242 0x2aac30a801d0fee 0x258400a801b02be 0x24740058a65000e) (w 0x3453a8aa90032 0x3c5c26c4015942a 0x27ec0a2806b023e 0x14c429b401b8442)) (q (w 0xf2422884230dee 0x1a6c171830d0036 0x25846dc84730db2 0x24fc2d28aa9000e) (w 0xd8c3878dab0692 0x28540068a750ac2 0x5463b8019050a 0x6e48e800b14ca)))) (q (q (q (w 0x27ec1e482a705a1 0x138c36c830d143e 0x2aac33589b30c6e 0x36ac00d815f1ffe) (w 0x1c4b0828506c6 0xd2449f83f50242 0x299400a8c770032 0x29d4554891d0016)) (q (w 0x19aa00dca15001a 0x97473780030a66 0x71403588f30926 0x421c40b87d1031a) (w 0x88400d87f704ee 0xd24540893f0242 0x2aa400a85a518ee 0x25840a3800d14ea))) (q (q (w 0x2c5328a15000e 0x298c001c019123a 0x360108002800f 0x1dbc36d896b1501) (w 0x2aac0498435151a 0x643e48b490ef2 0x27ec300800d14a6 0x299449f81211236)) (q (w 0x2474005898d046a 0x560018aa907de 0x4f421a80c50075 0xd9408187791556) (w 0x23cc03582490ace 0x6400a8333032e 0x18040068a53076e 0x24fc090891b13f6))))) (q (q (q (q (w 0x2c4c6823514ca 0xc55483ef123a 0xbc78e8aaa802b 0x48400a89610ef2) (w 0x294c00c893f046a 0x2aa448e800b131a 0x61a00ac6010006 0x1de455585f9173e)) (q (w 0xc554800d0032 0x7679c80028037 0x7e21a819b0075 0x6a010c01d1555) (w 0x9a017c0150c02 0x1a02013c6f91472 0xa9c3738fdf05d2 0xd640138a8d0d5e))) (q (q (w 0x2aec4cb89fb027a 0x26345298db50f92 0xedc3bc8aab028e 0x2c5328003123a) (w 0x9e00680191552 0x9c7e88567211d 0x5401789610456 0xc006891d0032)) (q (w 0xf0454040158c02 0x2c4c6893f004f 0x294c00a80850006 0xbe300801b123a) (w 0x544c68085004d 0x2c001891d14a6 0x23cc1a18040804f 0x9c49f85f91f36)))) (q (q (q (w 0x25847f087cf0f2a 0x180400a8085005e 0x294c1db801914ca 0x3448e800b131a) (w 0x29f417640158006 0x218456c87db151a 0x27ec3e587c9165a 0xb448d819712c2)) (q (w 0x299449f82350242 0x263452983b70032 0xfbc006891d0016 0x9e00a80031552) (w 0x7455586270035 0x27ea00dc027001a 0x2a344cb86af027e 0x1f2423e84851576))) (q (q (w 0x1de46da87171556 0x6c4b0822b028e 0x294c1db801914ca 0x2aa448e800b131a) (w 0x5a013c0150006 0x3f841d68717090a 0x6c4b0822b028e 0xedc5328a97004e)) (q (w 0x2c4c68a530006 0x5e00a8aa9123a 0x298421a821d0cd5 0x25844fd813b0492) (w 0x484016891b1f92 0xedc532893f046a 0x2aa41f7800b131a 0x5c7e880150006)))))))) (q (q (q (q (q (q (q (w 0x6400e8aab123a 0x3c7c0f54015801a 0x2aac00a82531096 0x2142b38365003a) (w 0x3400b806b1fa2 0x3600c891d14a6 0x19ac1e082851249 0xc00c89b31502)) (q (w 0x1db200ac91d001a 0xc34011811f0726 0x4f414283591b56 0xf8c4dd8960802f) (w 0xed440b85c90fa2 0x5c03f88f31502 0x246c4fd801500d6 0x3421d800b14ca))) (q (q (w 0x2474090800307da 0x3fd438640158032 0x2a3440a833b1102 0xa1413b83b51626) (w 0x2a0400bc4010d5a 0x19ac3768de9124a 0x158400a85a50c9a 0x2aac554878b14ea)) (q (w 0x8d41f68121003a 0xc1db8019127e 0x6e300800d123a 0x29d400ec5f91365) (w 0x64300801b000e 0x189c00a401b801a 0x299401689610042 0x6c48e83b70016)))) (q (q (q (w 0x29d40018235127e 0x4200acaa9000e 0x5c4924011850a 0x8d41db86ed1bd2) (w 0x24fc090800307da 0x3448e8a810ac2 0x1c53a80190042 0x11343568d7a802f)) (q (w 0x1f440c6806b09b6 0x445e983b5102e 0x97c2398449028e 0x26cc3138f1f12c2) (w 0x8400280170cd6 0x158400a85a51502 0x8d4090800714ea 0x640058a65127e))) (q (q (w 0x247400183b70876 0x15844584011801a 0x25841158fee802b 0x640058a65002a) (w 0x6c006891d076e 0xc55483ef0022 0x56010800714ea 0x2cf414283d50735)) (q (w 0x27044fd80792016 0x11cc2248c850196 0x744588f1f12c2 0x8400a85a50bf2) (w 0xfbc0038a750ac2 0x640058a651552 0x4400680030876 0x112478f801c8007))))) (q (q (q (q (w 0x45c010800714ea 0x6400680110006 0x6dc09a8f048007 0x219a003c243084a) (w 0x361b583a70526 0x461b18b2319e9 0x19d416c40158006 0xd8c35780178dce)) (q (w 0x115c18780528033 0x23cc12b80a71e8e 0x21c431f85390a8e 0x645468a2710c2) (w 0x29944bd8a5306c6 0x1b9c5c840198c72 0x163c546871d0d5e 0x21c44638861144e))) (q (q (w 0x344c2a3863f10e6 0x24050806711e6 0x17b41138cf50032 0x25ec52983630006) (w 0x544b0860b0c72 0x68a00ac00b14ca 0x24fc67a801986c6 0x1a00ac003002a)) (q (w 0xd8c00b401b95be 0x29a42be85e2802f 0x19403481cf0366 0x108c3b382b50026) (w 0x8c184870908a2 0x5c2aa828905ce 0x2c2e6812912f2 0xb6c05282d905ae)))) (q (q (q (w 0x6402e828506c6 0x29400d8c8b0006 0x2b9c66980150956 0x4e5548a150006) (w 0x2aaa00ac00d13f5 0x5e300860902da 0x21843a480e50b19 0x1b9c5408e95101e)) (q (w 0x5c2228aab003b 0x27ec1b58e87151a 0x294c1d180030796 0x18e40058a6512f6) (w 0x3a1c00e8a8c8043 0x294c0058a6506d6 0x25843058cf5003b 0xe8c1e589fb0042))) (q (q (w 0x2c532897b0006 0x2c0400a40218c72 0x2aac54684850d2e 0x2c5328609002e) (w 0x176c51340158006 0x20c2a384850d2e 0xd9c06388f3151a 0x542228aab1646)) (q (w 0x29944bd8a530006 0x5601086390016 0x23ca010c36701c1 0x27ec423802109ca) (w 0x1a5c513800d10ca 0x25ec5298003090a 0x3631c800b14ca 0x27ea00ec3a70039)))))) (q (q (q (q (q (w 0x34546801d203a 0x258430584451556 0x2c532897b002a 0x174c54040158c72) (w 0x8640e8b2d003b 0xe8c1e589fb175a 0x209454680238006 0x2a02013c00b14ca)) (q (w 0x2c8c4fd833b110a 0x2a3400180271602 0x10a43b786db002e 0x2aac300860b12c2) (w 0x5e0058a650c12 0x10a405c8f1119c5 0x3eec407801c804f 0x761d3800b14ca))) (q (q (w 0xc1e58d130045 0x3ef454040238016 0x26f2016c3a7175a 0xd7401689fb02ce) (w 0x8c0a18b23127e 0xc0138a8d104a 0x29942228aab002a 0x3a4c54040238016)) (q (w 0x2a347578401159a 0xf2c4fd836b003a 0xc0058a650746 0x396c4cc842c805b) (w 0x1dac3b686ed0fd2 0xbe00184230016 0x27ec2228aab0c72 0x8c4b08a8d003a)))) (q (q (q (w 0x21e200ec015002e 0x3abc31f84011d8e 0x159449f82310bda 0x3f44fd87e70a72) (w 0x3d5c063901d19b6 0x8c4b0802d003a 0x299400b84451556 0x5425580030016)) (q (w 0x1ddc7578aaa802f 0x2a3455d838b0802 0xdac2e98587101e 0xe8c1e589fb1a26) (w 0x299400b8a810006 0x35dc597401d8016 0x1c59d809d1e0a 0xe9c2c340078486))) (q (q (w 0x8c01789fa8047 0x2a040058a65151a 0x8e00185a5000e 0x114440784011eb9) (w 0x27ec3f383110ba6 0x31c80e8e3f0e12 0x33d40118f570dce 0x2a0400e800712c2)) (q (w 0x5425580170b4a 0x2994554801319a6 0x285431c80030016 0x2b9c0088cd2800f) (w 0x418a008ca150006 0x151c16c863f0d0a 0xa2c47983090bda 0xc8449f821f0012))))) (q (q (q (q (w 0x19c56989bd01c2 0x2aac00c81490846 0x4ec0018a8d1a62 0x29940ac89fb0c16) (w 0xe7a009c3630016 0x27ec6698013054e 0x2aa4008896102b2 0x2c5328a5312f6)) (q (w 0x1c09d8a150c72 0xa008c00315ce 0x944de40138036 0x5644fd8c8b00ce) (w 0xa1416c801312c2 0x2aa45ff8aa306c6 0x2b9c00884ab014a 0x2854001800b14ca))) (q (q (w 0x36a2008c0070276 0x20c24286971356 0x10a475740138a8e 0x12143068a80802b) (w 0x11145558015151a 0x25840088a5319a6 0x1c1e589fb02b2 0xc50a800b14ca)) (q (w 0x22a42c48d4a802b 0x1a34407874b1692 0xdac2e9899d0cb2 0x2aac0138a8d1502) (w 0x2aa400a8cd31a62 0x27ec689815912c2 0xc0058a650796 0x560088007142a)))) (q (q (q (w 0x2a3410c86010025 0x2fc06388f307c2 0x2c8c214807106ce 0x5644b0824319ea) (w 0x25ec529813b0006 0x5e31c800b14ca 0x5c4fd842d19e9 0x4ec50a800319a6)) (q (w 0x4600a8011000e 0x2bbc07585cd12ad 0xd9c05f835307c2 0x90c5918df900e2) (w 0x56421689fa802f 0x33d4669801712c2 0x1c09d80150022 0x2854001800b14ca))) (q (q (w 0x182c57c8960800f 0x4c54640118c02 0x32cc41680c711e6 0x163c85486c08027) (w 0x1e8c0198b3702b6 0x20744108b2d10fa 0x115454084010716 0x5640068a8d018e)) (q (w 0xdac008801312c2 0x6b44fd8d130fce 0x24fc1268cd30032 0x25ec67a8aa907ea) (w 0x6240058a6514a6 0xf9c50a86390006 0x34d45d6400d800e 0x1272008c3a700a2))))))) (q (q (q (q (q (q (w 0xf2c2e688531e96 0x37e401880dc8027 0xc472940159966 0x31c71f870905b6) (w 0x445468f570dce 0x2a0400a896102b2 0x642558a650266 0x9340d68d1313f6)) (q (w 0x24fc67a800b0006 0x2aa41fa83eb07e6 0x1c1f3800d19a6 0x4b40464007942a) (w 0x1e5318006801b 0x3c1408c800d0361 0x215c2e5825b03f2 0x4650a8ae714ea))) (q (q (w 0x340048c11059d 0xc240294015825a 0x96c04380f7002a 0x360c32b40158b96) (w 0x215c0998bdb002f 0x96c57385cb0bf2 0x14a00cca75142a 0x6e0d1803d06aa)) (q (w 0x1c53a85cb0005 0x201c2078c26803b 0x4341be879f04f6 0x22943ee87ad00ee) (w 0x1b6c37e88a71142 0x7441eb86b50d06 0x6d4144805f1ade 0x304419d834b06aa)))) (q (q (q (w 0x3400a8009008a 0x160c2798117025a 0x3e443008f1f11e6 0x240c6de85391e12) (w 0xdac54b8a391fe2 0x301c4b0815904b6 0x2c532800315ce 0x1b1c5298f4907ea)) (q (w 0x29d450a8aa91502 0x1da200acaa3000e 0x17dc31189c30a4e 0x155c4fd80150cd6) (w 0x301c005825b003a 0x2a8c55487751556 0x1c53a8a1515ce 0x96c002893f0006))) (q (q (w 0x2a8c55487751556 0xc0038a75142a 0x2a8c3ba8aab0036 0x2854554800315ce) (w 0x10e200ac00714ea 0x21c1ef83ff0022 0xc00a836301ee 0x68450a800714ea)) (q (w 0x1c53a8003002a 0x1c0018019142a 0x35a200ac6e90023 0x6624886570996) (w 0x194432b84ff1e3d 0x3b042488b968037 0x8e12285cb169a 0x540088aa905da))))) (q (q (q (q (w 0x96001800714ea 0x2c7c5f8874707b9 0x18443098a8109fa 0x9644798c29067e) (w 0xc54b8a39035e 0x101c1b5800714ea 0x45c41087e502b2 0x2dec17a851d024a)) (q (w 0xe944cb881d165a 0x4411283ed1552 0x9e0058a6513f6 0x2a0427e84eb1e39) (w 0x2aac52986f91472 0x30a430086110c26 0x2a5c51c80a111e6 0x5642038003002a))) (q (q (w 0x20843f2881f1116 0xbd428e81250ef2 0x265c40e8b2d16f6 0x8941f68aa9074a) (w 0x27ec008802512c2 0x2a32016c00b14ca 0x1abc1458a8116ee 0xc0cf82d9059e)) (q (w 0x9c40ac801506d6 0x265c40e8b2d16f6 0x441d2800b14ca 0x1544335402f93f6) (w 0x3b0478f86550ca2 0x2aac0168027005e 0x89419d8aa90ef2 0x29941f6802512c2)))) (q (q (q (w 0x544fd80110016 0x1c53a85cb14a6 0x6c55540278006 0x17e43e28aa90ef2) (w 0x172c013893f049e 0x440038a750006 0x47c2968676804f 0x2dec19d827116aa)) (q (w 0x2cb41d283ed044a 0xbb2016c997103a 0x93c4188aa91e3e 0x1644094802d127e) (w 0xa14052856109b6 0xc01385cf002a 0x944b0800714ea 0x2c53289fb0022))) (q (q (w 0x3bfc014849c8023 0x562e583cd048a 0x440018111194d 0xa012c00714ea) (w 0x440038a750222 0x6cc087800c804f 0x29d400885cb079a 0x1db2006c003000e)) (q (w 0xd6414082cf072e 0x1de45558f1f027a 0x2aa4006899911be 0x9c50a8025079a) (w 0xc0038a750022 0x18646c1864c801b 0x26f417381d30e36 0x2aa412787791556)))))) (q (q (q (q (q (w 0x4b40b081150362 0x5400680090136 0xf340038a750b96 0x9c50a80030022) (w 0x362ae8ff08013 0x461a2899b1501 0x1f12006c5f70019 0x24fc00ac5f90036)) (q (w 0x23cc04180108037 0x2aa41fa80090d52 0x612008ca531546 0x344e18f1f15ee) (w 0x6a006c5cb04b6 0x96c2e5800d0022 0x2aac0038a750006 0x329c55189fb17e6))) (q (q (w 0x104c0108acc8023 0xac1fa8f0f12c2 0x299412d8ec11552 0x172c00481df0016) (w 0x24fc001800714ea 0x25847eb88f28037 0x2c532824504b2 0x240038a750006)) (q (w 0x9679c8a148043 0xa64fd80278036 0x17e40998c2d002d 0x172c014824f168a) (w 0x5e001800714ea 0x3b0400c8c6d08f5 0x1f142fc824f0b96 0x27ec0058017004e)))) (q (q (q (w 0xc0038a750022 0x3b0478f802a802f 0x23ca00cc5cb04b6 0x3b041a18f1f106e) (w 0x2c5328021044a 0x8c4b085cb0012 0x1c53a8019142a 0x93c00a40218006)) (q (w 0x5c5558021127e 0x1c53a80030b96 0x329a008c01113f6 0x29d40018cb702ea) (w 0x3b200ac011000e 0xc140608bb90e9e 0x5e0fb837307fa 0x29d4001825b0049))) (q (q (w 0x23943844021800e 0x24406b81370622 0x1c53a84cb0dee 0xf2c03e8009003a) (w 0x8400880150006 0x24400a40239556 0x3f72013c0030022 0xc44015866b0c86)) (q (w 0x8c01380d7026e 0x28541e5807d18f6 0x29d40018aa90ef2 0x7400a8011000e) (w 0x25a010caab0042 0x2aa011c3cb06ce 0x1274616899918b6 0x44004825b0796))))) (q (q (q (q (w 0x9e0038a750006 0x3a543928595158d 0x4ec59688dd10c2 0x116c7d987f50fe6) (w 0x9dc351870d0676 0x190c2988a810d36 0xac760866b0c02 0x240ef800b14ca)) (q (w 0xf2c00a807d14a6 0x29d4001825b0022 0x743998027000e 0x2c5328aa907ea) (w 0x294c00488f30106 0x9e5558aa918c2 0x2aa4013802318c1 0x29d40018aab0042))) (q (q (w 0x24fc00a8011000e 0x5400c80028043 0x1fd200cc00714ea 0x77c5408d3904d6) (w 0x294c041893f07da 0x6450a80090686 0x660038a750042 0x245298697003a)) (q (w 0x544c7866a803b 0x29d4546801d0042 0x3c7c41b401d800e 0x23cc12c85cb1d82) (w 0x29d4001801d0047 0x7600a8021000e 0x294c00481810031 0xc0038a750b96)))) (q (q (q (w 0x743118de08033 0x840038a75002a 0x743358018803b 0x84011800714ea) (w 0x540038a750006 0x6407a80248033 0x440038a75002a 0x7a00ecaab0006)) (q (w 0x167421e401f8c4e 0x121434b8401097e 0x25e47ef8a8d0eda 0x19446aa85390b4a) (w 0x864e681df0ca6 0x8478f855b0d71 0x29940418343045e 0x2aa41f78a530012))) (q (q (w 0x258407a8a150016 0x7400a8011003e 0x1c53a8019049e 0x2f8c00740218006) (w 0x6a43a780fb06be 0x30c00b81310356 0x159c2f98b7912f2 0x3d44e6802111e6)) (q (w 0x7400f8003049e 0x29d400880150032 0x29d400c85f9000e 0x6c4fd400f800e) (w 0x1de450a825b0026 0x29d4001800f1552 0x4665b8aab000e 0x2aa43bc83491429))))))))) (q (q (q (q (w 0x1c53a8cb70022 0x3292008caab001e 0x440038a75180e 0x96c00240139546) (w 0x29944fd8225142a 0x1c53a80030016 0xb4a00ac011001e 0x115c2298c7b060a)) (q (w 0x285412d84230796 0x4c4b080150dd2 0x29d400188f3068a 0x2a8c0088009000e) (w 0x3459c4013927e 0x29d400180131552 0x365518011000e 0x34008824f0009))) (q (q (w 0x3c001800714ea 0x1934074866a801b 0x173c00680110ac2 0x1c53a8003001e) (w 0x2c4c200839c8027 0x9dc2248117034a 0x26641f6822303be 0x2c0098f1f07ca)) (q (w 0x96c50a8343002a 0x3428389610012 0x1c53a800f0022 0x145408003127e) (w 0x1c53a800f0022 0x4400680030046 0x36c2002c00714ea 0x141278e271e16)))) (q (w 0x29d40078011001a 0x11c0008003000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h64 h106 h122
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2520914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z740,Z4065,Z740,Z740⟩,Z1553,Z2382⟩,⟨⟨Z159,Z3780,Z159,Z159⟩,⟨Z921,(R (R Z4145 u114 114) u124 124),Z921,Z921⟩,Z1771,(R Z2645 u123 123)⟩,⟨⟨Z404,Z3922,Z404,Z404⟩,(R u21 Z1086 21),(R u101 Z1933 101),Z2891⟩,⟨⟨Z561,Z3994,Z561,Z561⟩,Z1341,(R u122 (R u106 Z2163 106) 122),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z778,Z4084,Z778,Z778⟩,Z1585,Z2415⟩,⟨⟨Z184,Z3827,Z184,Z184⟩,⟨Z967,Z4161,Z967,Z967⟩,Z1811,Z2662⟩,⟨⟨Z471,Z3939,Z471,Z471⟩,(R u21 Z1144 21),Z1983,(R u57 Z2926 57)⟩,⟨⟨Z598,(R Z4012 u124 124),Z598,Z598⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),Z3327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z807,Z4101,Z807,Z807⟩,Z1637,Z2462⟩,⟨⟨Z287,Z3866,Z287,Z287⟩,Z1014,Z1844,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z516,(R Z3959 u126 126),Z516,Z516⟩,Z1194,Z2023,(R u64 Z3071 64)⟩,⟨⟨(R Z642 u5 5),Z4030,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1411,(R u106 Z2253 106),Z3408⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z825,Z4128,Z825,Z825⟩,(R u37 (R u1 Z1677 1) 37),(R Z2563 u58 58)⟩,⟨⟨Z334,(R Z3901 u90 90),Z334,Z334⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),Z2824⟩,⟨⟨Z541,(R Z3978 u124 124),Z541,Z541⟩,Z1225,Z2054,(R u64 Z3221 64)⟩,⟨⟨Z697,(R (R Z4047 u90 90) u124 124),Z697,Z697⟩,(R u85 Z1481 85),(R u101 Z2317 101),Z3460⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3525,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z749,Z4070,Z749,Z749⟩,Z1565,Z2388⟩,⟨⟨Z164,Z3787,Z164,Z164⟩,⟨(R (R Z934 u90 90) u114 114),Z4149,(R (R Z934 u90 90) u114 114),(R (R Z934 u90 90) u114 114)⟩,Z1775,Z2649⟩,⟨⟨(R u1 Z415 1),Z3926,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R Z2907 u128 128)⟩,⟨⟨Z565,Z4000,Z565,Z565⟩,Z1363,Z2185,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z782,(R Z4088 u114 114),Z782,Z782⟩,Z1589,Z2420⟩,⟨⟨Z189,Z3833,Z189,Z189⟩,⟨Z972,(R (R Z4165 u124 124) u126 126),Z972,Z972⟩,Z1817,Z2666⟩,⟨⟨(R Z484 u42 42),Z3943,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1158 85),(R u101 Z1988 101),(R u57 Z3000 57)⟩,⟨⟨Z606,Z4016,Z606,Z606⟩,Z1397,Z2229,Z3334⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z812,(R Z4106 u114 114),Z812,Z812⟩,Z1644,Z2470⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,Z1031,Z1851,Z2765⟩,⟨⟨Z520,Z3963,Z520,Z520⟩,Z1206,Z2030,(R u57 Z3124 57)⟩,⟨⟨Z648,(R Z4034 u90 90),Z648,Z648⟩,Z1425,(R u106 Z2260 106),Z3432⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4132,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1712,Z2604⟩,⟨⟨(R Z347 u69 69),Z3906,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1895 101),Z2838⟩,⟨⟨Z545,Z3982,Z545,Z545⟩,Z1231,Z2058,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z706,Z4051,Z706,Z706⟩,Z1506,Z2339,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z763,Z4074,Z763,Z763⟩,Z1571,Z2395⟩,⟨⟨Z176,Z3810,Z176,Z176⟩,⟨Z944,Z4153,Z944,Z944⟩,Z1788,Z2653⟩,⟨⟨(R u65 Z437 65),Z3931,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R Z2911 u128 128)⟩,⟨⟨Z588,Z4004,Z588,Z588⟩,Z1367,Z2194,(R u64 Z3283 64)⟩⟩,⟨⟨⟨Z61,Z3632,Z61,Z61⟩,⟨Z786,Z4093,Z786,Z786⟩,Z1596,Z2427⟩,⟨⟨Z258,Z3841,Z258,Z258⟩,Z983,Z1828,Z2683⟩,⟨⟨Z496,Z3947,Z496,Z496⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R u57 Z3010 57)⟩,⟨⟨Z614,Z4020,Z614,Z614⟩,Z1403,Z2233,Z3349⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z817,Z4110,Z817,Z817⟩,(R Z1654 u128 128),(R Z2484 u128 128)⟩,⟨⟨(R Z297 u69 69),Z3881,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1037,Z1865,Z2777⟩,⟨⟨Z525,Z3967,Z525,Z525⟩,Z1216,Z2045,(R u64 Z3172 64)⟩,⟨⟨(R Z666 u69 69),(R Z4038 u90 90),(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1443 u90 90) u124 124),(R Z2274 u124 124),Z3437⟩⟩,⟨⟨⟨Z149,Z3758,Z149,Z149⟩,⟨Z883,Z4136,Z883,Z883⟩,(R Z1737 u42 42),Z2618⟩,⟨⟨Z369,Z3914,Z369,Z369⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),Z2849⟩,⟨⟨Z550,Z3986,Z550,Z550⟩,(R u57 Z1251 57),(R u57 Z2080 57),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z720,Z4056,Z720,Z720⟩,Z1517,(R u106 Z2356 106),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z773,Z4078,Z773,Z773⟩,Z1580,Z2411⟩,⟨⟨Z180,Z3820,Z180,Z180⟩,⟨Z956,(R Z4157 u124 124),Z956,Z956⟩,Z1799,Z2658⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u57 Z2922 57)⟩,⟨⟨Z592,Z4008,Z592,Z592⟩,(R Z1388 u89 89),Z2214,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z792,(R Z4097 u124 124),Z792,Z792⟩,Z1605,Z2435⟩,⟨⟨(R Z270 u5 5),Z3861,(R Z270 u5 5),(R Z270 u5 5)⟩,Z992,Z1840,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R Z506 u90 90),Z3952,(R Z506 u90 90),(R Z506 u90 90)⟩,Z1180,Z2011,(R u57 Z3014 57)⟩,⟨⟨Z618,Z4025,Z618,Z618⟩,Z1407,Z2243,Z3375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z821,Z4124,Z821,Z821⟩,(R Z1658 u128 128),(R u57 Z2490 57)⟩,⟨⟨Z309,Z3896,Z309,Z309⟩,Z1041,Z1869,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z531,Z3972,Z531,Z531⟩,Z1221,Z2049,(R Z3183 u58 58)⟩,⟨⟨Z671,(R Z4043 u90 90),Z671,Z671⟩,(R u21 Z1449 21),(R u37 Z2291 37),Z3452⟩⟩,⟨⟨⟨Z155,Z3764,Z155,Z155⟩,⟨Z899,Z4140,Z899,Z899⟩,(R u106 Z1756 106),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z400,Z3918,Z400,Z400⟩,(R u21 Z1080 21),(R u37 Z1911 37),Z2859⟩,⟨⟨Z557,Z3990,Z557,Z557⟩,(R Z1311 u58 58),(R u122 (R u106 Z2155 106) 122),(R u64 Z3268 64)⟩,⟨⟨Z724,Z4061,Z724,Z724⟩,Z1529,(R u106 Z2368 106),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z742,Z4066,Z742,Z742⟩,Z1554,Z2383⟩,⟨⟨Z160,Z3783,Z160,Z160⟩,⟨(R (R Z931 u90 90) u114 114),(R (R Z4146 u114 114) u126 126),(R (R Z931 u90 90) u114 114),(R (R Z931 u90 90) u114 114)⟩,Z1772,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z405,(R Z3923 u90 90),Z405,Z405⟩,(R u85 Z1103 85),(R u101 Z1934 101),Z2892⟩,⟨⟨Z562,Z3997,Z562,Z562⟩,Z1346,(R u106 (R Z2165 u105 105) 106),(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z779,Z4085,Z779,Z779⟩,Z1586,Z2416⟩,⟨⟨Z186,Z3830,Z186,Z186⟩,⟨Z969,(R Z4162 u124 124),Z969,Z969⟩,Z1813,Z2663⟩,⟨⟨Z473,Z3940,Z473,Z473⟩,(R u21 Z1145 21),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨⟨Z602,(R Z4013 u126 126),Z602,Z602⟩,Z1394,(R (R Z2222 u105 105) u123 123),Z3328⟩⟩,⟨⟨⟨Z87,Z3653,Z87,Z87⟩,⟨Z809,Z4102,Z809,Z809⟩,Z1638,Z2463⟩,⟨⟨Z288,Z3868,Z288,Z288⟩,Z1015,Z1845,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z517,Z3960,Z517,Z517⟩,Z1199,Z2024,(R Z3076 u58 58)⟩,⟨⟨(R Z643 u5 5),(R Z4031 u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1412,Z2254,Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z830,Z4129,Z830,Z830⟩,(R u37 (R u1 Z1678 1) 37),(R Z2565 u58 58)⟩,⟨⟨Z335,Z3902,Z335,Z335⟩,(R u85 Z1060 85),(R u101 Z1891 101),Z2829⟩,⟨⟨Z542,(R Z3979 u126 126),Z542,Z542⟩,Z1226,Z2055,Z3231⟩,⟨⟨Z698,(R (R Z4048 u90 90) u126 126),Z698,Z698⟩,(R u85 Z1487 85),(R (R Z2325 u105 105) u125 125),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z750,(R Z4071 u114 114),Z750,Z750⟩,Z1566,Z2389⟩,⟨⟨Z172,Z3789,Z172,Z172⟩,⟨Z936,Z4150,Z936,Z936⟩,Z1782,Z2650⟩,⟨⟨(R u1 Z417 1),Z3927,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1108 85),(R u101 Z1938 101),Z2908⟩,⟨⟨Z566,(R Z4001 u114 114),Z566,Z566⟩,Z1364,Z2191,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z783,Z4089,Z783,Z783⟩,Z1591,Z2424⟩,⟨⟨Z190,Z3835,Z190,Z190⟩,⟨Z979,(R Z4166 u124 124),Z979,Z979⟩,Z1818,Z2667⟩,⟨⟨Z486,(R Z3944 u90 90),Z486,Z486⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R u57 Z3001 57)⟩,⟨⟨Z607,(R Z4017 u90 90),Z607,Z607⟩,Z1398,Z2230,Z3337⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z813,Z4107,Z813,Z813⟩,Z1646,Z2476⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,Z1032,Z1853,Z2770⟩,⟨⟨Z521,(R Z3964 u90 90),Z521,Z521⟩,Z1213,Z2035,(R u64 Z3160 64)⟩,⟨⟨Z651,(R Z4035 u90 90),Z651,Z651⟩,Z1426,(R u106 Z2262 106),Z3433⟩⟩,⟨⟨⟨Z141,Z3725,Z141,Z141⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4133 u114 114),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1724,Z2613⟩,⟨⟨(R Z349 u69 69),Z3908,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1065 85),(R u101 Z1896 101),Z2839⟩,⟨⟨Z546,(R Z3983 u90 90),Z546,Z546⟩,(R u57 Z1239 57),Z2059,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z707,Z4052,Z707,Z707⟩,Z1507,Z2343,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,Z4075,Z767,Z767⟩,Z1572,Z2400⟩,⟨⟨Z177,Z3813,Z177,Z177⟩,⟨Z945,Z4154,Z945,Z945⟩,Z1796,Z2655⟩,⟨⟨(R u65 Z443 65),(R Z3932 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1112 85),Z1957,(R u57 Z2919 57)⟩,⟨⟨Z589,Z4005,Z589,Z589⟩,Z1372,Z2195,Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z788,Z4094,Z788,Z788⟩,Z1597,Z2428⟩,⟨⟨Z261,Z3854,Z261,Z261⟩,Z985,Z1829,Z2692⟩,⟨⟨(R u106 Z498 106),Z3948,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R u57 Z3011 57)⟩,⟨⟨Z615,Z4021,Z615,Z615⟩,Z1404,Z2240,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z818,(R Z4111 u124 124),Z818,Z818⟩,(R Z1655 u128 128),(R Z2485 u128 128)⟩,⟨⟨(R Z298 u69 69),Z3884,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1038,Z1866,Z2795⟩,⟨⟨Z528,Z3968,Z528,Z528⟩,Z1217,Z2046,(R u64 Z3173 64)⟩,⟨⟨(R Z668 u69 69),(R Z4040 u90 90),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1444 u90 90) u124 124),Z2276,Z3439⟩⟩,⟨⟨⟨Z150,Z3759,Z150,Z150⟩,⟨Z894,Z4137,Z894,Z894⟩,(R u106 Z1749 106),Z2619⟩,⟨⟨Z373,(R Z3915 u124 124),Z373,Z373⟩,Z1076,Z1905,Z2850⟩,⟨⟨Z554,Z3987,Z554,Z554⟩,(R u57 Z1254 57),(R u57 Z2083 57),(R u64 Z3265 64)⟩,⟨⟨Z721,(R Z4057 u114 114),Z721,Z721⟩,Z1518,Z2359,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,Z4079,Z774,Z774⟩,Z1582,Z2412⟩,⟨⟨Z181,Z3821,Z181,Z181⟩,⟨Z957,(R Z4158 u126 126),Z957,Z957⟩,Z1800,Z2659⟩,⟨⟨Z462,Z3936,Z462,Z462⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨Z593,Z4009,Z593,Z593⟩,(R (R Z1389 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),Z3322⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z795,(R Z4098 u124 124),Z795,Z795⟩,Z1606,(R u64 Z2443 64)⟩,⟨⟨Z284,Z3862,Z284,Z284⟩,Z1011,Z1841,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z512,Z3954,Z512,Z512⟩,Z1182,Z2016,(R u57 Z3015 57)⟩,⟨⟨Z619,(R Z4026 u114 114),Z619,Z619⟩,Z1408,(R Z2245 u42 42),Z3395⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z822,(R Z4125 u114 114),Z822,Z822⟩,Z1659,Z2554⟩,⟨⟨Z331,Z3897,Z331,Z331⟩,(R u21 Z1045 21),Z1870,Z2806⟩,⟨⟨Z532,Z3974,Z532,Z532⟩,Z1222,Z2051,Z3211⟩,⟨⟨Z681,(R Z4044 u90 90),Z681,Z681⟩,(R u21 Z1452 21),Z2299,Z3454⟩⟩,⟨⟨⟨Z156,Z3775,Z156,Z156⟩,⟨Z901,(R Z4141 u114 114),Z901,Z901⟩,(R Z1761 u114 114),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z401,Z3919,Z401,Z401⟩,(R u21 Z1081 21),(R u37 Z1915 37),(R u64 Z2867 64)⟩,⟨⟨Z558,Z3991,Z558,Z558⟩,(R Z1312 u58 58),(R u122 (R u106 Z2160 106) 122),(R u64 Z3269 64)⟩,⟨⟨Z734,(R Z4062 u124 124),Z734,Z734⟩,Z1540,Z2370,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3522,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z744,Z4067,Z744,Z744⟩,Z1558,Z2386⟩,⟨⟨Z161,Z3784,Z161,Z161⟩,⟨(R Z932 u114 114),(R Z4147 u114 114),(R Z932 u114 114),(R Z932 u114 114)⟩,Z1773,Z2647⟩,⟨⟨Z406,Z3924,Z406,Z406⟩,(R u85 Z1104 85),(R u101 Z1935 101),Z2895⟩,⟨⟨Z563,Z3998,Z563,Z563⟩,Z1358,Z2170,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z780,Z4086,Z780,Z780⟩,Z1587,Z2417⟩,⟨⟨Z187,Z3831,Z187,Z187⟩,⟨Z970,(R Z4163 u126 126),Z970,Z970⟩,Z1814,Z2664⟩,⟨⟨Z476,Z3941,Z476,Z476⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨⟨Z603,(R Z4014 u126 126),Z603,Z603⟩,Z1395,Z2223,Z3330⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨Z810,Z4104,Z810,Z810⟩,Z1640,Z2465⟩,⟨⟨Z289,Z3873,Z289,Z289⟩,Z1019,Z1847,Z2753⟩,⟨⟨Z518,Z3961,Z518,Z518⟩,Z1201,Z2026,(R u57 Z3106 57)⟩,⟨⟨Z645,(R Z4032 u126 126),Z645,Z645⟩,Z1413,Z2256,Z3417⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4130 u124 124),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2567 u58 58)⟩,⟨⟨Z343,Z3904,Z343,Z343⟩,(R u85 Z1061 85),(R u101 Z1892 101),Z2830⟩,⟨⟨Z543,Z3980,Z543,Z543⟩,Z1227,Z2056,Z3237⟩,⟨⟨Z700,(R Z4049 u90 90),Z700,Z700⟩,(R (R Z1496 u89 89) u125 125),Z2329,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z751,Z4072,Z751,Z751⟩,Z1569,Z2392⟩,⟨⟨Z173,Z3791,Z173,Z173⟩,⟨Z941,(R Z4151 u124 124),Z941,Z941⟩,Z1785,Z2651⟩,⟨⟨Z429,Z3928,Z429,Z429⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R Z2909 u128 128)⟩,⟨⟨Z586,(R Z4002 u114 114),Z586,Z586⟩,Z1365,Z2192,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z784,Z4090,Z784,Z784⟩,Z1592,Z2425⟩,⟨⟨Z191,Z3839,Z191,Z191⟩,⟨Z980,(R Z4167 u126 126),Z980,Z980⟩,Z1820,Z2679⟩,⟨⟨(R u106 Z489 106),Z3945,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R u57 Z3002 57)⟩,⟨⟨Z609,Z4018,Z609,Z609⟩,Z1399,Z2231,Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z815,Z4108,Z815,Z815⟩,Z1649,(R Z2482 u128 128)⟩,⟨⟨(R Z294 u69 69),Z3879,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1035,Z1854,Z2771⟩,⟨⟨Z522,Z3965,Z522,Z522⟩,Z1214,Z2042,(R u64 Z3162 64)⟩,⟨⟨Z660,(R Z4036 u90 90),Z660,Z660⟩,Z1428,(R u106 Z2264 106),Z3434⟩⟩,⟨⟨⟨Z147,Z3733,Z147,Z147⟩,⟨(R u85 (R u65 Z862 65) 85),Z4134,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1728,Z2615⟩,⟨⟨(R Z352 u69 69),Z3909,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1066 85),(R u101 Z1898 101),Z2840⟩,⟨⟨Z547,(R Z3984 u90 90),Z547,Z547⟩,(R u57 Z1242 57),Z2060,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z718,Z4053,Z718,Z718⟩,Z1512,Z2345,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z768,(R Z4076 u124 124),Z768,Z768⟩,Z1573,Z2401⟩,⟨⟨Z178,Z3816,Z178,Z178⟩,⟨Z946,Z4155,Z946,Z946⟩,Z1797,Z2656⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3933,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1128,Z1958,(R u57 Z2920 57)⟩,⟨⟨Z590,Z4006,Z590,Z590⟩,Z1373,Z2196,Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z789,Z4095,Z789,Z789⟩,Z1598,Z2430⟩,⟨⟨Z262,Z3858,Z262,Z262⟩,Z988,Z1833,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u106 Z500 106),Z3949,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u57 Z3012 57)⟩,⟨⟨Z616,Z4022,Z616,Z616⟩,Z1405,Z2241,Z3352⟩⟩,⟨⟨⟨Z113,Z3672,Z113,Z113⟩,⟨Z819,(R Z4112 u126 126),Z819,Z819⟩,(R Z1656 u128 128),(R Z2486 u128 128)⟩,⟨⟨Z305,Z3886,Z305,Z305⟩,Z1039,Z1867,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z529,Z3969,Z529,Z529⟩,Z1219,Z2047,(R u64 Z3174 64)⟩,⟨⟨(R Z669 u69 69),(R Z4041 u90 90),(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1446 u90 90) u124 124),(R u37 Z2278 37),Z3445⟩⟩,⟨⟨⟨Z152,Z3762,Z152,Z152⟩,⟨Z897,(R Z4138 u124 124),Z897,Z897⟩,Z1751,Z2630⟩,⟨⟨Z378,(R Z3916 u126 126),Z378,Z378⟩,(R u21 Z1077 21),(R u37 Z1906 37),Z2855⟩,⟨⟨Z555,Z3988,Z555,Z555⟩,Z1305,(R Z2086 u42 42),(R u64 Z3266 64)⟩,⟨⟨Z722,Z4058,Z722,Z722⟩,Z1519,(R u106 Z2362 106),Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3574,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z775,Z4080,Z775,Z775⟩,Z1583,Z2413⟩,⟨⟨Z182,Z3823,Z182,Z182⟩,⟨Z959,(R Z4159 u126 126),Z959,Z959⟩,Z1801,Z2660⟩,⟨⟨Z465,(R Z3937 u124 124),Z465,Z465⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨Z596,Z4010,Z596,Z596⟩,(R (R Z1390 u89 89) u123 123),(R Z2218 u105 105),Z3323⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z805,(R Z4099 u126 126),Z805,Z805⟩,Z1627,(R u64 Z2452 64)⟩,⟨⟨Z285,Z3863,Z285,Z285⟩,Z1012,Z1842,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z513,Z3957,Z513,Z513⟩,Z1188,Z2018,(R u64 Z3069 64)⟩,⟨⟨Z621,Z4027,Z621,Z621⟩,Z1409,(R u106 Z2250 106),Z3397⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3694,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z823,Z4126,Z823,Z823⟩,(R u37 (R u1 Z1666 1) 37),Z2560⟩,⟨⟨Z332,Z3899,Z332,Z332⟩,(R u21 Z1049 21),(R u37 (R Z1888 u5 5) 37),Z2813⟩,⟨⟨Z534,Z3976,Z534,Z534⟩,Z1223,Z2052,(R u64 Z3219 64)⟩,⟨⟨Z694,(R Z4045 u90 90),Z694,Z694⟩,Z1470,(R u101 Z2304 101),Z3456⟩⟩,⟨⟨⟨Z157,Z3776,Z157,Z157⟩,⟨Z903,(R Z4143 u114 114),Z903,Z903⟩,Z1765,(R Z2643 u113 113)⟩,⟨⟨Z402,Z3920,Z402,Z402⟩,(R u21 Z1083 21),Z1931,Z2882⟩,⟨⟨Z559,Z3992,Z559,Z559⟩,(R Z1313 u58 58),(R u106 Z2161 106),(R u64 Z3270 64)⟩,⟨⟨Z735,(R Z4063 u126 126),Z735,Z735⟩,(R (R Z1548 u90 90) u126 126),(R u106 Z2373 106),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z747,Z4069,Z747,Z747⟩,Z1559,Z2387⟩,⟨⟨Z162,Z3786,Z162,Z162⟩,⟨(R (R Z933 u90 90) u114 114),Z4148,(R (R Z933 u90 90) u114 114),(R (R Z933 u90 90) u114 114)⟩,Z1774,Z2648⟩,⟨⟨(R u1 Z408 1),Z3925,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1106 85),(R u101 Z1936 101),(R Z2906 u128 128)⟩,⟨⟨Z564,Z3999,Z564,Z564⟩,Z1362,Z2179,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3610,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z781,(R Z4087 u114 114),Z781,Z781⟩,Z1588,Z2418⟩,⟨⟨Z188,Z3832,Z188,Z188⟩,⟨Z971,Z4164,Z971,Z971⟩,Z1815,Z2665⟩,⟨⟨(R Z481 u42 42),Z3942,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z605,Z4015,Z605,Z605⟩,Z1396,Z2228,Z3331⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z811,Z4105,Z811,Z811⟩,Z1643,Z2468⟩,⟨⟨Z290,Z3874,Z290,Z290⟩,Z1021,Z1848,Z2764⟩,⟨⟨Z519,Z3962,Z519,Z519⟩,Z1204,Z2029,(R u57 Z3112 57)⟩,⟨⟨Z647,Z4033,Z647,Z647⟩,Z1414,Z2258,Z3427⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4131 u126 126),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 (R u65 Z1698 65) 101),Z2594⟩,⟨⟨Z346,Z3905,Z346,Z346⟩,(R u85 Z1062 85),(R u101 Z1894 101),Z2837⟩,⟨⟨Z544,Z3981,Z544,Z544⟩,Z1228,Z2057,Z3257⟩,⟨⟨Z705,Z4050,Z705,Z705⟩,Z1500,Z2332,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z757,Z4073,Z757,Z757⟩,Z1570,Z2394⟩,⟨⟨Z175,Z3792,Z175,Z175⟩,⟨Z943,(R Z4152 u126 126),Z943,Z943⟩,Z1787,Z2652⟩,⟨⟨(R u65 Z434 65),Z3930,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1110 85),(R u101 Z1940 101),(R Z2910 u128 128)⟩,⟨⟨Z587,Z4003,Z587,Z587⟩,Z1366,Z2193,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z785,Z4092,Z785,Z785⟩,Z1595,Z2426⟩,⟨⟨Z247,Z3840,Z247,Z247⟩,Z982,Z1822,Z2680⟩,⟨⟨(R u106 Z492 106),Z3946,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R u57 Z3003 57)⟩,⟨⟨Z613,Z4019,Z613,Z613⟩,Z1402,Z2232,Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z816,Z4109,Z816,Z816⟩,Z1653,Z2483⟩,⟨⟨(R Z296 u69 69),Z3880,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1036,Z1857,Z2776⟩,⟨⟨Z524,Z3966,Z524,Z524⟩,Z1215,Z2043,Z3167⟩,⟨⟨(R Z665 u69 69),(R Z4037 u90 90),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1437,Z2267,Z3436⟩⟩,⟨⟨⟨Z148,Z3756,Z148,Z148⟩,⟨(R u85 (R u65 Z868 65) 85),Z4135,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1734 u42 42),Z2616⟩,⟨⟨Z353,Z3911,Z353,Z353⟩,(R u85 Z1069 85),(R u101 Z1901 101),Z2841⟩,⟨⟨Z548,Z3985,Z548,Z548⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z719,Z4055,Z719,Z719⟩,Z1513,Z2349,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z771,(R Z4077 u126 126),Z771,Z771⟩,Z1577,Z2409⟩,⟨⟨Z179,Z3817,Z179,Z179⟩,⟨Z954,(R Z4156 u124 124),Z954,Z954⟩,Z1798,Z2657⟩,⟨⟨Z459,Z3934,Z459,Z459⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u57 Z2921 57)⟩,⟨⟨Z591,Z4007,Z591,Z591⟩,Z1384,Z2203,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z790,Z4096,Z790,Z790⟩,Z1599,Z2434⟩,⟨⟨Z264,Z3859,Z264,Z264⟩,Z989,Z1839,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u106 Z503 106),Z3951,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1171 85),Z2009,(R u57 Z3013 57)⟩,⟨⟨Z617,Z4024,Z617,Z617⟩,Z1406,Z2242,Z3372⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z820,Z4113,Z820,Z820⟩,(R Z1657 u128 128),(R Z2487 u128 128)⟩,⟨⟨Z308,Z3895,Z308,Z308⟩,Z1040,Z1868,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z530,Z3971,Z530,Z530⟩,Z1220,Z2048,Z3178⟩,⟨⟨(R Z670 u69 69),(R (R Z4042 u90 90) u114 114),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1447,(R u37 Z2287 37),Z3447⟩⟩,⟨⟨⟨Z154,Z3763,Z154,Z154⟩,⟨Z898,(R Z4139 u126 126),Z898,Z898⟩,(R u106 Z1753 106),Z2639⟩,⟨⟨Z379,Z3917,Z379,Z379⟩,(R u21 Z1078 21),(R u37 Z1909 37),Z2858⟩,⟨⟨Z556,Z3989,Z556,Z556⟩,(R Z1310 u58 58),(R u106 Z2154 106),(R u64 Z3267 64)⟩,⟨⟨Z723,Z4060,Z723,Z723⟩,Z1520,(R u106 Z2366 106),Z3510⟩⟩⟩,⟨⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨Z777,Z4083,Z777,Z777⟩,Z1584,Z2414⟩,⟨⟨Z183,Z3825,Z183,Z183⟩,⟨Z962,Z4160,Z962,Z962⟩,Z1808,Z2661⟩,⟨⟨Z470,(R Z3938 u126 126),Z470,Z470⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨Z597,(R Z4011 u124 124),Z597,Z597⟩,(R (R Z1391 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),Z3325⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z806,(R Z4100 u126 126),Z806,Z806⟩,Z1634,Z2457⟩,⟨⟨Z286,Z3864,Z286,Z286⟩,Z1013,Z1843,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z515,(R Z3958 u124 124),Z515,Z515⟩,Z1190,Z2022,(R u64 Z3070 64)⟩,⟨⟨Z622,Z4029,Z622,Z622⟩,Z1410,(R u106 Z2251 106),Z3401⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3706,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z824,Z4127,Z824,Z824⟩,(R u37 (R u1 Z1672 1) 37),(R Z2562 u58 58)⟩,⟨⟨Z333,Z3900,Z333,Z333⟩,(R u21 Z1050 21),(R u101 Z1889 101),Z2823⟩,⟨⟨Z539,Z3977,Z539,Z539⟩,Z1224,Z2053,(R u64 Z3220 64)⟩,⟨⟨Z695,(R Z4046 u90 90),Z695,Z695⟩,(R u85 Z1475 85),(R u101 Z2311 101),Z3458⟩⟩,⟨⟨⟨Z158,Z3778,Z158,Z158⟩,⟨Z906,(R Z4144 u114 114),Z906,Z906⟩,Z1770,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z403,Z3921,Z403,Z403⟩,(R u21 Z1085 21),(R u101 Z1932 101),Z2886⟩,⟨⟨Z560,Z3993,Z560,Z560⟩,(R Z1314 u58 58),(R u122 (R u106 Z2162 106) 122),(R u64 Z3271 64)⟩,⟨⟨Z738,Z4064,Z738,Z738⟩,(R (R Z1551 u90 90) u126 126),(R Z2379 u126 126),Z3517⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
