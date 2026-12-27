import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s118053 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139101174472861) (lf 8121131093) (lf 9518817198302440767492)) (node (lf 46732801155093) (lf 1794253) (lf 3547567) (lf 46732801155093)) (node (lf 7010483411371519295630) (lf 16711884953) (lf 3424615) (lf 7010483411371519295630)) (node (lf 12819226791) (lf 127558852591782) (lf 100067638165556) (lf 12819226791))) (node (node (lf 9597689991) (lf 106115691307167) (lf 17181909224) (lf 9597689991)) (node (lf 47830836387863) (lf 16040845519) (lf 3375401) (lf 47830836387863)) (node (lf 10805780625) (lf 9298154428528259072156) (lf 3506553) (lf 10805780625)) (node (lf 1080961229026328720) (lf 136905372803303) (lf 116560447045686) (lf 1080961229026328720))) (node (node (lf 84122371432581) (lf 1613893) (lf 2089087) (lf 84122371432581)) (node (lf 84628054144109948558278664) (lf 102762974708232082422267924) (lf 3408193) (lf 84628054144109948558278664)) (node (lf 127005875298439) (lf 14967054497) (lf 131951059927056) (lf 127005875298439)) (node (lf 1499191) (lf 68726792429645) (lf 12885778496) (lf 1499191))) (node (node (lf 87420906365063) (lf 8486466154191170060422) (lf 70927023808625) (lf 87420906365063)) (node (lf 981886983818403986) (lf 122060287959190) (lf 3539285) (lf 981886983818403986)) (node (lf 1532079) (lf 107598678076773038304034852) (lf 131951596797976) (lf 1532079)) (node (lf 11585104751533025091610) (lf 111225898279995991999184976) (lf 16644923512) (lf 11585104751533025091610)))) (node (node (node (lf 106662426886276) (lf 69823350956063) (lf 7852564565) (lf 106662426886276)) (node (lf 99516071190675) (lf 14027432133) (lf 3522833) (lf 99516071190675)) (node (lf 1318945) (lf 14832853147) (lf 3408241) (lf 1318945)) (node (lf 16040583343) (lf 8121032807) (lf 116560312827956) (lf 16040583343))) (node (node (lf 10134610055) (lf 1581121) (lf 8523849851) (lf 10134610055)) (node (lf 118207768879251) (lf 62127843385361) (lf 3309867) (lf 118207768879251)) (node (lf 3557138469) (lf 69825364418591) (lf 3441021) (lf 3557138469)) (node (lf 1532087) (lf 132506789388489) (lf 15772074038) (lf 1532087))) (node (node (lf 1155085) (lf 125907840344261) (lf 115457138711704186634747966) (lf 1155085)) (node (lf 119307280507017) (lf 120960776315028) (lf 3408201) (lf 119307280507017)) (node (lf 126456052375686) (lf 14832836769) (lf 10200834072) (lf 126456052375686)) (node (lf 105015642742935) (lf 8855504637150434525356) (lf 139650862661696) (lf 105015642742935))) (node (node (lf 927837191354318991) (lf 99135754527523827993837576) (lf 17249067257) (lf 927837191354318991)) (node (lf 33537319477261) (lf 48934106603593) (lf 3473751) (lf 33537319477261)) (node (lf 12685025453) (lf 1062977070777794724) (lf 98966515908636) (lf 12685025453)) (node (lf 1548349) (lf 111225898279994892218925104) (lf 1548349) (lf 1548349)))) (node (node (node (lf 11074084997) (lf 69823216672799) (lf 8523800679) (lf 11074084997)) (node (lf 117108525703317) (lf 13758931085) (lf 3473689) (lf 117108525703317)) (node (lf 35736342749201) (lf 68725718556701) (lf 3539313) (lf 35736342749201)) (node (lf 7583703085) (lf 8121032805) (lf 15772057652) (lf 7583703085))) (node (node (lf 13355901063) (lf 141300197744817) (lf 114852675792889672658288700) (lf 13355901063)) (node (lf 100615582834823) (lf 16174948557) (lf 3473717) (lf 100615582834823)) (node (lf 125906229502117) (lf 14967038159) (lf 3383707) (lf 125906229502117)) (node (lf 4094074901) (lf 1080992019110461640) (lf 139650191573046) (lf 4094074901))) (node (node (lf 95118293082253) (lf 8412670172895966150788) (lf 140754603065534) (lf 95118293082253)) (node (lf 972861642219094152) (lf 103367511432038939215151174) (lf 3244363) (lf 972861642219094152)) (node (lf 401445) (lf 1153043565163249824) (lf 10201096216) (lf 401445)) (node (lf 450585) (lf 69826572574823) (lf 117661166649416) (lf 450585))) (node (node (lf 7674638256168252850316) (lf 128107668906183) (lf 17249018097) (lf 7674638256168252850316)) (node (lf 1302559) (lf 66526426865737) (lf 3309923) (lf 1302559)) (node (lf 11611185293) (lf 108203214782563847118798918) (lf 136349911810076) (lf 11611185293)) (node (lf 106115557187765) (lf 9445818464106941382832) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 11074183301) (lf 140200686117051) (lf 7986798647) (lf 11074183301)) (node (lf 7822122132367603810436) (lf 6376005711) (lf 3359007) (lf 7822122132367603810436)) (node (lf 12953329823) (lf 16980353237) (lf 3375481) (lf 12953329823)) (node (lf 106114751783057) (lf 8121032777) (lf 139650057355316) (lf 106114751783057))) (node (node (lf 4899086345) (lf 1153027620231151776) (lf 140754468831452) (lf 4899086345)) (node (lf 7896026205551489900690) (lf 5839167571) (lf 3506487) (lf 7896026205551489900690)) (node (lf 1368103) (lf 17114587295) (lf 83572547584016) (lf 1368103)) (node (lf 12685058197) (lf 1941613) (lf 116561118134336) (lf 12685058197))) (node (node (lf 1171471) (lf 56630687948871) (lf 2105473) (lf 1171471)) (node (lf 32437673631771) (lf 103367511432038939215052822) (lf 3391829) (lf 32437673631771)) (node (lf 10920940892388130586632) (lf 6913040483) (lf 125354526933016) (lf 10920940892388130586632)) (node (lf 991285) (lf 140203907735783) (lf 136353804124246) (lf 991285))) (node (node (lf 10134659219) (lf 8560262138234951729288) (lf 3293443) (lf 10134659219)) (node (lf 34636696870935) (lf 14564368537) (lf 3457381) (lf 34636696870935)) (node (lf 11879702695) (lf 131407277777063) (lf 109961766567966) (lf 11879702695)) (node (lf 106115557138589) (lf 1007699) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 1106053) (lf 139100905971869) (lf 8389566565) (lf 1106053)) (node (lf 46731190509573) (lf 1794255) (lf 3375377) (lf 46731190509573)) (node (lf 8191075032088930599054) (lf 136903761928345) (lf 3457383) (lf 8191075032088930599054)) (node (lf 11745419407) (lf 130857387475110) (lf 105565196386356) (lf 11745419407))) (node (node (lf 10134560903) (lf 140200686117039) (lf 17181909208) (lf 10134560903)) (node (lf 47832447049751) (lf 16040714383) (lf 3408169) (lf 47832447049751)) (node (lf 12953329817) (lf 1826911) (lf 3375485) (lf 12953329817)) (node (lf 1499317) (lf 132506789404873) (lf 117659958689846) (lf 1499317))) (node (node (lf 110511187370117) (lf 55531042054213) (lf 70927023726655) (lf 110511187370117)) (node (lf 88520954929301) (lf 102762974726246480931749908) (lf 3522881) (lf 88520954929301)) (node (lf 100067236438150) (lf 17248805073) (lf 136349106503696) (lf 100067236438150)) (node (lf 11437512784544503480342) (lf 68726792429613) (lf 131954281152576) (lf 11437512784544503480342))) (node (node (lf 96217938927759) (lf 1646665) (lf 70927023743041) (lf 96217938927759)) (node (lf 981886983952621714) (lf 118761685827734) (lf 3359063) (lf 981886983952621714)) (node (lf 128655344124076) (lf 128108474179749) (lf 136349643374616) (lf 128655344124076)) (node (lf 1548475) (lf 111225898279995991999184944) (lf 136355548954736) (lf 1548475)))) (node (node (node (lf 1089541) (lf 69823216705591) (lf 7852433461) (lf 1089541)) (node (lf 117108257235091) (lf 15906513101) (lf 3473683) (lf 117108257235091)) (node (lf 18144022470681) (lf 1810525) (lf 3441009) (lf 18144022470681)) (node (lf 8781505959783715618958) (lf 7047274569) (lf 117659824472116) (lf 8781505959783715618958))) (node (node (lf 11208351879) (lf 96718788228421268288176160) (lf 2072701) (lf 11208351879)) (node (lf 87421443301511) (lf 14027448521) (lf 3326251) (lf 87421443301511)) (node (lf 3557072901) (lf 14967070935) (lf 3473789) (lf 3557072901)) (node (lf 1499283) (lf 136904835899593) (lf 131953610063926) (lf 1499283))) (node (node (lf 24740957921293) (lf 125908377215173) (lf 115457138711704186634616894) (lf 24740957921293)) (node (lf 119307280490633) (lf 118761551593620) (lf 3424585) (lf 119307280490633)) (node (lf 319525) (lf 17248788641) (lf 98966247473176) (lf 319525)) (node (lf 104465886920854) (lf 9298240007368015970476) (lf 16643981379) (lf 104465886920854))) (node (node (lf 82209907429028706310520840) (lf 99135754527527676485877768) (lf 17249067201) (lf 82209907429028706310520840)) (node (lf 85837127663781805736280084) (lf 66526426882133) (lf 3490135) (lf 85837127663781805736280084)) (node (lf 11879686285) (lf 127558718357668) (lf 100066027552796) (lf 11879686285)) (node (lf 68723570860085) (lf 132507057856721) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 13221568645) (lf 69823216607263) (lf 8523800663) (lf 13221568645)) (node (lf 99516071190661) (lf 15906611405) (lf 3522841) (lf 99516071190661)) (node (lf 35736342732817) (lf 14832853205) (lf 3359091) (lf 35736342732817)) (node (lf 4362477585) (lf 7047258185) (lf 131953475846196) (lf 4362477585))) (node (node (lf 7305658333200028598407) (lf 141300197728433) (lf 114852565098911132447113276) (lf 7305658333200028598407)) (node (lf 118207768879239) (lf 16174948553) (lf 3506485) (lf 118207768879239)) (node (lf 125906229436549) (lf 17114587351) (lf 3408255) (lf 125906229436549)) (node (lf 3557072917) (lf 1117020816129425608) (lf 12885450816) (lf 3557072917))) (node (node (lf 774704907479523460) (lf 1630279) (lf 140754602934462) (lf 774704907479523460)) (node (lf 972865490711134344) (lf 103366625961301253300994070) (lf 3293515) (lf 972865490711134344)) (node (lf 303113) (lf 1153043565163184288) (lf 109961363914776) (lf 303113)) (node (lf 991287) (lf 69826572574799) (lf 126457259802696) (lf 991287))) (node (node (lf 7674638256168252850312) (lf 128106595147913) (lf 17249018049) (lf 7674638256168252850312)) (node (lf 34636831121431) (lf 16711885015) (lf 3375461) (lf 34636831121431)) (node (lf 15906349229) (lf 108203214782563847118798886) (lf 98966650126366) (lf 15906349229)) (node (lf 106115557187741) (lf 958563) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 13221666949) (lf 106115691372719) (lf 7986667575) (lf 13221666949)) (node (lf 7822230218758660702340) (lf 14027448519) (lf 3440927) (lf 7822230218758660702340)) (node (lf 106113677893785) (lf 14832803997) (lf 3408249) (lf 106113677893785)) (node (lf 132504104607919) (lf 132506789404901) (lf 105565330604086) (lf 132504104607919))) (node (node (lf 4899151881) (lf 1153027620231053472) (lf 140754468831420) (lf 4899151881)) (node (lf 7896026205551422750854) (lf 1744981) (lf 3522871) (lf 7896026205551422750854)) (node (lf 6912663591) (lf 9371950412022486253726) (lf 98965710602256) (lf 6912663591)) (node (lf 12148056213) (lf 68727060930661) (lf 117660629778496) (lf 12148056213))) (node (node (lf 17043571204103) (lf 127007486189767) (lf 70927023841401) (lf 17043571204103)) (node (lf 50029859676187) (lf 103367511432038389123694614) (lf 3424597) (lf 50029859676187)) (node (lf 10994736881380318609442) (lf 106993846205060452603936802) (lf 126454038577176) (lf 10994736881380318609442)) (node (lf 532505) (lf 140203907735727) (lf 136354743648356) (lf 532505))) (node (node (lf 1220629) (lf 8560262142083443769480) (lf 3350935) (lf 1220629)) (node (lf 86441664369572614550798358) (lf 136903762026649) (lf 3506533) (lf 86441664369572614550798358)) (node (lf 12819243183) (lf 130857454854342) (lf 136350046027806) (lf 12819243183)) (node (lf 139101174472885) (lf 811091) (lf 139101174472885) (lf 139101174472885))))) (node (node (node (node (lf 1204357) (lf 9298010295745849426076) (lf 8389566549) (lf 1204357)) (node (lf 46732801187861) (lf 1053962173398220994) (lf 3408145) (lf 46732801187861)) (node (lf 8191210140627843104918) (lf 1794139) (lf 3506535) (lf 8191210140627843104918)) (node (lf 16040452263) (lf 1908841) (lf 13087703092) (lf 16040452263))) (node (node (lf 11208302727) (lf 140200686117023) (lf 16712007896) (lf 11208302727)) (node (lf 87421443301523) (lf 1712209) (lf 3506473) (lf 87421443301523)) (node (lf 12953329809) (lf 69825364451415) (lf 3391869) (lf 12953329809)) (node (lf 1532085) (lf 136904835915977) (lf 125356540198966) (lf 1532085))) (node (node (lf 110511187435657) (lf 55531042086981) (lf 69826438225983) (lf 110511187435657)) (node (lf 84122774184073) (lf 102762974726248130400518164) (lf 3547567) (lf 84122774184073)) (node (lf 126456052433063) (lf 17248805025) (lf 85772107743256) (lf 126456052433063)) (node (lf 12819292311) (lf 132507057823949) (lf 136352327729216) (lf 12819292311))) (node (node (lf 96217938911367) (lf 44535120453701) (lf 70926889590897) (lf 96217938911367)) (node (lf 51129237069845) (lf 999917878962077846) (lf 3408215) (lf 51129237069845)) (node (lf 1417261) (lf 129757943210180) (lf 138548666662936) (lf 1417261)) (node (lf 1564859) (lf 111225344864161882050265136) (lf 138555109113976) (lf 1564859)))) (node (node (node (lf 9463472261) (lf 69823216705567) (lf 8523817079) (lf 9463472261)) (node (lf 86321931657349) (lf 14832738501) (lf 3375385) (lf 86321931657349)) (node (lf 18144022470673) (lf 68725718605909) (lf 3457393) (lf 18144022470673)) (node (lf 1450033) (lf 62129454227529) (lf 125356405981236) (lf 1450033))) (node (node (lf 13355835527) (lf 106115691421873) (lf 114852675792889672658419804) (lf 13355835527)) (node (lf 100615985504407) (lf 16174948559) (lf 3375413) (lf 100615985504407)) (node (lf 6778429477) (lf 17114587355) (lf 3539325) (lf 6778429477)) (node (lf 1482805) (lf 136905372803273) (lf 136351656640566) (lf 1482805))) (node (node (lf 42333143965709) (lf 7822338331541218279556) (lf 115457101795695841518534718) (lf 42333143965709)) (node (lf 720660063086346376) (lf 990910679573102740) (lf 3457353) (lf 720660063086346376)) (node (lf 401447) (lf 17248755921) (lf 100065759117336) (lf 401447)) (node (lf 450613) (lf 9298226494919463764140) (lf 16644595832) (lf 450613))) (node (node (lf 82209907429036952849072136) (lf 99135754527527676485861384) (lf 17249050873) (lf 82209907429036952849072136)) (node (lf 8117414157133615939732) (lf 66526426882121) (lf 3318163) (lf 8117414157133615939732)) (node (lf 15906250925) (lf 129757741613220) (lf 105563585773596) (lf 15906250925)) (node (lf 68723839311901) (lf 9445818464107210014896) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 10000375941) (lf 106115691405495) (lf 8523800631) (lf 10000375941)) (node (lf 117108257235077) (lf 15906480269) (lf 3440925) (lf 117108257235077)) (node (lf 88521357631641) (lf 16980353243) (lf 3506547) (lf 88521357631641)) (node (lf 7583834161) (lf 8121098345) (lf 136351522422836) (lf 7583834161))) (node (node (lf 1122313) (lf 869299194305052832) (lf 114852675792886373586534460) (lf 1122313)) (node (lf 118209782161559) (lf 14027399313) (lf 3359031) (lf 118209782161559)) (node (lf 98967590576260) (lf 14967038111) (lf 3441023) (lf 98967590576260)) (node (lf 11363716799950764670996) (lf 1117024664621465800) (lf 13087801408) (lf 11363716799950764670996))) (node (node (lf 918820095555379332) (lf 56630687899719) (lf 1153061708313116862) (lf 918820095555379332)) (node (lf 972865490711117960) (lf 103367511432038939215151126) (lf 3342667) (lf 972865490711117960)) (node (lf 401417) (lf 1153043564894748832) (lf 116558433779736) (lf 401417)) (node (lf 532533) (lf 69826438291535) (lf 136352864600136) (lf 532533))) (node (node (lf 7674638256168252833928) (lf 128107132035269) (lf 17248952513) (lf 7674638256168252833928)) (node (lf 34636831121423) (lf 14564384921) (lf 3391845) (lf 34636831121423)) (node (lf 8707709976289488437388) (lf 108203214755541699262988326) (lf 100066161770526) (lf 8707709976289488437388)) (node (lf 139101174472891) (lf 974931) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 7231862348606289805445) (lf 106115691372703) (lf 2039929) (lf 7231862348606289805445)) (node (lf 7822230220957683957892) (lf 14966989007) (lf 3473695) (lf 7822230220957683957892)) (node (lf 10805813401) (lf 16980353229) (lf 3424633) (lf 10805813401)) (node (lf 106114751766673) (lf 136904835916005) (lf 13087719478) (lf 106114751766673))) (node (node (lf 84122371432583) (lf 1153027620096835744) (lf 140754468700348) (lf 84122371432583)) (node (lf 1253401) (lf 102762974726248130400632900) (lf 3440955) (lf 1253401)) (node (lf 100617059360903) (lf 17248805085) (lf 100065222246416) (lf 100617059360903)) (node (lf 103915996881045) (lf 68727060930637) (lf 125357211287616) (lf 103915996881045))) (node (node (lf 25840603766799) (lf 127008023044231) (lf 70927023841393) (lf 25840603766799)) (node (lf 87421711769747) (lf 122609976533143) (lf 3473749) (lf 87421711769747)) (node (lf 1433773) (lf 107598678076773038304280612) (lf 10201423896) (lf 1433773)) (node (lf 991297) (lf 140203773452463) (lf 136354877866086) (lf 991297))) (node (node (lf 46731190509587) (lf 8560262142083443753096) (lf 3449251) (lf 46731190509587)) (node (lf 86441664369572614550765582) (lf 16711885001) (lf 3359079) (lf 86441664369572614550765582)) (node (lf 11879702671) (lf 130857454854310) (lf 12885426211) (lf 11879702671)) (node (lf 106115557073053) (lf 13651140118578578866258) (lf 106115557073053) (lf 106115557073053))))) (node (node (node (node (lf 1204359) (lf 1564735) (lf 8389566517) (lf 1204359)) (node (lf 86321931657363) (lf 7315529805) (lf 3440913) (lf 86321931657363)) (node (lf 8191210140627843072142) (lf 14967087323) (lf 3375473) (lf 8191210140627843072142)) (node (lf 12819226767) (lf 7584161895) (lf 109963242962996) (lf 12819226767))) (node (node (lf 13355786375) (lf 9371806279240076607646) (lf 140754200363224) (lf 13355786375)) (node (lf 100615582834835) (lf 62127843434569) (lf 3244331) (lf 100615582834835)) (node (lf 1351717) (lf 52232641437727) (lf 3416479) (lf 1351717)) (node (lf 1482899) (lf 136905372803301) (lf 126456051843126) (lf 1482899))) (node (node (lf 900799099506311300) (lf 55531042021381) (lf 115457138711704186634747998) (lf 900799099506311300)) (node (lf 119307280507029) (lf 120960776315076) (lf 3375433) (lf 119307280507029)) (node (lf 126455515504774) (lf 17248788697) (lf 86871619387416) (lf 126455515504774)) (node (lf 12282290327) (lf 139104127590573) (lf 138551351017536) (lf 12282290327))) (node (node (lf 113810124955783) (lf 99135754491495030974873608) (lf 17249067261) (lf 113810124955783)) (node (lf 18143888187405) (lf 1777753) (lf 3424599) (lf 18143888187405)) (node (lf 11879686309) (lf 129757943210148) (lf 139648178307096) (lf 11879686309)) (node (lf 12819325083) (lf 111225898279995991730552880) (lf 139654620758136) (lf 12819325083)))) (node (node (node (lf 10000343173) (lf 69823216672815) (lf 8121147479) (lf 10000343173)) (node (lf 99516339658901) (lf 15906480325) (lf 3408153) (lf 99516339658901)) (node (lf 18144022437905) (lf 68725718556749) (lf 3482023) (lf 18144022437905)) (node (lf 7583703087) (lf 7584161893) (lf 126455917625396) (lf 7583703087))) (node (node (lf 11208417415) (lf 141300197744829) (lf 114852675792889672658419772) (lf 11208417415)) (node (lf 118208171548823) (lf 14027432137) (lf 3424565) (lf 118208171548823)) (node (lf 99517413499013) (lf 14967070879) (lf 3359103) (lf 99517413499013)) (node (lf 4094074917) (lf 1117024664621465828) (lf 138550679928886) (lf 4094074917))) (node (node (lf 86321394720901) (lf 8412634141899923931268) (lf 140203773386943) (lf 86321394720901)) (node (lf 972865490711134356) (lf 1761367) (lf 3490121) (lf 972865490711134356)) (node (lf 319497) (lf 999920078052524192) (lf 105563317338136) (lf 319497)) (node (lf 532535) (lf 1957999) (lf 116561655005256) (lf 532535))) (node (node (lf 82209907429036952849055752) (lf 128107132035271) (lf 17249050817) (lf 82209907429036952849055752)) (node (lf 8117414157133615890572) (lf 48934106505241) (lf 3514795) (lf 8117414157133615890572)) (node (lf 12684992677) (lf 1892455) (lf 116558702215196) (lf 12684992677)) (node (lf 68723570810909) (lf 9445818464107209818288) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 11074117765) (lf 106115691405471) (lf 7986798679) (lf 11074117765)) (node (lf 117110136316053) (lf 8707854109071898083468) (lf 3522845) (lf 117110136316053)) (node (lf 10805829785) (lf 14832804045) (lf 3252619) (lf 10805829785)) (node (lf 7583703057) (lf 7584161865) (lf 138550545711156) (lf 7583703057))) (node (node (lf 1677860873) (lf 1153027620231151792) (lf 139104127525053) (lf 1677860873)) (node (lf 7895918115861830975622) (lf 16174948497) (lf 3408183) (lf 7895918115861830975622)) (node (lf 125355869642884) (lf 17114587343) (lf 3539327) (lf 125355869642884)) (node (lf 12685058213) (lf 1117024664621449416) (lf 109964048269376) (lf 12685058213))) (node (node (lf 918828892453707908) (lf 47833655336967) (lf 1153061708313116862) (lf 918828892453707908)) (node (lf 17044376608787) (lf 103367511405016791359471638) (lf 3375445) (lf 17044376608787)) (node (lf 860209) (lf 1153042465383121056) (lf 117657945423896) (lf 860209)) (node (lf 434201) (lf 69826438291503) (lf 136353669906516) (lf 434201))) (node (node (lf 10109185061857406386195) (lf 7969930299079227113608) (lf 3227907) (lf 10109185061857406386195)) (node (lf 17044242358287) (lf 16711885013) (lf 3424613) (lf 17044242358287)) (node (lf 1433647) (lf 108203214782563847118569510) (lf 105563719991326) (lf 1433647)) (node (lf 106115557138605) (lf 1007715) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 1105927) (lf 140200686117047) (lf 113643749955258445950943320) (lf 1105927)) (node (lf 1237015) (lf 14966972615) (lf 3522847) (lf 1237015)) (node (lf 12953329821) (lf 16980353181) (lf 3449251) (lf 12953329821)) (node (lf 132504104607917) (lf 128108608659657) (lf 109963377180726) (lf 132504104607917))) (node (node (lf 110511187370119) (lf 1630403) (lf 1153060608667254972) (lf 110511187370119)) (node (lf 1677910037) (lf 102762974726248130400632852) (lf 3375425) (lf 1677910037)) (node (lf 127005875364007) (lf 17248805081) (lf 105562780467216) (lf 127005875364007)) (node (lf 103366241058964) (lf 68727060930605) (lf 126456722931776) (lf 103366241058964))) (node (node (lf 43432789811215) (lf 8486430125394151096454) (lf 70927023841345) (lf 43432789811215)) (node (lf 102815008792731) (lf 999917878962077846) (lf 3490133) (lf 102815008792731)) (node (lf 1532077) (lf 107598678058756990325784612) (lf 15771828248) (lf 1532077)) (node (lf 991257) (lf 9372026984762365821102) (lf 16643981419) (lf 991257))) (node (node (lf 46731190542357) (lf 12175328519692063703106) (lf 3482023) (lf 46731190542357)) (node (lf 105014166282391) (lf 14564270233) (lf 3408231) (lf 105014166282391)) (node (lf 16040468655) (lf 1071984270166769830) (lf 16643981347) (lf 16040468655)) (node (lf 139101174472877) (lf 8389599349) (lf 139101174472877) (lf 139101174472877))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a601e80410011 0x8442f5c4290895 0xae416a45ed882a 0x10b41fc82bc8bdf) (w 0x11f423f852909ba 0xe341b084f709f2 0x58a1c6c3bb0486 0x2210cc2190446)) (q (w 0xd5a1fcc03f0086 0x149c27a447d88d6 0xfa41b0847f8a12 0x17c6096838f032e) (w 0xb4e16c83f505a5 0x131c16cc53109c5 0x9541c5826905a6 0x17ce293852487eb))) (q (q (w 0x118e23183d10891 0xa122fac2d90919 0xafa196c337065a 0x2219bc2b905d2) (w 0x14ba2fbc0890126 0x112c2fcc5230a62 0x10a420983290862 0x29405580088bf7)) (q (w 0xba405182d68157 0x14222fec2b90836 0x11bc21c45f38be6 0x34a2ffc5e50b8a) (w 0x8840b14601822e 0xbfc2ea4217842e 0xbf42a946038602 0x1462302c6030ac6)))) (q (q (q (w 0xb22303c52f0a62 0x14c426b4609812e 0x62a306c4e30c17 0xf6e0b1821907b6) (w 0x13a2307c3a50849 0x184e28186118a1e 0x136a30ac52709b1 0x119c21e46178a3e)) (q (w 0x18661d6842688cf 0x15be2b480970add 0x173e2e780970b0d 0x168230dc5310a0d) (w 0x175a30ec581012e 0x142230fc595012e 0x13b426946218a4e 0x56c13f84a98952))) (q (q (w 0x56c23d84aa89a7 0x894083447b89aa 0x80e101843c8957 0x15bc04780910b11) (w 0x9e4144827a89ab 0x15be0b3816284f7 0x160a311c5cd0011 0x185428d46258246)) (q (w 0xc5c18982848c4f 0x18ae1a282e08c53 0x14ba316c30b06ad 0x18be224861b8c36) (w 0x12aa101c31f0405 0x22255c1190672 0x352318c0b30152 0x2208dc11b011e))))) (q (q (q (q (w 0x14a2319c0b1014e 0x17e421746358a3e 0x6040bc82348c6f 0x23404380088c73) (w 0xfe404680d48c77 0xfe2046c0a70c66 0x23406980cf010e 0x18f6125836a811b)) (q (w 0x18fe21884810a59 0x190629a851f09cd 0x836106821302b5 0x4253851708ed) (w 0x136429384c8894f 0x19160f6822a8c87 0x12e625c84ef09d5 0x152a323c1a902c5))) (q (q (w 0x192e2a686498346 0x1936096839306bd 0x193e2de82430b6d 0x16aa328c41b05a1) (w 0x1942329c5a50776 0x1fc2b446518572 0x185e30b85288cab 0x8da32bc4770001)) (q (w 0xf3232cc18102f2 0x196e1f683f10516 0x19762c382430b19 0x197e2d282430b3d) (w 0x22330c13f0c8d 0x129c0ad4663834e 0x129e30b82be82b7 0x7c40b14665885a)))) (q (q (q (w 0x124428784cc8ccf 0x20604086548923 0x123a32ac2110aed 0x76c2cd46158c2a) (w 0x1204270466983a2 0x138605085748903 0x17ea335c0130011 0x18fc261466d8422)) (q (w 0x37606e80ec8c7f 0x4d2337c1cf0ae9 0x7542dd41358022 0x19ce0ea85b88ce3) (w 0x33a17dc2fb0849 0x23208ac63b022a 0x12e416b43038606 0x199a25cc41b0386))) (q (q (w 0xc04212466783ee 0x19de29884f28ceb 0x19e619482090895 0xc4419b86170861) (w 0x185e20381ef010a 0x14941b081af085d 0x4da0d7c40709ea 0x11cc211467b82ce)) (q (w 0x19fe17e86690cfb 0x11cc340c1a30b05 0x75c33f82fd0846 0xd7c0a583748d07) (w 0x133c27784fb0a0a 0x163413483590812 0x1a162c3838b0cba 0x2840e5821d0ae5)))))) (q (q (q (q (q (w 0x78c0b14687813e 0x8ec11c8199033a 0xdc41fb844c83c7 0x1664194868987a2) (w 0x81c10e821f0ae6 0xaa429d812503c6 0x131c29a850504d6 0x13ac298851f09de)) (q (w 0x1a1c16b84e309ce 0x95434283a70b26 0x162c2c484170572 0x108417382f305ee) (w 0x11cc1c5803b0846 0x16442c1858f0b0e 0xca4169468b83ae 0x1a2a346c2ef04aa))) (q (q (w 0xf9a347c6830346 0x16ac28583d108ba 0x16bc26582ad0a3e 0xc4c18c826b050a) (w 0xd541a882a5062e 0xc8c2d0811905ee 0x1a3416982b90aea 0x11cc2d4859d05ae)) (q (w 0xb4e12a82ef082e 0x8ec11c81990ccd 0x14f410381250d23 0xf4422e82a90892) (w 0x15aa349c4290b52 0x42408f80c100fe 0x1fc18883368d2b 0x16941d384208d2f)))) (q (q (q (w 0xff234cc47306b2 0x108a34dc4050572 0x1a6c2d0869d85ee 0x10a434985ab0d32) (w 0x1a662cf841708e6 0x1a6e10b83290ae9 0x14f41fb819d089a 0xfde1e882a906e2)) (q (w 0x81c21083a70b56 0x197c34a8239047a 0x16bc0fd869d0b42 0x1454134826b0d32) (w 0x123426385350a0a 0x13ac298851f09de 0x16a416984e309ce 0xbbc20b809f08e6))) (q (q (w 0x862169c59f04aa 0x7ec21d8239078e 0x8f40ce8218878f 0x1a5c2b581f90472) (w 0x14f41e385af080a 0x197c1d385ab0552 0x135c34a826904d6 0x138c298848d098e)) (q (w 0xbdc2d082b905ae 0xb4c2d884230842 0x16a420b82ef04aa 0xb4e04f84730b3e) (w 0xdb2179c2f30845 0x86428ac13102da 0x1a5234cc239047a 0xd4a270c11909c2))))) (q (q (q (q (w 0x2fc19183370616 0x9ac16b82d1054a 0x147c26384d709ce 0x112429785350a62) (w 0x16c4214845d07a2 0x16a411c8699040e 0xae412a82ef082e 0x120434b4695880a)) (q (w 0x47c270856b0926 0x12aa240c40505de 0x14f42d8857500c6 0xb5c15486930142) (w 0x1324272853304d6 0x15ac34b84d90a4e 0x16ac34a81f90cce 0x16a4120865f074e))) (q (q (w 0x108412a82ef082e 0x168424084050572 0xbcc2d1842305ee 0xb5a249c59f08e6) (w 0x137427482c1017e 0x124c13484cd0a1e 0x9541778417080a 0xbdc2d082b90b3e)) (q (w 0x11cc17985a30846 0x16ac1fb85b0817f 0x197c10383a7078e 0x9a41358239047a) (w 0x131c29a850509c2 0x14c428f84ef091a 0x16a427184e709d6 0x168c12a82ef082e)))) (q (q (q (w 0x7ec2cf847305e6 0x12360b6843a87ef 0x46411c823d042e 0xfdc16b80a10aea) (w 0xae405f85af03f6 0x108c21082f70b42 0x95417784170b52 0x167c23982f30b46)) (q (w 0xfde2fa80c0817f 0x16ac26482a904d5 0x6640cd85270a7a 0x2fa249c23b09b2) (w 0xec17985a305a6 0x169c2cf84730716 0x1a0c34785810cd2 0x1ca169c1d103ae))) (q (q (w 0xc4415f44e180c6 0x1a0e15a82768beb 0x36e06c80db09a5 0xeba30dc61b07cd) (w 0x1a3e13b82790566 0x186e22e861b088d 0xa9415985e307a2 0x12a410646938852)) (q (w 0x134025820d84fe 0x12a630a80c08097 0x165430ac1a30b59 0x77c0eb82d30d2b) (w 0xaac13b42d383a2 0x26c239869c8557 0x108204dc1a30b06 0xe0234fc3a108e2))))))) (q (q (q (q (q (q (w 0xc04d46a1873a 0x2f403c80b9016e 0x19a203cc0f1059e 0x2e204dc5830346) (w 0x58a05cc1a3034e 0x47c0f182150436 0xb0415480810a76 0x14c426384d704da)) (q (w 0x1974204803b09c6 0x16242c382b90bde 0x16442c0858d0b26 0xbdc17e83850172) (w 0x11cc211842105ce 0x75c05e869f0136 0x1a8e04f82cf03a2 0x1a960028003016d))) (q (q (w 0x47c0fe805101dd 0xaa4040830b0a76 0x135c13682c1057a 0xec2718531098e) (w 0xae42f7865d0812 0xbdc17e85890b0e 0x1634211838f05ce 0x26c05c859308e6)) (q (w 0xb3c04f81d70d3e 0x75c03c86a3017a 0xca420980f10d42 0x11441ee816280f3) (w 0x16042cc821f0352 0x26c05c84730b22 0x123c06046a3817a 0x5a411c448f8a4e)))) (q (q (q (w 0x87c22983410476 0x11cc2c085990846 0x1e4351809b0172 0x7440eb80bd01e2) (w 0x68c2b94079859e 0x5a40d040b98aea 0x78c11d823902fe 0x16442c184730232)) (q (w 0x9b21a0c1a30706 0x136415485270992 0x102401d86970a7a 0x197c2d7856b0332) (w 0x7e433385a10b3e 0xb9c17b82fd03f6 0xe3c211823b0472 0x16942d584730232))) (q (q (w 0xd042c086690b52 0x1a7c35081d103ae 0x190e321826c8683 0x14f403d82a90582) (w 0xae4204803b037e 0x167c32f8167033a 0xbdc17e823d0b42 0xe3c21181f705ce)) (q (w 0x16942d58473042e 0x75c2c086690b52 0x117433246a383a2 0x1a9e18883bb0852) (w 0xd0407f81c50d45 0x1e405c86a10d3e 0x1a8a03cc1d703a2 0x1a0205cc6690232))))) (q (q (q (q (w 0x1a841a080b9043a 0x3b207fc1d70d3e 0x204185811f03fa 0x135c16082bd00f6) (w 0x197420484e30a62 0x16242f780e30572 0xbdc20983290506 0x108c2cc83df05de)) (q (w 0x11cc10f858702c6 0x16342b983a50312 0xe0c2c885830d0e 0x6ac0d181a90702) (w 0x71634f86a10396 0x43c1a0c4a90581 0x6740df853d00f6 0x119c2d744a982ce))) (q (q (w 0x8f4233c4810692 0x58c33382270952 0x16a40f283830312 0xae417385750142) (w 0x42c03f834083cb 0x7e40f282388683 0xec1a0856b023e 0x167c32f82b90812)) (q (w 0xb9c17b82fd0b42 0x15d423980a10846 0x7142c086690b4a 0x7440eb807901fe) (w 0x11cc17940798d42 0x71633485a301ff 0x11cc17981a30b15 0x10bc31a84f683cb)))) (q (q (q (w 0x79434046a186c2 0x75c0e881c503cb 0x75c169869500f2 0x162a03cc1d103be) (w 0x79207fc58301fe 0x68c2ca41e583ae 0x77c0eb81e505a7 0x1a56188866483cb)) (q (w 0x11ac21884290bcd 0x75c16946a388b2 0x101434b42d383be 0xddc27785048d2f) (w 0x1a341e886a989d6 0x87c2b985990142 0x1a3612a8417043a 0x10142b980a10681))) (q (q (w 0xdb42cb81190482 0x5cc0ff85690476 0x58c0b781fd02d2 0xe9c2c9868d0352) (w 0xae401d82550d0a 0xbdc17e85890b0e 0x1084211838505ce 0x105c2c884730272)) (q (w 0x1aae0eb81410b1e 0x102415c80810d29 0x16342c483bb08ba 0xe7417382f70b26) (w 0x10a421084230d3e 0x7f40ff85690b2e 0x87c10a859902c6 0x58a34ac59108e6)))))) (q (q (q (q (q (w 0x16620f9c1f303fa 0x1ab6191832908a6 0x1a9a357c33908a5 0x166420482b90102) (w 0x11442c685890b2e 0xb9c17b859303fe 0x1a7c3308379073a 0x7cc2b484210846)) (q (w 0x11cc35581470d2a 0x51e0eb81a30b22 0x16242f7808107ed 0x166417382f70652) (w 0x114405080370846 0x49420b85730a76 0x163c084811f0232 0x5e40c0813f0476))) (q (q (w 0x11cc0eb8147030a 0x9041b640818346 0x67c2c383b107ea 0xb9c17e816702da) (w 0x108c0b180a1006e 0x15cc29d86ad0842 0x8e408c81250352 0x163c2c88473046e)) (q (w 0x1a141d38592828f 0x161c01d82550d1a 0xb9c17b82fd0b12 0x75c2108423070a) (w 0x51c0c2c41708e6 0x19640eb81390b1e 0xaa429d414788e6 0x8f4136819d06f3)))) (q (q (q (w 0x15a4298811f098e 0xae42f7834109c6 0x162401d82430812 0xbdc2c985870b1a) (w 0xe141d2839d05ce 0xca421084230d3e 0x16640b180a10826 0x87410f82150ae6)) (q (w 0xd021d8c59108e6 0x162412184090572 0xb9c17b85870b1a 0x108421183a5073a) (w 0x15cc29d80370142 0x47c08c81250ad2 0x19640a383b10472 0x75c23981a30102))) (q (q (w 0x16dc1d585bc806f 0xdc34040818776 0x75c03c81e505a6 0xc442538430828f) (w 0x79622e84050852 0xb4e1bb861305ad 0x167c01d838b017d 0x169c0a4867f005e)) (q (w 0x16b433481d70b02 0x7920a4c1d103be 0x7e42d7856b00fe 0x89a1fac1e903f6) (w 0x77c2d681c50172 0x2640df43f783a2 0x8dc11c8167023e 0xc0d2816307ee))))) (q (q (q (q (w 0xfd432c8143000e 0xb9c17b85a10572 0x108421185ab073a 0x2f422081490d3e) (w 0x75c2c081c50b52 0x77c2d6866908e6 0x47c11e409983a2 0x2841a084a90ad6)) (q (w 0x12ac20481630aea 0xac2d2865f034a 0x5140a1839d005e 0xb9c21085a90cb2) (w 0xbdc2d082b905fa 0x8ea0a2c4730846 0x16bc0bc81810902 0xec0a281fb0cce))) (q (q (w 0xbdc17e85a10b3e 0x11cc04c85b10846 0x160433485a9038a 0x75c03c81470b5a) (w 0x124a03cc1d103be 0x168401d86970902 0xb9c13882f70b3e 0x88c2108423070a)) (q (w 0x7e433385af0ad6 0x7142d8847303f6 0x75c2d685810b52 0x26612981d103be) (w 0x1abc05b41458346 0xdc0e581ab0062 0x11cc10f80ff059e 0x2640a285950b32)))) (q (q (q (w 0x1e40ef81d7017a 0x6ac01880088133 0xdc08c81cb0d4a 0x87c07f8239059e) (w 0x2f42ca859908e6 0x1e411f81df03ae 0x30205bc1a30132 0x1ec087826b0922)) (q (w 0x6fc29e80a10552 0x59c0ce85750b56 0x8f410c8225033e 0x168401d84670472) (w 0xb9c13882f70b3e 0x11cc2108423070a 0x16042d481c50b62 0x75c04c80b70b5a))) (q (q (w 0x1e412981d103be 0x98401880be8133 0x9c41c2823f0b4e 0x2de23984210846) (w 0x2fe266861105ad 0x197c2ba82690142 0x2dc34f839d0172 0x167c2d0803b0572)) (q (w 0xe14173827105ee 0x11cc12984210846 0x16b40e282cf0b02 0x2e60eb81d103be) (w 0x306183829f0675 0x16b40e284130171 0x108205cc1d103be 0x10f42d7410f88e6)))))))) (q (q (q (q (q (q (q (w 0xfd411c83490902 0xae405b869f0b56 0xbdc2cf85a10076 0x43c21182e704e2) (w 0x71423982cf0172 0x77c0eb85ad0b02 0xf5c26940b783a2 0x68c05b40b987aa)) (q (w 0x108a0a2c0790132 0xdc345414785fa 0x26405b814701fe 0x5142ca847300f2) (w 0x9a20a3c1df03ae 0x162412182b9017e 0xe7417b86870b1a 0x108c01b82ef070a))) (q (q (w 0x2dc12980ff0842 0x165423980790132 0x51c0ef81d7028a 0x1a541d840378076) (w 0x104c01b403b8436 0x3fc21083a50b0e 0x5142ca8473028e 0xde0ef81d70132)) (q (w 0x142a03cc2fd0c1d 0x14041f180998a3e 0x75c01b809a816f 0x97c13980d2806f) (w 0x2d4170829f068a 0x9c31580d28137 0x17da04dc0b50136 0x2bc06980cf004e)))) (q (q (q (w 0x11241088577022e 0x160c280851f0a6a 0x166c09d81cd06ee 0x11641c285b50136) (w 0x26e12985bf0822 0x82c107832509a5 0x111c14c8287077e 0x14d41f383e30892)) (q (w 0x1404298851f0a0e 0x10a409d837709fa 0x34a05fc3d10822 0x45c0568261004e) (w 0xca42de85770756 0x14d41f184470776 0xe1418085b50a16 0x11b42e3842908b2))) (q (q (w 0x11c42e183d10822 0x16ec23485c90b7e 0x51e0f781b4828b 0x47403d85830ada) (w 0xc406980d10346 0x16f41d58261004e 0xddc1f983590296 0x147c257850106e2)) (q (w 0x16ec05f859b028a 0x15f42da82530136 0x153c18085c10b66 0x10a422c8385006e) (w 0xf44208846d0b8e 0x17242df84710b86 0xaa4040409b88d2 0x14c428383e707c6))))) (q (q (q (q (w 0x14fc19484470a5e 0x34c30081210aee 0x20621483850602 0xaa4103862f07cd) (w 0xf42db81cb0a7e 0x2c404083f9004a 0x10a41c285b5000e 0xaa428383e6828b)) (q (w 0x17a4297853f0a62 0x72c10381ab0892 0x16d412a83770272 0xfe20a4c3d10822) (w 0x2040a485b70356 0x10a422c83850b6a 0xf44208846d0b8e 0x11a42e484710b86))) (q (q (w 0xdc41fd82da8103 0x16f41d585b704aa 0x14c428383e30776 0x15dc19484470a5e) (w 0x1404040809f015a 0x10a422c838509ce 0xf44208846d0b8e 0x11a42e484710b86)) (q (w 0x6a418480e08103 0x4541a781050356 0xca42bb8117015a 0x111c15282070646) (w 0x142c29a83e70892 0x16d40a280810a3e 0x10a422c83850602 0xf44208846d0b8e)))) (q (q (q (w 0x11a42e484710b86 0x2de05b83728103 0xeac2de83590776 0x4ec05f82550b6e) (w 0x16cc2be80810b36 0x171c22c83850b82 0x170c1e8841108da 0x20623485c908e2)) (q (w 0xc8c2bb80af05c9 0x45622484470422 0x27c05786550385 0x14dc26284bb05c6) (w 0x10a4180813b022a 0xb8a08ac3d10822 0x16ec08a859b016a 0x17242e1809b0102))) (q (q (w 0x11b423484710b8e 0x153c18085bf08b2 0x183416b4081806e 0x105c12a82e9066e) (w 0x204211409b8572 0x20601b854f0602 0xf441dd845d016d 0xca42f640b786b2)) (q (w 0xd7423f83e2822b 0x153c04086748293 0x117405f4081806e 0xdd2105c565017f) (w 0x132427f8269029e 0xba432684f50a4e 0x83e20b83590486 0x7ca0a3c085028d)))))) (q (q (q (q (q (w 0x8fe11d823d0436 0x13cc134815306bd 0x97e27e8531098e 0x954204820f0c91) (w 0xf4435482d0841f 0x87c2a385670652 0xd4a130c417043a 0xc2c1918539024a)) (q (w 0xafc16882a50552 0x131c26b84e904d6 0x13f428185310a1e 0x11442b342698572) (w 0x9ce1e7827187a2 0x6cc130826906ee 0x52c0a981a30a96 0x1074302825505ce))) (q (q (w 0xbcc2ab82b9082e 0x11cc21182f70aaa 0x5e40ce81628367 0xe429c81250476) (w 0x72c25081a902b2 0xb4c27e809f0a62 0x157c130827306ee 0x98620b825505ce)) (q (w 0xaa429c812503c5 0x138c29884c704d6 0x157c0e5809f05ae 0x14d4282868883c7) (w 0x139c275851f09de 0x151c2b3832905a2 0x105c103821d043e 0x4e40a781e284d3)))) (q (q (q (w 0x6cc205864a829f 0x1584134814f04c2 0x7041078559074e 0x954173810f070a) (w 0xae420b841d0c0a 0xbdc2aa82f30aae 0x41a0a7c4730846 0x8e4191866702fa)) (q (w 0x13a408c86510476 0x27c051850f0a8e 0x157c1bb82d30a06 0x159a0d9c2b9082e) (w 0x5f42b084ab017e 0x7ec33385650336 0x151c08c823b0472 0x15742a8809f0146))) (q (q (w 0x15820e0c5490abe 0xd642ac83a704e2 0x13ac277850506ea 0x6cc1e781c105ae) (w 0x954173838508e6 0xae420b841d0c0a 0x6ce09d82f70aaa 0x5b42b0843b0415)) (q (w 0x159c0fb823d033e 0x151c08c8225042e 0x6cc10384b90146 0x153409d81cd0a96) (w 0x155412a82b9029e 0xb9c17b86050aae 0x11cc20e842305e6 0x15742a8810f070a))))) (q (q (q (q (w 0x382087c5490abe 0x4060838101065e 0x53e18e82af06ad 0x100c1dd814b0291) (w 0xf441ac80b708ba 0x526305852e816f 0x85a0a5c4290c35 0x6ce11c823d033e)) (q (w 0x2242fb80210201 0xa943164101811e 0x2de20880b68383 0x78e0f783110bf5) (w 0x35c02d805d02b5 0x43407d80fd01b2 0x366180842280bb 0x2042398037021e))) (q (q (w 0x43e23980d881fb 0x11cc07e80d90ab5 0xe0a040c0370102 0x99c09c83cf04a6) (w 0xe4154815907ca 0x10b40e083e881fb 0x1a820adc42908ba 0xfa20e0c2430776)) (q (w 0x14a40ad420b8c42 0x149c27b85090a3e 0x90c1dd81af06c2 0x6be22e8429025a) (w 0x56a0a3c4b1028d 0x14bc29885230a0e 0x15e420983290bd6 0x11740d783bb0ba2)))) (q (q (q (w 0x6be1ef838282b7 0x17a42db82a90a7d 0x35406780a707f2 0x3c067420f8b6a) (w 0xd14004826181a6 0x6ac17182e104ba 0xb2212ec5b5016a 0x15b430b8673012a)) (q (w 0x1164130811d0696 0xaa412085f084d3 0xd2c04e853f058e 0x34c068811d0242) (w 0x5141e78383004e 0x16d413480090282 0x101c0d6842908b2 0x109423685c70776))) (q (q (w 0x104c03c85b70602 0x43c06c84690b92 0x16e2068c1ab0102 0x30c2b682c90c2e) (w 0x30e22c811d0696 0xb2c2f882430b71 0x83c2f480130a7e 0x15b20a2c5b501aa)) (q (w 0x25431d85b90c2e 0x18cc0618145041f 0xc040d580d10162 0x172421484590b6a) (w 0x171c1dd840708d2 0x1e42db80d908da 0x83a061c081021e 0x30c2dd40d18b6a))))))) (q (q (q (q (q (q (w 0x36418085bd04ba 0x1092061c081021e 0xe842134145873a 0xaa4105420f88e2) (w 0x30c340420b8a4a 0xc040a2820f0b86 0x6fa061c081021e 0xd842b68127011e)) (q (w 0x18242dc864f0622 0x10b4217830b03d2 0x16f420184f50a4a 0xbc018838284bb) (w 0x4842f480d50bee 0xf8c15483cf0a7e 0x974293850907d2 0xeec2db85b5034e))) (q (q (w 0x34a134c4290b7a 0xaa429f81210bd2 0x974293850907d2 0xeec2db85b5034e) (w 0x2242f4425d8b7a 0x9c609080d3019e 0x1724214826904b9 0x116423684690b8e)) (q (w 0x160c33a83a50846 0xe3c061859b039a 0x5142de820f0b86 0x30e0408301021e) (w 0xfa404cc0990995 0x83e01c82a904da 0x132c1b0815304d9 0x142c293851f09ea)))) (q (q (q (w 0x6fa12ec3e90a12 0xd840f4807b024e 0x13d4134c42f0582 0x143c293852b09ba) (w 0x9ce204850d0a12 0x136427a852504d1 0x5e411d42698812 0xa1e0fb8667042e)) (q (w 0x8e411e819d042d 0x664031818a8533 0x7dc3338287042e 0x68c2a642878532) (w 0xa1c2a381150533 0xf3c13485270a66 0x157c214827307c6 0x8f2134c3bb0572))) (q (q (w 0x88c10c8667033a 0x9a42b382738d22 0x157c1078539024a 0x9ca134c3bb0486) (w 0x7e40df4273824a 0x49c188807b0a8a 0x13741b082bd0582 0x1334277850f09f6)) (q (w 0xe4154826d099e 0x11742b382730a72 0xae42af83bb04d2 0x10f2134c4090486) (w 0x5b411e42878616 0x10f414983490792 0x15940fd829f8876 0x15842aa855904d2))))) (q (q (q (q (w 0x18142ab8385073a 0x108434f82e705ee 0x157c20e842305e6 0x157c14f426988e6) (w 0x5ac0f3816285cb 0x3bc076823902f6 0xc2c03d811f047e 0x51c15e82c10a8a)) (q (w 0xd8427c850f09ba 0x4b417285650776 0xae42ac82430812 0xe141ce85610aaa) (w 0xb9c17b86050aae 0x108c17984210d3e 0x152c239855f083a 0x67c0b1414784d2))) (q (q (w 0x8e411e82150436 0x7340a3854c83cf 0x6d20a3c2690a96 0xb9626f84ef0966) (w 0x90c1888085057a 0x66c0f942ef825a 0x3f429c4309847e 0x66425184c90a12)) (q (w 0x47c11f81f30a4e 0xbbc1b0854509ea 0x10240f4855f0776 0xb0207ec243025a) (w 0x8042a2808505ca 0x4b412180fd0aca 0x155415c85590812 0x18142ab8385073a)))) (q (q (q (w 0xbcc21082e705ee 0x7a434f85610846 0x152c0e6854d028e 0x30c2a7847304d2) (w 0x20601b841d0102 0x10c407ec6350a39 0xffc214845b083e 0x51e16c8518825b)) (q (w 0x103417583110259 0xb66303841e84d3 0xae420f814705a9 0x19042f7414785d6) (w 0x116c16c85ea85cb 0x440df42d9881a 0x74c325400f801e 0x20401b856303b2))) (q (q (w 0x107c31382be864b 0x10341ca83ff05d6 0x52415f432f8572 0x101418882b9022a) (w 0x15c42d685d90af6 0x1ec2f285e70c3e 0xcbe188832e8293 0x16bc2d885a30ad6)) (q (w 0x5240e985a10b56 0xcfc03d808f020e 0x33417382f905ea 0xbc015802501a6) (w 0x11d423581a30286 0x18e411c845908de 0x6e41a0c123035a 0xe641c485d28693)))))) (q (q (q (q (q (w 0x4b418885a0869f 0xd4e20682e705f2 0x18c417880430b3d 0x9a418885a3025a) (w 0xb2a1aec40d0b3a 0x16841b8c1a70cd6 0x354017835d86ba 0x16c41ca8353019e)) (q (w 0x8ec23a846b0b56 0x16bc2b5866702f2 0x74c0d1859d0b52 0x7e40fd81e90246) (w 0xe262e6837086e7 0xdb42ed439d81aa 0xe961dc83bb0743 0x17541cb82a907d2))) (q (q (w 0x17a41fc80130a86 0x14240db81a70012 0x101435185250a4e 0x3541ce85d70622) (w 0x17942e681e90246 0x11640fc857103f6 0x70a0dbc4750bc6 0x14242f783e7088a)) (q (w 0x149429384b709ca 0x10142a186a30552 0x17641cb80730622 0x1814064834d0bae) (w 0x6dc17382f905ea 0x4e4091809f005e 0x15c40fd85e503d2 0x199c0c1817903f2)))) (q (q (q (w 0x11d42f184590bc2 0xec623585e7082a 0xc44202866d0af5 0xcfc2eb85d9020e) (w 0xec406782f905ea 0x15c40fd85e503d2 0x179c22c818303f2 0x199c0bc823b08d6)) (q (w 0xdcc30a81230bc2 0x50a1a0c3410692 0xd2606681a3004a 0xee4140805502e9) (w 0x10a4081866501c2 0x5240398311080a 0xd3419f85e50bce 0x1164237846b0462))) (q (q (w 0xb9c2b8807b0246 0x187c17a85d90572 0x90412183a081c3 0x149c264810384da) (w 0x1014140c33709b2 0xe5c01c82a90622 0x10ec2f185430bca 0x8f40b6819f033a)) (q (w 0x6940dd816301c2 0x24c03d85e10cce 0x15c40d6861f0112 0xbd42ec82e7011e) (w 0x68c070c12301a6 0xac01280d30c0a 0x173409183490bee 0xbc0a141bb8302))))) (q (q (q (q (w 0x16c20e4c1810392 0x11ac2d785ab065e 0xcbe22c846f08ea 0x16c42d5819f0431) (w 0x146c20f845b08ca 0xc4419b84d90a4e 0xdce20784010b52 0x8641e3819f053d)) (q (w 0xa1c19b429f847a 0x69411342878b3e 0x107c23085ab0366 0xa1c26c85270a36) (w 0xdcc2d7829f0b62 0x103c1cc832f047a 0x15ac20085a30b3e 0x187417382f505fe))) (q (q (w 0xd24069807b011e 0x16a40a18667004a 0x7240c08123035a 0x7240dd81d30346) (w 0x68c2d041438682 0x168a0c0c5d703a6 0x6ee2ec81d30346 0xbe417a81810572)) (q (w 0xd7c33b84e28303 0xd6412a824305ae 0xfb41cd85da850f 0x10cc15e83b90486) (w 0x14c42f1852309ae 0x17bc2fd84e308ba 0xca418884050852 0x15ec2b885e50826)))) (q (q (q (w 0xb9c30285d70bce 0x16c41cc8268853f 0x16842cf856b0b5e 0x85c0c4829f03a6) (w 0xa7e10381630432 0xd062f081d30b51 0xdcc0b3807b037d 0x11ac10c81f7047a)) (q (w 0x197c09881be8693 0x13642fa82bd00f6 0x146c2ba8527042e 0xb640f4841f0652) (w 0xd242d8835308b6 0x81c17381230622 0x100417f859f081e 0x58a1afc2f90b42))) (q (q (w 0x5ec2468373834a 0x11bc0fd83b1847a 0x48c2b5835f0b5e 0x80e237820286bf) (w 0x1a6a1e3c17b0add 0x16c407782d902e2 0xf1c11e846b068e 0x6fc0d282030b5e)) (q (w 0xe641af81f9011e 0x74c2d0859f0802 0xbfc17c82e70246 0xb9408a4171840e) (w 0x80e20d80a30652 0x1ec04785f50ae1 0xb40d742e5880a 0x32c2fb80e100ce))))))))) (q (q (q (q (q (q (q (q (w 0x19e11085cd018e 0xedc06680270701 0x4bc09880ab0012 0x48c0d38067037e) (w 0x19e10b85cd05fe 0x17942f382030af6 0x11bc23a846b045e 0xbe42eb82e708b2)) (q (w 0x67c033412f8b5a 0x8f40bd8163044e 0x4bc09181a50372 0x1a4151838280cf) (w 0x89411180e1005a 0x32c2fb806704e6 0xb609785cd018e 0x7dc11e8167037d))) (q (q (w 0x6fc0d283c680cf 0x8b414f4069847a 0x7a40fd81f903e2 0x85c2bd80a300d2) (w 0x16b4097802d00ce 0xbe409181710c0a 0x80a016c34105fe 0xd6c1fe406988ba)) (q (w 0x423c84ed09e2 0x9b4135824304ae 0x149c29884c90a26 0x1f404185250a46) (w 0x10a422e81e50862 0xe5c15484510bce 0x15c42f184050622 0x66c0bf80390bca)))) (q (q (q (w 0x7a40fd81f90cce 0x1a4411c823b0a86 0xdbc0c082e70246 0x175c2bf85cb0bbe) (w 0x2aa041c41b05f2 0xdf408383b70266 0x59c0b1817f02fa 0x38611981bf034a)) (q (w 0xaa403680e700d5 0x16403185430072 0xf9c13282d681cf 0x62c08383cf013e) (w 0x142426d82bd01ce 0x149c28f848509ca 0x79435185250a52 0x7e433385710622))) (q (q (w 0x15ec070823503d2 0x179c202839700d2 0x11ac19f85e50bc6 0x20c22c846f08ea) (w 0x60417f82e70246 0x106c17c85d70b9a 0x52403281068107 0x199c22c846b067e)) (q (w 0x6b411a823b03f6 0x23c17a82e70246 0x1962e685f7018e 0x19442bd8323020d) (w 0x133428784e90bfa 0xaa4129839704d6 0x150c01985e30072 0x3860cc817d0336))))) (q (q (q (q (w 0x121403680e900d5 0x150c29380390552 0x79402c806109b2 0x178c2f3810705ca) (w 0x11ac19f81490bca 0x8e422c846f08ea 0x15c403280e10cce 0x23c06380cb0bee)) (q (w 0x175c2d6808300f6 0x48c0d685cd0c0a 0xd0417a82f905ce 0x50c0c081a3005a) (w 0x23c197856a80b3 0x6942b7406580f6 0x199c11c8065037e 0x133c13540838246))) (q (q (w 0xe0c290825309de 0x38611c8459083e 0x15ac22882690b61 0x7ec0fc82330b5e) (w 0xb9c09180e103d2 0x100417f859f081e 0xe415482f90b42 0x5fc0cd853d0b56)) (q (w 0xbe42d080830332 0x38617f859f0732 0x16bc2b583530b61 0x7a40fd81f908d6) (w 0x384073c2350476 0x1640e9859f0732 0x60417f8123005a 0xb60d183410286)))) (q (q (q (w 0x16ba02cc12301cd 0x119411c80e183f6 0x13bc290841f08b2 0xe4154826b099e) (w 0x6640cd853d0b56 0x100412a80590106 0x5c42d0859f0b4e 0x48c0e9840f069e)) (q (w 0x20e17f82f905ce 0xd64120836b0bb5 0x5641ba82bd024e 0x143c252850509ba) (w 0x9ac26784cd09de 0xed42f180390552 0x66c20283110a86 0x199c2f285710332))) (q (q (w 0x17741c581fb03f2 0x178c05f85e681cf 0x11bc23a846b0bca 0x3a62bf85cb0bbe) (w 0x39e11c80e70475 0x12342f180bf0bc9 0x179c0fb823d0366 0x28c2bd8225042e)) (q (w 0x3a407382070972 0x9541c584190276 0x18142eb85dd0b5a 0x20c2ef85cb0afe) (w 0x48c0d18341005a 0x60417f82f905ce 0x51a016c2f50376 0x25c1654083881e)))))) (q (q (q (q (q (w 0x7ec1d88238817f 0x3a609185af01cf 0x3a40e980e70bc9 0x8a404083410246) (w 0x16bc0e985e481cf 0x8a404080e708de 0x10b42f983e881cf 0x1764174814881d3)) (q (w 0xf3c1c1412f8c3e 0x52c1e8813b8bba 0x4bc16f8323028f 0x1754154842b042e) (w 0x178c23585e70a86 0xdb20a4c45908ea 0x4c40ba80550522 0x9c13082310292))) (q (q (w 0xeec2ed83b90bee 0xfe42ea82a901d2 0x9c42a1808901a6 0x23c2b883110b9a) (w 0x48c067861f080a 0x11ac2f38429035a 0x15623a85e308b2 0x15408082e3025d)) (q (w 0x1054215815f03ee 0x17dc01280270b5a 0x33c04785cd01a6 0x11ac2f381ad0246) (w 0xe0c1da405588b2 0x8d40d0817f06ce 0x844299844882b3 0x14942bd83cf0a4e)))) (q (q (q (w 0x8cc21881010316 0x48c0f481f10cce 0x179c214841508b2 0x94202802108d6) (w 0x15c418885cd0bee 0x5f60d6861f011e 0xa5c2ee836306fd 0xcf40a5828507a2)) (q (w 0xc8c19583310686 0x5fc080812f05be 0x8d40ac81a102c2 0x154029814902fa) (w 0xc4407483bb0bb6 0x15c420280250552 0x187c2fb80270a86 0x34c1308271011e))) (q (q (w 0x10ac09181ad019e 0x11d42f185cd08b2 0x179c21485ad082a 0x1772029c26308d6) (w 0x9e413b839f0d26 0x14c426b82c30482 0xca408a85d50a5e 0x15ec2ec812f0572)) (q (w 0x2ac31884050622 0x1ec049861f018a 0x10542e6842b035a 0x1562b885ad0bce) (w 0x48c06a8023036d 0x52600786628203 0x35401181018202 0x173422c812300aa))))) (q (q (q (q (w 0x8c0a4415988d6 0x3520bec1f90236 0x56401885f70202 0x2042e6812302fa) (w 0x17e408a41018452 0xc442bd85d9085a 0x24c30f80ab0c62 0x6b408d80d50ae2)) (q (w 0x18da0acc4290b9a 0x15ec0df811503d2 0x29409bc1370bb2 0x17341fc80430152) (w 0x3142ed84030852 0x150c105842e8303 0x62e007804103d2 0x62c0558631026d))) (q (q (w 0x10a42e681810baa 0x3142ed83bb0806 0x2ac1138234826f 0x7dc0df800f02ce) (w 0x31409b815d02be 0x176c20183bb02b2 0x173422c81230202 0x179c23a85e30b5a)) (q (w 0x40623582290102 0xaa402983b901d1 0x15c420283110baa 0x187c2fb803f0a86) (w 0x33c0698271011e 0xd0409181ad0202 0x11d42f185cd08b2 0x8a404085e70852)))) (q (q (q (w 0x8cc270403f88d6 0xc442b840538cce 0x5c1c680ef0203 0x31c05581bf024e) (w 0x199200bc2e70b9a 0x40603d808f0202 0x116402980170199 0x2f4016803e802f)) (q (w 0xe0201fc2290102 0x34c06a85f70062 0x69c1fc415f8246 0x17542ee814302be) (w 0xe141cb83870c0a 0x2f42e685e3007e 0xfe23a82290102 0x187403286310b45))) (q (q (w 0x6b406980d50126 0xb20a1c59d0246 0x57e1148081017a 0x7a40fc835d0ad5) (w 0x60601180c50b3a 0x604011859d0291 0xf441c185a68317 0xaa4191814b079e)) (q (w 0x9c2d1859f05be 0x19429e83f9004a 0x9c4044861d0bee 0x57c0a1818b019e) (w 0x16ac2d88395081a 0x11ac01f81d30b3a 0xfe09181ad08ea 0x1a3c1f7828f04a1))))))) (q (q (q (q (q (q (w 0x17ba032c3a30566 0xba419b815f8c1a 0x196c03281a58baa 0x178c0cd823b0312) (w 0x1734215832908ba 0x9ec1284065880a 0x26c2ea41af8d1e 0xe0c2ee83af035e)) (q (w 0x86411d819b02fe 0x7dc33380650bce 0xc82032c4050b9a 0xd5c13b8307051a) (w 0x6940d9c2b306aa 0x10ac194845d0bc6 0x6962b88311080a 0x11dc00080d700ed))) (q (q (w 0xc9c13f84d10a2e 0xb0c123824500ba 0x143c26e849d0916 0xf94190850d060a) (w 0xd541a882a5055e 0x81c15c83cf089e 0x1de1d781ae8003 0x1772000c0010706)) (q (w 0x17541db809b0702 0x35c1c7800081af 0x5940cf85e30776 0x19411c823d0432) (w 0x17342ef842b0bb6 0xc44202857f0b96 0x179c13985430ae2 0xd52032c41b034a)))) (q (q (q (w 0x6be1248275065a 0x11f20dbc36d06ce 0x6dc1e582af0526 0xd9a0dbc1f7037a) (w 0x8640d7813102da 0x6dc11c823d0d32 0x90413641318366 0x178c33382a90d32)) (q (w 0x13241ec83dd070a 0x136429383830702 0xba419b80390bba 0x19409885d50136) (w 0x6942f382730a86 0x101403d85cd0856 0x19620d85710622 0x69633383dd0705))) (q (q (w 0x8e410c81650001 0x179c1398543034a 0x178c1c783bb02b2 0x177c21581b300ee) (w 0x101403d857f0b96 0x176403285710622 0xc4055857b0c62 0x17342fb801f005e)) (q (w 0x24c04b81ad0c3e 0x46c06a80d3013e 0x178a000c5db0246 0x864136819f0552) (w 0xe411c823d0992 0x13642a181a50a4e 0xe4c12182730bba 0x4bc04d82e9066e))))) (q (q (q (q (w 0x10ac2ed80010baa 0x15c4188840500f6 0x15ec31885d900ca 0x7c01780310156) (w 0x6b430f85cd0bee 0x34c04f8093012e 0x48c2d6811b01aa 0x90426b82c28003)) (q (w 0xe1429782790a62 0x4c42f38055022a 0x25c03d85ad0856 0x46c2b88311080a) (w 0x2ac2bd85f70062 0x24c31885d90572 0x35430f85cd01a6 0xd5202ac1ad0246))) (q (q (w 0x1a64227824d0512 0x17740d283830472 0x1542ea812f0136 0x15ec2ec80650002) (w 0xc4400f802f0062 0x17dc0558631080a 0x1ec04980970c3e 0x46c06a809f0ae2)) (q (w 0x10ac09181ad01a6 0x6fa000c5ad0b9a 0xb4000401f8cf6 0x20401f8341017a) (w 0x1f432b40018452 0x36c26880eb0a2e 0xf0402f805b04fe 0x1254219806d0786)))) (q (q (q (w 0x132c28f8529090e 0xac41908267060a 0xb741aa8351054a 0x434201842b04a6) (w 0xe0c12183110576 0x179c32d84290766 0x8ec0e482190312 0x172c2ef842b0336)) (q (w 0x5dc2b885db0afe 0x5fc11d402f8baa 0x156199821908ae 0x178c02dc45d026d) (w 0x179c05f85d7005e 0x48c057857b00aa 0x7dc0fc81e9006a 0xce422a402f8cce))) (q (q (w 0x5fc2f1805b0bce 0x2ec10b823b0336 0x150c2ea8393005e 0x2c02080130086) (w 0x8c2d68123000a 0xbe33381f70bb6 0xfbc1ab82930799 0xadc159804680b7)) (q (w 0x66c11d818900b6 0x1734017866280bf 0x3c00f402f8046 0x48c017801f847a) (w 0xc1c190402f818a 0xf141f5835506ae 0xa4c145835680cb 0xdac1b880650796)))))) (q (q (q (q (q (w 0x196008801306da 0x1de1d482b307e1 0x1c41f7829500ad 0x62403b8047056e) (w 0x15e0cd823b030e 0x198a038c2e900d1 0xbc0be806700ca 0xd0409180c50046)) (q (w 0x2042e6803f0856 0xb7a017c0010452 0xba432140778656 0xa1403b85d9066e) (w 0x173415282ad0562 0x8ec0c483ee80fb 0x67c1b9409b8336 0x26c333823d022b))) (q (q (w 0xd5c18383210526 0x176c121807d06aa 0x10a422e80e880fb 0x4de19982de81d3) (w 0x4dc2ec80a301ad 0x3a42f384ab0af6 0x1f42f183bb0552 0x101421585db0726)) (q (w 0x35e2ea85710622 0x56615883c50135 0xb7c03b83310509 0xca4051815e80ef) (w 0x1dc2ec833705d2 0x179c2bd841502b2 0x66c11d83db042e 0x17340f881f70cce)))) (q (q (q (w 0x8f40bd811480ef 0xc4420280770472 0x5661c185dc822b 0xc8c2f38415028d) (w 0x179a0afc2df026e 0x5de0f481a503ca 0x8f40bd85150341 0x9542ee81770472)) (q (w 0x1324136826b0482 0xcdc17484d90a4e 0xaa40af85d90572 0x35c08a85e3072e) (w 0x9401380210baa 0x15c41fc84050622 0x25c30f85f70a86 0x9c403d808f0112))) (q (q (w 0x48c0d6802f019e 0x16b42e6803f0682 0x401a82290102 0x8a404080bd005a) (w 0x197c01c826c8003 0x11942d581b30b3e 0x10ac2d28391083e 0xe641a4402f87fe)) (q (w 0xbc098859f08a6 0x16c415282730a7a 0x17bc191832906aa 0x149c26484e50a36) (w 0xbac15c85f509b2 0xc42d18575081e 0x18742fb86310156 0x15ac03d8093012e))))) (q (q (q (q (w 0x34c08d80d5013e 0xffc2158123035a 0x1542d8402f8b3a 0x3c0fb86670302) (w 0x3e2ce81230c62 0x119421a80fd083d 0x8ec0cd85ab0ca6 0x15ac2d883110432)) (q (w 0x7e40fb86670302 0xbac00f83ff03d2 0x33c00785a3081e 0x8642d8400f8246) (w 0x8f4103819f05b2 0xa4c04d86670472 0x16ac19183070642 0xa94154835506ae))) (q (q (w 0x136429384c904da 0x197c29e82f1058a 0xfe42f483110b3e 0x1ec04780890ad6) (w 0x10ac09182bb001e 0x3e01a859d07fe 0x1874067802306e1 0x16941c8800f0b42)) (q (w 0xbc2ce8123035a 0x20c1918456801f 0x92c05f401f813e 0x8ec0bf801f0b42) (w 0x16c41398219008e 0x16ac1ca84650316 0x18c433385a300ae 0x8c0be80650292)))) (q (q (q (w 0x10ac09180cf00ce 0x3c017859d07fe 0x7a41038238801f 0x16c4206812d05b2) (w 0xffc16f81370646 0x8ec0cd8666803f 0x16c42d583490472 0x146c20f845b08ca)) (q (w 0x103c19b84d90a4e 0xe64178801f0b46 0xfe418880270b3e 0x18742fb80c50ad6) (w 0x3c03d808f0112 0xffc09181ad005e 0x74c016800f8b3a 0xd0405e803f0002))) (q (q (w 0x68c07382290102 0x7e2f480d48003 0x14241f0402d8bee 0x9fc29383d3054e) (w 0xd84187830d09ea 0x101412183bb071a 0x14c42638266805f 0x70c1c184b504a6)) (q (w 0xecc15285d70486 0x16c05f85d50bb6 0x10c03284150cb6 0x16b42f381890026) (w 0x89c31185e10b9a 0x81c05780a905e6 0x35401181c9013e 0x1402b805e8063)))))))) (q (q (q (w 0x7ec33382170176 0xfe01181f703f2 0xfc02ac4230bc1 0x7e40fd823b0062) (w 0x35411e81f703e2 0x15410c40318246 0x7dc11d8031007f 0x150a018c123047a)) (q (w 0x178c0208055832e 0x8c05482f30c46 0xc442fd857a80af 0x175c10b845d080a) (w 0x15c42f185e70bb2 0x12e202dc2070bc2 0x108c02d405f84aa 0x7a40fc81f700ae))) (w 0x68c018823b047a 0x6340aa8157029a 0xc6000812301aa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,106115020038192),(7,42540042483812996781311792683733164086),(11,476193164197844589022265045369996758992721292862440130598549579753440109558145097),(15,65289152316550637692272785),(22,534848736551977603017070485638),(23,30144898690526792523277696647416416507262356963364),(24,348491351097432576968227313587764641898616),(27,4295360537),(29,5050891977945134058149577388097561),(31,77380661267697494255829112),(37,172881056492390892499089600031124338384909),(41,42706195963479070895113105050388537480),(42,1116971880479072305),(44,36059224361191575556658630756754325558),(46,3189150858733221330172583010611119795462086660),(47,2089306092920198452038083394453526),(52,314474553079710072246114902047),(56,314474553079705567546170597407),(59,474340490963343612449206646411247390515602799144019994129572719769952408652144660),(60,16711999689),(62,3885804714248710297214454535696901695236744673673587468225034306937503399970166964232),(64,16710631472),(65,316949224343213744051458842646),(70,65289410724106550436405401),(76,3023177),(85,873785749153177732),(91,38388006967746843095375920),(92,21103746043025966306876933333882077218),(96,9371950413671753638046),(97,136899465838640),(104,2141079816627085029638756684478533048453300277),(108,17181909145),(109,17613853160286055090968586459025743899),(110,66497856775239681491239059),(112,7121294492849165795382),(116,2576175539736601708340870654853168),(127,1121495269033639988),(128,22655293804347030277045208741224553270912488218706),(129,446491676255195343522299235320775450370056),(135,16711688345),(150,314474553374993094760607711292),(151,23204148724118767211247316545911671130846317322292),(154,98967590576265),(157,9150476864553676038246),(161,5213114116572836809717542279913526),(162,136904701681880),(163,2765561935836455740891442133269393523178340400),(164,873801693950713990),(165,2576175540341064627155384631164976),(167,9445872495206029926560),(172,9150657026134043983974),(173,12856828590371312286123021021153550452786283680981789828358192),(184,38884320637495369782391816204474572882),(190,65289152465184819162325143),(194,5050797893897390297983061034582041),(197,2408743209672178662880042385548023888733863990),(217,42540407629089816906005962753448312968),(224,174245343525695840494371702726625738588196),(226,1121496368545185817),(241,21270224108098389608834956118452330525),(242,2576175538828984902831325090914324),(243,77380144839928223479816352),(249,1053948428361777309),(257,316951038063912497879529742367),(262,21103644591356310488466181658163560479),(263,2596428236361126758926598617301009),(267,1053948428495978655),(287,77379886400858108460269725),(302,174243847961639086270327252896857440419888),(303,7281672281235861884105234573738052),(304,972865490711134341),(308,314474553374930035019505696797),(312,7969867237686307373201),(313,9445881512300083847313),(320,185597190879703820851423275026283373534208598447652872),(323,1315901875013611364281224367501917269960982550),(332,99516003303448),(335,57903002414830282899770722705958950854754052999070243334860271983799675584534),(341,7969925795479599743112),(361,19608344260406572067310777442180055062),(364,314474553374984087561487188030),(375,20771540443743821547885328405765726237),(377,17181909207),(381,136904768659609),(385,75263048735927241127731353),(388,633898146528692007296411369629),(402,10201071664),(411,102762974726247580644745236),(416,16644923574),(440,65289853445963219148546182),(444,6641476447009623318580),(452,614083549338936014631278264440),(454,21270183520995355420532925860942520356),(462,5030572436184563885911424103399544),(464,9150648017835143397476),(466,74960632678442969395503213),(483,1053947328648847525),(508,905330187998216329),(561,945824577910340335369707855934),(563,2843640409978580767107509011000188096475242504),(573,12212221990245149016098),(583,125429300556103683204612104),(618,689132662241525788),(743,7379386762146062336052),(756,873782450148483209),(757,115457138711705835902058558),(759,103367511432038939215175702),(762,841837009925962532695685963796),(763,873797843781066886),(765,2596462903820604222816333502840863),(767,9150648031026598576192),(768,972864940955320456),(769,119307280253000),(770,119305065267224),(772,990910679572979865),(774,2810197),(778,136351589531702),(779,316950433490317721422740758557),(780,1153058409979510985),(782,6715303975492518330420),(785,1116972980930379896),(786,810736453880905780),(788,1053963823135441090),(789,1157543865919742102),(792,968380582781444228),(793,873798943292711044),(796,869298093920936096),(797,873784649641533574),(798,1044961021927170212),(799,97021019953573892331372604),(800,3137879),(802,792320315380849830560279035933),(803,128655142797484),(809,8855464076159572877366),(814,8412616116498780954676),(815,8412616117598292582454),(816,1053969318680035495),(819,1053948428361834670),(820,12886392857),(823,100066161860638),(824,117660629778485),(825,116561118134325),(828,945824880326280696910311858207),(830,16711876801),(833,7969898772232433442952),(834,37887054807484913966684463877904039944),(839,614087781132864643172786536584),(843,102763306745121808962527257),(846,17181909205),(847,16712081639),(849,7707952025528349268896646261604412),(854,77378263028784442378715167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s118053,get4 s118053 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s118053 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x48c06a80230711 0xfc01840578846 0x8f40fb823b00ae 0x6e4000818d0246) (w 0x40c68123047a 0x175403b807c8063 0x101401380250042 0x175c31183f90622)) (q (w 0x17842e685ad0ae2 0x98406981f903f6 0x33c04b808900f6 0x55c0aa810f0246) (w 0x48c11e80310346 0x152010c001031a 0xfe2e685e304e2 0x401880210846))) (q (q (w 0x8421185e48043 0x634091823d03f6 0x2a401640218002 0xe742eb402d8166) (w 0x2942ea857b00e2 0x35401185e9008a 0x11d42f1846b0bce 0xb42ec846f0bca)) (q (w 0xc623981230b9a 0x4bc03982b50ba9 0x3142fb80ab0052 0x5f401680310126) (w 0x178c01f81970a86 0x11d423585cd0b5a 0x8422c847308de 0x40c68123035a)))) (q (q (q (w 0x17c2ee40218346 0x85c2bd80a3053e 0x7e40f881f7040e 0x8f411d81e903f6) (w 0x16b42f0860505ce 0x372018c5d70572 0x5c2b885e903f2 0xeec1c681010622)) (q (w 0x11642e685e105ce 0x4cc0df4017880a 0xfe06480ab00a6 0x8bc3338063020d) (w 0xfc066803d0292 0x17dc0308072807f 0x5c2ed803f0196 0x65c214857b0a86))) (q (q (w 0x17942f185e70406 0x11ac1a3834d067e 0xc422c846f08ea 0x16b42eb85d90572) (w 0xbfc30285e10b9a 0xb9c18082f905ea 0x63409180bd0042 0x68c000814d02a2)) (q (w 0x8f400780e0802f 0x9c429e400f8246 0x16ac2d8818b032e 0x11d423581430b5e) (w 0x16740c6800f08de 0x168c15c8170801f 0xbe417a80590b42 0x10740e98341001e))))) (q (q (q (q (w 0x6340ab81a3002e 0x104c33c40018002 0x117c10485fa801f 0xaf407280fa802f) (w 0x147c26b849b0582 0xb5427184e70a62 0x102415c82e90486 0xf9c04c826a8043)) (q (w 0x1852018c2a907a2 0xfe00085c5039e 0x14e194845b0105 0x7740e981a30b35) (w 0x2ea01fc001007e 0x167a002c0050006 0xe9c1d685a50042 0xfe211803e8043))) (q (q (w 0x150202ac1970a7d 0x15202bc1950326 0x16d406185c304e2 0x15601f84710002) (w 0x1662e281d30b35 0x1640ee81cf0b59 0x1cc15a85b680b3 0x16e4014857700e2)) (q (w 0x24c04b85f70156 0x16ec0d385e901aa 0x65c29f8121005a 0x17242e385c3031a) (w 0x16d4061859b00aa 0x164238846d08d2 0xa601f80010346 0x16ac329865f041d)))) (q (q (q (w 0x95401840558b3e 0x1540a285a70063 0x14f42cf85a105d2 0xd42f483f906e2) (w 0xc002811701aa 0x69c16785ab0b3a 0x1912001c425070a 0x474298856b097e)) (q (w 0x3c06a852f0212 0x2433780230412 0x167422c80030156 0x16c423685af0852) (w 0x73c2d5819508d2 0x40d1805908e2 0xe0d38029007e 0xc440f680170cdd))) (q (q (w 0x18742b580ab080a 0x6b4001808f0126 0x16bc23485b10b3a 0x1642368029039e) (w 0xe01f80010346 0x7b4188863f0455 0x1014084811d0ad6 0xee41b68652800b)) (q (w 0x13042938525085e 0x14f40f481110456 0xb40a480110026 0x17dc202800501aa) (w 0x162ce86310166 0xdc4304834b01a9 0x19bc10480050b42 0x168c05980af0bee)))))) (q (q (q (q (q (w 0x10a42ce84590006 0x11a42d8846d0b5e 0x11c40e785ab032a 0xfc00081a300b2) (w 0x131426140038052 0x7b4002c5370456 0x19bc2b58209001e 0x10a40848117023a)) (q (w 0x167c17481e48047 0x15ac1fc82b903da 0x1ec04780890c3a 0x6b401180cf01a6) (w 0x82411540238b3a 0xcd4293866f0982 0x44c21882df0a4a 0x1014188802703da))) (q (q (w 0x23c30e85f70ad6 0x168c31580cf01a6 0xc138853d0046 0x16bc2d58429032a) (w 0xa40e7859d0b62 0x164234846d08e2 0x6b401f84590346 0x5e40e540038002)) (q (w 0x9541ac83748047 0x19e432082d48053 0x104c214845f0652 0xa620b8028805b) (w 0xfe214845f0861 0xc18081a300b1 0x65c2b040018002 0x74c14c40038a72)))) (q (q (q (w 0xb4a02ac00103be 0x16620983d104aa 0x11d42a181970bc5 0x63411a8237024a) (w 0x17e334854e80b7 0x1862b181d10b59 0x18e08c82170475 0xe9c2ad82870ab1)) (q (w 0x159a032c2b90d3e 0xc2b0827300d2 0x18142aa840500ca 0x108c21082e705ee) (w 0x28c0fd85650836 0x157c0fb80630a8e 0x11cc1798557031a 0x1564204806480cf))) (q (q (w 0xbdc30283a70aaa 0x155c211842105ce 0x151c00180a305e6 0x19c11e8119024a) (w 0x6342ab854d0836 0x123a032c47305e6 0x15d426c80a10216 0x15ac031807f0d2e)) (q (w 0x7ec0fc81f70b5e 0x842d540638b52 0x2840cb83290826 0x15ac2ba853d0b62) (w 0x47c08c812508ce 0x8dc11e82070212 0xbf42d0859f00c6 0x108c21082e705ee))))) (q (q (q (q (w 0x7440e28473031a 0x68c02f806100ca 0x5540a8815700aa 0x97a010c001064a) (w 0xd6401482430812 0xe9c2ad855904aa 0x702014c3850d3e 0xba42f74055880a)) (q (w 0x76c0e7829880bf 0x20a000c0010042 0xc6416440218802 0x842c482f9012a) (w 0x11442cc86ad08c2 0x72c0568573013e 0x164c0e583950c66 0x8ec0cd817f02f2))) (q (q (w 0x7fc0fa81630436 0x774312858308de 0x40ec85910b0a 0x2b4029857280c3) (w 0x5e40e58053813e 0x15a411f81f302f6 0xffc0f4859104d2 0xf14124836480c7)) (q (w 0xd5c1aa83070642 0x163417f82b3011a 0xe541c885870b26 0x77431283850732) (w 0x19600081d90b0a 0x19e0b4819b0c8d 0x2b401086ad0ae5 0x5e40b14021813e)))) (q (q (q (w 0x119401081cb0352 0x8ec0b480670b26 0x1940318599043e 0x16440ee86250b06) (w 0x76400080610b2e 0xffc02940218576 0xbfc12a858680a7 0x241e8826106ee)) (q (w 0x4e4330813d0b1e 0x13f402981cb0356 0x14640f981fd0a62 0xe54134841f0ad2) (w 0x11ac11785930b32 0xbac010845908ea 0x16140ee86250b06 0xffc20781e90b22))) (q (q (w 0x76400080610b2e 0xbb4185812c8043 0xfe40098587059a 0x29c319809501aa) (w 0xd42031c40f0b0a 0x81c18582d90646 0x9417681cb025a 0x22c1fc80090b9e)) (q (w 0x18c06780d304c2 0xbe41ff840f0b0a 0x4d413e40658b12 0xacc31e824b02de) (w 0xe442c385930b1a 0x1a61c28399072a 0x25406a80130595 0x9400440718c66))))))) (q (q (q (q (q (q (w 0x9840e5808b00e7 0x1c403bc0cf01a6 0x16140328599043e 0x1962c482f903d2) (w 0x8bc2cc806300ed 0xbe4034806508d6 0x18942c180210b12 0x165c0f4858503ba)) (q (w 0x860ec800100c2 0x1860ff81f502c5 0x6ac17180270011 0x2d4031c0d304c2) (w 0x1a62c5806585ea 0x16140ee86250042 0x165a010c00103b2 0x100417582d90876))) (q (q (w 0x165c1ff82d880e3 0xb34176831900ef 0x35402180130b0e 0x1da03ec2f9012a) (w 0xfe42e782ed0876 0x18cc06780d30116 0x1c42c482f900fa 0x58c1ca832902da)) (q (w 0x86c2c985990ae6 0x81c10f821d042a 0x160c11e823903ce 0x16442c281dd0c4a) (w 0x1c6010800103b2 0x87416c83290ae5 0x1ca03bc3ff040e 0x1972039c0d304c2)))) (q (q (q (w 0xaa4136824106da 0x1cc17f85870072 0x6740b3816d0a76 0x6a40d5817902c6) (w 0x133c03b82350396 0x14c20f852109de 0x16442c2862505d6 0x166422c840f0042)) (q (w 0x11bc2cb83ff08d6 0x1c423a8593072a 0x40ec81dd0b06 0xeec1b6858c8043) (w 0x65c18580e90772 0x161c29d82cd0552 0x4402180410026 0x1614319809501aa))) (q (q (w 0x1da029c39507fe 0x1cc2e781cb05da 0x33c069808b07f2 0x842c482f900a6) (w 0x165c2c98599072a 0x1c4237847508d6 0x16140ee86250b06 0x1614034800103b2)) (q (w 0x40ec81dd0c4a 0x94c12a81588043 0x138c29884c704d6 0x1754174805f0552) (w 0xf92029c0350086 0xee415283e90886 0xc2c02e843906ae 0x126c0da82bf0252))))) (q (q (q (q (w 0x147c25684d70a0e 0x17bc27184e70a62 0xca420982b90816 0xa6c13e4069810a) (w 0xc541d7868f050a 0x17342f085ff06da 0x12c02e40718bca 0x9640a9812900de)) (q (w 0x12c424482db036a 0x143c26284e9093a 0xcec2868511060a 0xd5c152829d07ca) (w 0x1c41dc843706a2 0x102c16785dd07a2 0xca420984410572 0x17540a7810d010a))) (q (q (w 0x15c42f1806905d2 0x7a40ea85c50402 0x15fc00085950af6 0x12e2f285df0b96) (w 0xd5c1aa83150675 0xe0c1be826f04b6 0x1a417485d50096 0x177c06a80190036)) (q (w 0xb3c091857f0b96 0x15c40f484410016 0x7542e285e50402 0x178c02980010b2a) (w 0x12e209857b0652 0x12409382410039 0x131c03781b504da 0x138c2988483095a)))) (q (q (q (w 0x31c2f780390552 0x14c02582e70c06 0x6642f18543021a 0x71c0c6819b02fe) (w 0x15c410d80850476 0x17842f2820100c2 0x27c0ea85c50246 0x165420585cd0c66)) (q (w 0x15ec19484130002 0x760f48021015a 0x12e20580850be9 0x1a60ae81610409) (w 0xae42f7860d0095 0xd5406081b28097 0x175415983f906ae 0xc242b8804b05d2))) (q (q (w 0xb3c09185cd0bc2 0x110415d80a7013e 0x2b42bd83290826 0x14c2a140718856) (w 0x5fc0bc819901aa 0x178411f81f30c76 0x173431980b1013e 0x2b42bd83290826)) (q (w 0x684129868280a7 0x13940b4801b05b6 0xfe4293823b01aa 0x17ec2ea8525040e) (w 0x1a418886170862 0x178c22e80530ae2 0x29c04f812300e2 0x165420585cd0c66)))))) (q (q (q (q (q (w 0x15ec19484130572 0x10a421581e9015a 0xf44129815880a7 0xaa401c844704d6) (w 0x6642f1854308ba 0x131c29a817f02f2 0x147c11f81f30612 0x138c27385710a62)) (q (w 0xb9c30185ef0096 0x178400e842900a6 0x16540ea85c50246 0xca4209809f0002) (w 0x7601080ad0af6 0x178c1be83870bb9 0x8ec0e3819b02fe 0xf2a029c3850436))) (q (q (w 0xda413e81730516 0x3542ed80190036 0x17542f183f9071e 0x12c17382e900e2) (w 0x7cc03085710bca 0x178400e838500a6 0x16540ea85c50246 0x18cc053809f0002)) (q (w 0x15ec19484130b9a 0xaaa00cc021015a 0x1754120825307f2 0xcdc16182db05ce) (w 0x147c26b84e7057e 0x17424c849b0a62 0xc542b88285010a 0x10fc185831f063a)))) (q (q (q (w 0x172c2e685e10bbe 0x7615c840b0afe 0x15c4173808d0ba9 0x139c02e82d500be) (w 0x14d4262851f093e 0x179422e85eb0a6e 0x6740b68543003a 0x86c2f1816302ca)) (q (w 0x8e40f38207042a 0x104c1948019047a 0x15fc2e585e10bbe 0x16540ea85c50246) (w 0x15ec053809f0002 0x1734319800b015a 0x1142005c2b90042 0x6610f823b02fe))) (q (q (w 0x8e411d81690c8e 0x178400585e7043e 0x16540ea85c50246 0x832005c0210002) (w 0xc3c18683bf07a6 0x1a8c21785eb088e 0x14c428f85230a6a 0x172c2ef84e309ce)) (q (w 0x11d42f184590afe 0x179c23785e50852 0xf4c06d401d88d6 0xf9c07583bf077a) (w 0x125c0cb810d07d2 0x149c26285430a12 0x84c15282b5070a 0x9dc13c85250a5a))))) (q (q (q (q (w 0xc4400d86a30bf6 0xfe42b880d5010a 0xb9c2ea8253011a 0x7416a805f05b6) (w 0x48c2bf85cb0bbe 0x173431980a7013e 0x179422c82b90816 0x104c23a85e308de)) (q (w 0x15ec23585e70652 0x135c19b401b815a 0x3bc271830b0a62 0x3542ea800d00be) (w 0x18ec319809f011a 0x1ba025c5cd0162 0xe403585eb01ea 0x120c29a81970552))) (q (q (w 0x13c298851f0a86 0x3bc27184e70092 0xb9c30183470bde 0x6c42b8863b0096) (w 0xca400d81e903de 0x17942f185e70826 0x1164237847508d6 0x1714091840b0016)) (q (w 0x27c000859503aa 0x15ec2e686330162 0x58a005c021015a 0x8ec1f7821502e6) (w 0x5a40d482048037 0xd54150801b0097 0x7542e285e1055a 0x13e00080690b2a)))) (q (q (q (w 0x65c15483a501d1 0x13c0f34053872e 0x16540ea85c50bc2 0x14c2f184750002) (w 0x179420381d50b8a 0x682027c0010b2a 0x8e411d816900ce 0x179c235821f0032)) (q (w 0xc5c1898285009e 0xb3418583190636 0x10400985d50a86 0x25406a80110086) (w 0x18cc00585d705f2 0x171409185cd0bc2 0x84000859503aa 0x86c011823a8017))) (q (q (w 0x4e0d5809c8023 0x178400881f30576 0x660918261019e 0x12cc02e812b0369) (w 0x133c28f84ef0936 0xe6c2ee40238996 0x93c133836704aa 0xb1c15282b10482)) (q (w 0x10e2ea85cd06ae 0xab41aa82a10035 0x3dc0f080b88037 0x544037806d009a) (w 0x14d4259844d036a 0x147c2778487097a 0x177426584cf0046 0xd9c1c2839b0086)))))))) (q (q (q (q (q (q (q (w 0xa941588305049e 0xd441ab82c70676 0x17342ef801b0c52 0x1104167857f0b96) (w 0x10a420381e90826 0x43419480610bca 0x17840f985710af6 0x42ca81d50b8a)) (q (w 0x8e15481468037 0x6c2f18397032e 0xca40b2816f02e6 0x854116857b02c6) (w 0x150c2ea8207043a 0x17a41fc81cb004e 0x175c04580730012 0x98403d80350032))) (q (q (w 0x104c2e680cf01a6 0x2c00880610bca 0x7542e285e10246 0x6601080010b2a) (w 0x113407980f901d5 0x17741cd837b079e 0x17bc168825304aa 0x6e15c84130652)) (q (w 0x15ec10e804b0475 0x139429984950036 0x136c2f185270a3e 0x17d422e85db09b2) (w 0xae4042831105de 0xbe430185d70c2e 0x101c214801905ce 0x7cc03085710bca)))) (q (q (q (w 0x2c00885e103d2 0x16540ea85c50246 0x4a00cc0210002 0x5b421f8319063e) (w 0x4411c821502c6 0x98400c823d0bc2 0x7542e28123019e 0x2c01080010b2a)) (q (w 0x6e20381e28027 0xb040ad82410741 0x2342ea82e9072e 0x173415c801b0ae2) (w 0x5b41e3818d059e 0x8f4008821502c6 0x101c00580cf00f6 0x112c297853109ae))) (q (q (w 0x17840f385e308ba 0xca400985e50852 0x81c209821d0af6 0x171409180190472) (w 0x84000859503aa 0x17541cb80228087 0x1cc00483f9004e 0x179402185d70116)) (q (w 0x33c06982610026 0x178c0c684130b9a 0x8742bd832903ce 0x8540b1819d0a86) (w 0x178400580110472 0x17140918019047a 0x84000859503aa 0x15c404282808013))))) (q (q (q (q (w 0x102c21f830b063e 0x14c426381028027 0x10a422e844b0a5e 0xe415480130bca) (w 0xbe430185d7072e 0x5b42a1800905ce 0x15ec0b18329033a 0x87410a83c70bc6)) (q (w 0x8f411c81e7040e 0x442f084130032 0x7542e281230016 0x2601080010b2a) (w 0x8ec0f980610095 0x242f3821f0472 0x171409185e10022 0x84000859503aa))) (q (q (w 0x6ac03940098016 0x4ec1f340118396 0xb440cb82a904aa 0xf417483970a86) (w 0x18ec2ea8025004e 0xae400d8571011a 0x14c428380d3019e 0x14d428f84e70a5e)) (q (w 0x104c21483290896 0x4e2e68011040e 0xee4093804902e9 0xaa421781b500de) (w 0x17540f7810d032e 0x17a41fc85710a86 0x4c2eb808b0122 0x14c42918483095a)))) (q (q (q (w 0x58c194844b0a5e 0x86c11782310af6 0x44103821d042a 0x33c069807b006a) (w 0x101c22c85cd0bc2 0x1772009c4130852 0x72c09f82d104aa 0x7a411781f3003a)) (q (w 0xca415c84130bc2 0x177200cc46b0bce 0x18ec0a5814107a2 0x5ac2a180ef0552) (w 0x6a431c8163033a 0x178402d81cb046a 0x761cb81230b9a 0x3bc0068051008d))) (q (q (w 0x3b2011c63b019a 0xa0c01980e30196 0x5041c183df0546 0x9542ee8023000e) (w 0x147c27382d104a6 0x86c22581630a6a 0x6400e8207042a 0x17342f080f10652)) (q (w 0x11d42f184590246 0x104c23785e50852 0xbfc173846b0bce 0x175c15c83470c06) (w 0x8c0b1400785f2 0x60c06f802b03e6 0x87408381050396 0x185c2b880070af6)))))) (q (q (q (q (q (w 0x180c1a3833f0bae 0x10a400982f905fe 0x17942f185e7080e 0x1164237847508d6) (w 0x17342f0800b0012 0x16540ea85c50246 0x1762003c0210002 0x1714091800700ca)) (q (w 0x42e6859503aa 0x95434240078042 0x262c382e9082e 0x30c29f81970b85) (w 0x364003400b83aa 0x10a400286788027 0x15c0f684130412 0x15cc2b485970b32))) (q (q (w 0x11b4238800b0b06 0x48c009845908d2 0x42408b811d0242 0x8aa005c0070002) (w 0x1304103853b0226 0x18042938011008a 0xfc2b98525015a 0x15a40f68311002e)) (q (w 0x10142c283010606 0x15cc05680ce8033 0xc440f2801700f6 0x5e20282b903da) (w 0x27c056802d0ae5 0x19741dd825c803b 0x161c1cb84050b1a 0x514018858e8043)))) (q (q (q (w 0x17a429d82a90042 0x33c0698087006a 0xe5c00b8569003a 0x65400c858705d2) (w 0x16142cb85990b26 0x2c18080010b06 0x11b4234847308b2 0xae4003801308e2)) (q (w 0x1d400a8632802f 0x11415a80d301aa 0xbc0f5847a802b 0x17a200cc42900aa) (w 0x27c06780d3010e 0x16f40a285bf00b2 0xba430b856d0032 0x64429f80150b6e))) (q (q (w 0x534214818f032e 0x170c0c6815102ae 0x16cc2e085c70b92 0x75406185b50afa) (w 0x2c18082b9002e 0x11b4234847308b2 0x5e003801308e2 0xeac2c780b70b19)) (q (w 0x661c2800100f2 0x33c00ec08b0bd1 0x15cc29d80ad0c02 0x14cc1f4800f0552) (w 0x18ca007c5850a12 0x33c06a80ef001a 0x7b4185856909aa 0x1494217842d03d2))))) (q (q (q (q (w 0x100c1dd800f0a4e 0x3621485890b0a 0x3540a5804106f1 0x18cc2b980950652) (w 0x3e2098585015a 0x14ec23181130009 0x22c2f4820703da 0x33c069801109aa)) (q (w 0x5142c783d1001e 0x642c3800d0b1a 0x104c2148195070a 0x16242cc859305f6) (w 0x42c185850b2e 0x11cc22c800b0602 0x4c238846d08d2 0x7a002c017000e))) (q (q (w 0x2c4053863301a2 0x74069400d8b6a 0x542db800d019e 0x63421481970a7e) (w 0x16d42e385c90b86 0x140ea86730186 0x11a42368471002e 0x2c009845908e6)) (q (w 0xb82002c0070602 0x18a005c0b50602 0x2d4179800b068a 0x42c2858b0017) (w 0x3600280070602 0x75433885b50015 0x140038301001a 0x1600383010cfa)))) (q (q (q (w 0x1e2ca81d30b01 0x1c0ec81cd0b59 0xc0433e8582800f 0x140038581039e) (w 0x43c2cd400b8002 0x14000800703aa 0x1652002c00b039a 0x158a003c54b03be)) (q (w 0x1e00381d903ae 0x163a005c2fd0c31 0x108434f83a70012 0x14ec0cb85930016) (w 0x11cc01b8155024a 0x2600081db0b06 0x8ec01d81850b1d 0x5340c681d10b02))) (q (q (w 0x76c2c18473006e 0x400280070a96 0x11cc34e85890012 0x1c2a581db0b06) (w 0x76c07f8001000a 0x400280070a96 0x53401484208013 0x2c2a982e90102)) (q (w 0x153c239869d0aaa 0x75c000800703aa 0xc005c0050012 0x7542a78081024a) (w 0x240eb8001000e 0x2c2b04003800a 0x1842b2801b08ba 0x86c2a285670a8e))))))) (q (q (w 0x8fc103821f043a 0x157c001823b047a 0x1a742aa8081031a 0x153c23981cd0a9a) (w 0x75c000800703aa 0x155a001c009000a 0x153c239800305e6 0x1c00481d503ae)) (w 0x1000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h89 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u81 := (R u89 (R u85 (R u65 Z873 65) 85) 89)
  have good : Claims4 f s118053 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1542,(R u57 Z2949 57),(R (R u1 Z18 1) u5 5)⟩,⟨Z475,(R u101 Z1891 101),Z3339,Z475⟩,⟨Z771,(R u112 Z2268 112),Z3787,Z771⟩,⟨(R u85 Z1166 85),(R (R Z2644 u113 113) u123 123),Z4034,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1587,(R (R (R Z3100 u92 92) u122 122) u123 123),(R u65 Z115 65)⟩,⟨Z519,(R u101 Z1998 101),Z3508,Z519⟩,⟨(R u112 Z821 112),Z2380,Z3863,(R u112 Z821 112)⟩,⟨(R Z1231 u84 84),Z2678,Z4054,(R Z1231 u84 84)⟩⟩,⟨⟨Z178,Z1712,Z3211,Z178⟩,⟨Z587,Z2141,Z3615,Z587⟩,⟨Z982,(R u112 Z2468 112),Z3914,Z982⟩,⟨Z1341,Z2770,Z4073,Z1341⟩⟩,⟨⟨Z331,Z1815,Z3269,Z331⟩,⟨(R Z669 u69 69),(R (R Z2219 u105 105) u123 123),Z3715,(R Z669 u69 69)⟩,⟨(R u85 Z1066 85),Z2567,Z3936,(R u85 Z1066 85)⟩,⟨(R Z1470 u25 25),Z2880,Z4157,(R Z1470 u25 25)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1563,(R u57 Z2954 57),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z488,(R u101 Z1932 101),Z3399,Z488⟩,⟨Z777,(R u101 Z2311 101),Z3827,Z777⟩,⟨(R u85 Z1170 85),(R u20 Z2656 20),Z4039,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1606,(R u57 Z3106 57),(R u65 Z125 65)⟩,⟨Z542,Z2030,Z3524,Z542⟩,⟨(R u20 Z894 20),Z2401,Z3876,(R u20 Z894 20)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z2685,Z4060,(R u121 (R u89 Z1274 89) 121)⟩⟩,⟨⟨Z247,Z1750,Z3233,Z247⟩,⟨Z600,(R (R Z2166 u105 105) u122 122),Z3653,Z600⟩,⟨(R (R Z986 u81 81) u84 84),(R u112 Z2474 112),Z3920,(R (R Z986 u81 81) u84 84)⟩,⟨Z1384,Z2802,Z4078,Z1384⟩⟩,⟨⟨(R Z350 u69 69),Z1842,(R u112 Z3296 112),(R Z350 u69 69)⟩,⟨Z685,Z2225,Z3721,Z685⟩,⟨(R u85 Z1104 85),(R Z2590 u113 113),Z3944,(R u85 Z1104 85)⟩,⟨Z1500,Z2885,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1572,(R u57 Z3010 57),(R u65 Z64 65)⟩,⟨Z498,(R u101 Z1938 101),Z3436,Z498⟩,⟨Z785,Z2348,Z3832,Z785⟩,⟨(R u20 Z1195 20),(R u20 Z2662 20),Z4045,(R u20 Z1195 20)⟩⟩,⟨⟨(R u65 Z129 65),Z1641,Z3181,(R u65 Z129 65)⟩,⟨Z546,(R u112 Z2051 112),Z3568,Z546⟩,⟨Z927,(R u112 Z2413 112),Z3881,Z927⟩,⟨(R u28 Z1300 28),(R Z2696 u84 84),Z4064,(R u28 Z1300 28)⟩⟩,⟨⟨Z287,Z1763,(R (R Z3259 u123 123) u125 125),Z287⟩,⟨(R Z615 u92 92),Z2191,Z3665,(R Z615 u92 92)⟩,⟨(R u28 (R u20 Z1000 20) 28),(R u112 Z2484 112),Z3926,(R u28 (R u20 Z1000 20) 28)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z2811,Z4104,(R u28 (R u20 Z1402 20) 28)⟩⟩,⟨⟨Z403,Z1852,(R u112 Z3307 112),Z403⟩,⟨Z724,Z2237,Z3773,Z724⟩,⟨(R u85 Z1108 85),Z2615,Z3958,(R u85 Z1108 85)⟩,⟨Z1527,Z2910,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1583,(R u57 Z3014 57),(R u65 Z69 65)⟩,⟨Z507,(R u37 Z1960 37),Z3460,Z507⟩,⟨(R u112 Z813 112),(R u112 Z2367 112),Z3858,(R u112 Z813 112)⟩,⟨Z1216,(R u20 Z2667 20),Z4049,Z1216⟩⟩,⟨⟨(R u20 Z160 20),(R Z1655 u92 92),(R (R Z3205 u122 122) u125 125),(R u20 Z160 20)⟩,⟨Z561,(R u57 Z2067 57),Z3578,Z561⟩,⟨Z936,(R u112 Z2418 112),Z3895,Z936⟩,⟨(R u89 Z1320 89),Z2753,Z4068,(R u89 Z1320 89)⟩⟩,⟨⟨Z300,Z1782,Z3264,Z300⟩,⟨Z621,Z2195,Z3708,Z621⟩,⟨(R u20 Z1012 20),(R u57 Z2490 57),Z3932,(R u20 Z1012 20)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z2837,Z4130,(R u28 (R u20 Z1409 20) 28)⟩⟩,⟨⟨(R u65 Z434 65),Z1868,Z3325,(R u65 Z434 65)⟩,⟨Z736,(R u112 Z2262 112),Z3780,Z736⟩,⟨(R u85 Z1156 85),Z2627,Z3969,(R u85 Z1156 85)⟩,⟨Z1538,(R u57 Z2924 57),Z1538,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1545,(R u57 Z2951 57),(R u65 Z19 65)⟩,⟨Z477,(R u101 Z1895 101),Z3392,Z477⟩,⟨Z772,Z2269,Z3789,Z772⟩,⟨(R u85 Z1167 85),(R (R Z2646 u113 113) u123 123),Z4035,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1588,(R (R (R Z3101 u92 92) u122 122) u123 123),(R u65 Z116 65)⟩,⟨Z531,(R u101 Z2000 101),Z3509,Z531⟩,⟨(R u112 Z822 112),Z2382,Z3873,(R u112 Z822 112)⟩,⟨(R u121 (R u89 Z1265 89) 121),Z2679,Z4055,(R u121 (R u89 Z1265 89) 121)⟩⟩,⟨⟨Z182,Z1726,Z3220,Z182⟩,⟨Z592,Z2142,Z3619,Z592⟩,⟨(R (R Z983 u81 81) u84 84),(R u112 Z2469 112),Z3915,(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1367 u25 25),Z2771,Z4075,(R Z1367 u25 25)⟩⟩,⟨⟨Z334,Z1818,Z3273,Z334⟩,⟨(R Z670 u69 69),(R (R Z2220 u105 105) u123 123),Z3716,(R Z670 u69 69)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2583,Z3937,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u89 (R u85 Z1478 85) 89),Z2881,Z4162,(R u89 (R u85 Z1478 85) 89)⟩⟩⟩,⟨⟨⟨Z35,Z1566,(R u57 Z2956 57),Z35⟩,⟨Z489,(R u101 Z1934 101),Z3407,Z489⟩,⟨Z778,Z2329,Z3828,Z778⟩,⟨Z1180,(R u20 Z2657 20),Z4040,Z1180⟩⟩,⟨⟨(R u65 Z126 65),Z1630,Z3158,(R u65 Z126 65)⟩,⟨Z543,(R u112 Z2042 112),Z3525,Z543⟩,⟨(R u20 Z897 20),(R u112 Z2409 112),Z3877,(R u20 Z897 20)⟩,⟨(R u121 (R u89 Z1277 89) 121),Z2687,Z4061,(R u121 (R u89 Z1277 89) 121)⟩⟩,⟨⟨Z261,Z1752,Z3234,Z261⟩,⟨Z606,(R (R Z2167 u105 105) u122 122),Z3654,Z606⟩,⟨(R u28 (R u20 Z991 20) 28),(R u112 Z2477 112),Z3923,(R u28 (R u20 Z991 20) 28)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2803,Z4097,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z376,Z1843,(R u112 Z3300 112),Z376⟩,⟨Z694,Z2226,Z3722,Z694⟩,⟨(R u85 Z1105 85),(R (R Z2591 u113 113) u122 122),Z3945,(R u85 Z1105 85)⟩,⟨Z1507,Z2897,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1573,(R u57 Z3011 57),(R u65 Z65 65)⟩,⟨Z499,(R u101 Z1939 101),Z3439,Z499⟩,⟨Z791,(R u112 Z2356 112),Z3833,Z791⟩,⟨(R u20 Z1199 20),(R u20 Z2663 20),Z4046,(R u20 Z1199 20)⟩⟩,⟨⟨Z139,Z1647,Z3183,Z139⟩,⟨Z547,(R u112 Z2054 112),Z3569,Z547⟩,⟨Z929,(R u112 Z2414 112),Z3882,Z929⟩,⟨(R u28 Z1302 28),(R Z2697 u84 84),Z4065,(R u28 Z1302 28)⟩⟩,⟨⟨(R Z294 u69 69),Z1765,(R (R Z3260 u123 123) u125 125),(R Z294 u69 69)⟩,⟨(R Z616 u92 92),Z2192,Z3668,(R Z616 u92 92)⟩,⟨(R u28 (R u20 Z1003 20) 28),(R u112 Z2485 112),Z3928,(R u28 (R u20 Z1003 20) 28)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z2814,Z4107,(R u28 (R u20 Z1403 20) 28)⟩⟩,⟨⟨Z404,Z1854,(R u112 Z3309 112),Z404⟩,⟨Z730,(R u112 Z2255 112),Z3775,Z730⟩,⟨(R u85 Z1111 85),Z2616,Z3964,(R u85 Z1111 85)⟩,⟨Z1529,(R u57 Z2916 57),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1584,(R u57 Z3015 57),(R u65 Z70 65)⟩,⟨Z509,(R u101 Z1985 101),Z3463,Z509⟩,⟨Z815,(R u112 Z2368 112),Z3859,Z815⟩,⟨Z1217,Z2674,Z4050,Z1217⟩⟩,⟨⟨(R u20 Z161 20),(R Z1657 u92 92),(R (R Z3206 u122 122) u125 125),(R u20 Z161 20)⟩,⟨Z564,Z2117,Z3579,Z564⟩,⟨(R u20 Z945 20),Z2434,Z3901,(R u20 Z945 20)⟩,⟨(R u89 Z1322 89),Z2764,Z4069,(R u89 Z1322 89)⟩⟩,⟨⟨Z305,Z1797,Z3265,Z305⟩,⟨Z622,Z2196,Z3710,Z622⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2511,Z3933,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u28 (R u20 Z1411 20) 28),Z2841,Z4145,(R u28 (R u20 Z1411 20) 28)⟩⟩,⟨⟨Z459,Z1869,Z3328,Z459⟩,⟨Z747,Z2265,Z3782,Z747⟩,⟨(R u85 Z1157 85),(R (R Z2641 u113 113) u123 123),Z3978,(R u85 Z1157 85)⟩,⟨Z1539,(R u57 Z2926 57),Z1539,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1551,(R u57 Z2952 57),(R u65 Z21 65)⟩,⟨Z478,(R u101 (R Z1904 u69 69) 101),Z3393,Z478⟩,⟨Z773,Z2276,Z3791,Z773⟩,⟨(R u85 Z1168 85),Z2647,Z4037,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1589,(R (R (R Z3102 u92 92) u122 122) u123 123),(R u65 Z117 65)⟩,⟨Z539,Z2011,Z3514,Z539⟩,⟨(R u112 Z823 112),Z2394,Z3874,(R u112 Z823 112)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z2681,Z4057,(R u121 (R u89 Z1268 89) 121)⟩⟩,⟨⟨Z185,Z1729,Z3231,Z185⟩,⟨Z593,Z2143,Z3620,Z593⟩,⟨(R (R Z984 u81 81) u84 84),(R u112 Z2471 112),Z3918,(R (R Z984 u81 81) u84 84)⟩,⟨(R u89 Z1379 89),Z2791,Z4076,(R u89 Z1379 89)⟩⟩,⟨⟨Z343,Z1819,Z3275,Z343⟩,⟨Z678,(R Z2221 u123 123),Z3718,Z678⟩,⟨Z1076,(R (R Z2588 u113 113) u122 122),Z3938,Z1076⟩,⟨(R u89 (R u85 Z1484 85) 89),Z2882,Z4165,(R u89 (R u85 Z1484 85) 89)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1569,(R u57 Z3000 57),(R u65 Z62 65)⟩,⟨Z496,(R u101 Z1936 101),Z3432,Z496⟩,⟨Z779,Z2335,Z3829,Z779⟩,⟨Z1182,Z2659,Z4042,Z1182⟩⟩,⟨⟨(R u65 Z127 65),Z1634,Z3179,(R u65 Z127 65)⟩,⟨Z544,(R u112 Z2045 112),Z3563,Z544⟩,⟨(R u20 Z898 20),(R u112 Z2411 112),Z3879,(R u20 Z898 20)⟩,⟨Z1288,Z2690,Z4062,Z1288⟩⟩,⟨⟨Z262,Z1760,Z3237,Z262⟩,⟨(R Z612 u92 92),(R Z2169 u122 122),Z3656,(R Z612 u92 92)⟩,⟨(R u28 (R u20 Z994 20) 28),(R u112 Z2478 112),Z3924,(R u28 (R u20 Z994 20) 28)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z2804,Z4098,(R u28 (R u20 Z1396 20) 28)⟩⟩,⟨⟨Z378,Z1844,(R u112 Z3302 112),Z378⟩,⟨Z720,Z2231,Z3756,Z720⟩,⟨(R u85 Z1106 85),(R (R Z2592 u113 113) u122 122),Z3946,(R u85 Z1106 85)⟩,⟨Z1516,Z2907,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1580,(R u57 Z3012 57),(R u65 Z66 65)⟩,⟨Z500,(R u101 Z1941 101),Z3454,Z500⟩,⟨Z804,(R u112 Z2358 112),Z3840,Z804⟩,⟨(R u20 Z1200 20),(R u20 Z2665 20),Z4047,(R u20 Z1200 20)⟩⟩,⟨⟨Z141,(R Z1653 u92 92),Z3184,Z141⟩,⟨Z548,(R u112 Z2055 112),Z3572,Z548⟩,⟨(R (R Z930 u81 81) u84 84),(R u112 Z2415 112),Z3883,(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1313 u25 25),(R Z2698 u84 84),Z4066,(R Z1313 u25 25)⟩⟩,⟨⟨(R Z295 u69 69),Z1773,(R Z3261 u125 125),(R Z295 u69 69)⟩,⟨(R Z617 u92 92),Z2193,Z3670,(R Z617 u92 92)⟩,⟨(R u28 (R u20 Z1006 20) 28),(R u112 Z2486 112),Z3929,(R u28 (R u20 Z1006 20) 28)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z2823,Z4111,(R u28 (R u20 Z1405 20) 28)⟩⟩,⟨⟨Z405,Z1856,(R u112 Z3310 112),Z405⟩,⟨Z732,(R u112 Z2256 112),Z3776,Z732⟩,⟨Z1128,Z2618,Z3965,Z1128⟩,⟨Z1530,(R u57 Z2921 57),Z1530,Z1530⟩⟩⟩,⟨⟨⟨Z87,Z1585,Z3052,Z87⟩,⟨Z510,(R u101 Z1986 101),Z3464,Z510⟩,⟨(R u112 Z816 112),(R u112 Z2369 112),Z3860,(R u112 Z816 112)⟩,⟨Z1222,Z2675,Z4052,Z1222⟩⟩,⟨⟨Z172,(R Z1658 u92 92),(R (R Z3207 u122 122) u125 125),Z172⟩,⟨Z565,Z2138,Z3593,Z565⟩,⟨Z979,(R u112 Z2464 112),Z3902,Z979⟩,⟨Z1331,Z2767,Z4071,Z1331⟩⟩,⟨⟨Z308,Z1811,Z3266,Z308⟩,⟨Z645,Z2214,Z3712,Z645⟩,⟨(R u85 Z1060 85),Z2563,Z3934,(R u85 Z1060 85)⟩,⟨(R u28 (R u20 Z1412 20) 28),Z2850,Z4151,(R u28 (R u20 Z1412 20) 28)⟩⟩,⟨⟨Z466,Z1870,Z3333,Z466⟩,⟨Z749,(R u112 Z2266 112),Z3784,Z749⟩,⟨(R u85 Z1158 85),(R (R Z2642 u113 113) u123 123),Z3987,(R u85 Z1158 85)⟩,⟨Z1540,(R u57 (R Z2929 u25 25) 57),Z1540,Z1540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1553,(R u57 Z2953 57),(R u65 Z25 65)⟩,⟨Z486,(R u37 Z1908 37),Z3394,Z486⟩,⟨Z775,(R u101 Z2304 101),Z3826,Z775⟩,⟨(R u85 Z1169 85),(R u20 Z2654 20),Z4038,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1605,(R (R Z3104 u92 92) u122 122),(R u65 Z118 65)⟩,⟨Z541,Z2017,Z3521,Z541⟩,⟨Z883,Z2400,Z3875,Z883⟩,⟨(R u121 (R u89 Z1271 89) 121),Z2684,Z4058,(R u121 (R u89 Z1271 89) 121)⟩⟩,⟨⟨(R Z190 u84 84),Z1732,Z3232,(R Z190 u84 84)⟩,⟨Z595,(R (R Z2164 u105 105) u122 122),Z3652,Z595⟩,⟨(R (R Z985 u81 81) u84 84),(R u112 Z2473 112),Z3919,(R (R Z985 u81 81) u84 84)⟩,⟨(R u89 Z1381 89),Z2797,Z4077,(R u89 Z1381 89)⟩⟩,⟨⟨Z344,Z1841,(R u112 Z3293 112),Z344⟩,⟨Z682,Z2223,Z3719,Z682⟩,⟨(R u85 Z1103 85),(R (R Z2589 u113 113) u122 122),Z3939,(R u85 Z1103 85)⟩,⟨(R u85 Z1487 85),Z2884,Z4166,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1571,(R u57 Z3002 57),(R u65 Z63 65)⟩,⟨Z497,(R u101 Z1937 101),Z3433,Z497⟩,⟨Z782,Z2346,Z3830,Z782⟩,⟨(R u20 Z1189 20),(R u20 Z2660 20),Z4043,(R u20 Z1189 20)⟩⟩,⟨⟨(R u65 Z128 65),Z1636,Z3180,(R u65 Z128 65)⟩,⟨Z545,(R u112 Z2048 112),Z3566,Z545⟩,⟨Z926,(R u112 Z2412 112),Z3880,Z926⟩,⟨(R u28 Z1299 28),(R Z2695 u84 84),Z4063,(R u28 Z1299 28)⟩⟩,⟨⟨Z284,Z1761,Z3257,Z284⟩,⟨(R Z614 u92 92),Z2170,Z3658,(R Z614 u92 92)⟩,⟨(R u28 (R u20 Z997 20) 28),(R u112 Z2483 112),Z3925,(R u28 (R u20 Z997 20) 28)⟩,⟨(R u28 (R u20 Z1399 20) 28),Z2806,Z4103,(R u28 (R u20 Z1399 20) 28)⟩⟩,⟨⟨Z379,Z1850,(R u112 Z3306 112),Z379⟩,⟨Z723,Z2232,Z3763,Z723⟩,⟨(R u85 Z1107 85),Z2594,Z3950,(R u85 Z1107 85)⟩,⟨Z1519,Z2909,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1582,(R u57 Z3013 57),(R u65 Z67 65)⟩,⟨Z501,Z1957,Z3458,Z501⟩,⟨(R u112 Z810 112),(R u112 Z2366 112),Z3854,(R u112 Z810 112)⟩,⟨(R u20 Z1201 20),(R u20 Z2666 20),Z4048,(R u20 Z1201 20)⟩⟩,⟨⟨(R u20 Z158 20),(R Z1654 u92 92),Z3204,(R u20 Z158 20)⟩,⟨Z560,(R u112 Z2057 112),Z3574,Z560⟩,⟨(R (R Z932 u81 81) u84 84),(R u112 Z2416 112),Z3886,(R (R Z932 u81 81) u84 84)⟩,⟨(R u89 Z1319 89),(R Z2699 u84 84),Z4067,(R u89 Z1319 89)⟩⟩,⟨⟨(R Z298 u69 69),Z1774,(R Z3262 u123 123),(R Z298 u69 69)⟩,⟨Z619,Z2194,Z3707,Z619⟩,⟨(R u28 (R u20 Z1007 20) 28),(R u112 Z2487 112),Z3930,(R u28 (R u20 Z1007 20) 28)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z2824,Z4121,(R u28 (R u20 Z1408 20) 28)⟩⟩,⟨⟨(R Z429 u25 25),Z1866,Z3321,(R Z429 u25 25)⟩,⟨Z735,(R u112 Z2261 112),Z3778,Z735⟩,⟨Z1129,Z2619,Z3966,Z1129⟩,⟨Z1537,(R u57 Z2923 57),Z1537,Z1537⟩⟩⟩,⟨⟨⟨Z88,Z1586,Z3073,Z88⟩,⟨Z512,(R u101 Z1995 101),Z3467,Z512⟩,⟨(R u112 Z819 112),(R u112 Z2371 112),Z3861,(R u112 Z819 112)⟩,⟨Z1223,Z2676,Z4053,Z1223⟩⟩,⟨⟨Z176,(R u101 (R u65 Z1698 65) 101),(R Z3210 u122 122),Z176⟩,⟨(R u28 Z568 28),Z2140,Z3614,(R u28 Z568 28)⟩,⟨Z980,(R u112 Z2467 112),Z3903,Z980⟩,⟨(R (R Z1340 u92 92) u122 122),Z2768,Z4072,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z309,Z1814,Z3268,Z309⟩,⟨Z647,(R Z2218 u105 105),Z3713,Z647⟩,⟨(R u85 Z1062 85),Z2565,Z3935,(R u85 Z1062 85)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z2856,Z4156,(R u28 (R u20 Z1414 20) 28)⟩⟩,⟨⟨Z472,(R u37 (R Z1888 u5 5) 37),Z3335,Z472⟩,⟨Z756,(R u112 Z2267 112),Z3786,Z756⟩,⟨(R u85 Z1159 85),(R Z2643 u113 113),Z4011,(R u85 Z1159 85)⟩,⟨Z1541,(R u57 Z2947 57),Z1541,Z1541⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
