import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2713033 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 136350046027806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526037914533249156) (lf 6376005711) (lf 9445818463007429755056)) (node (node (lf 112711552868493) (lf 16107601972) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607919) (lf 66526426882073) (lf 70927023841377)) (node (node (lf 118208171532435) (lf 17047289982) (lf 118208171532435) (lf 118208171532435)) (lf 106115557187741) (lf 69825364418591) (lf 3342667)) (node (lf 122606218076311) (lf 117111478853765) (lf 1908841) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 1736867) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 53331750395921) (lf 2072757)) (node (node (lf 7674638247921714299016) (lf 136351656640566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557072917) (lf 119311307448473) (lf 141304358904001)) (node (node (lf 119307280490633) (lf 16107880534) (lf 119307280490633) (lf 119307280490633)) (lf 69823350956063) (lf 140202699579551) (lf 3490145)) (node (lf 35736342732825) (lf 127008023109831) (lf 132506789159081) (lf 13423018008))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 132505178546321) (lf 13872528070710259417176)) (node (node (lf 99516339626131) (lf 139650862661696) (lf 99516339626131) (lf 99516339626131)) (lf 4362526761) (lf 68725987057755) (lf 3252619)) (node (node (lf 837756402579759250) (lf 136354743648356) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551866527) (lf 123710025212065) (lf 3391859)) (node (lf 106113677910161) (lf 8560262142083443769540) (lf 132507057823917) (lf 98966515908636))) (node (node (node (lf 110512261111941) (lf 16107503656) (lf 110512261111941) (lf 110512261111941)) (lf 7449600047) (lf 103366625961301253300994070) (lf 115457138711704186634747998)) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (lf 12819341499) (lf 9298167940976811344076) (lf 3326251)) (node (node (lf 8117288054694580748428) (lf 16913399932) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 869299194305052832) (lf 1062977070777794724) (lf 3359103)) (node (lf 811043) (lf 5436448837) (lf 140203773452463) (lf 10940039198)))) (node (node (node (node (lf 1597573) (lf 12080021539) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 7449731143) (lf 1007715)) (node (node (lf 17043571204103) (lf 105565330604086) (lf 17043571204103) (lf 17043571204103)) (lf 106114751766673) (lf 136903762043093) (lf 70927023611969)) (node (node (lf 118209782210711) (lf 15436775526) (lf 118209782210711) (lf 118209782210711)) (lf 106115557138605) (lf 123710025195679) (lf 3359063)) (node (lf 8191210140627843104918) (lf 1630279) (lf 66527500738601) (lf 136349106503696))) (node (node (node (lf 11074183301) (lf 15033720928) (lf 11074183301) (lf 11074183301)) (lf 8560081976655523119240) (lf 114912858284177) (lf 8523817079)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 136904298930329) (lf 141304224686305)) (node (node (lf 972861642219094152) (lf 125359358771296) (lf 972861642219094152) (lf 972861642219094152)) (lf 96111964126363120197550110) (lf 9371954918371161194654) (lf 3424613)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 893035) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 100066832859176) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 8855446076609906966672) (lf 8389615707)) (node (node (lf 99516339658901) (lf 1736899) (lf 99516339658901) (lf 99516339658901)) (lf 8120623129) (lf 123709890978005) (lf 3547567)) (node (node (lf 981886983952621714) (lf 16108011622) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551768223) (lf 123709890896033) (lf 3424633)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 9298226494919463764140) (lf 13423050780))) (node (node (node (lf 110512261243017) (lf 100067638165556) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 122610110881991) (lf 115457138711701987074490430)) (node (node (lf 47830433718279) (lf 17046683715) (lf 47830433718279) (lf 47830433718279)) (lf 1548349) (lf 9298167940976408625308) (lf 3178813)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 1153027620096835744) (lf 108203214782563847118798886) (lf 3506559)) (node (lf 55528357437477) (lf 6241755205) (lf 132507192107217) (lf 105563719991326)))) (node (node (node (node (lf 1335443) (lf 12885426211) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 14966972615) (lf 679987)) (node (node (lf 96217938927759) (lf 14228570166) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607913) (lf 123709622509721) (lf 70926620958785)) (node (node (lf 7896026202252887867526) (lf 16644735096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 139101174472877) (lf 140202833862863) (lf 3490135)) (node (lf 18144022470673) (lf 12027664488512300269574) (lf 132506789404841) (lf 10200834072))) (node (node (node (lf 4764852231) (lf 1925155) (lf 4764852231) (lf 4764852231)) (lf 10994736881380318609442) (lf 123709085556937) (lf 8523800679)) (node (node (lf 84672462880915) (lf 123158187999296) (lf 84672462880915) (lf 84672462880915)) (lf 12752183462) (lf 9150593986187708924056) (lf 141303956250817)) (node (node (lf 17044376608787) (lf 16107962464) (lf 17044376608787) (lf 17044376608787)) (lf 106115691372719) (lf 1843297) (lf 3457383)) (node (lf 53330676293649) (lf 119311039013063) (lf 1941739) (lf 16107372568))) (node (node (node (lf 92919001325703) (lf 13423149096) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 14832804037) (lf 2072701)) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (lf 3557105689) (lf 123709890928845) (lf 3408153)) (node (node (lf 51131384602653) (lf 1966315) (lf 51131384602653) (lf 51131384602653)) (lf 96718788228421268288176160) (lf 9445746397715736690848) (lf 3187075)) (node (lf 123705863905425) (lf 1679555) (lf 13503516619794991923246) (lf 125354795368476))) (node (node (node (lf 7379454317793767399556) (lf 13423247412) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 16040583343) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 118207768879251) (lf 15034024032) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311925) (lf 53332690034719) (lf 3547567)) (node (lf 86441664369572614550765582) (lf 680003) (lf 128108608413863) (lf 86871082516496)) (node (lf 95119098552453) (lf 14832738501) (lf 141303419347121) (lf 14228373534)))) (node (node (node (node (lf 2483200005) (lf 1597603) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 16040714383) (lf 2040021)) (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 123709622493385) (lf 141304358969585)) (node (node (lf 84122774184073) (lf 125358687682646) (lf 84122774184073) (lf 84122774184073)) (lf 9298010295745849426076) (lf 122610245099679) (lf 3318163)) (node (lf 53328528793625) (lf 113812943986823) (lf 132506789388457) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 1966243) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 123709085556881) (lf 7986667575)) (node (node (lf 10182836931262867980292) (lf 15772155968) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4362526773) (lf 14832853147) (lf 9482770506747171700928)) (node (node (lf 102815008792731) (lf 126459138850916) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117039) (lf 106390194929471084095471648) (lf 3309935)) (node (lf 123705863954589) (lf 128107668906181) (lf 68726792429613) (lf 86871887822876))) (node (node (node (lf 92918464454789) (lf 125355600674856) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 990910679573102740) (lf 14020088513050138345532)) (node (node (lf 117110136283269) (lf 1597547) (lf 117110136283269) (lf 117110136283269)) (lf 8120705065) (lf 139103053717709) (lf 3162411)) (node (node (lf 88521223348365) (lf 16913358972) (lf 88521223348365) (lf 88521223348365)) (lf 141300197744817) (lf 13134568226422340206660) (lf 3416479)) (node (lf 8265006124671624773776) (lf 1925327) (lf 140203907735759) (lf 16107405340))) (node (node (node (lf 86321394720901) (lf 125356405981236) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783081) (lf 122060220711062) (lf 1153061708313116862)) (node (node (lf 100615582834823) (lf 1925320) (lf 100615582834823) (lf 100615582834823)) (lf 68723570810909) (lf 69825498701855) (lf 3195211)) (node (lf 122606352326807) (lf 1459208065340948484) (lf 1071984270166769830) (lf 98965710602256)) (node (lf 99517413499013) (lf 14832738445) (lf 9445818464107210014896) (lf 126454441230366))))) (node (node (node (node (node (lf 1106053) (lf 139648580960286) (lf 1106053) (lf 1106053)) (lf 8412526040113556504708) (lf 7449747535) (lf 1007735)) (node (node (lf 95118293049477) (lf 136351522422836) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849681) (lf 66526963769369) (lf 70927023841345)) (node (node (lf 118209782145171) (lf 14363033686) (lf 118209782145171) (lf 118209782145171)) (lf 139101174472891) (lf 69825364353055) (lf 3178833)) (node (lf 122606218043535) (lf 125907571875973) (lf 66527500755045) (lf 125353990062096))) (node (node (node (lf 13221568645) (lf 14362001443) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 1513254010252525584) (lf 1876181)) (node (node (lf 7674638256168252850316) (lf 138550679928886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363464594523139899412) (lf 136903762026649) (lf 141304358772929)) (node (node (lf 720660063086346376) (lf 136353804124246) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216705567) (lf 140202699514015) (lf 3514795)) (node (lf 53328528777241) (lf 127007486173319) (lf 136904835670185) (lf 14228324376))) (node (node (node (lf 13355901063) (lf 17046683683) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 132506252353681) (lf 17249018073)) (node (node (lf 117108525670547) (lf 1638467) (lf 117108525670547) (lf 117108525670547)) (lf 4362526745) (lf 68725987057741) (lf 3326211)) (node (node (lf 981871590655615122) (lf 138553766936676) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642808479) (lf 123710025179297) (lf 3252619)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 139104396091597) (lf 100066027552796))) (node (node (node (lf 92919001391241) (lf 136350717116456) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 103367511432038939215151126) (lf 115457138711704186634747966)) (node (node (lf 47830433718291) (lf 16644595832) (lf 47830433718291) (lf 47830433718291)) (lf 12685107355) (lf 9298167940976811344028) (lf 3391797)) (node (node (lf 8117414157133615939732) (lf 17047617662) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1153027620231151792) (lf 1892455) (lf 3383707)) (node (lf 1351843) (lf 6241787981) (lf 8855513644349823500462) (lf 92369580261406)))) (node (node (node (node (lf 1204359) (lf 12080930868) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 14027448519) (lf 1007699)) (node (node (lf 25840603766799) (lf 12214362166) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607917) (lf 119311441764505) (lf 70926889590881)) (node (node (lf 118209782145159) (lf 1736811) (lf 118209782145159) (lf 118209782145159)) (lf 106115557138589) (lf 123710025162959) (lf 3408215)) (node (lf 8191210140627843072142) (lf 56630687948871) (lf 128108608659625) (lf 139647641436176))) (node (node (node (lf 13221666949) (lf 15301640227) (lf 13221666949) (lf 13221666949)) (lf 1044928033423917192) (lf 132506252353743) (lf 8121147495)) (node (node (lf 10134659219) (lf 13423345728) (lf 10134659219) (lf 10134659219)) (lf 93696104730988573316399126) (lf 136903761928345) (lf 141304224686273)) (node (node (lf 972865490711134344) (lf 126458870415456) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115691405495) (lf 9371954918371161129118) (lf 3359079)) (node (lf 35736342700049) (lf 8486466157489704943750) (lf 909419) (lf 126454038577176))) (node (node (node (lf 13745036271621) (lf 105564391079976) (lf 13745036271621) (lf 13745036271621)) (lf 12685025453) (lf 6107619411) (lf 8389615675)) (node (node (lf 117108525703317) (lf 14362001475) (lf 117108525703317) (lf 117108525703317)) (lf 4362510377) (lf 123709890977949) (lf 3383707)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 9371810785588751483038) (lf 9445746397716005191888) (lf 3449251)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 1957999) (lf 14228357148))) (node (node (node (lf 7379454313395251101828) (lf 105565196386356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 122610110881943) (lf 115457101795695841518534718)) (node (node (lf 47832447049751) (lf 17047249022) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860085) (lf 1826911) (lf 3211583)) (node (lf 34636696870935) (lf 1597507) (lf 108203214755541699262988326) (lf 3539327)) (node (lf 55528894341157) (lf 14027432133) (lf 141303419363537) (lf 10603749406)))) (node (node (node (node (lf 1597587) (lf 12886237248) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 16040714439) (lf 13651140118577370775602)) (node (node (lf 113810124972175) (lf 117659958689846) (lf 113810124972175) (lf 113810124972175)) (lf 132503030800529) (lf 136903762043081) (lf 141304359002353)) (node (node (lf 7896026205551422750854) (lf 16913170556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139101174472861) (lf 123710025097375) (lf 3539287)) (node (lf 35736342749213) (lf 12027736546106338197510) (lf 136904835915945) (lf 10939990040))) (node (node (node (lf 4765048839) (lf 1335403) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 132505178579145) (lf 8523800663)) (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 12752183446) (lf 1794139) (lf 141303956119745)) (node (node (lf 32437673631771) (lf 136354475212896) (lf 32437673631771) (lf 32437673631771)) (lf 106115691372703) (lf 106390194929471084095537232) (lf 3309933)) (node (lf 88521357631641) (lf 114912455614601) (lf 1958123) (lf 136349643374616))) (node (node (node (lf 110511187370119) (lf 14228455464) (lf 110511187370119) (lf 110511187370119)) (lf 15906218149) (lf 121510330671253) (lf 14020102025499227553884)) (node (node (lf 99516339626117) (lf 15301640259) (lf 99516339626117) (lf 99516339626117)) (lf 8120606761) (lf 139103322218709) (lf 3522841)) (node (node (lf 85837127663781805736280084) (lf 16643981419) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691421873) (lf 9445746396616225063072) (lf 3219847)) (node (lf 123708011454617) (lf 1794253) (lf 13503584176538449985582) (lf 126454307012636))) (node (node (node (lf 1155085) (lf 14228553780) (lf 1155085) (lf 1155085)) (lf 16040452239) (lf 122060287959190) (lf 140754603065566)) (node (node (lf 87421443301511) (lf 15302459492) (lf 87421443301511) (lf 87421443301511)) (lf 68723839311917) (lf 69825498701911) (lf 3342661)) (node (lf 88521357615255) (lf 1614019) (lf 131407143297191) (lf 9663963152)) (node (lf 125905692598437) (lf 15906480325) (lf 141303419314353) (lf 117658348077086)))) (node (node (node (node (lf 4630683653) (lf 1638435) (lf 4630683653) (lf 4630683653)) (lf 8486285992611741450374) (lf 8781650092566125265038) (lf 2039989)) (node (node (lf 44531361898505) (lf 12214689846) (lf 44531361898505) (lf 44531361898505)) (lf 3959857203) (lf 136904298930389) (lf 141304358969569)) (node (node (lf 88520954929289) (lf 126458199326806) (lf 88520954929289) (lf 88520954929289)) (lf 1564735) (lf 140202699612319) (lf 3375457)) (node (lf 35736342749201) (lf 127008023060679) (lf 128108474212521) (lf 105563317338136))) (node (node (node (lf 10134610055) (lf 16643981347) (lf 10134610055) (lf 10134610055)) (lf 1925307) (lf 132505178579089) (lf 2039929)) (node (node (lf 86321931657363) (lf 16107700288) (lf 86321931657363) (lf 86321931657363)) (lf 3691421737) (lf 14967070875) (lf 9482770506746634698944)) (node (node (lf 120407194837147) (lf 15301697636) (lf 120407194837147) (lf 120407194837147)) (lf 140200686117023) (lf 106390194929471083827036192) (lf 3342703)) (node (lf 88521357598865) (lf 119310502109321) (lf 68726792233005) (lf 10469269532))) (node (node (node (lf 110510650499205) (lf 126455112319016) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 1761367) (lf 14020102025498287898684)) (node (node (lf 6641530511650192507012) (lf 1925315) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120705049) (lf 121510330736797) (lf 3195179)) (node (node (lf 121506840682645) (lf 17046683755) (lf 121506840682645) (lf 121506840682645)) (lf 141300197744801) (lf 13134568226422340206628) (lf 3441021)) (node (lf 1335331) (lf 1794243) (lf 140203907735727) (lf 136349911810076))) (node (node (node (lf 112709673787525) (lf 126455917625396) (lf 112709673787525) (lf 112709673787525)) (lf 97318524493969) (lf 1777753) (lf 140203706269886)) (node (node (lf 118207768879239) (lf 1966280) (lf 118207768879239) (lf 118207768879239)) (lf 68723570745373) (lf 69825364451415) (lf 3244363)) (node (lf 105014166282383) (lf 117111747322053) (lf 127558852591782) (lf 13087408144)) (node (lf 125906229436549) (lf 15906480269) (lf 8892402629997261095088) (lf 10604077086))))) (node (node (node (node (node (lf 1204357) (lf 11274616867) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 5436465167) (lf 974931)) (node (node (lf 112710479093893) (lf 138550545711156) (lf 112710479093893) (lf 112710479093893)) (lf 106114751766697) (lf 123709622509781) (lf 70927023808609)) (node (node (lf 100615985488007) (lf 15034122336) (lf 100615985488007) (lf 100615985488007)) (lf 103916399665309) (lf 123710025195735) (lf 3293521)) (node (lf 7010483411371519295630) (lf 117111747289221) (lf 57731273498665) (lf 15771762704))) (node (node (node (lf 10000375941) (lf 14362632278) (lf 10000375941) (lf 10000375941)) (lf 792726454291169416) (lf 123709085573321) (lf 1876149)) (node (node (lf 7674638256168252850312) (lf 139650191573046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103915996881045) (lf 136904298930377) (lf 141304224751857)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823216672799) (lf 9371954918371161194702) (lf 3539297)) (node (lf 35736342732817) (lf 127008023044231) (lf 9150666052579048063144) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 17046986878) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 8265082710607389065360) (lf 140754200363224)) (node (node (lf 117110136283283) (lf 1638595) (lf 117110136283283) (lf 117110136283283)) (lf 8120705079) (lf 68725987057693) (lf 3350935)) (node (node (lf 981886983952629915) (lf 15435915366) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551833775) (lf 141302345474265) (lf 3375481)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 139104396091565) (lf 105563585773596))) (node (node (node (lf 110511187435657) (lf 138549740404776) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 103367511405016791359471638) (lf 115457138711704186634616894)) (node (node (lf 17044108140551) (lf 16912449603) (lf 17044108140551) (lf 17044108140551)) (lf 12819325083) (lf 9298167940976811278492) (lf 3522869)) (node (node (lf 8117414155484147122316) (lf 138555109113976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1153027620231151776) (lf 61029942616135) (lf 3408255)) (node (lf 1368227) (lf 7315529805) (lf 9372026984762365821102) (lf 98966650126366)))) (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 14966989007) (lf 1007667)) (node (node (lf 43432789811215) (lf 13087719478) (lf 43432789811215) (lf 43432789811215)) (lf 132503030833297) (lf 123709622509769) (lf 70926889590849)) (node (node (lf 6715326495144419672198) (lf 1925332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139101174472885) (lf 140202833862871) (lf 3424599)) (node (lf 1318945) (lf 47834057990151) (lf 136905372803303) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 15435874339) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957384) (lf 123709085573265) (lf 8121147479)) (node (node (lf 10403094675) (lf 14228652096) (lf 10403094675) (lf 10403094675)) (lf 105015642742935) (lf 9150593986187843240136) (lf 141304224555201)) (node (node (lf 972865490711117960) (lf 15033262176) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115691405471) (lf 9371954918370892693662) (lf 3408231)) (node (lf 53328528744465) (lf 119310502125765) (lf 876643) (lf 10201423896))) (node (node (node (lf 84122371432583) (lf 11274838056) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 5839151123) (lf 8523833435)) (node (node (lf 99516071190661) (lf 14362894422) (lf 99516071190661) (lf 99516071190661)) (lf 4362510361) (lf 139103053766869) (lf 3227925)) (node (node (lf 33537319477275) (lf 139653412798566) (lf 33537319477275) (lf 33537319477275)) (lf 9371806279240076607646) (lf 8302034753247350751392) (lf 3506553)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 69826438291535) (lf 117658213859356))) (node (node (node (lf 7379454317793297612932) (lf 12080144436) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11745419407) (lf 119311441649815) (lf 141304358887615)) (node (node (lf 87421443301523) (lf 1736904) (lf 87421443301523) (lf 87421443301523)) (lf 68723570860061) (lf 53332690034775) (lf 3309887)) (node (lf 86441664369572614550798358) (lf 565315) (lf 108203214782563297027211302) (lf 83572547584016)) (node (lf 55528894275589) (lf 14832771277) (lf 141303419363505) (lf 13087522846)))) (node (node (node (node (lf 873787397950718084) (lf 1597475) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 16040845519) (lf 2072825)) (node (node (lf 927837190414786694) (lf 123157516910646) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607889) (lf 119311441666201) (lf 141304359002337)) (node (node (lf 1253401) (lf 17047388286) (lf 1253401) (lf 1253401)) (lf 103915996946589) (lf 140202833862815) (lf 3440987)) (node (lf 53328528793629) (lf 118211393167559) (lf 128108608430249) (lf 92369177608216))) (node (node (node (lf 10134560903) (lf 1925283) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 114912724066449) (lf 8523800631)) (node (node (lf 29139004497941) (lf 126456722931776) (lf 29139004497941) (lf 29139004497941)) (lf 12282282134) (lf 104576584825608357357961242) (lf 141303419248833)) (node (node (lf 50029859676187) (lf 138553498501216) (lf 50029859676187) (lf 50029859676187)) (lf 140200686117047) (lf 106389051217826615441096736) (lf 3211631)) (node (lf 88521357631633) (lf 119310502125705) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 110512261111943) (lf 117659019165736) (lf 110512261111943) (lf 110512261111943)) (lf 15906349229) (lf 14832803989) (lf 14020102025499227553852)) (node (node (lf 117108525670533) (lf 15435874371) (lf 117108525670533) (lf 117108525670533)) (lf 8120606745) (lf 123709890928797) (lf 3522845)) (node (node (lf 85837127663781805736230924) (lf 16644923512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691421857) (lf 6913040483) (lf 3375485)) (node (lf 7084274890716363292816) (lf 1695939) (lf 140203907735783) (lf 10469859356))) (node (node (node (lf 24740957921293) (lf 117659824472116) (lf 24740957921293) (lf 24740957921293)) (lf 8781505959783715618958) (lf 118761685827734) (lf 140754603065534)) (node (node (lf 100615985504407) (lf 15436677222) (lf 100615985504407) (lf 100615985504407)) (lf 68723839311901) (lf 53332690001951) (lf 3227975)) (node (lf 105014166282395) (lf 1630403) (lf 130857454854342) (lf 10939924496)) (node (lf 99517145063557) (lf 13758931085) (lf 141303419117745) (lf 123155906297886)))) (node (node (node (node (lf 9463472261) (lf 1638563) (lf 9463472261) (lf 9463472261)) (lf 8486322024707295297670) (lf 1712209) (lf 2072805)) (node (node (lf 6493974569610265067656) (lf 15772074038) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 123709622493337) (lf 141304358969537)) (node (node (lf 119307817394327) (lf 14362173526) (lf 119307817394327) (lf 119307817394327)) (lf 69823350956091) (lf 140202699579599) (lf 3408225)) (node (lf 53328528793617) (lf 118210990497927) (lf 136905372803273) (lf 10201096216))) (node (node (node (lf 11208351879) (lf 16644333688) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 132506252353737) (lf 8658034793)) (node (node (lf 99516071190675) (lf 136352327729216) (lf 99516071190675) (lf 99516071190675)) (lf 3691421721) (lf 122060556427418) (lf 9482761497348356702400)) (node (node (lf 102814874558611) (lf 15772450916) (lf 102814874558611) (lf 102814874558611)) (lf 105015911309471) (lf 106390194929469984315408416) (lf 3482023)) (node (lf 106113677910169) (lf 119311039013001) (lf 13429720636300764741676) (lf 10940022812))) (node (node (node (lf 92919001325701) (lf 11275165736) (lf 92919001325701) (lf 92919001325701)) (lf 4228243495) (lf 48934106587159) (lf 1153060608667254972)) (node (node (lf 7822122132367603810436) (lf 1966147) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8120508441) (lf 139103053717661) (lf 3244331)) (node (node (lf 121506840682637) (lf 17047576702) (lf 121506840682637) (lf 121506840682637)) (lf 141300197728433) (lf 13134550210374361710628) (lf 3506557)) (node (lf 303139) (lf 1925339) (lf 132507191861423) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 12080472116) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 66526963769431) (lf 2105473)) (node (node (lf 118209782161559) (lf 16644636792) (lf 118209782161559) (lf 118209782161559)) (lf 95507501207548606221221916) (lf 52232909938719) (lf 3260747)) (node (lf 122608365609119) (lf 112713432342661) (lf 1071984270166769830) (lf 13422952464)) (node (lf 8412526040113757855906) (lf 1695823) (lf 9445818464107209818288) (lf 15771877406))))) (node (node (node (node (node (lf 1335429) (lf 11275624488) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 6375989319) (lf 974899)) (node (node (lf 918828892453707908) (lf 139650057355316) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833321) (lf 119311441764553) (lf 70927023808577)) (node (node (lf 118208171532423) (lf 15302557796) (lf 118208171532423) (lf 118208171532423)) (lf 139100906021045) (lf 140202833862875) (lf 3277139)) (node (lf 8191075032088930599054) (lf 8412670172895966150788) (lf 66527500754985) (lf 16107307024))) (node (node (node (lf 11074117765) (lf 15033172003) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957412) (lf 132505178595529) (lf 1745077)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103366241058964) (lf 123709622395033) (lf 141304224751841)) (node (node (lf 972865490711134356) (lf 139652339056726) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823216607263) (lf 8265145767599913156766) (lf 3391845)) (node (lf 53328528777233) (lf 7896134315035445444742) (lf 9150666052578913616040) (lf 123155503644696))) (node (node (node (lf 7305658333200028598407) (lf 98967321215016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 8855378520966094717072) (lf 8523849851)) (node (node (lf 86321931657349) (lf 1736771) (lf 86321931657349) (lf 86321931657349)) (lf 8120623145) (lf 68725718491165) (lf 3416479)) (node (node (lf 981886983818403986) (lf 15772467302) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551833759) (lf 141302345474257) (lf 3408249)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 132507057627309) (lf 13087506460))) (node (node (node (lf 110512261177481) (lf 139649252048936) (lf 110512261177481) (lf 110512261177481)) (lf 11879702671) (lf 103367511432038939215052822) (lf 115457138711704186097745982)) (node (node (lf 47830836387863) (lf 16913031292) (lf 47830836387863) (lf 47830836387863)) (lf 104466222637210) (lf 9298154428528259072156) (lf 3522871)) (node (node (lf 8117414157133615890572) (lf 139654620758136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1153027620231053472) (lf 108203214782563847118798918) (lf 3441023)) (node (lf 1351717) (lf 5436448781) (lf 9372022478413690945710) (lf 100066161770526)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 16040730831) (lf 811091)) (node (node (lf 87420906365063) (lf 13423263798) (lf 87420906365063) (lf 87420906365063)) (lf 106114751733905) (lf 136904298930391) (lf 70926889394241)) (node (node (lf 7895918115861830975622) (lf 1966292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557073053) (lf 123710025162911) (lf 3473751)) (node (lf 18144022470681) (lf 56630687883271) (lf 132506789404873) (lf 86871619387416))) (node (node (node (lf 7231862348606289805445) (lf 15436374118) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915941000) (lf 132505178595473) (lf 8121147447)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 104465886920854) (lf 9150562459341049888920) (lf 141303956250849)) (node (node (lf 1269787) (lf 15772418144) (lf 1269787) (lf 1269787)) (lf 140200686117051) (lf 9371950412022486253726) (lf 3424615)) (node (lf 53330676293657) (lf 110514274869385) (lf 1007723) (lf 15771828248))) (node (node (node (lf 110510650499207) (lf 13087604776) (lf 110510650499207) (lf 110510650499207)) (lf 12684992677) (lf 12470404365078690807826) (lf 8523833403)) (node (node (lf 117108257235077) (lf 15033172035) (lf 117108257235077) (lf 117108257235077)) (lf 8120705077) (lf 121510733455517) (lf 3375385)) (node (node (lf 51131384569883) (lf 1966187) (lf 51131384569883) (lf 51131384569883)) (lf 1581121) (lf 9445746397716005191840) (lf 3539321)) (node (lf 106113677861009) (lf 1695949) (lf 69826438291503) (lf 123155772080156))) (node (node (node (lf 7379454317793767399558) (lf 13087703092) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16040452263) (lf 122060287959238) (lf 141304358756543)) (node (node (lf 100615582834835) (lf 14362935382) (lf 100615582834835) (lf 100615582834835)) (lf 35738221977629) (lf 69825498701915) (lf 3522881)) (node (lf 86441664369572614550798350) (lf 581699) (lf 131407277777095) (lf 85771570872336)) (node (lf 99517413531813) (lf 15906513101) (lf 132507191877809) (lf 13423067166)))) (node (node (node (node (lf 1089541) (lf 1335363) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 14966972559) (lf 2040037)) (node (node (lf 927837191354310790) (lf 125356540198966) (lf 927837191354310790) (lf 927837191354310790)) (lf 8855301943827497320616) (lf 136903762043033) (lf 141304359002305)) (node (node (lf 84628054144109948558278664) (lf 123159664394326) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 9298023808194401632412) (lf 140202699612375) (lf 3490139)) (node (lf 35736342749209) (lf 127007486189767) (lf 132506789388489) (lf 98966247473176))) (node (node (node (lf 11208302727) (lf 1966115) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 132506252353741) (lf 7986798679)) (node (node (lf 29138736029701) (lf 12885778496) (lf 29138736029701) (lf 29138736029701)) (lf 104465886920854) (lf 14967087323) (lf 9482770506747171700960)) (node (node (lf 87421711769747) (lf 139653010145376) (lf 87421711769747) (lf 87421711769747)) (lf 106115691307167) (lf 106390194929471084095537184) (lf 3285391)) (node (lf 106113677910173) (lf 128106595147913) (lf 68726792429645) (lf 139648178307096))) (node (node (node (lf 84122371432581) (lf 123156577386536) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 14295802005) (lf 14020102025499227422780)) (node (node (lf 117110136348821) (lf 15436636262) (lf 117110136348821) (lf 117110136348821)) (lf 4362412057) (lf 123709890863261) (lf 3522847)) (node (node (lf 121506840682651) (lf 16912449643) (lf 121506840682651) (lf 121506840682651)) (lf 141300197744829) (lf 1876069) (lf 3391869)) (node (lf 8264866511433774596240) (lf 1794255) (lf 132507192058063) (lf 15771861020))) (node (node (node (lf 42333143965709) (lf 123157382692916) (lf 42333143965709) (lf 42333143965709)) (lf 1450033) (lf 999917878962077846) (lf 140754602934462)) (node (node (lf 118208171548823) (lf 1638507) (lf 118208171548823) (lf 118208171548823)) (lf 68723570810925) (lf 69825498701903) (lf 3162443)) (node (lf 122606352326811) (lf 1613893) (lf 130857454854310) (lf 92368640737296)) (node (lf 125905424130181) (lf 15906611405) (lf 9445818464107210014928) (lf 125354929586206)))) (node (node (node (node (lf 10000343173) (lf 1736739) (lf 10000343173) (lf 10000343173)) (lf 1384489) (lf 53331750412305) (lf 2072789)) (node (node (lf 7674566190327676371080) (lf 16107618358) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074931) (lf 136903762026697) (lf 141304358904033)) (node (node (lf 119307280507017) (lf 15772336214) (lf 119307280507017) (lf 119307280507017)) (lf 69823350956079) (lf 122609976598687) (lf 3440993)) (node (lf 53330676293663) (lf 127007083520135) (lf 136905372803241) (lf 13087473688))) (node (node (node (lf 13355835527) (lf 16912449571) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 123709085524113) (lf 8121032793)) (node (node (lf 117108257235091) (lf 138551351017536) (lf 117108257235091) (lf 117108257235091)) (lf 8120623157) (lf 1810525) (lf 3227907)) (node (node (lf 120407060603027) (lf 16107995236) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866551) (lf 123710025212121) (lf 3359091)) (node (lf 123705863954585) (lf 128107668906121) (lf 132507057823949) (lf 92369446043676))) (node (node (node (lf 110511187370117) (lf 15771959336) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 103367511432038939215151174) (lf 2089087)) (node (node (lf 7822230220957683957892) (lf 1966275) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228358203) (lf 139103053652125) (lf 3309867)) (node (node (lf 6936696433977169445004) (lf 16644964472) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 141300197728417) (lf 13134568226422339960868) (lf 3539325)) (node (lf 417827) (lf 1053962173398220994) (lf 140203773452495) (lf 10603487262))) (node (node (node (lf 112710479126669) (lf 15772057652) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783057) (lf 53332287348761) (lf 70927023841401)) (node (node (lf 100615985488019) (lf 16913072252) (lf 100615985488019) (lf 100615985488019)) (lf 106115557187765) (lf 69825364418639) (lf 3293515)) (node (lf 87421577519247) (lf 125908377215173) (lf 130857387475110) (lf 14228258832)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 9445818464106941382832) (lf 16107421726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25ae449847d1129 0x25b6481847d1209 0x34c0fc8315054d 0x34c0fa82a692df) (w 0x25ce323866492e3 0x57a4bac635064a 0x8f24bbc24f04a2 0x1992197c32f0672)) (q (w 0x524bcc6050c16 0x154a4bdc05300be 0x1d64393497d8d46 0x119c30284608e4f) (w 0x1894313838688c3 0x13d423f846088cf 0x25fe28e846e8c0b 0x25d24c0c7630e11))) (q (q (w 0x1d5a4c1c4f90d02 0x261e38e89858eb2 0x130c4c4c5370ca6 0x1844231498b8b6e) (w 0x33400a46078c0e 0x1d8c3b0498d817a 0x195c3328755131f 0x264632386330a02)) (q (w 0x264e09b80c102bd 0x265607680f30029 0x265e285839508e1 0x2592302c0e70c09) (w 0x4aa4ccc61b0c42 0xcdc11e499b837e 0x6f4095432d865a 0x267e2aa8566933b)))) (q (q (q (w 0x220c438849f10e5 0x268e25588ec9343 0x128448849a58946 0x1e8a4d3c9a511fa) (w 0x269c3d987a1093e 0x12ac25488f09353 0x24cc25388fc9357 0x12943d349ab9356)) (q (w 0x26b64d587b30f42 0x26be43884a110e5 0x26c63b087630e89 0x24cc40081c31179) (w 0x26d63a986f89367 0x1c6a4dbc33b0309 0x1d863b089b98ec6 0x1b2e365873f0c25))) (q (q (w 0x1cfe45686191179 0x14ea4ddc6a30a9d 0x24124dec69108fa 0x23b24dfc8f10942) (w 0x26fc4e0c4a7093a 0x270e1ce8046937f 0x1c3e398873d0e1d 0xcd4398c5d50ce9)) (q (w 0x27161a382ae8e7b 0x6124e3c5a30c89 0xd1c1594185868e 0x1c264dc87089393) (w 0x11d2390c7230e41 0x143c23949b98736 0x273630586609397 0x1fd24dbc1bd136d))))) (q (q (q (q (w 0x11da4e7c7ef094e 0x27462908477873a 0x19124e9c5831251 0x3443e549d58b3a) (w 0xa1411e49d78f82 0x2434197891493b3 0xdec22c49db9042 0x277e148836893bb)) (q (w 0x21c24f0c43d0aa5 0x24424f1c8ed01a2 0x24424f2c88301a2 0x27a630a89e78c3e) (w 0x24524f5c61f10e5 0x27aa4f6c88701a2 0x34448749ef8c42 0x1c6437f49f19102))) (q (q (w 0x27ce11883cd0dbe 0x21c24fac20d0569 0xd8a4fbc8fd0c36 0xe7400a49f98522) (w 0x27f60f782a693f7 0x27fe0de833b06cd 0x1b8611886c50dc1 0xaca500c39d08e9)) (q (w 0x8341574a03866a 0x259a503c333140b 0x1d844ba4a098c66 0x6cc0924a0b8a72) (w 0x3240658872941b 0xf224ebc9d7141f 0x8f21f5c3c707d6 0x1d643714a118492)))) (q (q (q (w 0x20f447180148dc7 0x2856318856c9427 0x137e26f85c30cb9 0x285e24a84ab1245) (w 0x285c47e849711dd 0x136c0618458942f 0x81c1574a1986f6 0x287619f823c9437)) (q (w 0x287e43b81d310d5 0x22ba4fdc37513f5 0x8ba510c91703a6 0x71c4584a238522) (w 0x7941154a258392 0x1d2c3a44a2783c6 0x1cae3b1872a9453 0x1d8e51385a11071))) (q (q (w 0x154236fc6df0461 0xd32515c1bf0a2a 0x8b2516c2e104d6 0x179a517c5950422) (w 0xfcc2fb4a318826 0x28d610782b49467 0x104425b83f107bd 0x12f251bc5510aa6)) (q (w 0x7bc1174a39827e 0xa441b34a3b850a 0x17141438600947b 0x29064bc8462947f) (w 0x1fb63f087ed0029 0x290e07b80fb01e2 0x209446689950fe5 0xad440749959486)))))) (q (q (q (q (q (w 0x94c2fc4a4383ca 0x52522c5a1045e 0x1182523c0f901de 0xa441164a4988fa) (w 0x291c4524a4b8b42 0x1d2c3ad4a4d91d6 0x29462628656949f 0x4aa529c4db13b9)) (q (w 0x18644764a5580ca 0x2966358890e94af 0x2ec00a4a5b915a 0x297e0938a5d818e) (w 0x296a530c47b0c89 0x21cc531c8910572 0x31c0964a658c36 0x2964165873e94cf))) (q (q (w 0x21cc532820f10a6 0x15c4530863b0c36 0x67c3c7473f8c32 0xf344da873494c3) (w 0x1d2c38649b58ba2 0x1b743a186be94cb 0x1d5c32b4a698002 0x261c32b46c78d8e)) (q (w 0x29ae304855a8eaf 0x29b631984f308bd 0x1992537c059045d 0x1b143614a718ec2) (w 0x1da439085328d87 0x1c42362c98309f2 0xcac1b247118e46 0x29d630c87a294e7)))) (q (q (q (w 0x17da3abc7570a6d 0x19ca53bc5ff049a 0x1722234c64508d2 0x1b4a53cc5f714ee) (w 0xc3c19646d38d92 0x29ee0db836906ce 0xb44448820f10a5 0x186c30c8873057a)) (q (w 0x1afc0004a7d94ea 0x98c1b146bf8d82 0xfbc2e446c184d6 0x62253fc5f90bfe) (w 0x1b243734a818272 0x82e105823c8dcf 0x8c2364c6c90dc9 0x1b7411846e594d2))) (q (q (w 0x1bee37d83cc8dbb 0x8f2534c2ff0479 0x12f2182c315060a 0x21a2541c51b0276) (w 0x21aa542c2cd0586 0x2a165428889057a 0x14da543c33306c1 0x3842304a898346)) (q (w 0x2a3618d82b29517 0x58a547c3470cf5 0x1f40514163826e 0x1184384853a9523) (w 0x2a5614680a29527 0x219a54bc01d0029 0x2c254cc85509e6 0x2a760618a9b826e))))) (q (q (q (q (w 0x2a7e444820f1095 0x2a8642982cb1159 0xd2a551c6151225 0x2a8a09ec137027a) (w 0xae444f4aa58c32 0x2aa630c8912954f 0x2aae178819f0ead 0x2a82531c61914c5)) (q (w 0x3d415983330c32 0x2abe30c8914955b 0x1d9c332832114b5 0x18cc230870d0e96) (w 0xe2407080fd1206 0x1c3627c86470cfa 0xb840588a9702c9 0x4a40e3834b05ca))) (q (q (w 0x13143e58a5d024e 0x6543ab4a5b897e 0xd6c52f4a5d85f2 0x2aac52e88ad0f96) (w 0x19f41ba82b314b6 0x13e432386430c32 0x1fc455786190e1a 0x298c1078215155a)) (q (w 0x1cfc02281e50c32 0x2432321caa514fa 0x9b404e470d8c32 0x296e30c890e8e7f) (w 0x296a52fc0f51391 0x186443986430d32 0x298e1848a688c87 0x1912321c61b0c85)))) (q (q (q (w 0x29f42b886191346 0x129448246438c86 0x18643398411074e 0x1141ba864508d2) (w 0x2abc32185730ae2 0x24dc357896288d3 0x24c22b8c4690c86 0x11a42b886990d36)) (q (w 0xc8433244698c86 0x3d415945718a02 0x17fc1f785f88ae7 0x1a6e136809687df) (w 0x22024d1c24903fd 0x21ac35986450b3a 0x29a616884a50c36 0x29a416e82d113ed))) (q (q (w 0xd9413f8a6293ef 0x4d44f94a6986ce 0x10f42d24a7d8266 0x24422d2c3c3078e) (w 0x2aae4418a978c4e 0x27de16e89f705a2 0xd2a2d2c48d0b49 0x43a1a5c233046a)) (q (w 0x59a556c0050006 0x186c4394ab180fa 0x126c4484ab38c32 0x2ad652787288937) (w 0x142c2374ab78caa 0x2aee30c88729573 0x11ba55ec6af1175 0x40c23a4abf8a0a))))))) (q (q (q (q (q (q (w 0x2b0e0818a129583 0x2b161b48249054d 0x2b1e19a850d0ced 0x8f2564c0e70fe1) (w 0x19da180c301061e 0x7341b44acb8a2a 0x10c02282b4959b 0x2b4620985e4959f)) (q (w 0x173e2e685cf13e5 0x4aa569c26b0435 0x2b3c5694ad5806e 0x3f423a82b50566) (w 0x22ec2ce88aa95a7 0x2b5c55e864495af 0x2af64fb879b0952 0x191256bc28106cd))) (q (q (w 0x1acc31d8531135a 0xda41988300935b 0xc045394ad986ce 0x2b641458281047a) (w 0x2b6e218855294e7 0x223a394c74b0e51 0xa2c1964add8b3a 0x154256fc36506d2)) (q (w 0x3f45214ae18856 0x1542569cad315c7 0x153a572c42b0a16 0x243a573c5050996) (w 0x1864574c8ed0b3a 0x98c07c821a95d7 0x2bb615882b303ca 0x29f2577c05f14cd)))) (q (q (q (w 0x22c3724af18116 0x5c409981310112 0x26b2044c19102da 0x4c655e89f715d6) (w 0x2b62099c58d121d 0x1aa372c23d0512 0x49c15a8037003e 0x7c09349ad8256)) (q (w 0x16343224abd8256 0xd9a579c6af15d7 0x298c1968af584c6 0xa241964af78612) (w 0x9d257cc36506d2 0x2bdc196827f0122 0x9d657c830914c6 0xcac198828b0479))) (q (q (w 0xac213fc36506d2 0x293c3a44af7842a 0x191c33f86410cae 0x293e4c087448e93) (w 0x2bee2aa83890ad5 0x2bf63cb86270f45 0x190257fc7b305a6 0x293c23149b19362)) (q (w 0x4e41734a4f8c82 0x2c0619a82b08273 0x18a433f89b112e5 0x2c1624284729607) (w 0x2c1e00f8021054d 0x2bfa563c6a3158d 0x22424fbc13113ee 0x2c264f28aff858e))))) (q (q (q (q (w 0x2582585c67f1225 0x243a356c6ad0d6a 0x23245234b0d8d6a 0x2554163889c961f) (w 0x28461328a109623 0x257a589c0390af5 0x2c5635a834f0262 0x1ad458a82c7113d)) (q (w 0xa744f2812c962b 0x268c1534b1783a6 0x4c44e08b169347 0x17c47e4b17869e) (w 0x154c1fb85c89633 0x10f40354b1b8bfa 0xd9c1388b1b0886 0x298c58c895f0502))) (q (q (w 0x19440e9821f0612 0x2c1c4d1406b806a 0x74c10f806b06d2 0x10f42ff406b8232) (w 0xfec04349a38b2e 0x636180009637 0x54c0aa807514f9 0x189403540758322)) (q (w 0xd3c0988b151622 0x2794093406b962e 0x4c40e9829d00d6 0x2242035c9c1069e) (w 0xa0453141318c4e 0x1ac16381308d87 0x266416388a280d7 0xac2035c06b0c42)))) (q (q (q (w 0x298c098c33115ea 0x49c0968a47160e 0x2c464bd88fc9333 0xda4153832b1421) (w 0x74c0988a6306ca 0x14bc2a74b1580d6 0xf441ed847509ce 0x26b44bd83d506ea)) (q (w 0x8f41448b0f0256 0xda419a83330656 0x32406680bd06ca 0x194410f8b1514c6) (w 0x74c03581310c4e 0x189c5868627121a 0xdc15a41319382 0x2634523812b0513))) (q (q (w 0x239c4ac8999019a 0x74c03581310c42 0x263610b82b480d7 0x4c435689c100d5) (w 0xd9c1988a6280d7 0x189c486413186d2 0x2666313890e8d5b 0x62a4d6cae90c89)) (q (w 0x175410d4b0d8122 0x2c3e33a82b10bb6 0xac250ec3451439 0x9ac15a4b1584de) (w 0x189c4564b178566 0x2c7e2aa8568963b 0x2a5c16c806b1639 0x2a5e1cf83c880d7)))))) (q (q (q (q (q (w 0x1bba035c61b00d5 0x1dac1a886ef8de2 0x2c8650e82b2963b 0x195a591c5550ad5) (w 0x27da592c6470d06 0x186c3d949f780d6 0x10f42c783c8964f 0x70c19683669653)) (q (w 0x1ac16c8b269657 0x372035c9f705ae 0x1cba4fbc00b0006 0xaa4571472f8e96) (w 0x2b8e31388208e97 0x186c41e406b80d6 0x4b44bd8870964f 0x21bc0778a47019e))) (q (q (w 0x2fc4bd89e2965b 0x21bc59681270256 0x14c450f8873093a 0x25ee169806b05b2) (w 0x2cb618883030479 0xc62597c6b51101 0x19d2598c2330472 0x4b2599cb2d04d2)) (q (w 0x244424e80cf1632 0x22f40e988e3148e 0x25ec03588830596 0x244405f8b10948f) (w 0x291c47181270256 0x220c16588bd03a6 0x14c44d5897b00d6 0xccc15748e392f6)))) (q (q (q (w 0x26ae16588ba92f7 0xc843238b1d0ae1 0x1bc436b4a478c66 0x12a430c89ac8daf) (w 0x1ac4404b1191c6 0x26ac4718b110d5e 0x238c58886b30d5e 0x220c163886891c7)) (q (w 0x2c4615d88a09357 0x26ae4d58b1985a6 0x1acc322859d10e1 0x21a44d582c110d6) (w 0x26ac254888100d6 0x1912160c06b11c6 0xaec44486b315ba 0x1ac4d584a90596))) (q (q (w 0x238c16082bb113e 0x1e5c16e88828583 0xb4c16887b291c7 0x2752471c8e315bb) (w 0xe2423a4b35894a 0xb0455d88e2966f 0xb4453a4b3980d6 0x1ac16088e31672)) (q (w 0x20f430c88208583 0xb0440582d31673 0x18b4504406b80d6 0x28261cf8b288583) (w 0x23fa2b8c6470ae1 0x1a344b04b3b8d1a 0x4c4361827e967b 0xc2414583688263))))) (q (q (q (q (w 0x8f41a086768d87 0x2d062808972967f 0x2d0e013825103fd 0x2d0a34dc03d0d35) (w 0x16cc2f34b4383c6 0xeae1ba83aa8bcf 0xea22f1c5b30bc5 0xdd41d343a986ea)) (q (w 0xe1e1b98386874f 0x265a233c37308cd 0x79410c4997891a 0x8760f2821c8433) (w 0x179210dc1e50435 0x16c42e445e58b66 0x7fe0f181fe8b93 0x80a100c1e30401))) (q (q (w 0x78c0fe420383c6 0x28c62d98a3083fb 0x2b42508c1e31421 0x1abc59a4ad18b66) (w 0x16f62d485bc966b 0xe42227c371089d 0xdbc1c9439186de 0x174e2d585d28727)) (q (w 0x17421bcc36d06f1 0x41450345d18b56 0x274608389d0940f 0x2932517c055145d) (w 0x18cc2b84a4d908a 0x1d2631487488ae3 0x29125a0c6331681 0xdcc51b4a45850e)))) (q (q (q (w 0x1b1634086c4946f 0x297257cc1c115f1 0xd745994a5d898a 0x173e2d585ce86bb) (w 0x1b9213ac1c104e9 0xaa456946e58396 0x1b6636c823095a7 0xf32118c6db0461)) (q (w 0x1be41e646db8dee 0x1be637e83cc8def 0xf3237ec6ff0799 0x1c1c22743cd8e02) (w 0x1bfe38b84b4889f 0x184a25ac7150969 0x1bfa309c7590e82 0x1bc436a46ff8e46))) (q (q (w 0x1b663a886d88dab 0x8c236dc7510db5 0x1d4c37b42318ea6 0x1b363a186cc8de3) (w 0x1be237ac7430de9 0x1c6438246f78e6e 0x1bf638c86fc8df3 0x52380c8db0029)) (q (w 0xdcc00a43d587aa 0x1c1640a801486e7 0x52383c8d90029 0xdd400a436b86d6) (w 0xf461e8801486eb 0x521edc3db0029 0x231400a4715909e 0x1c6646480148e2f)))))))) (q (q (q (q (q (q (q (w 0x52391c8a90029 0x23ac00a473791ce 0x1d0e46f80148e83 0x523a8c8cd0029) (w 0x235c00a4753911a 0x1e7e3cf80148eb3 0x5240ac8d10029 0x1dec00a484f90de)) (q (w 0x563e380148ef7 0xf7a009c01307bd 0x241ef47c79032 0x3e00783de8013) (w 0x1c021efc8350f8d 0x76c3824701906a 0x1c16419870683b7 0x1c521b5c81706d5))) (q (q (w 0x207438b4707900e 0x1c5e41087188e2b 0x1cda391c8130e45 0x21143a047379082) (w 0x1d0e41c87428e83 0x1d4a3a8c8250ea1 0x20bc3ac4753901e 0x1e7e3c9879e8eb3)) (q (w 0x213a3e3c8291029 0x1dd43bd48159016 0x563de80148eeb 0xd722b8c6830ae1) (w 0x1624479435386a6 0x165c1bf83ca86bb 0x4c509477b887a 0x1ef64aa8009001e)))) (q (q (q (w 0xf2a40bc7270ab5 0xe0e2cb843d0706 0x206607c80ef06e5 0x20d607c80ef1425) (w 0x3a420c20f0af5 0x80a427c5070a22 0x28bc437c22b0492 0xaca446c2110b2a)) (q (w 0x1c1a454cb0f01f2 0xf22462c0bf019e 0x21a2464c43d0b42 0x17e2466c2c5059e) (w 0xf1a468c5910baa 0x3bc07c881906ea 0x1a34343896891af 0x236e2c1894891b3))) (q (q (w 0x237e17882f50f81 0x8ac158833f1421 0x239e1078591045a 0x2340b68af102e1) (w 0x3bc38348eb82e2 0x3bc40a470781f2 0x83c2bb4af181f2 0xd9a5a2c5d51667)) (q (w 0x2cb41a98b478672 0x2d26198836686a7 0x59a1a9c35306c9 0xd825a5c2a71686) (w 0x4040584b4d8636 0x2d460608b4f826e 0x4245a9c3330565 0x229419d87e696ab))))) (q (q (q (q (w 0xccc19a880296af 0x145c3de4b5796ae 0x2d6e19d867696b3 0x7fa5aec6970a42) (w 0xe544bf4b5f8492 0x147c28c87bc92ff 0x3c009872296c3 0x3c3a04b638012)) (q (w 0x19925b2c95d0012 0x41c23b4b678646 0x2da64c786ce88ef 0x2dae3b586d702d9) (w 0x16a42d7865512ad 0xbf637482fc96db 0x11c2374c1071401 0x192c32b4b6f8a3e))) (q (q (w 0xe041e54b7185da 0x2dd625b84e496e7 0x41e08081071425 0x1c0a561c10b1585) (w 0x11ba36dc4230db6 0x437947038736 0xdb61b6801b06f2 0x19ca1bcc48708e5)) (q (w 0xcd433b46f38d26 0x17fa5bcc6a116ef 0x1cf446a4b7b8baa 0x1cf646e88a711d2) (w 0x19825bec33506c5 0x244a5bfc5af0b56 0xe6c2ba4b818c4e 0x2e1622083c49707)))) (q (q (q (w 0x1982591c62b1645 0x2e1e27b853b0806 0x90e2dc82430ca9 0x90a5c4c02d06e5) (w 0x1af2121c5b914d6 0x29ae33b867b0baa 0x2c7a5c5c4871371 0x18845c04b1f8c56)) (q (w 0x36606c8736971b 0x2d8a5c4c1e31711 0x1a2c45f4b639172 0x17643394b8f8d22) (w 0x175c1d0841a9723 0x106e28f8093085e 0x2d6a5c9c01306e9 0x1ccc2de4b5b8d42))) (q (q (w 0x1cec2e845bd8dfa 0x1cce10a85768ba3 0x4c004800f0ea1 0x163c47e473b923e) (w 0x2e5e1f88166972b 0x11d25cccac308e5 0x2e761ce8b9b8216 0x10cc5cfc37b0785)) (q (w 0x11d428b80350f7a 0x2e861ce897f08de 0x199a5d1ca1d0ced 0x19da333c6690c06) (w 0x19d2334c6a1065e 0x2e96350828b065e 0xf843298ab50ab1 0x121c38143e18b6e)))))) (q (q (q (q (q (w 0x16de18d83628ab3 0x163c381c39b0791 0x109c21987bc956b 0x2ea63238756974f) (w 0x2e225d5c4f90d02 0xd2433b4bad801e 0x13dc27786fa975f 0x25740098b649763)) (q (w 0x29a41388a6296cb 0x9d60e08af904ea 0x2be614582810479 0x2ece2d9867312b9) (w 0x1dfa5dac30b054d 0x208448687f104ea 0xe541ce8b92976f 0x2ee614180a29727))) (q (q (w 0x2544009800f0e85 0x2ef61be83ca9777 0x2efe1f58387078d 0x15ec2ba826f0431) (w 0xf2401183c09783 0x2f164c786629787 0xf0a5e3c2710bc5 0x1d843304bc9806a)) (q (w 0x191c33047618a6e 0x2f362ec8a789797 0x19d25e7c07f02cd 0x2440514bd18bb6) (w 0xd0c57b42838506 0x2f5624188fc97a7 0x159a019c0330721 0x28a5ebc40307fe)))) (q (q (q (w 0xac200ec0a5003a 0x145c23740a3840e 0x17542c7857497b3 0x2d162c88b4497b7) (w 0x1c7c3018a290c81 0x15da5eec5370eae 0x11a632f857508d2 0xea25efc2f10ca9)) (q (w 0x5222b7c56f0826 0xf4c2714be1815e 0x1c843a644e389d2 0x19125f1c53709d3) (w 0x2f9e2ce8be58d62 0x15424eac49f13a9 0x25a5f4c513084a 0xeaa01dc4170076))) (q (q (w 0x2cd443044178822 0x14c462885297d7 0x214a5f6c1270256 0x1c1c02f812d019e) (w 0x2fb615f884917da 0x2fbe02f80cd0259 0x1a8c19783091589 0x211c3138852958b)) (q (w 0x218c2538bed17e3 0x26e45694bed97d6 0x218c1678bf097e7 0x2fb40e9884b17d6) (w 0xd4e19a835297d7 0xc0c5968af91691 0x3f40934bed84fe 0x2e962ea8ba497eb))))) (q (q (q (q (w 0x272e24880f71395 0x1802589c0371625 0x1b241514bf78b7e 0x2fae5f5885097f3) (w 0x1c1c095805310a1 0x2ff630c886297f7 0x2fec4244bff857e 0x231606788c517fe)) (q (w 0x2124383805f10a1 0x2314093812d057e 0x261c29c470797fa 0xad401b8128918b) (w 0x14dc3848462930f 0x2fee07e84728e13 0x2ffe26282f917b9 0x2192600c6ab10c1))) (q (q (w 0x30163458c038c3e 0x22a2603c0b30545 0x191c52e4807900e 0x11f442a48a989f2) (w 0xacc43280fd1152 0x1f8c40388670c3e 0x21840e387bf037a 0x191c3638764900f)) (q (w 0x1b1e26282f912e6 0x219c31484f91806 0x3014403831b066a 0x71c3df81bd0fc6) (w 0xb3c42582bf1092 0x215c383861910c6 0x3f45f9480797d6 0x11f442a885117e7)))) (q (q (q (w 0x218435088671152 0x30144038c0110ca 0x71c0de87bf0fc6 0xb3c15f884b1092) (w 0x215c383861910c6 0x1a5c1a9470797d6 0x201e34b867486a7 0x4b2424c6ab17d9)) (q (w 0x3f423a484b80ae 0x219634c864490c3 0xea2383c70710a5 0x3cc0954beb8822) (w 0x1b0c197836497db 0x194c30186409803 0x1c7438f89851452 0x49c01a812c8e3b))) (q (q (w 0x1d5c30587089807 0x1c1e3838bf0980b 0x214a5f8c6a113fd 0x14ca383c7070942) (w 0x18b427a864109d2 0x15d432185769813 0x302e3a286408c87 0x48a606cbe30c81)) (q (w 0x25ca607c0c700ae 0x1c1c4284c118c66 0x2c561388b148e0f 0xec08780350141) (w 0x11ae0bc846b03ae 0x211a609c0a103ad 0x1c1c3ca82d50c4e 0x86a383c85317fa))))))) (q (q (q (q (q (q (w 0x29c429b4bfd8082 0x1184387856694e3 0x13e45aa87e28e1f 0x86a54cc8671532) (w 0x10f43004c1584c6 0x53e0a7816c982f 0x6060bc818102c1 0x1304276844b0e11)) (q (w 0x306e21e85509833 0x231a60ec05d14cd 0x176c33c4c1f8c32 0x308e31388c69843) (w 0x21b2612c4a11185 0x309e15f8c239846 0x1c2627a81950e11 0x222c60f8c2711c1))) (q (q (w 0x10f4246854a9117 0x3541c08458984f 0x30ae2ea86729853 0x30b62ec85110cf1) (w 0x27fa612cc25118d 0x1a40944c2f8522 0x30ce2ef857e9863 0x19e261ac39b078d)) (q (w 0x11d261bc5d90a46 0x48a61cc4730822 0x159a61dc1bb00c6 0xb9433b4c3d8b96) (w 0x12a43598644987f 0x11bc02184729883 0x311602084749887 0x2f1e3398bc70ced)))) (q (q (q (w 0xd82623c06b1099 0x176433c4c49865a 0x31360cc85369897 0x313e07880bd0161) (w 0x15f21c1c05f0705 0x74c2a84c518736 0x33c05f836a98a7 0x315e255864498ab)) (q (w 0x14da62cc4270bfd 0xea42374c5b89ea 0x317e108822a98bb 0x2b4a630c61f118d) (w 0x10f41e54c6380d2 0x319e31188c698cb 0x4aa634c20f0455 0x31b607c8c6b80a6))) (q (q (w 0x174a4c3c0f9130d 0x297c3f5425f84be 0x222c27984f511d2 0x1a44342873c98df) (w 0xdaa39ec88b0cfa 0xad40fa80f901de 0x8ac45382cf10da 0x213410780691496)) (q (w 0x19042c085891186 0x117c4c087450e7a 0xdc41b788d518de 0x11f431688dd1116) (w 0x8144e287ea86d7 0x2c8c47484f501c2 0x1cac536845f08ca 0x222c1b8836f1302))))) (q (q (q (q (w 0xdc62c1847d0c5a 0x19043458c6111c9 0xdac2c183710e8a 0x23821b5c62d08fa) (w 0x319c469836b183e 0x3154631812886d7 0x222c07e8b9d1372 0x230c1b588cb0916)) (q (w 0xdc619a82ae86d7 0xf2a1b5c36b118d 0x1a4623446580d2 0x231a39ec36b119e) (w 0x4ac09680f918aa 0xb3c453484d9116 0x233c39e884d03a6 0x309460f88e106d6))) (q (q (w 0x28d21b5cc231186 0xac094473d81fa 0xe443040238046 0x222e1e9852a909b) (w 0x4aa453c4eb08e5 0x14445c848cf80d2 0x4fe09f80b091a7 0x8aa46ac6a10e61)) (q (w 0xe1a46ec59500c2 0x23961e08bc307e6 0x1a7c1e7842b1799 0x2400987169723) (w 0x4e25e6c90d001e 0x33438b43418682 0x31c38b4c1f817a 0x9a42f24c238176)))) (q (q (q (w 0x276613c89d88bcb 0xf2c20980390755 0x114c1c34c258782 0x17542be4c478056) (w 0x6c40cf87708afb 0x29860d78a6098ab 0x2400780130f3d 0x245dd4c618f5e)) (q (w 0x11f429b4bbb92a2 0xbe45284c638d22 0x12840964a518c8e 0x12b2637c06918cf) (w 0x31c6091812700ca 0x1d5a639c619103d 0x28a63ac4c505ea 0x56405040a38662))) (q (q (w 0x189c40f4159814a 0x31e608589f498ef 0x201441b85a11035 0x3e407781da98f7) (w 0x31fe148883698fb 0x118a640c3311435 0x7440524c8389d6 0x27342314c858886)) (q (w 0x321e426812a939b 0xd92644c6451075 0x7bc1134c8b837a 0x323e0e98366991b) (w 0x324632384f30cc1 0x324e35085d514fd 0x2b5a624c1bd1891 0x30043618a63065e)))))) (q (q (q (q (q (w 0xa8c17c87ba95af 0x7740ef80b30196 0x20320efcc771012 0x31bc63e88050576) (w 0x31dc4048aef024e 0x186441d4c018942 0x1eec0e38c00992b 0x202417882f91022)) (q (w 0x207c37181df18ee 0x18f46444c979036 0x2032644c5810cfa 0x186463e883b057e) (w 0x31dc40484590702 0x15244134c998942 0xddc2d0868b0796 0x271c2ae88371076))) (q (q (w 0x12fc32b867d1912 0x1a463781291932 0x20ac4c2872703c2 0x77425081df0c46) (w 0xb4c64a41dd8dc6 0x206c64b81dd100a 0x77640f8c771012 0x74c0f0c3351479)) (q (w 0x19fc4138843106e 0xe9a2a4c67d0d16 0x48a415c5770826 0x20ea644c0f900a2) (w 0x202440f861905aa 0x7760ee879118ee 0x202264bc19918b5 0x316264ccc77059e)))) (q (q (q (w 0x7c41174c598bb2 0x31641d583c69937 0x206c35084a1193b 0x8bc107802d106e) (w 0x17407c845b045a 0x1e4463f8a0318fa 0xafc16a8805101a 0x210c63b880905a6)) (q (w 0x20ec64c88110c8e 0x77640f81dd0c32 0x31dc40482d318f5 0x77440f86191076) (w 0x210c5a087de83bb 0x31ee18d83350666 0x209c3ef88a90f75 0x20240e981bd038e))) (q (q (w 0x300440d4c7f98ee 0x202416a87910196 0x30ec3b94c0198ee 0x1b240d380f503be) (w 0x22a43af87570fbe 0x30043dd8a51098a 0x1ad4174882709e6 0x191c63f836706c2)) (q (w 0xafc406863f0c7a 0x201414882d50f22 0x2024167881105a6 0x239c64e41df98ee) (w 0x47408d881b0702 0x280c1b380f918fa 0x31ec0ef88430d42 0x203440887910522))))) (q (q (q (q (w 0x18f416782d5100a 0x20c42c082d3057e 0x207c22d8c771012 0xd9a08dc1dd0eca) (w 0x11f441381d30d6a 0xa442a48c7b0c82 0x201440688110f22 0xb4c15f82cf05aa)) (q (w 0x1d943a38c771012 0x325441b811b03ba 0x129c4f0411b903e 0x48c03484ac83bb) (w 0x176c59641df824e 0x18f620685528a93 0x76e06780bf03b5 0x18fe21e84990aa5))) (q (q (w 0x46c41f861f103d 0x16342ea84688237 0x18dc416883708d3 0x18b441d86331086) (w 0x174096411b8236 0x1eee07889b88ee7 0x17e4300840f0bcd 0x1f7e24a89b8881f)) (q (w 0x4a226fc31309bd 0x20140348b9d03b6 0xafc40680fd05a6 0x1e4408d88230916) (w 0x2024639883b05aa 0x46e40f881b18ee 0xea0edc36b0f39 0xfc4623403b8306)))) (q (q (q (w 0xdae34987308307 0x1eea1f8c0d1183d 0x1aac26f4693892a 0x1dee24c877a89bf) (w 0x2c7a3c8c5831645 0x129c1c1479d8b06 0x1eee34088a88707 0x3242402c3d91721)) (q (w 0xc44648098d02 0xf861f183e0901b 0x291a408c4871741 0x1a8456b481b8d06) (w 0x9061208242903f 0x1b1a121c68b17fd 0x18cc4e646c78d02 0x11ae2a1846a9047))) (q (q (w 0x1be037800300e1 0x1c629483d70a59 0x2942294c2d90e0d 0x18cc404452d8d02) (w 0x203602a880c9013 0x11aa413c68b17b9 0xac5df446b823a 0x162449c482d878e)) (q (w 0x15450948318b0e 0x2ac23a483790c6 0x20fe0098bac9077 0x210e2ef85110ce5) (w 0x218e31686371295 0x223621e84990a95 0x154a071c0e308c5 0x10f424c84d5039a))))))))) (q (q (q (q (q (q (q (q (w 0x83411548a98d6a 0x3c43a0493980a2 0x189c48a49cd81f6 0x1904274853c93c3) (w 0x2c00180de89d3 0x212e066884a948f 0x294624e81d30259 0x27664ec829112a1)) (q (w 0x13d44934ad786ce 0x13cc4014b1f89f2 0x209a58fcb1f0fe6 0x224a591c195098a) (w 0x19ea5c8c62d0c5e 0x18e449145e18bc2 0x29025d0cb911142 0x29060758501064a))) (q (q (w 0x2eb647e85a112bd 0x1ee2527c47d149d 0x1dba5eec771034e 0x2f765ee8195033a) (w 0x153a5ffc47d11dd 0x83c580463d8c7a 0x10402284709803 0xd401c8470983f)) (q (w 0x311e1cd8abe9877 0x31ce32684fb0cc1 0x13f607384fd08c5 0x31de21c842d0011) (w 0xf8e29d83e30a6d 0x29f2044c11b0111 0x46c03a4a7d8236 0x173e08d85ce80eb)))) (q (q (q (w 0x1afa000c11b0001 0x46c36f46bf8236 0x23ae08d88ea8dbf 0x1b72370c11b0dc1) (w 0x46c36c46dd8236 0x8c608d82308db3 0xdb24f9c11b13e5 0x12dc293411b8236)) (q (w 0x31ee20e860086db 0x31f63d9848b1245 0x31f424484a30f49 0x144106822c8913) (w 0x31fe4f3896498fb 0x1a2427c832112e6 0x167c2d188fa9923 0x25cc5528c90992b))) (q (q (w 0x3246190868909f2 0x122448184970f45 0xb2c64a87069933 0x2ec0638a12992b) (w 0x4a409581d9193b 0x248c50b80fd193f 0x32461678c909943 0x328e44b85831131)) (q (w 0x14aa652c2cb0e0d 0x18ec64c4ca7896e 0x32a607e82b49933 0x252c450873d0f65) (w 0x1cf43d14cab9246 0x186448188911212 0x18cc1668ca51956 0x324431a86290c62))))) (q (q (q (q (w 0x168c034822e9923 0x32ae30c88908b47 0xb3453a4cad8572 0x2c965928aa4995f) (w 0xe1c51883f30bf5 0x1aec1078207005a 0x8b41e583c90c2a 0x185c03485a30c8a)) (q (w 0x23b4658c6190956 0x197c1a7853b083a 0xd4413b8ca50a62 0x186427c87690e42) (w 0x1dac3778c95195e 0x1a240cf83211922 0x4bc25e4cb3995a 0x38407e816d00e2))) (q (q (w 0x8345e68c230252 0x32c411684270866 0x13143e588ed00d2 0x191430a8aa50d76) (w 0x32bc30c8cb308f6 0x32b464a8b25097e 0x14c40b4865f069e 0x1d944c286d709f2)) (q (w 0x1bbc652835104ee 0x67c1908c910ed6 0x20d4094416d8d12 0x244405f80690702) (w 0x11ec20583cb1712 0x3bc64f46bb80d2 0xf241e384291712 0x1a423d85310d76)))) (q (q (q (w 0x1c405684bc8853 0x3bc56084bf0252 0x10745c4883f0a72 0x14c41e483c707d6) (w 0x284c05f891080e3 0xeac07e81290052 0x8b4107842900e2 0x11ec47e8069045e)) (q (w 0x2554344865f069e 0x9dc45087b318fa 0xfd4128808680e3 0xf2c050802902b2) (w 0x3f424a8ca10252 0x26a41e4408788b6 0x25c04383ab015b 0x2b2043c7b30a62))) (q (q (w 0x4a2056c7b300d2 0x269c0708611180e 0xe54491846114da 0x81c04380ad0712) (w 0x8bc11681e7041e 0x23f43d98c7d00d2 0xd3c038853b083a 0x299436484f902d2)) (q (w 0x9dc3b487210ece 0xae44508ca506a2 0x1bbc16682cf02da 0x67c1908c910ed6) (w 0x32940b68bad0d12 0x9242fd4071859e 0x3c3e3408784a6 0x2b649780130012)))))) (q (q (q (q (q (w 0x2b320acc0010799 0x40c239416d8602 0x5940bb816686a3 0x10a62a4880682ef) (w 0x28bc11680610f3d 0x8411345498b2a 0x238c3834689845a 0x18a4315894c8d77)) (q (w 0x74c24885528d93 0x15e40f2820a8ddf 0x307c61d89c28417 0xe942bd480781f6) (w 0x287433d48e38422 0x33c25084589387 0x7c1e14aa58702 0x2c961c08459159b))) (q (q (w 0x2eb64a8829110bd 0xccc4ae8b1f1821 0x301e22d831b066a 0x301c61dc2bf1139) (w 0x11f43208745131e 0xe41d34c078c5a 0x24f6311893c9923 0xe4e37d86f50725)) (q (w 0x1ab443f82d31759 0x325605f890c975b 0x327e09580ab0259 0x2552650c2d310bd) (w 0x2eb65d68cad8e1a 0x32be07780f90e01 0x4b4658c0cf1219 0x1a7634e86749967)))) (q (q (q (w 0x254265ac0bf0e01 0x3c40934cb78d42 0xac45fe82b29973 0x32ee24c88f897fb) (w 0x2942650cca110fd 0x32fe02f8cbd819e 0x32ca660c0cf0259 0x2432659ccaf00ba)) (q (w 0x19fc3294cbb9976 0xe245454cc38c8e 0x2e0c47c4a8b856e 0x331606381229707) (w 0x21fa657ccaf0565 0x1ac3834cc78d5a 0x332e05f81269993 0x4a256ac04115a9))) (q (q (w 0x4aa666c0f1017e 0xd1c3fe4ccf81fa 0x16cc27584f50cf6 0x334629489548ffb) (w 0x32d2599c5b31665 0x3d44cd4cb5819e 0x335607a82ae99a7 0x2eb466bc2cf1171)) (q (w 0x91c2ad4bad998e 0xb3c43f4cd9848a 0x33762c1893c99b7 0x8aa5d6cbad1959) (w 0x3172656c05d03ea 0xb3c6634c5d9886 0xdc111821a99bf 0x31160228c4499c3))))) (q (q (q (q (w 0x11ca671c6470ca9 0x173a337c2b30cde 0x13cc2994ce58982 0x33a6065812699cf) (w 0x255435682d510fd 0x17343304ceb8e1a 0x33ac3d74ced89ee 0x143c242854c8f5f)) (q (w 0x3fc54e4ceb89aa 0x33be1bc890c953b 0x192e32582eb0ca9 0x19d45d983470a4d) (w 0x25741ee83d90b66 0x2a262628a889767 0x1ff627987fd12b9 0xc7e18f831d0dbd))) (q (q (w 0x1eba36fc33306cd 0x49c0288701192a 0x1582380c12b157a 0x1c021d7c3b7075e) (w 0x22746648cbb1966 0xb3c45c81d3057e 0x1c344aa86ad10fe 0x21fa1dbc92f0f5e)) (q (w 0x1c344aa86ad19ae 0x26f40d887848e03 0x1c344aa841d0882 0x16cc2d085fb076e) (w 0x1e1647c8bad0b62 0x22762fe86ab12b1 0x23e42d086ab0bf1 0x24be603895912a2)))) (q (q (q (w 0x23e448680cb18dd 0xd9c1b086ab0632 0x1ebc5d6823b046e 0xb4c42f82cf1172) (w 0x1c344aa86ad10fe 0x14b444e423b92a2 0x71c29d87d7083a 0x16cc4a8823b031a)) (q (w 0x13cc3d78bad0b62 0x1d1c4c282cf1172 0x21fc320874d0e42 0x1a1423e862d0d5a) (w 0x1c344aa83b712ba 0xb3c42f88b9125e 0x16cc356887f05a6 0x25543428bad0b62))) (q (q (w 0x8ee1db895d0e1a 0x16c645c870d19a1 0x19043a687210f09 0x11f431686210d7a) (w 0x19f43fe870d12aa 0x8ec32f845b1766 0x16c445c83b70a62 0x1c344aa88b919b6)) (q (w 0x1af602e8cc48b63 0x14c45d98cb70b61 0x8ec32f83b708b6 0x1c344aa8cc71876) (w 0x97413085688477 0x16c6067812884bb 0x23e43c2c4951861 0x25543568ca08faf))))))) (q (q (q (q (q (q (w 0x32c465747fd8e1a 0x33bc47c489d8f5e 0x227419a83330a56 0xedc29883dd07b2) (w 0x247c61d87af0fae 0x2554356887f0476 0xede38087fd0e1a 0x1ebc1db80fd1875)) (q (w 0x1ab443f823b123e 0xf0a11dc70d12aa 0x32d43d743b7883a 0xf7624a88ce87b3) (w 0x24f2356c1c719d1 0x1c344aa890d0b12 0x337c4aa47018476 0x6f408947d78e1a))) (q (q (w 0xf640028c6f0252 0x188c517822f0406 0x2eb411b84a100d2 0x255466e89471666) (w 0x189c11d85810e1a 0x1c0442f87d71172 0x2e0c47c87af121a 0x16044868cdd128e)) (q (w 0x16cc38689550476 0xf4136821a846f 0x6e44e283470316 0x1a7c33c423b8a2a) (w 0x16e432a426d868e 0x16ce33f8bca87b3 0x2c82380ca5f0fe9 0x1c3611b82b503ca)))) (q (q (q (w 0x163c3d7c43d0781 0x223c52f87ee8faf 0x217e18a8b4a8ffb 0x2d2a43fc4311775) (w 0x225244ec0c90616 0x297c3ff47018e02 0x18843da48b9913e 0x71c44e48f98f2e)) (q (w 0xcc40f2823c913b 0x8dc15982b50656 0x15f62c7857c921b 0x247e2d48cc312ad) (w 0x22fa497c64f16cd 0x199249ec6870cfe 0x2872327c64f05be 0xadc11b83351026))) (q (q (w 0x62c20c867a928f 0x25562538c1a92a3 0x2c24acc3470ced 0x794158413d827a) (w 0x1c0638087a692bb 0x8dc0e98ac506c9 0xcbe11b832e937b 0x28da11ec2370479)) (q (w 0x8dc1964a37846e 0x29ee11b8a7a865b 0xc1253fc23714fd 0x8dc5314305846e) (w 0xc0611b830094c7 0x2b6253cc23714f1 0x8dc3724ac5846e 0x2b6611b8ade8dcb))))) (q (q (q (q (w 0x2842098c2370261 0x8dc50e4a11846e 0x9fe11b827e943b 0x2cb256fc2371655) (w 0x8dc59f4b2b846e 0x2c8611b8b20965b 0x239a534c23714d1 0x8dc00448e7846e)) (q (w 0x3e11b800e8013 0x213a009c2370025 0x8dc334484f846e 0x9d611b82748cd3) (w 0x207a57cc23715f1 0x8dc5d2481f846e 0x212611b88489667 0x29ca1a9c23706a5))) (q (q (w 0x8dc5c94a73846e 0x2d9e11b8ba2967f 0x31225c1c23718ed 0x8dc41f4b93846e) (w 0x2e8e11b8c92907f 0x270a0b6c23702d9 0x8dc10549c3846e 0x8de11b84288417)) (q (w 0x24da214c6b50261 0x2440a47018e02 0x2eb608282ae974b 0x1f0c3dc8a5f0fb9) (w 0x301e0e387dc9767 0x1cda17ec6d905f9 0x3c3ac46d98026 0xf023acc0090026)))) (q (q (q (w 0xa4436f4c1b8b2a 0x1a8c35089308dbf 0x1f9461788809877 0xda4184832e985f) (w 0xcbc1b24c4986ce 0x312413c828514c6 0x1a42d08c649893 0x4c0078ba498df)) (q (w 0xda4142832e98ef 0xcbc56b4c9386ca 0x1a5c64983110606 0xd9419589d88d2f) (w 0x27645a44ad786d2 0x2d2656b83031656 0x1b66004800f0db1 0x325625380691191))) (q (q (w 0x1782637c4a718dd 0x18c09643498692 0x32862d08c168bc3 0x32be14985a10459) (w 0x27f242fc62510bd 0x27f61a28a1d060a 0x32c603484a70251 0x1f12502c0f91409)) (q (w 0x8f2659c1d30392 0x19ca19ec343067a 0xeac2088cb58826 0x304069879e8823) (w 0x16842ff4cb78f1a 0x16842244cbb887a 0x8f2224c3c70786 0x83c1584cc58656)))))) (q (q (q (q (q (w 0x16846128cba998f 0x3cc0914cd18522 0xa141964cd780a2 0x3312645cc8b06d2) (w 0x129c6364cc58662 0x3fc08287c699b7 0x337e02e871499bb 0x8f2674c6b514e5)) (q (w 0x22fa540c33d1502 0x1eaa354c6b50d52 0x33be102820f0f3a 0x33c63448203044d) (w 0xc02679c4270bcd 0x2b5c5628cf584f2 0x49a67cc1c719ef 0x202a0dfc0f5037e))) (q (q (w 0x3fc5094b27964e 0x20ac2bd4cfb820a 0x2b442bb482b8b26 0x129625289c695a3) (w 0xac4112824b1439 0x33fe0ca8baa99fb 0x98417ec24705f9 0x28e0518a629a03)) (q (w 0x2ac00180f901b9 0xac418d8b4081bb 0x233e25588ce9a07 0x32ba682c3ab0789) (w 0x3cc5094caf80ce 0xd0411e4d0781da 0x34260608a9a8683 0x1ef2685c4430aa5)))) (q (q (q (w 0x165462f4d0d8a26 0x343e1e9852e98bf 0x167c688c6af0c89 0x345602887409a27) (w 0x345e0648305054d 0xf3c20583870795 0x15462f4d19977e 0x1a9e35384a498bf)) (q (w 0x4a68dc0ed1029 0x8b268ec4cb09ae 0x2ebc596486f90de 0x344e2548d12975f) (w 0x2e1267bc1cd19ed 0x176c53f4d1f80ce 0x1d0a690c301061e 0x102c1d54d2381da))) (q (q (w 0x1c3a692c3c70796 0x13fe31984ff0716 0xaca387c5df074d 0x6c42114d27867a) (w 0x180e30187568847 0x872694cacf06e9 0x34ae117822b04c6 0x156a5a6c2e91699)) (q (w 0x31641d542a18542 0x325451b8c6e9a5b 0xd0c15b4d2f887a 0x154e21b8552856f) (w 0x1c52698c4330c01 0x29ea699c0ef01f2 0xc046494cf599ea 0x71c18083689927))))) (q (q (q (q (w 0x31ee2da8c7a9a6b 0xd9a649c1c71925 0x9e6649833904f2 0x324e0f181e5044d) (w 0x83c42083b50459 0x9e60e382789a6f 0x5661c7838b02b1 0x34e6502835918f9)) (q (w 0xd8a0a7c151029d 0x54614885c5198a 0x1c1a69dc067045d 0x1b045fe42d185a2) (w 0x175c2bc4d3d8562 0x35062e2832e9a7f 0x17fa24dc49b1129 0x14c0914d438bae))) (q (q (w 0xdac6a085f89a8b 0x28ea6a0cb330baa 0x14c5094d4780d2 0x215c2c489289a93) (w 0x352e169870690af 0x353651389d90459 0x289e40e8069144d 0x211a6a7c5890f51)) (q (w 0x34f26a8c8790b12 0x1dc03a4d53866a 0x9a4399407582aa 0x9a6568857a80ef) (w 0x1c52399c58f1a81 0x2b460098009001e 0x34fa678c20719e1 0x109c6a14d3f872e)))) (q (q (q (w 0x2e562c68b949a83 0x1f3a6a1c05f1a91 0x99c14b4d498342 0x4aa133c0a7013e) (w 0x85415b429781ea 0xade2568126842b 0x308a670c26319c1 0x12346234c238196)) (q (w 0x355628b8478988f 0x34fa6abc48b17f5 0xfa408d4d3f8b1e 0xfa634a88d28237) (w 0x201a469c63318e5 0x122c6664807892a 0x16ce31485b298e7 0x325a666c1b919d5))) (q (q (w 0x112c27e4c9788fe 0x33ae3188cec89fb 0x33a21a0c3050681 0x1a840f04ce9839a) (w 0x33b62538d2e83c3 0xe4a520c6331481 0x1a8c4de439386de 0x322e0de8c8a937b)) (q (w 0x562697c5951a6d 0x1aac0a8415986de 0xdbe3168a4e82a3 0x23aa527c6a11a41) (w 0x2e4460648eb8322 0x293e1898a4e9723 0x17fa62bc59d18ad 0x34322eec4270bba)))))))) (q (q (q (q (q (q (q (w 0x10c5904d0d8a12 0x32544738a3f0756 0xfa434a8069087a 0x1a5602983c887d3) (w 0x28fe19e8b0d1501 0xf0a586c13b0311 0xfa20c1c12d0306 0x6bc3c643e98b42)) (q (w 0x4c5d24d218352 0x2e962888507109e 0x1fda1aec35d10a1 0x216a3f1c7e30b12) (w 0x20c641888590b06 0x25323cacd4f0f29 0x21ea428c8670b0e 0x24aa42cc8790b06))) (q (q (w 0xe242bd485b93a6 0x1e5a4e9c98114da 0x159422f4a6d85b6 0x1ea42c187aa9a6f) (w 0x35662c188f49a9f 0x236c49f4d5b91e6 0x83c50e82b091b7 0x29b61678a6c927f)) (q (w 0x346a523c1c9148d 0xa422c4d1b81e6 0x357e0f282b49abb 0x4ec0bf8b83013d) (w 0x24e049818a82ff 0x89c34482530405 0x3586132823c9707 0x18026b1c2cd1179)))) (q (q (q (w 0x22b20a8c29102a2 0x2a2c2bc4d65859e 0x25e4330831b0b96 0x260427989d30c16) (w 0xdd44204661931e 0xcf40f88c689083 0x25e608280ff1082 0x5fa4e9c24f0479)) (q (w 0x12d20bfc0790372 0x6e627d844b0c9a 0x12d64f482d513dd 0x15fa326c61f0f45) (w 0x118441183890b96 0xad2545c981131e 0x12d43264d6781c2 0x35a630a87b2896b))) (q (q (w 0x58a6b5c0c31029 0x30c50941638186 0x343e1e78d0e9adb 0x358a6b7c48111f9) (w 0x83c3304d6385aa 0xb544af4d718c66 0x35d644688709ae7 0x24ca6bbc1990fc9)) (q (w 0xf4c2934d7985aa 0xaf44484527879e 0x133426c8c769af7 0x35f6225846289b3) (w 0x28d26bfc2bf0f31 0x33c3e34d8181de 0x23c04f4d83817e 0x361615f8894813f))))) (q (q (q (q (w 0x17426c3c2b91141 0x331415945d18dc2 0x362615f88908dc3 0xd8c30085c51989) (w 0x363615f889e9b17 0x1ec26c7c0bf0e85 0xaf44504d9185aa 0x89c2d0881c9b27)) (q (w 0x36560f281e30522 0x1eca6cbc0691495 0xa7435d4d99857a 0x36766c987b29b37) (w 0x24026cacd951071 0xb243db4d9f8942 0x219e16388669b43 0x368e11982350699))) (q (q (w 0x8de188832f046d 0x1e6a6d2c2bb0e0d 0x271a652c2d1194a 0x352c443449f893e) (w 0x354e11b8d529b4f 0x1e9a6d4c5071855 0xcec61b4dab85aa 0x36b61648894986f)) (q (w 0x21aa6d7c2c51129 0x36a6d8c2d505b6 0x10c42a54db38156 0x74c4244db58932) (w 0xafc31088729b6f 0xa4411b8b7c9b73 0x36f6149822c9b77 0x23b201fc03f0315)))) (q (q (q (w 0xb1c429418b8c3e 0x22426e0c61f1b7f 0x243c3998dc11aa6 0x208433e8685122a) (w 0x1cce30f89050316 0x1ccc6a9c6151221 0x1a446a947338c3e 0x24143998d53915a)) (q (w 0x362443947338c3e 0x245448786211b76 0x208433e89110d0a 0x185430f8733120a) (w 0x1cce30f89051aa6 0xfa43d14d539992 0x116c15f889105aa 0x62c399861f1042))) (q (q (w 0xb1444843e99aa6 0x243c1f489ee9b77 0x74c67643e98c3e 0x370616a87a299db) (w 0xc346c58db91121 0x10f44108dc110e6 0x243c67682910b42 0xfa448a8687115a)) (q (w 0x19f40c587331aa6 0x1a9c48843e98c3e 0x1ccc0c5861f07d2 0x11f4478418b9aa6) (w 0x1a56250869487d3 0x3502353c19f18b5 0x73c1b347338b1e 0x25ee07a897a98b7)))))) (q (q (q (q (q (w 0x108e63184230a65 0x1c52023c217008d 0x6544014c6380ae 0x33c40a4d418fba) (w 0x199e19386669aa7 0x26726c5c0cf1b1d 0x2fc3a04d8f81ea 0x116440c81289b73)) (q (w 0x1a42cd83ca9b87 0x30c26e2c37f0942 0x33c3a04c318942 0x22d42c188b29b8f) (w 0x112c69b88d29167 0x353419582b091a7 0xf2c01c83c09a6f 0x27b64f687b69b93))) (q (q (w 0x4ac68ac0bf1a29 0x10cc0044dcb957a 0xe3c2304dcd884e 0x113407140e981d2) (w 0xe3e10b8bac81c7 0x1a9635286ab1179 0x1dba5d6c6191105 0x4b26e7c1a90362)) (q (w 0x1cfc1124dd193ae 0x1e40fa8d1704f6 0x71603181c5000e 0x217213dc0fd0fbd) (w 0xb6c16e88b71802 0x235619a88d490bb 0x280c51a8529116d 0x217642e87ad01fa)))) (q (q (q (w 0x2512600c30106c5 0x226c48e895b10ba 0x374e30c890a90bb 0x217642e8dd592a6) (w 0x158c569866f138d 0x16c2337c8f701fa 0x355c4854dd780be 0x189c16a887c9bb3)) (q (w 0x11ba6eacdd51216 0x37543d64ddb890a 0x377650188b69bab 0x242c31382cf10f9) (w 0x254a6eec0fd1bba 0x23da337cddd0cde 0x21746ea866f092a 0x19be48e889b12b6))) (q (q (w 0x263c5bf84eb1bb1 0x255c33f86290eaa 0x21f417888b690bb 0x1f5424586270d5a) (w 0x247c5b684c51216 0x255c33f80fd10ba 0x2ec426870490bb 0x32cc0938abd0256)) (q (w 0x16a45ef82f90faa 0x1c1624880fd0b5e 0x24b407e8a351991 0x1e7449d491f90ba) (w 0x198c3b3872f0c4a 0xacc15a831b040a 0x16bc5b6870510fa 0x255c33f80fd0b56))))) (q (q (q (q (w 0x251442e892d0c52 0x229c5bf4705923e 0x12443828755131e 0x255c33f885d125a) (w 0xaca382c62901fa 0x125423a479d81fa 0x16ac2b6838911ee 0xad22b6c0fd0b5a)) (q (w 0x15b607e856d040a 0x251407e87df11ed 0x198c3b3872f0ada 0x16ac2d7879d0636) (w 0x36dc4a7456d8c52 0x1a1c34288b7125a 0x226c382856d1066 0x19bc6ea8dd312a6))) (q (q (w 0x2dc35f456d923a 0xc404d86fb022e 0x1814071853b080a 0x2994390809b82e2) (w 0x1da43bf86d30dae 0x3064372876b0ece 0x191c4c587cb0cca 0x6643dd86330d02)) (q (w 0x1fc458f891501ce 0xc6c19a83310656 0x231c48582b316a6 0x1dfa2d6c9031042) (w 0x1c844c58c190136 0x1b9436986d714ca 0x1dac3b387690332 0x1b1c33287f10f96)))) (q (q (q (w 0xc6c19883330656 0x13cc41088c71216 0x26e32386810c66 0x13142d7c2f90ead) (w 0xa44600466f8346 0x1f2c1688687840e 0x191c04d82b10cde 0x240c41084f30d02)) (q (w 0x185c48385ad01c2 0x18ec4d4861b10e6 0x26e3588be508f6 0x149c0eb83871a3d) (w 0x1a1c0f08179155a 0x176c02083ab17fa 0x2ddc34e8b010bb2 0x26c48a8469066a))) (q (q (w 0x21cc30b89070b5a 0x124c25589a9120a 0x2cd4489861b08f6 0x22b430a86b117ca) (w 0x26e2ce863b1042 0xf3c21985e7010d 0x1ad436f43878466 0x1c5c25e80128a4f)) (q (w 0xe1c68c817d02ea 0x233c0348a3503e2 0x23b425585a30c2e 0x167c14384e318fa) (w 0x349c0a5865f0c2a 0x1fc4487882101ea 0x15cc177890500e2 0x1f2c4ce88ad1336))))))) (q (q (q (q (q (q (w 0x4a44fa83f110e6 0x5d607a82970366 0x3d40ba89c91229 0x5d403488ec82eb) (w 0x5f62cf886482eb 0x175c2368acf074d 0xa5e2bb857b056a 0x15dc2ba80450431)) (q (w 0x2b7c17f8af8870f 0x2bd2236c6c315b2 0xb546bf44e384d6 0x168e16488688ae7) (w 0x175e2b985ad8f2e 0x22b234ecc430751 0x187c48746c38c3e 0x187c6e088728dbf))) (q (q (w 0x1c163448cc88dcb 0x20ce16d82c91111 0x21760d581970ee1 0xc462e283110cb9) (w 0x243a44dc50716ed 0x187c41086e51b6e 0x11ba372c62113d2 0x286c59548a7872a)) (q (w 0x1234453435586aa 0x2cfc3eb48a78a16 0x245dd875906e6 0x1d66246800f0026) (w 0x215449185891231 0x62c3408964916f 0x247e2678a82919f 0xe862ef83a10ae9)))) (q (q (q (w 0x177e085810306e5 0xa36220828d014d 0x21c2496c4831221 0x1dd249dc77900ca) (w 0x19402f877101da 0x1df40768c62928b 0x49c60189450fde 0x69c1214945825a)) (q (w 0x255e08180b0929f 0x1c24cdc37508dd 0x11a44874a1b85de 0x2bca56fc9151507) (w 0x5d45504af38952 0x22b417880710fe2 0x186c439813317ca 0x241456f86151226))) (q (q (w 0x4ce4d2890f15e6 0x22b4550c2f100e1 0x1c5c57788ec95bf 0x269407c87cb01de) (w 0x26b634c89ac95e7 0x7244828071122a 0x185448982f115e6 0x186c43987cb134a)) (q (w 0x26b24d2c0f50fe2 0x26b608a863b1352 0x1c44828d131991 0x269417789ad122a) (w 0x3d43f8861b10e6 0x269404d88ec934b 0x13cc52f8914934b 0x2b524d6c4f50fe2))))) (q (q (q (q (w 0x9ac10d8987148e 0x12a468982b3056a 0x6cc636821a930f 0x1b1c3f887cb02ea) (w 0x245418d826b00e2 0xbc434c82b3056a 0x26a4574809b0c8a 0x18ec31b89ad11da)) (q (w 0x2a8c4848873022a 0x4cc4d28987120a 0x4cc569409b8c36 0x45404d8c991206) (w 0x245456f87f085e3 0x167c0be817517ca 0x241404d8c9905e2 0x4544d28aa3130e))) (q (q (w 0x26e099861b10e6 0x243a099c1f10449 0x164c634409b8136 0x5f60e1852682eb) (w 0x8ac49c805d1081 0x2412112cd81041e 0x167c51142f18c3e 0xe6c0f2857a8a4f)) (q (w 0x145c63b4699904a 0xa4464948418a3a 0x269630c8716930f 0x26b616786271015) (w 0x3400380110e29 0x444d68716948f 0x14a24d6c00d000e 0x26b43914a27944e)))) (q (q (q (w 0x26b600680070022 0x289c41785950a51 0x1c0088723148e 0x26b459c482f801a) (w 0x355c5f58474935b 0x27ca513c48b01fa 0xafc5094407880e 0x2b6e2688ada948f)) (q (w 0x20e456fc6b118ad 0x2ba63c989ad103a 0x284c4d68d951a95 0x34008800715d2) (w 0x2b8e571880a95d3 0x2b8a579c6211015 0xcc2b34ae995d2 0x1acc25240338ad2))) (q (q (w 0x159e26a8458894b 0x1414359c4c90a9d 0x26b40648bb495eb 0xf7a5b6c1e30f26) (w 0x2b25dac4d10992 0x266c4ca849109f2 0xf541ba83db08f2 0xca4cac45b07a2)) (q (w 0x83c2d340338dea 0x159a2bac57f0aea 0x142c6214567893a 0x266e2828c428b4f) (w 0xc5a4ddc1d31375 0xc5e17082330672 0x2f7e50180411601 0x240a4fac0f913e9)))))) (q (q (q (q (q (w 0xb3c5f2c8750c4e 0x13e027809e97d7 0x352c600cc311201 0x2974305870901c2) (w 0x116c3458803163e 0x131423e863b0582 0x6f416788c098af 0x16243204c5798ae)) (q (w 0x31a6557896698c7 0x8cc1248253081d 0x31f60168d5c881f 0x49a649c51908e5) (w 0x2d9264cc12b1a2a 0x121c4804b658a32 0x136c26780089967 0x134426480089a27))) (q (q (w 0xb1c4524d1598fa 0x347e3138da69a33 0x11d26aec91518d2 0x2c43a04da7872a) (w 0x11d4239839d0976 0xb41bd8da7107e 0x3684452483f9202 0x211441f85df139a)) (q (w 0x31a422b8cb3005a 0x28c4043483f922a 0x13442a940878466 0x28c634584e88aa7) (w 0xafc659c627110d 0x34540e98c989b43 0x34566e581269933 0x31f422c8b9d1b71)))) (q (q (q (w 0x6f429584b71202 0xb3c4608c991a2a 0x355c07e88871872 0x3684452848b0c4e) (w 0x326616a8cb28a57 0x357441f852b0f6e 0x57a295cc69122a 0x52241fc0ab015e)) (q (w 0x326448a4cb38972 0x29346004c9998d2 0xb1444389ed03ea 0x31a448a8529059e) (w 0x1c924f6cc990f6e 0x14dc059860d17f2 0xbe42628c5714ba 0x1ab468a87dd031a))) (q (q (w 0x11f430f89690d16 0x315c603460d89ea 0x183452680290ee6 0x187c4b481e71b3e) (w 0x18363138887126e 0x88409180291b71 0x281c0de80f519aa 0x2294306880316ae)) (q (w 0x8863138887057e 0x3452014c0290ee5 0x74c0148da1149a 0x31a448a8221093a) (w 0x27b4460852b124e 0x245468f8c990f6e 0x1414239422198d2 0x183614882268a57))))) (q (q (q (q (w 0x371a3b9c39b0fad 0x2fcc034878518e6 0x2d924f6cb9d01fa 0x1a541f581d9084e) (w 0x1e141ce8c1f0196 0x16844e6874107ba 0x34aa34ac06918e6 0x1a540018381186a)) (q (w 0x8ac11782910526 0x219c4f685a100d2 0x240449389ed114a 0x259c241847d0f6e) (w 0x14c448a8221155e 0x32c2b3469588f6 0x219e34f8b7a8acf 0x21c24e6c5c71a61))) (q (q (w 0x166430049ed86f6 0x3ec06d45bf8b7e 0x116441d8475102a 0xdec24384d1164a) (w 0x293602988149077 0x13961e783d709c9 0x2d5e34084f31751 0x2cfe59f83950011)) (q (w 0x12dc20683ed18ed 0x2ea6119820296cb 0x25a063c0c70249 0x10f44384bf384e6) (w 0xd36170834c97f3 0x2052600c1d11a15 0x2202603c0fb01e2 0xe044384c1f884e)))) (q (q (q (w 0x9c6138823c986b 0xa0a62bc42f18ed 0x10dc63b4c698876 0x12944384c998856) (w 0x9541384cd59992 0x9c617086010bfe 0xa441b3836917f2 0x2fe64408cc91016)) (q (w 0x194c17485b7029d 0x1d9436b89850caa 0x16d42e585b30ed6 0x22041488ca11976) (w 0x1f9428080e710e2 0x7340e187970f82 0x191c6648bf903a6 0x220c4f588850cfe))) (q (q (w 0xa14101414f99aa 0xf1c116822b06fe 0x327c40a80430082 0x1a450f8cbf0256) (w 0x11ec240879710e2 0x53a2dbc531069e 0x424582414f965e 0x17dc14085e6965f)) (q (w 0x29be1478a6e8bef 0x2d6a1d2c3a51735 0x2d1c69a4b9b8a42 0x124c4e34b47838e) (w 0x3356559888297f3 0x21c22fbc5f70c01 0x342e441888117ce 0x11ca575c6b115d5)))))))))) (q (q (q (q (q (q (w 0x13ac27c87e50212 0x2b6414083009a2b 0x342a53dca7b036e 0x10cc5fb49a19342) (w 0x2c7658e897297ef 0x168a685c47d10ed 0x16b268fc81506a2 0x306c5e180690bbe)) (q (w 0x26e41cd880b156a 0x40c34483da8b5b 0xb241488869041e 0x301a55ac80b1b62) (w 0x203455a4bc3954a 0x2d9463b8bc30f2e 0x26e42d68433081a 0x220442c8d510ab2))) (q (q (w 0x10362c0862310e2 0x10342d6c48710e1 0x1a7634e8bd8881b 0x2fca406c10908f1) (w 0x10f44404ab58832 0x21ca60dc87117e7 0x6c44354d2b893a 0x3576245846e9a63)) (q (w 0x21ca6cfcc1f10e1 0x2fea26ccd9f09b2 0x1a44734d9f892a 0x368644088591aa2) (w 0x369e2128c4718ed 0x132463b842510e1 0x36e64398db787da 0x35c65a28d71110d)))) (q (q (q (w 0x6f454984f50fc9 0xe24618812d01c2 0x69c1eb844908aa 0x21dc26787c10ef2) (w 0x1e5c2288069135e 0x21a446682c910d6 0x69c29e871b1ae2 0x12fc26787c10ef2)) (q (w 0x160443b847d0d16 0x21c41f688810882 0x36e426c8885083a 0x1126439840d10ea) (w 0x21cc22486231aa1 0x115631188588893 0x31da224c8730892 0x21c42248a93983e))) (q (q (w 0x1a84435444987da 0x13a4443819f1856 0x21a43f2862f0d8a 0x1b163458bfb01ee) (w 0x11ca5fdc6a11855 0x68c3cb848b0d8a 0x1b1625f84cf0f82 0x35743bc81ad0f2d)) (q (w 0x1b1463b840b0836 0x1c8429984f90fca 0x18a432084e90e9a 0xfb45b284bf083a) (w 0x21dc34588810892 0x21cc26c88851836 0x1e5c5fd8db08837 0x21cc5b2840b1aba))))) (q (q (q (q (w 0x1b16440841b110e 0x29b4466806311cd 0x11145fd886b0a52 0x156420d88870d8a) (w 0x22041f68b6510e6 0x6a4435441b9836 0x111626787c117f6 0x10bc5ad8d310ef1)) (q (w 0x13cc443844518ee 0x1f943a687210a66 0x3024439864109d2 0x107420d88750c5a) (w 0x11241f68b65097e 0x306c43b868b1102 0x21ca20dc4d9110a 0x11f443a88710ab2))) (q (q (w 0x2d9460d88770836 0x10be1f68a928837 0x365c222c9ab108d 0x202c3348233043a) (w 0x13e450546c58c76 0xb1443586c5110e 0x21a434580f70fca 0x10741bc839d1aae)) (q (w 0x69c20d8b65097e 0x221444084410ef2 0x136421784cf0f82 0x21d4438887308de) (w 0x2d94241847d0f2e 0x36dc43b442f88f6 0x10be439842f0d8b 0x28c2473c49508e5)))) (q (q (q (w 0x10f43bc8877033a 0x1f94440841d0882 0x10bc5b288e701ee 0x112420d887b0c56) (w 0x239e26c8885097e 0x1de443b81ad1461 0x1e5c4408441087a 0x221425f841d11ce)) (q (w 0x21ec315844909b2 0x239e438842f0836 0x1de43e0891f18ad 0x30240d881a90fca) (w 0xfb425f841d09d2 0x10bc20d887b0c56 0x1124473887510e6 0x1364442868d1102))) (q (q (w 0x282e2648c98923f 0x1a8433c85ef06cd 0x6343f2886b0676 0x1a2c2748c09123e) (w 0x10744408a0b10ee 0x13644428b65097e 0x10bc20d887b0c56 0x1124473887510e6)) (q (w 0x1c8467386c48bdf 0x221c33f86410e9a 0x239c43a88730bde 0x106c43d862b085e) (w 0x107426c88850892 0x221220dccd5097e 0x1684232442f93d6 0x146428f8c768893)))))) (q (q (q (q (w 0x13e40cc853a88cb 0x17be59f847089b3 0x222a362c0bf1029 0x14a4441488b879e) (w 0x176428e86f291cf 0x11e408e846e8de7 0x194c68085b2923f 0x1d1416f8985131e)) (q (w 0x190458187490e8e 0x21a2505c6290c8e 0x25cc18d82c9198e 0x28c6314871b131e) (w 0x21dc50f8d2b15a9 0xa444404a1f869e 0x2b52549c80b1a6a 0x275c0914b65935e))) (q (q (w 0x1443e081c71813 0x1a844404c1b8082 0x26044c78a41110e 0x19f427a85370e36) (w 0x19042758be29483 0x290443a840d100e 0x29064d0867d0c5e 0x2f8e23e8c4510e9)) (q (w 0x27ac44284c51482 0x4a406f803d1342 0x6340de87e5135e 0x8344348a1f16ca) (w 0x2c001804100a2 0x29064388c1b0296 0x37c275840d1819 0x13144388785100e)))) (w 0xc00589eb110a 0x21a43178041007a 0x6540a589a1041a 0x3d943e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008532686258180),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,7674638256168252850309),(17,972885831676248197),(20,7969754638899999875205),(25,8053003013385211921342655961415758),(29,122607224676495),(30,2397592836740362998110727227258622546851127325),(31,67102725648525156399890567),(35,69822771817639228533178503),(39,62871558931741709610090631),(53,1843241),(55,900812294652559497),(56,4685909879624235917343),(58,3166850113202627106908418604445470220431294481),(59,1044962119425335471),(67,628946386297930153534623686821),(68,389300641935207681905832873525591345864708),(73,67103020796430335752716433),(77,136903426236569),(79,62870046294216368882516103),(81,7121294493398921978018),(86,1008926177124515936),(99,65287897924442826694787205),(108,76170185763930494244798588),(110,7822243731756700311687),(113,103367511432038939214684179),(116,103366958029716727928135687),(131,9150553421901131186296),(141,418872699906048006),(152,77380144655275140729553056),(153,6494033129601170997381),(156,855787295844065437),(158,628931575443754630663082508435),(159,986374640124461203),(167,70125999441775354083729460),(168,42540427911504256113344858334688518306),(172,262474421489161483201370275844),(177,66498779238544706425299091),(182,77379554359460933263442077),(186,9187518980837935972488),(187,67405731857672160349945996),(190,8892344059559316627615),(191,557121078272726585324201902213),(192,67405731727066671241920652),(193,4624936624419614004798504805015688),(194,77075773229426949473091726),(197,16979599447),(220,15495837029652341907482),(223,8302007711304795758740),(226,6678482549341814923397),(237,548888),(238,77380144799410671112683673),(239,5030592243528567645568295047970964),(240,9408924951217222000800),(254,1026919682631073957),(255,1026915284316102788),(256,1026919682362613892),(257,1026919682631049348),(261,71939646596761015184359593),(266,1040432130981879958),(268,819750800968704134),(269,1035923583082487942),(270,1035927981531652230),(272,17047003262),(274,70126220757662197494333593),(280,1769972931565568044),(283,9408979020801700765858),(285,631418941572030865646854316182),(286,102266259734690),(288,940942028977764200924332826669),(289,2535600813381616266737337235669021),(302,108203214755541699262930991),(303,1648386740299874343),(307,4868293345967529398097962876371080),(308,9372026980913873535142),(310,77077913403056559163367583),(312,633898146454972586095898132642),(314,9445602259984048185489),(316,77380661164101506740494489),(317,1040449724912951449),(319,77380144655277889642840224),(321,72845455265533977341075596),(324,100615381393543),(326,72845197002109745213046920),(331,72846340961482433365467302),(336,107598382910851810972835861),(347,5030592243528567785179883496456340),(352,139654620700759),(360,11274723353),(376,16980377696),(382,269902967459890680502558244892),(384,869298643609600157),(386,851279847053607069),(392,9445872508950931841197),(395,9408974489714014150812),(399,14905541226988472623148),(406,869299742987010207),(407,1148524020670759074),(414,860288145685758111),(416,77075699505508196780597405),(420,1148544913472086175),(421,1144019871287582878),(422,9371806280889344049310),(424,999917878961954963),(425,9408978994412750389408),(426,626455997522892336470261244054),(430,1026930677478531177),(437,1148557009375518910),(438,8265145769249180598430),(439,316949223900460361085037985814),(440,1148524020133838998),(441,887298196832829572),(442,896305396087570564),(444,999917329072070806),(449,8892362091551219982469),(451,8781695141205104771240),(455,1040435979809448071),(456,1468220762757849094),(457,32040297760945562395926534),(464,1148545463832207567),(466,1040450275608289415),(467,963883583378350214),(468,1035941177416278150),(469,1035945575865442438),(471,8707894637619850805385),(475,7969898772232433369169),(486,15053020595190753755202),(488,923326993851793540),(490,932334193106534532),(492,114852675792889671651393581),(493,986377388634980484),(494,7933005268139679883414),(495,119860593524899),(496,316950433490394291414177030221),(497,106390194929471083827011616),(500,1008916275814670423),(501,8560262140434176327816),(503,9445818464106941358256),(504,99516071190662),(515,2150170653798176453410861072367660),(518,7933059317379904643124),(519,77380624486820780614983845),(520,9445881510102470025350),(523,1035950524204638342),(525,121510062096436),(529,3925388515712633758514657782762701783212589121),(532,72846082535909922618753184),(535,12080611380),(546,1116992775226982452),(548,72845750562080486868721817),(551,1801489334743490578),(554,8486461639591191191604),(560,12617996333166656798742),(562,8228216242956611608628),(563,112163407962244),(564,140204444623079),(565,37056632180424777868648959363538632844),(566,633898146196650609570183643295),(571,8191327264457543114887),(580,977398225181523992),(589,1121515616441466934),(591,1153058408100339881),(594,1121520015763841193),(602,2072728),(620,871548477969045273932535685145),(623,1139543210634780829),(625,1153027619224346784),(626,1135030266232430748),(628,2596448046424069914590413289291808),(638,103367511418528140332621849),(639,2576138397908276708162469263695894),(659,9187564022331767816328),(660,11275280449),(661,1013430327178879126),(662,14020097521897922011165),(676,571989053166296435671879008280),(681,77380144799408472895103136),(684,1040453574143418569),(691,1013427027301343385),(694,7181353014),(695,1076488417469587590),(696,14093884498192089227295),(697,100065759666229),(698,614090803816416130057866100919),(702,9408924972109151125670),(721,819754096348528665),(722,41210733388109899868707539066578862216),(723,1013428677844263047),(726,977399330935046196),(727,21270183535845799930424613608951644189),(728,7969952790685863182469),(729,14093884498194371297374),(731,38552175947344175988013237243266916404),(734,269902968788186869195566759980),(735,77380144817418472820965545),(740,1135037413527748780),(743,314470321470415540720478142508),(744,33551602663459632861003820),(745,1648386740299874350),(747,100067638968441),(750,77380144830928721678827695),(751,7932987261437885997188),(752,7969754636150751002769),(753,1080995317645164718),(754,1144046262788145329),(755,1144045712428351662),(759,549711271869839665271319838870),(763,5192925804921273141655915116216513),(769,2596457950246357384608438959964192),(770,12618009843414641926169),(771,12617996333166656643094),(774,8892375584755768672420),(777,15385134061506068627506),(798,9445746396616225054880),(799,77380144799410671918325920),(801,1121527164670107745),(805,14020102025498287628341),(806,16979787800),(807,115457138711701986000478267),(816,562185022450957858874867831506468109746263),(819,115457138711697587953852447),(820,9408924967160811716770),(823,2596457951153051749317209468674073),(835,5192893603971444565228516766138525),(836,1044931881915957381),(841,1040449724912705683),(842,1144046804959764569),(843,9408978994411810865312),(844,1044962120633180246),(845,113260906135695),(846,631418941461512557183219908808),(850,1157564208629350464),(851,871548476862218111512295776287),(852,1157557610485874752),(854,7969952812676565639318),(857,77379554490088964776173728),(861,136351522816152),(862,6235720159176139391109),(863,1787965337157812228),(864,1153027620096827559),(865,16980115520),(866,64381941411478204589310004),(867,314474553264218049226603929629),(868,139653412757623),(869,15237560108916392214578),(870,3252501),(873,3547417),(874,3547421),(875,3547423),(876,1135026966690889852),(877,32039854998555396720312336),(878,1783483730447679532),(879,2072816),(880,869295344940499094),(881,3416373),(882,139103321989303),(883,3547447),(884,972895730502197383),(887,77379554481079565961142425),(888,14499618272979467206722),(889,1148557009375387855),(890,3252551),(891,14794766178158820032578),(892,3318097),(893,14610298737421724516418),(894,14942340130748496445506),(895,129661795582611912733114394),(896,8264708851355110064152),(897,70126220906306276918108296),(898,1044958820420599941),(899,1376296),(900,21270041497080061025804663764105273366),(902,140200014872726),(903,77077839584549018143350918),(904,3514711),(906,109960961769604),(907,116558031536260),(908,954852191243387012),(910,874024357973937155575280009304),(912,3514721),(913,864771401797632064),(915,3416421),(916,3449189),(917,3383655),(919,3449191),(920,1153061708514517182),(921,9445818460256972906672),(923,1134987379439861884),(925,981902380337037398),(926,1040449723704877209),(927,53199193175658590463164552),(928,1143994578694602878),(929,131951194325124),(932,38388007003775639376035900),(933,118209782243481),(936,963850593599782998),(937,819735405523927094),(939,2596457951153051749319410840993824),(940,557138912068617926376649146470),(944,21270224100671354684636769964616515616),(945,110512261324936),(953,72846304040972139433107652),(954,657604719426961424),(957,8892362091552025682056),(962,7933005268139210096788),(968,13208413748962578186278),(970,8412471985919958523928),(974,118210252169369),(975,684627416702812184),(983,72846340934460285912662212),(989,38388006895680449608409117),(990,1117012568181407864),(995,1008886589873487968),(1003,72846304040972138493558980),(1007,1040449724912705686),(1009,8412471989218493407262),(1014,711649014467035166),(1022,1148527866410352670),(1026,77078319244940828349309135),(1028,14093884498193632993367),(1030,999917328065290399),(1032,631424382328659081766752018552),(1034,810728206269186100),(1035,15385071003414905503780),(1036,7268841412844082880644),(1037,314474552120375782775898505247),(1039,9408924951217087725728),(1041,7748727258272121498166378772488214),(1043,2535600813381616266739538607964192),(1045,75264155630653002701127814),(1046,574473094970082794893888102536),(1047,864780748921446502),(1048,1035953269896061033),(1049,105565331071001),(1050,9150409303414520447096),(1051,74960817064825511073480744),(1053,37388898626940872476823082663272480820),(1055,6936696433976968110220),(1056,9408843898519966613556),(1057,1153061707843379407),(1060,9335137974922383736992),(1061,7969808679346279424133),(1062,7969961814377993674887),(1063,1148541615004549255),(1064,9371981909726180876393),(1067,8412724196295184293984),(1068,8486529193585601749044),(1069,8486529217774857560160),(1070,711647910324084761),(1071,66497598579374392717058196),(1072,972895730301067417),(1073,136354877857879),(1074,1148554810352271576),(1075,77077913376038260135559344),(1079,70126110063686956488917124),(1087,8855450585157538005193),(1093,1144037465621373086),(1094,77380144799411771899814089),(1101,9445881507354026451127),(1102,68916889154720540321357977),(1107,123709488226505),(1108,8892344070555641061533),(1113,8486529200182671515712),(1115,9150611998933997396054),(1116,1148549856642908190),(1122,115154907121677145612091424),(1124,72846082639502610793832584),(1126,100067638714433),(1127,9150166094738910617687),(1128,77380661380311127124476073),(1129,520008283748476679030181297572125786964055),(1130,1148550411634352311),(1131,4706053878899433496267874852995204),(1132,1144052852475240513),(1133,1080990369707925609),(1134,8523301078498788278405),(1135,810733703222796349),(1137,1044962121572753543),(1138,586853704731496090487578239174),(1139,1116991674909204532),(1141,389300641935232441916208542080267184160785),(1148,83571205636120),(1158,106115154411670),(1167,999917328065110169),(1174,1117009262330716185),(1175,115457138711701986000461855),(1180,8560113501852780404871),(1181,810732054760554512),(1182,1135012667871715449),(1183,9408879909722651959458),(1186,7969714099905477459984),(1187,9408663730892821413952),(1191,2535600813381616266737337235644433),(1192,77077212287150924137488534),(1194,77380144799411770624311449),(1195,968374535534575763),(1196,1153061707239055519),(1198,12752183459),(1205,8265105215405815439414),(1206,1008923978503233625),(1207,99517413433477),(1208,846776247090651269),(1209,115457138711705835902058558),(1210,115457138711705834291126303),(1211,6383316631413488566420),(1212,4706091014078297540169694620868744),(1213,869295344537821337),(1214,77077323026176458423279776),(1215,1148536666665377993),(1216,3383639),(1217,14093884498192760234015),(1218,3416445),(1219,1085495066498506915),(1220,2596457951153457591200931113533472),(1221,2596457951153199336783898911285280),(1222,127005875159175),(1223,3383679),(1224,316951038063930512276495761439),(1225,56826191963905616159858828),(1226,4503227295194704603312754841870431),(1227,1013428127551529110),(1228,1966261),(1229,1013430327178879111),(1230,7969862721992052097160),(1231,108203214782563847118823494),(1232,106114952658996),(1233,77380144857962415681773744),(1234,136898996650116),(1235,14563876984),(1236,14563606552),(1237,136351657132073),(1238,1573027),(1239,119309092462644),(1240,14130782487742193139800),(1241,9150310206077084893214),(1242,274854729019115366590001463342),(1243,77076142159802075190575246),(1244,1040450275608436886),(1245,77077323035185857238147225),(1246,631417429234187251788138356884),(1247,14563876960),(1248,15101272217),(1249,9408911456361258516642),(1250,1148518521434792086),(1251,1153058408301666473),(1252,140200014766230),(1253,123709487833241),(1254,77380144830927622167199917),(1255,977367990826434590),(1256,9408812373322373521543),(1257,851282595832701090),(1258,1153058409979486409),(1259,84122639171612),(1260,869296994543542434),(1261,954869236693827710),(1262,8117540287063462060180),(1263,9445818439364976648352),(1264,17047134334),(1265,109961431654452),(1266,1116976830227611700),(1267,16980574328),(1268,2072696),(1269,16980017204),(1270,959379433793683508),(1271,2072628),(1272,131951664209972),(1273,262470492037476332793191841836),(1274,100616656593031),(1275,954848893111279751),(1276,9445818439365111021737),(1277,7933005284632488460420),(1278,631407152995754114171500994708),(1279,9445881489758954447001),(1280,972895730502123655),(1281,140200686051478),(1282,855784545856987271),(1283,869295344739147911),(1284,72846304040972138493051015),(1285,1427420576919997585973801598206217451997659164),(1286,65287861030954679275782280),(1287,86321931657268),(1288,105015844151461),(1289,1116972980930379896),(1290,108203546823956623799140390),(1291,119307280253014),(1292,7969952819276588228755),(1293,4685909879623765975069),(1294,1148522920622260386),(1295,58337312376457652589035572),(1296,7895931627206777421888),(1297,8892375584755768656008),(1298,725165861937872960),(1299,69521167687169556727668870),(1300,3449209),(1301,77380661308242536426627225),(1302,9371806280889343991966),(1303,1040442026653720711),(1304,480517087201995590937006441645279445155865),(1305,77380144857964063808397509),(1306,127005875314838),(1307,77379554463061318557016224),(1308,999920078253432979),(1309,8560158544446727987336),(1310,9445818439365110866080),(1311,4503148070054836992469201363058833),(1312,636359517505070933847783301172),(1313,10939973686),(1314,77380144857947019029061768),(1315,9150242659781671575605),(1316,103367622126017478889357334),(1317,8892235973167320187016),(1318,60755163952632667999076404),(1319,5172611206156221633643797888123037),(1320,8301994206003069091976),(1321,7969952819276588228756),(1322,7969898751338826875025),(1323,2040008),(1324,141303956013249),(1325,2040048),(1326,2596457951153051749317209468690461),(1327,140200014766233),(1328,711652310518341665),(1329,869298644079460514),(1330,3449175),(1331,7969714102104837128325),(1332,77378373754332164943773841),(1333,631425591512805177070622081214),(1334,98966248038465),(1335,8560158537849054044293),(1336,21270224100671354205007912149505785888),(1337,77380144655275139454468253),(1338,16711352344),(1339,9445818464106941382829),(1340,633901471333153050184327495884),(1341,9445818439363231735965),(1342,2150128559605231334346751075393563),(1343,633901471333153050184327233708),(1344,4503148070659668846165739286274198),(1345,140204444541140),(1346,105565331554329),(1347,7121289989798958989471),(1348,871548477895258300936769216537),(1349,8377207144781434183276034200887318),(1350,12282150975),(1351,1148548761762848927),(1352,62870636653085369849487502),(1353,633883637426522692395902115892),(1354,72845455256526777146785932),(1355,70126220906302428157116551),(1356,76773910812992501776637992),(1357,716158662482231443),(1358,959367336615452819),(1359,8523260544995784310824),(1360,4686035998006323879967),(1361,16711843964),(1362,990909029500002437),(1363,131953609678901),(1364,16913473660),(1365,16643981364),(1366,963857191877664901),(1367,17047691390),(1368,66497856833787026402869393),(1369,2039860),(1370,131402243891334),(1371,13171551798108588179516),(1372,1013428677844263110),(1373,16711581748),(1374,972865490711134341),(1375,1013430327178879174),(1376,972895730301067411),(1377,9150553435095270719608),(1378,77378373722804218773110941),(1379,1148541614467588279),(1380,954849988259815447),(1381,1153061707440439455),(1382,65289669010057028514783365),(1383,13356163207),(1384,119860593524936),(1385,8486475169635688054937),(1386,972869339471618183),(1387,77378373745326065670439072),(1388,77380144655277888233537695),(1389,77379554463064067738771616),(1390,136349642825769),(1391,1121528811856863385),(1392,77380144799411771631329440),(1393,1335348),(1394,77380144799408473029337248),(1395,77379554476576516559077533),(1396,1335320),(1397,1121528813870317761),(1398,8486358058452787724441),(1399,7969898751339095335045),(1400,6752319063033396625460),(1401,16979877940),(1402,77379554476576516559511712),(1403,127006345191599),(1404,1085473625552068770),(1405,108206203191132585085149222),(1406,10200973336),(1407,116560447348777),(1408,140200686051494),(1409,38388007003775639510253630),(1410,1013431976379195542),(1411,103366240837765),(1412,74961223055333516502269993),(1413,1135023662987993209),(1414,67103463518288104782012566),(1415,633902378027301561432032952454),(1416,1116992771199508521),(1417,127558852092039),(1418,16040517807),(1419,12282355862),(1420,136351656091689),(1421,1067447680156934276),(1422,21270224108098994329909108472895897632),(1423,1144031963700273247),(1424,1148518521837469846),(1425,2535600813381616266737337705422877),(1426,66498890031625530464845957),(1427,10939727924),(1428,72846304040972138493558920),(1429,1139516821281816738),(1430,77380661294708645384437919),(1431,8302034750498370150559),(1432,1135011022027219100),(1433,9408924972108614082722),(1434,136905372737737),(1435,118761685434439),(1436,1335416),(1437,1135017065918177345),(1438,1135039056150732865),(1439,8043748802220925706402),(1440,115457138711705833821421599),(1441,125355601207437),(1442,1148550411634270377),(1443,77380661164105355031191705),(1444,77380587377132908953485472),(1445,564567155771003225575670390932),(1446,869291495843684413),(1447,968361341596369043),(1448,968373436358566035),(1449,106115154305174),(1450,118210453495967),(1451,314474552489432276835808804896),(1452,77078171589914098054824056),(1453,1148550411030372511),(1454,1148557007630377119),(1455,1026918033095172228),(1456,9150589481488032718968),(1457,981897982156210240),(1459,9445881505702342918306),(1460,3137817),(1461,115758115495227372037423126),(1462,99516742344728),(1463,7969961827575153287318),(1464,14020102025497213886493),(1465,70125667490469417988456581),(1466,9298167942076524232860),(1467,1153061707239137463),(1468,1148550411030372535),(1469,77380661380308928101482672),(1470,9445881489759759950000),(1471,14093889002893308944478),(1472,16912916604),(1473,71637415128336662732808358),(1474,72846340826363998915141768),(1475,63477776523861256272513163484692340768),(1476,108312969494662),(1477,1040449725718405270),(1478,1482876),(1479,1135012667871666273),(1480,35560540602743588104654358347606851616),(1481,58337607564905675761115289),(1482,132506789404792),(1483,61964717119179488180207756),(1484,74961592143371465166717048),(1485,1148550410560610463),(1486,972895730502393991),(1487,65289853509026811628535944),(1488,136353804632183),(1489,5172638443557316751253578446143660),(1490,9408852910117267865652),(1491,9150670547930928717944),(1492,1026919682832375940),(1493,314474552489432276833996636191),(1494,117110068936756),(1495,9445881505701604638879),(1496,119688342092277903713206338),(1497,5756073271013224464412),(1498,1013431426489106595),(1499,9445687834975312003088),(1500,72845455265533976401526924),(1501,131956026753228),(1502,70125667467949770584162437),(1503,574473094970082794893887996036),(1504,8560329690579020873862),(1505,544758604907589905165440966708),(1506,124826313813717562738720830),(1507,9445881515601102094542),(1508,65289669010057028514799751),(1509,115457138711705835902189662),(1510,119860996194508),(1511,66498484090639526938181777),(1512,1153061708514181295),(1513,127005875363999),(1514,1117002665260949529),(1515,108203214755541699263078479),(1516,1148538315999994054),(1517,1148550411634417862),(1518,711654512695975969),(1519,140200686051463),(1520,981886983952621719),(1521,534844504794987510164932468788),(1522,14362001460),(1523,1121528812863561921),(1524,77379554463060768935116959),(1525,117655865049153),(1526,7969714103204348756103),(1527,7969898762884168753285),(1528,9408924951216752156825),(1529,1013424828613820468),(1530,7969961814378463568020),(1531,77380144830940816575373488),(1532,1153058408234557609),(1533,1148550411634589889),(1534,1035932380182200488),(1535,963880279541031001),(1536,77380144799410672119259281),(1537,972865490711117959),(1538,174245343444519154615431753007436440797206),(1539,7932910683750807928884),(1540,5903647236802543517724),(1541,15200693644017347133528),(1542,2596448046424069914591513069420576),(1543,5903665252851260727429),(1544,115457138711705834291388478),(1545,37222603058978762911321896711393214600),(1546,1035925232349929606),(1547,77380144848956865694474416),(1548,2596457949944125916191783693582358),(1550,7969754636151019479173),(1552,9445881516150320775343),(1553,86321931657350),(1554,591805464962424588981524570308),(1555,77380144799411771899830473),(1556,8117540287063193264261),(1558,9445881516150522241214),(1559,633902376256369086662053363742),(1560,7859218291844371890324),(1561,1148544912465641638),(1562,959375034605936692),(1563,9445881516149314166943),(1564,118761685901462),(1565,141304358510688),(1566,108207678930658481849253958),(1567,1153061707239088283),(1568,1121523865665151129),(1569,122060287959175),(1570,118761685573767),(1571,1040455223679312073),(1572,77380661164108104280064160),(1573,9445881516150320914622),(1574,871548476862227120910640603161),(1575,968373436022988947),(1576,8781695141207319584934),(1577,77379554490087314971697305),(1578,711647912471830561),(1580,77380661380308926490812592),(1581,9445602264932789985425),(1582,8486502191785355886792),(1583,1040442026183917703),(1584,981897982155882520),(1585,113643749955258444944179241),(1586,72846340934460285912645768),(1587,7859218286896569548936),(1588,72845344585069535083765900),(1589,7969898751338826875015),(1590,7969898763983680381063),(1591,8892344063958235553945),(1592,5030592243528567605032049909596305),(1593,968391028141875336),(1594,2596457951153051749317210274005021),(1595,981897982156111924),(1596,118209782292615),(1597,9445818460804647592017),(1598,990910679572848773),(1599,16644014200),(1600,869295345141883030),(1601,103371385356380809277882390),(1602,72846082459332233862955144),(1603,65289927183388373549236359),(1604,6752269527285920596103),(1605,77378373745318368619258009),(1606,8560104498502420471974),(1607,9445746381771072995481),(1608,963883583378350217),(1609,986407080079646870),(1610,8892344063958369771673),(1611,106390194929469984247898137),(1612,8892344073304956895284),(1613,8560081978854747472005),(1614,9150292209824074612856),(1615,972865490711109768),(1616,77380144848953015792959657),(1617,8486529194685113376822),(1618,105564391800885),(1619,9371954918371362455710),(1620,118209782268057),(1621,16711598134),(1622,8560104494653659881605),(1623,1085478022457639057),(1624,8301940149613401129108),(1625,995397782834733202),(1626,1153061707239252167),(1627,6678405983748827086872),(1628,7969961801733610045587),(1629,77380144857960215047700649),(1630,8301994206003068993669),(1631,8301994210403799998597),(1632,7969952794534355206277),(1633,14020097521899533074524),(1634,869299743725289634),(1635,127006345191593),(1636,1843368),(1637,7969952794534355320979),(1638,8302003224201131188381),(1639,7969961814378463568008),(1640,348489191385925354324619846342153684394153),(1641,8302007711304795758728),(1642,12080578612),(1643,6235720160275651002503),(1644,13134550210374361653293),(1645,8301940157310452310151),(1646,8264965591174996852832),(1647,7379458821943284801670),(1648,126455716831369),(1649,14020102026598940508220),(1650,21104030009139818081447655068085469228),(1652,8892344059559316570269),(1653,115457138711704185628008527),(1654,77380144799400225215422617),(1655,7261555775244954236806101858033688),(1656,574473093752453557095543177385),(1657,76775681952659249403863214),(1658,77378373749821968246628509),(1659,77379554359464781218594973),(1660,77378373722800370482389145),(1661,9150409306713055330424),(1662,631406548532790262012252012680),(1663,314474552489432276833996627997),(1665,945841504495173462358925959199),(1666,4706088545150464936051577227116678),(1667,9150301217023463555192),(1668,815238954265788563),(1669,8264952059481232695348),(1670,9150598493085333971064),(1671,1144036915261579422),(1672,1121528813937500376),(1673,995412629462950021),(1674,534855083486407613810683404340),(1675,6678505071188846551193),(1676,1144014369366941737),(1677,6641544022998964535348),(1678,1013431426018943123),(1679,4503229787094046354102825741877273),(1680,702645111263600673),(1681,8855153311844110745732),(1682,574473699433001609407595872390),(1683,824253300681728150),(1684,896316942033502340),(1685,1013429225250824244),(1686,42540468476323464228437028212485521542),(1687,8523373153686153199785),(1689,900820541056934020),(1691,8560158545545971155080),(1692,77682044068785470445920391),(1693,8560194570494699405457),(1694,77379738826909367880048808),(1695,1085494517682479270),(1696,9371657643955940237345),(1697,9150490368207477612664),(1698,7416311777694326096007),(1699,70125113998060368868745369),(1700,8264843959344669401113),(1701,11275280437),(1702,8560158547195238596744),(1703,8486529178192438960152),(1704,8412526037911579992116),(1705,64381941411478205394632756),(1706,1148538315932745878),(1707,999917329071923353),(1708,1035937873579024485),(1709,1035953272043544681),(1711,12282257558),(1712,860289795288826018),(1713,136352327180313),(1714,116561118437429),(1715,12282282007),(1716,139098422444056),(1717,64381941429492603098791988),(1718,74961259836229473207877752),(1719,1117002664724062233),(1721,136355548405785),(1722,633898146196781235403276845108),(1723,6641539488606366998553),(1724,1117015859333079065),(1725,116560446791705),(1726,103367511432040588549742614),(1727,819738703185747992),(1728,1040432130579177619),(1729,8265100695865148883040),(1730,1008906380210077749),(1731,1116992771199606837),(1732,116560447348789),(1733,1080981018826154118),(1734,131953610137653),(1735,7969862735186594308232),(1736,131951596871733),(1737,1116992771199508505),(1738,12953395363),(1739,8892235973167320187033),(1740,1116976278525108277),(1741,136350717378613),(1742,1116992773347541045),(1743,999917328266616985),(1744,5172579010344364846210050490703924),(1745,1144019320927789214),(1746,11274739765),(1747,571996308160240326075376631860),(1748,9445881516150925041883),(1749,1008889887535661109),(1750,1008906380210077721),(1751,1008906380210077761),(1752,105565196853273),(1753,6641530511650326749316),(1754,77379554490089514330595529),(1757,116560447348801),(1758,8892375571561427640456),(1759,116559507824695),(1760,116558434082869),(1761,4462664967282390910024395160354948),(1762,8449568166842304110745),(1764,8560262142083443753095),(1766,1085487370991116421),(1767,702640713217089569),(1768,7969714099904672333852),(1771,7969952817074343690373),(1773,1013431976379195590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713033,get4 s2713033 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713033 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4403c68b085d 0x220201eca1f1342 0xba4155831b13f2 0x182c39287570dce) (w 0x131438485370c22 0x13d407588850d16 0x65401e887513d6 0x834434862f040a)) (q (w 0xf65208a1f1342 0x267443884a101bd 0xc00581bd19ae 0x2f8a308c04100a2) (w 0x18443f2803d08f6 0xf650f89a10296 0x290401e8a930f81 0x292c440403d8412))) (q (q (w 0xf6028803d10e2 0x8262a8841b0a9d 0x17ec30086a10bcd 0x221c18d8b028c23) (w 0x26840858371055e 0x290608182b4943f 0x1576311855d10f1 0x12c08b811b0032)) (q (w 0x83c43d80e902b2 0x66230887d10e6 0x45c05c801b0ab9 0x292c113804903ce) (w 0x1bec2d086cd0032 0x14dc1f183ff10e2 0x260439084610a76 0x183c22686d30e4e)))) (q (q (q (w 0x1d1c3a2874d10e6 0x21b4320836f0e9e 0x2684316829110fa 0x202c67488770296) (w 0xd6c300401981ce 0x188c42c8b83198e 0x6344d0853b083a 0xa444058ce910ee)) (q (w 0x188c439401b8b02 0x28c400d88728173 0x220446a888709f2 0x120c0db87e510b2) (w 0x221405c81cd10ee 0x2e442c401b93d6 0x6e00d820f0237 0x1a2c60c80191101))) (q (q (w 0x18b427a80e7110a 0x736241887513d6 0x21a416489a11509 0x121c3cb8b9d03cf) (w 0x3ec23a43ff90e2 0x21c4243839d07fe 0x1576224888087ff 0x3322366c0690889)) (q (w 0x17c438474f80a2 0x1b344384a85980e 0x1a43ef8ad30c76 0x2a145d6848b10e2) (w 0x143435182088d9b 0x73c14a80a68fbf 0x26ae31d89aa814f 0x106c4d5855d108d))))) (q (q (q (q (w 0x2eb44388bc30702 0x106e2458c0701fa 0x4a22aec9dd10e1 0x1b341ff8c731aa6) (w 0x283220dc48b0836 0x35aa366c7c113ae 0x68c60649ab81aa 0x120c25f84db0f82)) (q (w 0x1f940cc8c0c941b 0x120c3428a0d08ca 0x18a4206841b0f2e 0x12fc27586191106) (w 0x2a4e2688c76950b 0x12dc54288770a16 0x142c4f68c76950b 0x27b654284590a0a))) (q (q (w 0x16e432a82450abd 0x262c5c384c113e6 0x1f940cc83230a6e 0x2f2c130855d08ca) (w 0x1c9c4c2898f0e42 0x2c0c3a387450e9a 0x27b443b84830c82 0x221443c867f0c8e)) (q (w 0x116430f862306ee 0x21f443684eb150a 0x18a4206841b0f2e 0x177a122c6191106) (w 0x11cc1648869186a 0x220c122880b08b2 0xdde20d87970c32 0x347a232c40d0c81)))) (q (q (q (w 0x1e5c43883ff0702 0x91430c88830836 0x157e0d18a0a8abb 0x168a4f6c4f91899) (w 0x27b42d1c7e50212 0x116425f8473150b 0x11943a687210aba 0x1e5c43b84830d0a)) (q (w 0x186444186290836 0x229c4384465848a 0x119623284c918ee 0xe0425e80af07b5) (w 0x310c438855d967e 0x119422c846f08e6 0x168a232c2451016 0x134443b8a0d09f2))) (q (q (w 0x11cc442867f06ee 0x1e5c12284650c3e 0x220c314840d0836 0x1c8454242458c32) (w 0x1a1431486410e9a 0x14dc27584730906 0x68c320874d0e42 0x21dc3e084830d0a)) (q (w 0x1e5c25f84d109b6 0x220c314840d0836 0xffc4d543778c32 0x13142d1c7c108cb) (w 0x14dc0d7855e941b 0x120c320874d0e42 0xca22afc6850c52 0x98432789f305e6)))))) (q (q (q (q (q (w 0x1bb432386651796 0x28342af42f38dfa 0x91443e847309d6 0x103443b841b0f2e) (w 0x193e21786191106 0xad439782050f21 0x25cc164876710d2 0x19fc314841b0f2e)) (q (w 0xc9415988688ddb 0x143c3f286ed0636 0x21ec1c4847309d6 0x26e4218883b110a) (w 0x193c311887913d6 0x52c43886191106 0x21c2327c2450b46 0xa4411786ed8b42))) (q (q (w 0x36cc00f8c7d1102 0x1e5c6d886bb06ee 0x186444184650836 0x157a1bbc2450c9e) (w 0x187c4424465898a 0xb244348d1508ca 0x1e5c30c8883081a 0x10ba232c87d0836)) (q (w 0x1f044d5820d143e 0xb244348d1508ca 0x91420686bb1b62 0x220c20d87970906) (w 0x142c63b44658c32 0xac566450b8a0a 0x2cfc4cb84251b66 0x106c4058c7710e2)))) (q (q (q (w 0xddc2328877048a 0x1ad46d8402b8296 0x142c3cb854b1102 0xac20d84c906ee) (w 0x1864441846510ee 0x21c4232887717e6 0xc02015c2450b46 0x26ac03f81770506)) (q (w 0xaa0e0c1c11016 0x2e6c440402b8b5a 0x1f7a122c02b110e 0xa0e0158887090a) (w 0x21dc0cc82450fc9 0x106c3cb818d0506 0x1f04262842e848b 0x369c21e8bc68507))) (q (q (w 0x152c20588710862 0x121428686a31bb6 0x15721bbc02b110e 0x11bc4d5845906f6) (w 0x202c243837907fe 0x26ac22c440b90e2 0x21c41ff848706f6 0x21dc141840b1082)) (q (w 0x12fc015888706ee 0xffe2648a928507 0x191c26286810b5d 0xe042ef8b8a8817) (w 0x14c1cf804688cb 0x244c16789ee808f 0x6f40ef450b8d1a 0x168e07b899c8abb))))) (q (q (q (q (w 0x16b607c80ef0e2d 0x16be48385830c81 0x92e170824b1ac1 0x13a2d7c62b0b5d) (w 0x6a463a404f886a 0x193e0318dbc886b 0x20ac001805110dd 0x164c25584970c36)) (q (w 0x1ecc294879a8957 0x20ae0cb87b88fbf 0x22ea41dc0f91319 0x2632420c95f167a) (w 0x34c3a1486f8216 0x66c3fa49ab8182 0xe8c6194a0d8f02 0x33c1ea43a3842e))) (q (q (w 0x5ec1574a1f817e 0x11e10b804718da 0x1f5c0c381850a49 0xf6c1b98095028e) (w 0x287c032874306ea 0x4ac55e80bf0196 0x12840238b8b024e 0x11e69382350466)) (q (w 0xf1a0a3c4a11bad 0xdd41b987430b1e 0xdec21983ca82f7 0x61e16f82fc830b) (w 0x276c31382bf1015 0xcd4197880f0cbe 0x1e4412f899e842f 0x30f433d425f8c56)))) (q (q (q (w 0x9845e542df8c12 0x13443de42fd9822 0x20bc59c45258992 0x1f5e3508c368cf7) (w 0x20e2407c3e911f9 0x143c597482f930e 0x276e0de8cd6930f 0x33b2542c4d11b69)) (q (w 0x165c5fb4a938d6a 0x1dce2468772959b 0x193a597c67f19c5 0x92c138464f8b3e) (w 0x9c607c8c868497 0x17420c3c5a9030d 0x173427f45a98b56 0x6d60da8a3e89ff))) (q (q (w 0x11b22e8c23319e1 0xf7c3ac446d8d6a 0x10d634784348eb3 0x26520a8c6ab02a1) (w 0x1a0c58e468f89d6 0x198631986608d07 0x1d231bc63711a5 0x2dfc17940758322)) (q (w 0x234e06189dc85e7 0x32b40168c651101 0x28d4112820f11ae 0x89625380690b02) (w 0x26563fc85830fed 0xcac66289d91919 0x28fe417820f198e 0x180258ec43d10cd))))))) (q (q (q (q (q (q (w 0x10f435a82911706 0x33242c088711102 0x2cf66628cc69673 0x255635a81d312a9) (w 0x17ec2bb8263070d 0x2d9634f8da8870f 0x74c4aa84b703b9 0x13ee27d8636896f)) (q (w 0x230231bca3314f1 0x2ccc43348d991b2 0x4dc004874290cf 0x13144c8413b8276) (w 0x1a7c5154a338d02 0xdd443087529457 0x8e42f189c294f3 0x331415845e3846a))) (q (q (w 0x98420185a89387 0x2c0c2d985330b9e 0x3ec3e34b7f8d16 0x3341534b8781e2) (w 0x13e03f804e9737 0x16ca5d6c4431771 0x319a2d9c4030802 0x34ea5dcc06501a2)) (q (w 0x1424359428f851e 0x4444bc8cc68a13 0x1782088c005155a 0x17c06341d183a2) (w 0x178651b8c64818f 0x326a359c4d51851 0x34bc14b497980c2 0x103c1014a37841e)))) (q (q (q (w 0xa44580860d0d12 0x2f0e0fb822e955b 0x322a5e3c51b0ced 0xb1445f4be399ea) (w 0x2dee3508b7a97e7 0x2fde06680bd1a51 0x301e07d849518d5 0x34da0c1c5970305)) (q (w 0x27640994597841e 0x3682099c32b198a 0x18b43208a6d0c46 0x370c4344c0d90ea) (w 0x2a944eb82c51016 0x221443984bf098a 0x306e423806913d6 0x1a9c60fca5f0fc9))) (q (q (w 0x21a4606874d0e42 0x1a2c4398c1b058a 0x11f422d89eb110a 0x11c67089fe981b) (w 0x1a840de899d06e2 0x10f4515404781ea 0x30ae16c8c0c9457 0x202c434804710d6)) (q (w 0x3354439841b10ea 0x21c44d78a2b10ee 0x28ac6158876808f 0x21d466a8871135e) (w 0x21aa515c8730836 0x21a45788a0305b2 0x21c4034805f108e 0x1a442382c719aa))))) (q (q (q (q (w 0x4b2615ccd510e2 0xfec2e44c338196 0x33246854c3584ae 0x332261bc84718c6) (w 0x33645974c3d8b42 0x310e4c287270b72 0x14dc3a4814d1415 0x1c8451484c10372)) (q (w 0x536279847d0e9a 0x21d20dcc4f305f9 0x1e5c626c8730836 0x175a62bc48308fa) (w 0xa444684c678212 0x1a8431586bb10f6 0x28a42da88810c82 0x268431d871f0e3a))) (q (q (w 0x14846bb85368e3b 0x106c6334c6b89d6 0x16f2633c9a106f2 0xf9437e873904be) (w 0x21f432b8653048e 0x91e206802b10da 0x91c16f83350bad 0x1cac63387e509e2)) (q (w 0x19043a38745130a 0x11bc43d83890c56 0x100443884870ab2 0x315c63585370a7a) (w 0x106c3cb840d0506 0x1a2c122802b110e 0x315c345871d1342 0x268420682830836)))) (q (q (q (w 0x916217802b110e 0x1a7c2a98ba50411 0xdec6378cc8848f 0x144463b887310e2) (w 0x30ac3bd425f8a0e 0x1a7c446428390e6 0x10060e78a5485bf 0x2ff2206c38508b1)) (q (w 0x1845de44f1962a 0x1c7601588728dfb 0xc840cf84f914e1 0x1dee20d88728e73) (w 0x26861e783d709c1 0x1aea46ec1f111b9 0xc6c52acabb198e 0xc41c94b15822a))) (q (q (w 0x39c0b88605080a 0x1f941998a548063 0x1c8429d803102e3 0x1d9c3b486d714ca) (w 0x130c58a86650ed6 0x120431485630982 0x21ac279867f0c8e 0x45425a888505b6)) (q (w 0xc643e8abb1106 0xc429b8a310d75 0x12d4442867f0902 0x13cc55d8883022a) (w 0xc40cc81708063 0x220c08a82db10d6 0x18fa018c8871576 0x2ce20b8c6b50386)))))) (q (q (q (q (q (w 0x18a43208db10c46 0x83c55d88830cfe 0x2aec6d888828727 0x5f468187e49463) (w 0xe4c3a2898f1462 0x221433f8481041e 0x220c4398115096a 0x2a521c9c8811576)) (q (w 0xe4c6644a5580fa 0xc6443803110ee 0xc41c9c71d10e9 0x1ac43b4031910e) (w 0x2a565468b028e3b 0x315c10f80b91aa2 0x221438e887509e6 0x220c439841b13d6))) (q (q (w 0xc43cb88871576 0x20241c685a88173 0x263c36e86bf1492 0xc8c193844d1302) (w 0x318c581836f0e8a 0x21b443e88791aa2 0x315c342821f0c52 0xe3655d888309e6)) (q (w 0x7a43a3860f102d 0xe34631836f0b72 0x1f9431188791aa2 0x38457880f5002e) (w 0x87c31485630172 0x21d42798c570d0a 0x27ac44288870e3a 0xc43cb88730836)))) (q (q (q (w 0x304205ccabb1106 0x1a1427982b10636 0x19043a2898f189a 0x83c01887970c52) (w 0x221c34280b9108e 0x10bc55d888318ae 0x2e439e884683d3 0x211a1b7c0310f2e)) (q (w 0x2221c6c0b9146a 0x1b5c39389850482 0x237c3b587650d06 0x7242b883210f82) (w 0x14043bc886b031a 0x21e40e88a51025a 0x17431180cf0fca 0x38457880f5002e))) (q (q (w 0x21cc442867f071a 0x34ac1b7887513d6 0x21b443e81e910ee 0x2aec44188870c52) (w 0xc43cb80b9108e 0x1ce44d78c1a8113 0x21ac112887718ae 0x165c43886470cfe)) (q (w 0x27ac02e87e5110a 0x221c3148af101ea 0x2242c08abb1106 0x211c40580310f2e) (w 0x2e44238a350172 0x1e5c5808db08063 0x21c449f88dd15e2 0x2aec441880b146a))))) (q (q (q (q (w 0x239a044c20f0062 0x21aa044c0891576 0xc4440808911aa 0x226351889a8063) (w 0x2aec441868d085d 0x24e404382028173 0x32546e280bf102a 0x14a465881470b42)) (q (w 0x21cc0188abb1106 0x197c4388a6d087a 0x2932043cabb1106 0x21cc25086cd018e) (w 0x21c2063c7c10366 0x2aec44185291862 0x13cc3cb843513ae 0x191c43a8c5705b6))) (q (q (w 0x21cc01589eb110a 0x21da0e8cabb1106 0x21e44081d1010e 0x30da0e8c34f1461) (w 0x188c1c088790892 0x1d9c5148871087a 0x127457887e50ae2 0xc443d862b01ea)) (q (w 0x27ac44288750172 0x2aec44188730056 0x2aec4418a6d010e 0x12fc39c41e99102) (w 0x21c44d787e51852 0x10d407a8af10f82 0x315c16d84f30f2e 0x191c04381e910ee)))) (q (q (q (w 0xac43a89eb110a 0x220c018887b0c56 0x21e43980b91576 0x21cc3e08a9d018d) (w 0x21c60f8886818f 0xb6460d41e98f2e 0x19043a687210d4e 0x2aec4418c570c56)) (q (w 0x896439841b10ea 0x26bc11285871819 0x106c43a81e910e2 0x21ec55d88830f2e) (w 0x221c43980b90062 0x2e643b81d1010e 0xffc40285a10a51 0x220c439828305be))) (q (q (w 0x74644088711576 0x7a655d8a6d1105 0x21c443825f1101 0x221c0e881e90172) (w 0x7a44f580b9010e 0x14cc1f28652810f 0x24ec6e840b98986 0x6340ce8195135e)) (q (w 0x315c64b85370f2e 0x74627a8abb1106 0x7a661881470d89 0x12845528af10d59) (w 0x1f04438808710d6 0x221425f84c510e6 0x25a0e8c1d113d6 0x294106820707fa)))))))) (q (q (q (q (q (q (q (w 0x2640338caf0db6 0x115400c4225883a 0x21f414882250ef2 0x5a4043886b10da) (w 0x220c018879710e2 0xf8c35d88811576 0x14ec31588731832 0x21ec0738c570332)) (q (w 0x13143e084f50062 0x22140e88797192e 0x6655d888313d6 0x72c3bc801b0399) (w 0x325c26287c10032 0x7443cb86bb0332 0x27ac442808710d6 0x6655d888308b6))) (q (q (w 0x2aec44180310235 0x1c7c51486410037 0xc443d862b0032 0x6655d888318ae) (w 0x21d408dc24510e5 0x21c4358019039b 0x21c08d886a8033 0x13cc5bc88868237)) (q (w 0x13ac08d887503a3 0x220462b818d0a6e 0x1f044f58885098a 0x21ac00c87e5036e) (w 0x220c3a68721010e 0x3d4063411b9576 0x205450386ba818f 0x2aec043886b002e)))) (q (q (q (w 0x31c43987c1153a 0x21c44f58885098a 0x13e02781c0844b 0x33ac44381e10d75) (w 0x5641e6845f0c16 0x3a407182250002 0x21ec315886d10fa 0x315c043886b0062)) (q (w 0x263c4c08abb1106 0x1304261811b0e8a 0x643f280c70f2e 0x21c44f58885098a) (w 0x13cc5ad88868003 0x21c435800109d6 0x742000c0190fca 0x31e043886b09d6))) (q (q (w 0x21c43586a112b1 0xbcc27d814c81d3 0x16cc32380b90cae 0x18ac154886d10fa) (w 0x64043803110f6 0x263c4c08747130a 0x14cc4f588850e8a 0x220c62b874d0e42)) (q (w 0x136c02741c19576 0x68c0d687c10ef2 0x31dc43980470f2e 0x1a843eb80e9178e) (w 0x14cc20e81c1110e 0xaa400080c70a6e 0xccc55d888318ae 0x21c43580190fca))))) (q (q (q (q (w 0x21c408d874d0e42 0x21c4358881039a 0x11e0308bc28003 0x11c40a80ff0565) (w 0x21c419988810522 0x211c50388590b02 0x18ac62b86410b0e 0x220c018887b0002)) (q (w 0x21ac00c87e51576 0x182c6414001810e 0x16d412a86550cd2 0x26043cb860101ce) (w 0x74c64c82e9130a 0x226c5be87470e8a 0x16dc443864103c2 0xa443f286ed029e))) (q (q (w 0x21ec315880b02fa 0x220c37288850062 0x21cc043886b0d6a 0x2aec00088770036) (w 0x6600088771992 0x2a14439401b8726 0xcd433c85d918ee 0x226c00c88750a1a)) (q (w 0x21ac35a801b110e 0x21c40008877010e 0xffc218897c8003 0x1a8c104851118ee) (w 0x444040198932 0xffc29f8c4a8003 0x220433e8873048e 0x221433f8887066a)))) (q (q (q (w 0x455d88830dca 0x21ca00dc08710d6 0x150433c85d907fe 0x19fc44383350036) (w 0x1b9444288810cfa 0x220c000808710d6 0x35d4440401b9576 0x6c43980010cfa)) (q (w 0xdec2d08c24809f 0x150c63b867510e2 0x21cc1bb804f0a22 0x226c64c83350062) (w 0x220433e867f110e 0x220c00086e5110a 0x21c435801b1576 0x64438401b9992))) (q (q (w 0x221c44d801b10e6 0x220c37288850cfe 0x19f4043886b1576 0x201c43b40198002) (w 0x2aec44180010032 0x6655d84450003 0x2aec44180010bad 0x6f40148d1a8037)) (q (w 0x299430382aa8053 0xc63b587670dce 0xa43f28983064a 0x7a4117820501c2) (w 0x28bc4d780691b2e 0xb1443582910bae 0x315c00088690c5e 0x2aec44189eb110a)))))) (q (q (q (q (q (w 0x21dc015887509e6 0x2ea2014c0190b42 0x349410e838106fe 0xa4401e8d97045e) (w 0x1a44d785a10002 0x6401485d7007b 0x21a401582c510d6 0x220455d88830002)) (q (w 0x221a014c87110e6 0x9e2015c0291456 0x2334435404f8d42 0x4405804f010f) (w 0x6c01488870032 0x221443b84c50f82 0x220455d888313d6 0xae015801a818f))) (q (q (w 0xac43586a1185d 0xa444380190fca 0x234401e402b8036 0x182c4c488730b6a) (w 0x13c3e08709032a 0x18bc40582910d42 0xa4443801918ae 0x116c4f588850d16)) (q (w 0x31c00d8abb1106 0x443480eb10e2 0x21c43b802b09ea 0x220455d88830002) (w 0xa612b8b1a8033 0x6443a877b0035 0x220c00080868033 0x40f3401b9576)))) (q (q (q (w 0x332454988708003 0x6400d80010f2e 0xf7c59f40019102 0x6e2888ae08033) (w 0x2015c61f1205 0x28f4664403d903e 0x415f8892809f 0x20946648c4903c2)) (q (w 0x1a3445789210cfa 0x26ea043c02b124a 0x298c00040c78a0e 0xb1c1a9889281d3) (w 0x208dc82510aa 0x1a5c08d414f85aa 0x1a4434588af124a 0x21e4128087122e))) (q (q (w 0x240c269863f11dd 0x1a1433f8917124a 0x19f44908087124e 0x46e16487a4810f) (w 0x6b621e858f10cd 0x46a0e0c43d19a1 0x2494345834f1442 0x70208dc0870056)) (q (w 0x1cec5b383f30a86 0x16845be8c5904aa 0x209466482911942 0x226c2b180871242) (w 0x249c33e811b1126 0x249434589170cfe 0x23ba043c8ef0056 0x2484043891b035a))))) (q (q (q (q (w 0x19fc3458927122e 0xae412802b124a 0xae0158beb115d 0x244a043c30d0001) (w 0x36208dc18b0d16 0x169c00740c5818a 0x121457a40d99336 0x1f2c26289128383)) (q (w 0x7462ea826c839b 0x2d620f3c3370601 0x134420641e98a3a 0x8960298bec8413) (w 0x90652b8adf14b5 0x17c0968d8b121d 0x6e60dc8186848b 0x91e26b84cb1775))) (q (q (w 0x292c293826b13a5 0xda4170824b077a 0xa4441789c706ce 0x1fc2125c59d0d62) (w 0x92c168425789ea 0x92e52b8ab314b6 0x1e8431d89a917cd 0x296c120824b04bf)) (q (w 0x39c5a987f08497 0x2dc0ac426d81c2 0x2a40248605022e 0x1c5c29386d314ca) (w 0x25e4207876b0ece 0x1fc418d8cc51682 0x6dc3438c191316 0x1f2c136868109e6)))) (q (q (q (w 0x241c48589051212 0xa44252818d0c66 0x271c23d882f093e 0x2ab410686470cbe) (w 0x185c358829d0b3a 0x1ac45fc849f1206 0x180467985f884db 0x17a452285c884f3)) (q (w 0x75a141c433077a 0x103c1b1828f0666 0x179c1e785c904aa 0x52c13c82830bfe) (w 0x1ac44e384a504da 0xa442e886510cbe 0x34bc2ce8617053a 0x271c24f82911af6))) (q (q (w 0x80c293426d8d62 0x2a8a147c00300aa 0x127c125824104da 0x9b63588a5705a2) (w 0xbce358849f1229 0xc04159817903ad 0x8745be833516ee 0x5e6252806700aa)) (q (w 0xa3c20b83f30789 0x149c12986690b92 0x2e0c2ff826f02f2 0x167441782910506) (w 0x185c35889c717f2 0x2f1c0eb417988d2 0x80c1b18dcd0602 0x35ea137c441065e))))))) (q (q (q (q (q (q (w 0x149c137824f16fa 0x18042fc83bd0bb6 0x1854179861702f2 0x127c41789c704da) (w 0x167416884a50522 0x1ac4125824114ae 0x5e6120825f053a 0xba418581cd16ad)) (q (w 0x5e4559424b9226 0x27ea12fca5b02f3 0x257a136c5171472 0x11ca137c25f057e) (w 0x13444ee42838a2e 0xb461cc83c0851f 0x7d42ae89db1a45 0x266400042f3854e))) (q (q (w 0x2e5a137c26f061b 0xa9c016846707ea 0x8f410b82e6805b 0x2f4078878485cf) (w 0x25c453781d6866f 0x352c4af435383ea 0x236a1b7c30d04be 0x25844a785810b2e)) (q (w 0x188c23e86df09ea 0xdde03489311242 0x31cc0a38b9d0e85 0x243c250837701fa) (w 0x71c03487870fb2 0xdbc6c8895f039e 0x23ec12f895f061a 0x35ca1b7c26f113e)))) (q (q (q (w 0x1a4c569437784be 0x301c1ee8abd0e86 0x352a1bfc0fd092a 0x1adc3dd87d919f2) (w 0x24c423e88390cbe 0xdfc49086df12c2 0x1284487437f92be 0x3e40778743048a)) (q (w 0x1ec41bf89631406 0x227c47d825f06ee 0x916186836f04de 0x12846368d8b024d) (w 0x6f407a890f06df 0x1ec44cc814e86ef 0x227c1bb895f06ff 0x23ec12f82450ffe))) (q (q (w 0x16542cb424584de 0x32fc077874286ef 0x74c66d890f06de 0x9bc44f824506fe) (w 0x9be12f895f11f6 0x11c37e89790b91 0x332414885a1182e 0x2cba1b7c43d0d6a)) (q (w 0x17221bfc7b7130a 0x12341b7438d87ee 0x18ac48d43938dca 0xa2c4e643998c5a) (w 0x1841bb8d04877b 0xdf41e780030b42 0xf36240890286fb 0xe4c21e837d1991))))) (q (q (q (q (w 0x25e402385c886fb 0x1b9414885a11942 0x9bc1be8cc90d6a 0xdc01a82ae808f) (w 0x2df41bf872c86fb 0x2e0c3d4825519de 0x1e3417c86230b92 0x189c00082d50f6a)) (q (w 0x20bc67b8a930dca 0x16d465d85cb0b42 0x1ad466482911942 0x45c564890286ff) (w 0x19fc331876b0da6 0x2cc48a831b0c8e 0xa9c5be89f90092 0xa4412982551476))) (q (q (w 0x1ad4372891302fa 0x20bc214818d079a 0x17220beca3f0732 0xb54000817d0c4a) (w 0x32842e5837f0f46 0xa442d08a931976 0x9bc35a86e51992 0x177c1ba83c082fb)) (q (w 0xf021bfc10b0206 0x2cfc007801306e6 0x1234453837f0a56 0x2b042958b3e86ff) (w 0xdfa1c9c48d0206 0x309a1bfc43d187a 0x229c1ef8bb50a0a 0x1ad40be837f1042)))) (q (q (q (w 0x1a620bec04704de 0x1684417437f8b1e 0x116431380da87bb 0x208445484d106f6) (w 0x36e24680110e96 0x163c2fe8ac70bcd 0x8cc14589cd0b8e 0xf3c21e86b5121a)) (q (w 0x42c08183d087bf 0x36e06d83df87be 0x3322147c499051d 0x24242c783bd167a) (w 0xf9635a80ab051e 0x2e7a1bbc3771991 0xd41bb89090932 0x10f41f283d10086))) (q (q (w 0x14bc5ef810e86ef 0xa3c0b881d30156 0x126454284d115b6 0xf961e983cf0d6a) (w 0x17da1fac8c91991 0xee41f983bd16ce 0x30f41e243b9879e 0x10f435a85430772)) (q (w 0x4c40a743b987ea 0xd43d183b907eb 0x158c35a80f90086 0xfd635a83f48773) (w 0x2cbc3ad8a290b5d 0x19a417489150cfe 0x2394662854306c6 0xfd465083bd0b6a)))))) (q (q (q (q (q (w 0x332414885a10b7e 0xeac07787a3079a 0xddc2b183b907a2 0x244c1e7843d0d6a) (w 0xf9441086e507ca 0xef459085e686ef 0x168451a8c811976 0x33241e786b50522)) (q (w 0x14ba1dcc3771042 0x2a1426881711406 0xf4c06d83770772 0x1ad4023817d079e) (w 0xb543d0404784de 0x53a0bec00101b7 0x189c00043778c4e 0x74c1bb87a08773))) (q (q (w 0x18341278cc487cb 0x164456b820f06ce 0x4c40be43f58522 0x207413786b507ca) (w 0x1d3c38a4131808e 0x2af40958127017e 0x30043be88eb01c2 0x1dac25f84c70dae)) (q (w 0x140433f89731322 0xcd411f87ef1202 0x230c18d8cc50666 0x18b437288ff11ee) (w 0x33a43e48531137e 0x1ad440e827f05d2 0x23bc1f28131009e 0x13e023826f0d6a)))) (q (q (q (w 0x2b942a981c115a1 0x4c635a83e5090a 0x13a0a7c0a3029d 0x13e023826f0262) (w 0x337a023c04711da 0x36042c885971a72 0x9bc6a5881d07ea 0x11ec5fa8bfe8263)) (q (w 0x9fe2628cfe82fb 0x4c647681310771 0xf9631382d30001 0x1b1c5ff831b0f39) (w 0x18a430f88ff0f76 0x1f240de87ef09f2 0x235448043f5838e 0x4c4313800107ea))) (q (q (w 0x23b402388f104de 0x1b1c30f88fe8263 0xc6c19a890109f2 0x1f240de87ef11e2) (w 0x38415943f7838e 0x13d452e860b0e12 0x23d431588ef17fe 0xdc21fec4c50d16)) (q (w 0x122c07e8a27188a 0x187c1fe88fe87ff 0xfdc1fa890107fe 0x1fbc47a862b11e2) (w 0xee40e387c9037a 0xee447643f591da 0x118c226815887ef 0x5c4778b1f08c2))))) (q (q (q (q (w 0x38469980fd01ea 0x352c1fb43fd91ee 0xcd4350836687ff 0xff46408300882f) (w 0x131426089810f92 0x19043a487450986 0x2404345862b103a 0x188c6ad43fd85d2)) (q (w 0x289c5ff83fd0837 0xa4447a8361140a 0x207442488ff03c2 0x16f432589f287fb) (w 0x106c320408b8116 0x1d9c0658a2902fa 0x13e436386650f92 0xff418d83330fde))) (q (q (w 0xffc0f089010c8e 0x212447f868b07ee 0x4c447a862b07ea 0x23c440e826f11da) (w 0x36e1fb80db008e 0xd842fd844103ad 0xca438381690522 0x8c42c086eb05ba)) (q (w 0x16d418d82610abe 0x16ac17482fb05da 0x1d5c4c48a710b96 0x1a14314834f0ec2) (w 0x52c3238483022a 0x1cac01941318346 0xbb43a285cf1762 0x1d2432083e105f6)))) (q (q (q (w 0x24642aa858309d2 0x1a1431488cb1236 0x13dc27784f30c8e 0x1fb41a983608067) (w 0x31e45aa82b30206 0xc6c2e78bc482fb 0xf8417d82ed0e8a 0x1d24320855502fa)) (q (w 0x1fac3fc87f709d2 0xcc5aa814f132a 0x16841ee8a3f0c4a 0x45434286290522) (w 0x13e40d186470906 0xaa4279856d09de 0x53e16e8a988067 0xaa413781310066))) (q (q (w 0x197c00080db008e 0x4c632f814e8067 0x2d54543830b0f99 0x28ec1da8478829f) (w 0x1fb466283510206 0x31e4185897102fa 0x5f62758b1f0f72 0x2d540a781b70f99)) (q (w 0xa442d083dd02fa 0x9bc27c84f30262 0x45432f80db008e 0xc2c0db8a868263) (w 0x1f442c1855e829f 0x61a0bec7d30faa 0x1d844c48a7104c2 0x61e32381991756))))))))) (q (q (q (q (q (q (q (q (w 0x53c4ca87fb1415 0x168451f862502fa 0x120c0c380010522 0x7861a786290d0a) (w 0x1fec2af86250fc5 0xa045fe42618002 0x2194c333029e 0xca40be43518c4a)) (q (w 0x61c13083510002 0x1a14241834f0c52 0x53c09c8af882fb 0x16242af43298666) (w 0xca43ea87bf0fa2 0x5f45e9895d14c6 0x784130833306a2 0xd3c0198131030e))) (q (q (w 0x18a400080db04de 0x1efa019c4830d0a 0x4c601984c505ba 0x189c18588210651) (w 0x4c6000826f0262 0x53c0bec6270f95 0xcc26281310522 0x27ca098c26f0002)) (q (w 0x2c0c6218323064e 0x16bc2c184ff0e8e 0x168451f89090aaa 0x189448382dd10a6) (w 0x242c241868501ce 0x2a520a7c4f9118e 0x242438b85830206 0x168451f897118f2)))) (q (q (q (w 0x120c16e890710a6 0x189431389030616 0x189c3f884f9029e 0x1314260813102fa) (w 0x36c13780330986 0xce0008b810002 0x263c39080b916fd 0x1d143a6814d130a)) (q (w 0x190417d82ed0e8e 0x1a14314847d0e92 0x86a098c4c50c8e 0xfc453c87850d26) (w 0x7e45cd414d892a 0xaa4500814c829f 0xad458b874b092a 0x324093414d81fa))) (q (q (w 0x5320c3c18d17ba 0x2c5c4868a63029e 0x29c20a6c0fd0e96 0x191c3428629151a) (w 0x784313896c83c3 0x9860008afd029a 0x275c09381c702f9 0x10040c38261098a)) (q (w 0x457e814d163e 0x77c5a5417d8cbe 0x1f2c0e386250616 0x425f84c513ae) (w 0x1e0c6318776830f 0x1d9c3f18a29033a 0xacc18d86651606 0x18a40ef8c710c4a))))) (q (q (q (q (w 0x197c58f86470d0a 0x6543e84261831a 0x1d22176c7e30b12 0x179a17dcb03169a) (w 0x9cc55a8419131a 0xa417d85810bf6 0xa5422080a7014a 0x334064812117ba)) (q (w 0x61c0f0818d04c2 0x2c7c0be847b0942 0x457e814d0cbe 0x11c06d826f16a6) (w 0x47446b402984be 0xab453181f506c2 0x365c0348207045e 0x29e14885a11b2a))) (q (q (w 0x241c4298a2918c5 0x1f2a090c5370e3e 0x1894090817d898a 0x1a14314862712da) (w 0x92a090c65f163e 0x4820c3c47d0c4e 0x3d40a6818d038e 0x2fbc23d875683c3)) (q (w 0x1f343a884c5032a 0x92e18582e90fe6 0x1d2431282ed0e0d 0x61c5ee8bb902fa) (w 0xba4185824b08fa 0x3bc07c86470d0a 0x61e32f80f5163e 0x4841b0829517b9)))) (q (q (q (w 0x1c5cd81f9198a 0x48631380f50b5a 0x330c32b81b912e5 0x1c2c38889850ed2) (w 0x191c34286291492 0x22dc2b68a0a8373 0x163c1e283890372 0x7fc10d843300be)) (q (w 0x8d411c84e11386 0x2d0c0af8cb30972 0x227401682a7097e 0x52c5b686250192) (w 0x61c313896d0242 0x3bc58f80a703c2 0xa407080f501f2 0xcc5c08afd029a))) (q (q (w 0x9bc12f834f0d0a 0x406d80470552 0x189c48240298cbe 0xce2d08d46805b) (w 0xb2053c02d0001 0xa600080470052 0xd8c4fc8b331829 0xb40518b0e805b)) (q (w 0xcd461d8bdf1602 0x2c3a051c829126e 0x81c1848cc50d42 0x3260f28a630426) (w 0x1cd437885bb0461 0x15a42b584090ba6 0x195c5b886090c92 0x1d144c2872b0cb6)))))) (q (q (q (q (q (w 0x1a2c32084c50e8e 0x1a543ee894d0d92 0x256c474885112d2 0x96c57b82070192) (w 0x8140f28a63198a 0xc2418582e90146 0x2c0442289c28147 0xb2051c3090146)) (q (w 0x1a845ef8b0112ba 0xa405189e1066a 0x1884000804704de 0xb66a580298002) (w 0x165c10783b30af5 0xb42d0815104f2 0x36c6628af90b8a 0xcc4195826f0d56))) (q (q (w 0x3261ee8d4a8147 0xcc40648b2b0145 0x28e01480db04de 0x1aac05189f90059) (w 0xa041b140a384de 0x3fc1ed8bcc8243 0x15456681d70c3e 0x17446cb8caf0d12)) (q (w 0xd541038d4d0bba 0xa0401685a11692 0x28c1898b2b0606 0xa414e80db008e) (w 0x9bc064826f0d56 0x3392016c02901b6 0x26c3d140a38986 0x36e28d8b0c8193)))) (q (q (q (w 0x2bda0a6c34515ed 0x9bc45d41518662 0x1e3c0db878c830f 0x14ec29e84f5098a) (w 0x69c20541b9831a 0x7e6659815e83c3 0x23b20ffc6191209 0x132c0044213966a)) (q (w 0x10f42f0423189ae 0x96e18281668497 0x1d8c0ba81110405 0x10c1cd83b5050e) (w 0x15ec51b8297146a 0x185c10786450956 0x296c2c68cab0c36 0x412f8ca48223))) (q (q (w 0x32ac04d81110c36 0x1ac445641118c32 0x44630c8a5b0222 0x186400082cd0191) (w 0x44665581110c36 0x35f20bac2550b91 0x344c206426189da 0x186454142738012)) (q (w 0x2acc15c811084f3 0x2f8c3588a5a852f 0xa5c45687a31042 0x296c2558aea85db) (w 0x1b9c15582050c2e 0x25d407583250ed6 0x13cc34082ed0fe2 0x240c31c8279155e))))) (q (q (q (q (w 0x310448286151226 0x1e8c2c98297115a 0xa6608880010532 0x238c38b8c231971) (w 0xaae2c98497183a 0x71c155861b0531 0xa6614b88ad0f46 0x263c40485cb0c85)) (q (w 0x186c000852d0eaa 0x1f2c4818279155e 0x241430a89130532 0x164c14b88ad1882) (w 0x2bac52d42798f46 0x1e8c4568279092e 0x1ac43d84279852e 0x9e630c8278852f))) (q (q (w 0x9e430d8da50001 0x3dc5b742798222 0xaae5898a968533 0x1f6216bc2d71025) (w 0x1e422342ed8342 0x4ee001813b02c2 0x9e455982bd0221 0x58612f88ac8223)) (q (w 0x317213cc25f1155 0x11ca181c46f196a 0xe0469243298202 0xd4e26e8c288663) (w 0x234a185c30b0001 0x25421aac4db090e 0x148c04943b38a46 0xa661ca82988127)))) (q (q (q (w 0x1b21e2c58f18a1 0x2c72036c0a5003a 0x14845d740a58b1e 0xf5c28b869c87b7) (w 0x35e06b825a87bb 0x82624e80cf0411 0x1e8a12dc6ab0621 0x25b447683cd1526)) (q (w 0xf3607d8b8a8623 0x218ac3150001 0x25bc00041ef83de 0xbfe17f800087eb) (w 0x2184c3090001 0xa9c00040d181a2 0xff64c98000854f 0x21ffc9710001))) (q (q (w 0xa7406f40d381a6 0x306060800081bf 0x205ec0bd0001 0x7d400040cd819a) (w 0xc6614e831883eb 0x2183c3070001 0xa7410041fb83f6 0x80e14e82028403)) (q (w 0x20fec29d03f9 0xc1400042a5854a 0x10265838000860b 0x2cc2206ca690001) (w 0x2d440004419853a 0x10be5c680008837 0x221acbb70001 0x2d2c000427584ea))))))) (q (q (q (q (q (q (w 0x111e5f78000888b 0x2224cc4f0001 0x212c00043f187e2 0x117e4de800088ab) (w 0x2233ccb70001 0x342400043418682 0x10a6214800088d3 0x2240c85f0001)) (q (w 0x345c000449793fa 0x129614e8b82893f 0x20e2c1c50001 0xa746d9446d88da) (w 0x12ae4d58000853b 0x2263cbb90001 0x2e6c00044d39702 0x13b65fb800089d3))) (q (q (w 0x2179c2f30001 0x314000414f829e 0xcde19b8000818b 0x2019c0330001) (w 0x444484400181ae 0x60c1e440d79222 0x74c21e86b503ba 0x245c02789028307)) (q (w 0x13be30c80c883bb 0x77608a81dd1246 0x19fc31489b11795 0x1096212887e89ef) (w 0x13ee1828ab10681 0x1c0a27fc497198d 0x23142964527891a 0x35b2294c681098a)))) (q (q (q (w 0x74c22345339852 0x1506243897e888f 0x8242afcd630f35 0x157a104c6190772) (w 0x204c10483d1017e 0xee430c828f173a 0xf7c1374209891a 0x1092002c011000a)) (q (w 0xf7e2468b25157e 0x284c372836f04dd 0x18642468b9d008e 0x44002839286df) (w 0x358c3d9400586de 0x186405f82cf06df 0xee41c9828f0412 0xee21c9c0050022))) (q (q (w 0x14104855f859e 0x284c552836e8413 0x2e7430c83b90412 0x8261c98005091a) (w 0x2842f985e30d71 0x152c2a683cb03aa 0x75435c854e8a97 0x152c21e843f0bc6)) (q (w 0x940a08239012e 0x116428284bd003e 0x2a941c0861f0012 0x261c00386190d66) (w 0x14453848d173a 0x1e7a00fc2090726 0x284c16d89ad14f2 0xaa400f87230c32))))) (q (q (q (q (w 0xe4c002848d173a 0x158c6238758800b 0x164538209000a 0x186400fc2bf1295) (w 0xee40028c471132 0x2262012c8a70eb2 0xee430c8005003e 0xf0c01a8742803f)) (q (w 0x2e2c1cd83df0156 0xdec147801f0ee6 0x7e24680250862 0x961ce8bc908e9) (w 0x2a9405f8ae906e9 0x2ba41e84035822a 0x75608a8aa5017e 0x7541dc80050ae5))) (q (q (w 0x1234218837b004a 0x18640028d9d051e 0xdec01281d50772 0x96147848d0862) (w 0xa740b984bd0011 0x5ce01288a7160a 0x186421e857312bd 0x6423a41d58a9a)) (q (w 0x229c06c810d0a56 0x940028019891a 0x265c2958012821b 0x826012848d0156) (w 0x143c1dc817303a9 0x142468209021a 0x186408c85a4821b 0x1d0c1b98475192a)))) (q (q (q (w 0x188c24680d9006a 0x2fc55280250ac6 0x7e00f811515d2 0x643a1843d1999) (w 0x43461480c301b2 0x94002848d003e 0x1452387528033 0xee422c83810c32)) (q (w 0x1234012801901b2 0x11cc05784bc800b 0x229c00280130a0a 0x2ae2002c48d004a) (w 0x4c2468011167e 0x6600284d10992 0x134426488a71775 0x30f41e0401f800a))) (q (q (w 0x2ed4004837506e6 0x7c21e88a7001e 0x1426484d10032 0x84c4884005891a) (w 0x7e1ce8bbe8033 0x168411781f50e2e 0x1a419b890f0522 0x145c3394025892a)) (q (w 0xebc1dd846e81b3 0x13442648b62821b 0x22b400288aa8233 0x7560fc816682e7) (w 0x18f2036c44300d9 0x7e61e783d709ce 0x34f2090c6a10241 0x70c236420993f2)))))) (q (q (q (q (q (w 0x84e06881288387 0x8e63e182f91145 0xa7615f82cf1111 0x23621c9c2bf1145) (w 0x109c16843af927a 0x10cc6e442d1801e 0xb7438342d185a2 0x24d433f89368777)) (q (w 0x1a14345896887a3 0x85c4fc43d187a2 0x1a845e843df8d42 0x10c616a879e884f) (w 0x208a236ca1d0ce9 0x12364c7898109e6 0x30b2098c4f30261 0x13e449744e78d3e))) (q (q (w 0x143e26d8bce8a0b 0x14ae02680fb0245 0x243c5498dbf0031 0xd8a00cc64d0c3e) (w 0xaf400c454b9b46 0x6630f88ed13de 0x15363cd82cf15f9 0x15a619a802d1ad1)) (q (w 0x107410784a50c01 0x6e42c087b11a9e 0x1da4390847d1606 0x1e34562867f12e6) (w 0x12963c986290d8e 0x83c3d08a410a91 0x184099456d9a9e 0x4ce3c98a410f3e)))) (q (q (q (w 0x83c23a8afb0f55 0x2e740998205055a 0x15b4581847b0f42 0x27641dc84a50f4a) (w 0x1cbc3d487930656 0x1e9c27c89730ece 0xc6c199878f009e 0x18a42b487b50cfe)) (q (w 0xee2195c3350f6e 0x18643d9832b1b36 0x1834128883e8657 0x83c3c68a350a92) (w 0x16043ca8d4f0d8e 0x11f435b86410052 0x1ecc3d087b50a62 0x12963db86330cfa))) (q (q (w 0x1ecc252804f0f4d 0x2d043b38a29052e 0x19f43da87b70a02 0xab459b856a809f) (w 0x352c3978133040a 0x13e44b980290ece 0x142438b9d0f4e 0x18a43d2867d0f42)) (q (w 0x13c14b87b31a9e 0x33141ab835906b6 0x1ed4195831b0f26 0x1edc199878f0ad2) (w 0x1ea43d58555066a 0xf142f583c08267 0xe6c35b82ad0b1e 0x1424389b908ca))))) (q (q (q (q (w 0x1e9414b81330f42 0xd5c1ac835b009e 0x1e4c662831b0656 0x15a4199878f066a) (w 0x13e2a687a30c46 0x4ce2bb870f0af5 0xa5e489868d1159 0x236281808d02dd)) (q (w 0xf0a195cb6b0cc9 0x8bc38343579b9a 0xd661638706845f 0x53a1e1c3b91121) (w 0xdfc3a1414f8612 0xb1c1e1417b82f6 0x24221bfc7070052 0x1c7c51486410c56))) (q (q (w 0x3f450143c38d16 0x7ee0fd84e8878b 0x921e1c3c30a6d 0x9647d83b906a2) (w 0xd440fa89fb177d 0x1a42d08d951446 0x944768337092a 0x2aac1bf8be50772)) (q (w 0xcde3118910804b 0x11d21bfc0fd162d 0x23f450b846593f6 0x129650980fb107a) (w 0x140e07880fb1425 0x2aaa012cab30049 0x3cc6a245499566 0x1c5c60184ad01e7)))) (q (q (q (w 0x13cc581456988b6 0xee42b4456b88fa 0x2e4a2b4c025037a 0xee40f782f30522) (w 0xa9c0f1802508b6 0xee407682b685e7 0x24142b58914856f 0x2a1c5e0831b1062)) (q (w 0x2d7c1da83bf06c2 0x134c1a88123024e 0xee44f780ed056e 0x116c0de85690016) (w 0x3b617982a7004a 0x241448a81310f95 0xe1c09c88311216 0x17d42f985ed0be2))) (q (q (w 0x27bc26986b715f2 0x9408a81db069e 0x3d41dc81bd06ca 0x10241968b930246) (w 0x6f4076814f03f6 0x2aac15381e305e6 0x4c601e890e81db 0xee415381e3038e)) (q (w 0x1c1c0f783de8273 0xa427a8b910b12 0xf40c681bd0fe2 0x940f1845b121e) (w 0x134c0e689070d16 0x9422d896d120a 0xa9c0f1845f0272 0x15241a889ef0772)))))))) (q (q (q (q (q (q (w 0x53e12b89048273 0x300c09680210e85 0x223c16388fc83c7 0x95e57f891083f7) (w 0x191c15bc68114e1 0x2c7c0e682b685e7 0x3ac01842b78c8e 0x1fc44488983064a)) (q (w 0x365c1dc8031840a 0x9422d8b1f0582 0xfdc56f80ed014e 0x95a076c139061a) (w 0x2b7c07687070772 0xa9c110830d07ee 0xa455540ed8272 0xc341fb8adf01da))) (q (q (w 0x9423e8aaa81db 0xee44b6413995be 0x116c07681391266 0xc341fb8adf004a) (w 0x111c5af40ed885e 0x277c1fb8351094e 0x3b40e986b506d2 0x14ba076c2a7061a)) (q (w 0xee401e813983f2 0x9422d81130022 0x129c0e9830b010e 0x44e35a84b712aa) (w 0x44c0fccae30385 0x300c076812704de 0x44e1fb84a703a6 0xc24074832f17a1)))) (q (q (q (w 0x209a12bcae301da 0x6443c0432f92da 0x6465ee87f50f9e 0x95e12b81130489) (w 0x4b40328a57101d 0x18e415b436588f6 0x224448a8435032a 0x12b409642b78f96)) (q (w 0x365c1dc80630c9e 0xe1e0e7802508b6 0x7ea15bc45b056d 0x1c1c15b8619098e) (w 0x29c18d8365070e 0x9d420684e3048a 0xc2c0128ae301d2 0x44c076808709a6))) (q (q (w 0x2660e7809904ae 0xcb41b382810489 0xc240de8ae301d2 0x5f20fdc11301da) (w 0xba45ab82758772 0x11f404384d30616 0x3ac60242b7804a 0x22943ee8803098a)) (q (w 0x116c58f847d056e 0x134c18582e9004a 0x95c053808707a2 0x44c04c81fb0322) (w 0x116c5d080ed0616 0xc945194099804a 0x22843ed89670323 0x9404c88011266))))) (q (q (q (q (w 0x21c269830b05d2 0x7ec12b811301da 0x266089824502f2 0xc320bcc113014d) (w 0x1f6a0fdc0990d42 0x259c40088a10322 0xba401282450d62 0x3b404384d30616)) (q (w 0x7ec0bc80990226 0x1f0c13f87e68323 0x91668c847d058e 0x35045ee8031070d) (w 0x77c0be80e1180a 0x1adc12287070772 0x64431d862d08fa 0x116c0bc81fb163e))) (q (q (w 0x134c18582e9004a 0xd7c33e8113010e 0x2422018c0ed0132 0x172c1c485650416) (w 0x1d544c0848d08c2 0x3843a486570b02 0x116c1dc855d02fa 0xbfc184830b05d2)) (q (w 0xc404c867d0226 0x134c31d84f30c8e 0x9423e80ed010e 0xb1c1a888968063) (w 0x11f417487490b12 0xc2c018870704ea 0x94076808709a6 0xee452c80988063)))) (q (q (q (w 0x243a018c0311556 0xc404c89150d42 0xc608980a70772 0x45404cc0c91221) (w 0xa401840ed8062 0x243a018c3b901da 0x45457480d10852 0x4e2076c03103a6)) (q (w 0x278c4df8955096e 0x197c4f886b50386 0x4545748a0f08b6 0x224400c81d30a62) (w 0xc4068802501da 0x3b4098891481db 0x454574803101a2 0x6f411240ed83a6))) (q (q (w 0xc401489e48227 0x1c1c1208b090482 0xf0a098c03101a2 0x134c0e68583032a) (w 0xc443f8814f0236 0x275c48289ef120e 0x283c012845b13ca 0xd44076856301a2)) (q (w 0x288c1528b930482 0x2ba401880690b42 0x61c0198291022a 0xc2012c131069e) (w 0x96012803393c6 0x1c1a076c2111b2d 0x3b41ac405180a2 0x20ec44889f10066)))))) (q (q (q (q (w 0x3441f880d71212 0x14a2012c0250062 0x10dc377403189f2 0x131432d403389ae) (w 0x27ec44740d785f2 0x1d4c3a58a7881db 0x11d469480ec8237 0x31cc08d800d01f6)) (q (w 0x4c615f802481db 0x31cc22d8241094a 0x8ac383413981da 0x5f634588fe82f3) (w 0x125422d869302f5 0x6461f685fc82f7 0xd9c15980fd03ad 0x77e16487a68387))) (q (q (w 0x22540888933004a 0xcd444a82bf066a 0x175433a81111266 0x14ac50941fb8d42) (w 0x3dc6078a0f0836 0x8ae14582588417 0x257415882070609 0x95e1dc87f0848b)) (q (w 0x344c0c0427594be 0x9d457e41818a46 0x2acc3d94275833e 0x1f441f81d484ff) (w 0x1fc20eac235062a 0x127c152c7cb0326 0xade11981ef0772 0x64c3f689cf08a9)))) (q (w 0x2c8407789f5031a 0x26b413a8a5f056e 0x1f2a163cafd069e 0x1a6c64241c5838a) (w 0x1d0c3e383d50526 0x2ff80c6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544757999005658408721193205812),(2,123709488275657),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,139103321989175),(13,77380661380305078804144288),(14,7674638256168252850309),(15,4706083593995028985776417889378436),(17,972885831676248197),(18,12953264180),(20,106115153993780),(21,117656402206806),(22,1144053406526529657),(24,314474552489378214395135647773),(25,633898146196749701958205677721),(26,66498779297112941655138438),(29,122607224676495),(30,9408924951215812640820),(31,67102725648525156399890567),(35,123708011634809),(39,860288144343244824),(40,84121834545192),(53,1843241),(54,40047557410410626946114397745225777286),(55,900812294652559497),(56,4685909879624235917343),(58,386578382959305066761281567924922548912145),(59,1044962119425335471),(67,139101174472756),(68,1148541614736023735),(69,284361451966139990237968532103827833379166192817807375),(70,708140088780875086135868735505),(73,77076658808251026444042385),(76,116560514449432),(77,136903426236569),(79,62870046294216368882516103),(81,2576175538225075449395465035399212),(82,9408924972110761762992),(83,15033172020),(86,1008926177124515936),(92,7708187197865530131992532612743245),(94,84122639949876),(96,86321663205428),(98,9298118361792853803060),(99,77077323026178108227592345),(100,136903426236440),(102,84122639835188),(104,117108257234996),(105,86321663090740),(107,114852675792881974801506333),(108,1153061708313092311),(109,77077101530108795473338518),(110,7822243731756700311687),(111,7822122130718134927413),(113,103367511432038939214684179),(116,869298643609600052),(118,65289927318492512938655798),(121,7416311780993062305927),(131,9150553421901131186296),(134,584376917737195180433704517769),(136,2040039),(137,7969898769481171411079),(140,8302030245798761463872),(141,65289927048272686871511094),(144,9408924951217691918511),(152,106113140727863),(153,77077581330131986209357958),(156,65289927318514504312094852),(157,326707630253518710233325391745822972084357),(158,628931575443754630663082508435),(159,986374640124461203),(163,959377231817392261),(166,140203236188335),(167,1008922875367514199),(168,127006546518191),(172,262474421489161483201370275844),(176,16711843904),(177,66498779238544706425299091),(182,77379554359460933263442077),(184,72846082657523606574604447),(185,123709488103488),(186,1135037413527748797),(187,67405731857672160349945996),(188,1044926384022028328),(189,69823399088004176815374468),(190,1135017065918177377),(191,557121078272726585324201902213),(192,5172566634569863903951761836179589),(193,596755108982805387624687280264),(194,72846340893926240267346056),(195,1966144),(197,16979599447),(200,77380144857966263704068272),(214,77077913371531360362569890),(218,549700692145365843257385468049),(220,479149643515923986301965296052444880044056),(223,8302007711304795758740),(224,9445746396066402181280),(225,42539839657241080481193717686628221072),(226,64079304128202726594478108),(230,1135023664799686749),(232,77077913371531361771774111),(234,428375616455404435738861903924),(237,548888),(238,7896075758891352981590),(239,1008889887535661111),(240,314474552489441284032781590545),(241,72543518913499502723891346),(243,7121303503895436451997),(244,9408956492909435781240),(247,95119098552372),(250,92919806599220),(252,1085491218207727668),(253,9408924972110694588512),(254,1026915284316102709),(255,16711942240),(256,1026913085091250229),(257,1026915284114505781),(260,77380144821913825104593079),(261,5030569944285406535006995436470324),(265,7969952790685863182388),(266,1040432130981879958),(267,1148524020670759033),(268,819750800968704134),(269,1035923583082487942),(270,1035927981531652230),(272,17047003262),(274,7969898751339229552775),(277,72846488364282292471103628),(279,1044931881580167208),(280,1013431426018943109),(283,9408979020801700765858),(284,9297978754047796494389),(285,631418941572030865646854316182),(286,102266259734690),(288,16711688345),(289,2535600813381616266737337235669021),(290,7010614028955859263540),(291,1080987620459790493),(293,5192893615759762727192692924874888),(299,10603626526),(301,1139543211641413805),(302,108203214755541699262930991),(303,2040001),(304,103367511445551387431854102),(307,4868293345967529398097962876371080),(308,9372026980913873535142),(310,5172559208745083154613084496306308),(311,1966273),(312,7969961814378463568007),(313,65894427121817113412665477),(314,77075772945648489056182296),(316,16711745600),(317,1040449724912951449),(319,83570937200664),(321,1148538315999994006),(324,100615381393543),(326,72845197002109745213046920),(327,1013427027905683604),(331,1135023667215868025),(332,7969961827575354613913),(334,105565331071029),(336,107598382910851810972835861),(338,954849992890654753),(339,103365100077108),(341,8560329700476370624647),(347,428378336686077025937749606433),(352,139654620700759),(355,5172467586068020134549185854939160),(360,72846340902935088521052295),(363,105564055347225),(367,77077913344508114606137545),(371,631407757643099838675059687545),(374,1080949676838232089),(376,16980377696),(377,2576175540340474259280834415018016),(381,32071195498580538706124423652719689816),(382,945824880326294207709663911983),(383,28083328974500488587753002083409756256),(384,869298643609600157),(385,77380661330763833635692744),(386,851275997957562420),(387,139100906020916),(388,106115557072948),(389,106115556941876),(395,9408974489714014150812),(396,9298010295745312423989),(399,14905541226988472623148),(404,999917878961758355),(405,21270224100671354094183299529998286870),(407,304928561910228467320602703053980067921952),(408,4706088545755149238312969694134405),(411,16644874360),(414,860288145685758111),(416,77075441242078467832651828),(420,1148544913472086175),(421,1144019871287582878),(422,9371806280889344049310),(424,1876020),(425,9335025395928023670917),(426,7933059331129169125523),(427,596752993362621062023832731781),(430,1026930677478531177),(437,1148557009375518910),(438,8265145769249180598430),(439,1116998270905679925),(440,1148524020133838998),(441,887298196832829572),(442,896305396087570564),(443,14295179289),(444,999917329072070806),(446,104465886683271),(447,118209782341785),(449,8892362091551219982469),(454,1135037413527888044),(455,1040435979809448071),(456,1468220762757849094),(457,1135007169977983029),(460,126458199482487),(464,1148545463832207567),(465,1148544912465518727),(466,1040450275608289415),(467,963883583378350214),(468,1035941177416278150),(469,1035945575865442438),(471,1144052856703164537),(473,9408771827179080376470),(475,7969898772232433369169),(476,1744948),(477,11275280409),(478,77380144830927622167339181),(482,1148536115432972441),(486,8523364153085175996551),(488,1144052858850648185),(492,114852675792889671651393581),(493,9445881501853313941663),(494,9408875425917187055816),(496,316950433490394291414177030221),(497,106390194929471083827011616),(498,14295179305),(500,1008916275814670423),(501,8560262140434176327816),(503,9445818464106941358256),(504,84122639843380),(506,95118292983860),(510,56825417196149820548546612),(511,846769649215381556),(512,7969898769480768733329),(515,2150170653798176453410861072367660),(516,103363288014900),(517,314474552489441284032781615133),(519,77380624486820780614983845),(520,9445881510102470025350),(523,9408924951217222058144),(524,1135011021691519029),(529,3925388515712633758514657782762701783212589121),(530,1080987620258488521),(531,1148550409084190895),(535,1015860),(536,5608467797629438206005),(546,564567155770944674382266662964),(548,968358592548855860),(551,1801489334743490578),(554,7969714099905276977204),(560,12617996333166656798742),(562,65289927264454266152173700),(563,5608481308422950846488),(564,716158662482223156),(565,37056632180424777868648959363538632844),(566,9445881514498435940514),(571,8191327264457543114887),(576,66497303408946816979468340),(580,977398225181523992),(587,631407152995700067127346233396),(589,1121515616441466934),(591,6420205617060791918644),(597,1080950232232017972),(602,2072728),(617,16912449588),(620,871548477969045273932535685145),(623,1139543210634780829),(626,1135030266232430748),(627,1148550411231813822),(628,846766900167876660),(630,7342628389138921070644),(631,16711606296),(632,1076486767530926248),(635,38388007003778938716274776),(637,42373604926609097886983108837594243124),(638,103367511418528140332621849),(639,631419242253896213419093295156),(641,9150553418602596302968),(642,115457138711701986201788447),(644,77379554476576516424859807),(645,116556890579009),(647,64382863906313925882445969),(658,9150598491986426708088),(659,70126220946838673564442760),(660,314474552489441279634735104029),(662,14020097521897922011165),(665,5030582340612753309935096401281144),(672,1148536116775346377),(677,633902074024950218950148726942),(678,105563317805080),(681,77380144799408472895103136),(684,1040453574143418569),(687,14295179329),(691,1013427027301343385),(693,38388007003775639711572030),(695,1076488417469587590),(696,14093884498192089227295),(697,100065759666229),(698,614090803816416130057866100919),(702,9408924972109151125670),(721,7969961819875954598024),(724,4095636594410358423596),(726,954863736585379972),(728,7969952790685863182469),(740,1135037413527748780),(743,314470321470415540720478142508),(751,7932987261437885997188),(754,1144046262788145329),(755,1144045712428351662),(759,549711271869839665271319838870),(769,2596457950246357384608438959964192),(770,12618009843414641926169),(771,12617996333166656643094),(776,4888645092304779248445423617441966),(777,15385134061506068627506),(795,633901471333153050184327495877),(806,16979787800),(816,68626101373407941757186014586782548055),(819,115457138711697587953852447),(820,9408924967160811716770),(823,2596457951153051749317209468674073),(829,105564056264806),(839,532363184033769196465056374879),(841,1040449724912705683),(845,113260906135695),(850,1157564208629350464),(852,1157557610485874752),(854,7969952812676565639318),(862,6235720159176139391109),(864,1153027620096827559),(865,16980115520),(867,314474553264218049226603929629),(869,15237560108916392214578),(873,3547417),(874,3547421),(875,3547423),(876,1135026966690889852),(877,32039854998555396720312336),(880,869295344940499094),(881,3416373),(882,139103321989303),(884,972895730502197383),(889,1148557009375387855),(890,3252551),(891,14794766178158820032578),(892,3318097),(893,14610298737421724516418),(895,129661795582611912733114394),(896,8264708851355110064152),(898,1044958820420599941),(899,1376296),(902,140200014872726),(904,3514711),(906,109960961769604),(907,116558031536260),(908,954852191243387012),(912,3514721),(913,864771401797632064),(915,3416421),(916,3449189),(917,3383655),(919,3449191),(920,1153061708514517182),(921,9445818460256972906672),(923,1134987379439861884),(927,53199193175658590463164552),(928,1143994578694602878),(929,131951194325124),(932,38388007003775639376035900),(937,819735405523927094),(944,21270224100671354684636769964616515616),(954,657604719426961424),(968,13208413748962578186278),(974,118210252169369),(975,684627416702812184),(983,72846340934460285912662212),(989,38388006895680449608409117),(990,1117012568181407864),(995,1008886589873487968),(1003,1148550410023739551),(1007,1116998271979683864),(1014,711649014467035166),(1022,1148527866410352670),(1026,77078319244940828349309135),(1028,14093884498193632993367),(1030,999917328065290399),(1031,1117015866312695895),(1032,631424382328659081766752018552),(1036,7268841412844082880644),(1037,314474552120375782775898505247),(1045,5829873724570430832665),(1046,574473094970082794893888102536),(1047,127556302217379),(1049,105565331071001),(1050,9150409303414520447096),(1051,74960817064825511073480744),(1053,127005875183751),(1055,6936696433976968110220),(1056,1135043461646909569),(1057,1153061707843379407),(1060,9335137974922383736992),(1062,7969961814377993674887),(1063,1148541615004549255),(1067,8412724196295184293984),(1069,8486529217774857560160),(1070,711647910324084761),(1072,972895730301067417),(1073,136354877857879),(1074,1148554810352271576),(1079,127008022913159),(1093,1144037465621373086),(1094,77380144799411771899814089),(1113,8486529200182671515712),(1116,1148549856642908190),(1127,9150166094738910617687),(1130,1148550411634352311),(1131,4706053878899433496267874852995204),(1148,83571205636120),(1158,106115154411670),(1167,999917328065110169),(1174,1117009262330716185),(1186,7969714099905477459984),(1187,9408663730892821413952),(1191,2535600813381616266737337235644433),(1195,968374535534575763),(1205,8265105215405815439414),(1206,1008923978503233625),(1209,115457138711705835902058558),(1211,6383316631413488566420),(1213,869295344537821337),(1215,1148536666665377993),(1216,3383639),(1218,3416445),(1220,2596457951153457591200931113533472),(1221,2596457951153199336783898911285280),(1223,3383679),(1230,7969862721992052097160),(1231,108203214782563847118823494),(1232,1135030266232471759),(1233,77380144857962415681773744),(1234,136898996650116),(1235,14563876984),(1238,1573027),(1241,9150310206077084893214),(1242,274854729019115366590001463342),(1243,77076142159802075190575246),(1244,1040450275608436886),(1247,14563876960),(1248,15101272217),(1249,869295344940531874),(1250,1148518521434792086),(1252,140200014766230),(1253,123709487833241),(1254,77380144830927622167199917),(1255,977367990826434590),(1256,9408812373322373521543),(1258,1153058409979486409),(1259,84122639171612),(1265,109961431654452),(1267,16980574328),(1268,2072696),(1270,871548477969045276132095811609),(1271,2072628),(1273,262470492037476332793191841836),(1274,100616656593031),(1275,954848893111279751),(1277,7933005284632488460420),(1279,9445881489758954447001),(1281,140200686051478),(1284,72846304040972138493051015),(1286,8264852992934283845665),(1287,86321931657268),(1288,105015844151461),(1289,1116972980930379896),(1290,108203546823956623799140390),(1291,119307280253014),(1292,7969952819276588228755),(1293,4685909879623765975069),(1294,1148522920622260386),(1295,7859245309593845407878),(1298,725165861937872960),(1299,69521167687169556727668870),(1302,9371806280889343991966),(1306,127005875314838),(1312,118209782268051),(1313,10939973686),(1319,5172611206156221633643797888123037),(1321,7969952819276588228756),(1322,72845455256526777952116878),(1323,2040008),(1325,2040048),(1327,140200014766233),(1328,711652310518341665),(1331,7969714102104837128325),(1333,631425591512805177070622081214),(1337,77380144655275139454468253),(1338,16711352344),(1339,9445818464106941382829),(1341,9445818439363231735965),(1342,2150128559605231334346751075393563),(1343,633901471333153050184327233708),(1344,4503148070659668846165739286274198),(1348,871548477895258300936769216537),(1349,8377207144781434183276034200887318),(1351,1148548761762848927),(1352,62870636653085369849487502),(1357,716158662482231443),(1358,959367336615452819),(1359,8523260544995784310824),(1360,4686035998006323879967),(1362,990909029500002437),(1363,131953609678901),(1364,16913473660),(1369,2039860),(1371,13171551798108588179516),(1374,972865490711134341),(1376,972895730301067411),(1377,9150553435095270719608),(1381,1153061707440439455),(1382,9445818459157327061168),(1383,13356163207),(1386,972869339471618183),(1388,77380144655277888233537695),(1389,77379554463064067738771616),(1390,136349642825769),(1394,77380144799408473029337248),(1395,77379554476576516559077533),(1396,1335320),(1398,8486358058452787724441),(1399,7969898751339095335045),(1401,16979877940),(1404,1085473625552068770),(1406,10200973336),(1407,116560447348777),(1408,140200686051494),(1409,38388007003775639510253630),(1413,1135023662987993209),(1416,1116992771199508521),(1419,12282355862),(1420,136351656091689),(1423,1144031963700273247),(1424,1148518521837469846),(1425,2535600813381616266737337705422877),(1427,10939727924),(1428,72846304040972138493558920),(1429,1139516821281816738),(1430,77380661294708645384437919),(1433,9408924972108614082722),(1434,136905372737737),(1437,1135017065918177345),(1439,8043748802220925706402),(1440,115457138711705833821421599),(1441,125355601207437),(1442,1148550411634270377),(1443,77380661164105355031191705),(1447,968361341596369043),(1450,118210453495967),(1451,314474552489432276835808804896),(1454,1148557007630377119),(1456,9150589481488032718968),(1457,981897982156210240),(1458,1148550411634614491),(1459,9445881505702342918306),(1460,3137817),(1465,70125667490469417988456581),(1466,9298167942076524232860),(1467,1153061707239137463),(1468,1148550411030372535),(1469,77077913376038258994585776),(1474,72846340826363998915141768),(1475,8265109703064537825376),(1476,108312969494662),(1479,1135012667871666273),(1482,132506789404792),(1484,74961592143371465166717048),(1486,972895730502393991),(1489,5172638443557316751253578446143660),(1491,9150670547930928717944),(1493,314474552489432276833996636191),(1494,72846082454832482526281868),(1497,5756073271013224464412),(1502,70125667467949770584162437),(1507,1153061707037786271),(1509,115457138711705835902189662),(1514,1117002665260949529),(1515,108203214755541699263078479),(1516,1148538315999994054),(1517,1148550411634417862),(1518,711654512695975969),(1520,981886983952621719),(1524,77379554463060768935116959),(1525,117655865049153),(1528,9408924951216752156825),(1529,1135012667536121911),(1530,7969961814378463568020),(1533,1148550411634589889),(1534,1035932380182200488),(1537,972865490711117959),(1538,174245343444519154615431753007436440797206),(1540,5903647236802543517724),(1541,15200693644017347133528),(1544,115457138711705834291388478),(1545,37222603058978762911321896711393214600),(1546,1035925232349929606),(1547,77380144848956865694474416),(1548,2596457949944125916191783693582358),(1552,9445881516150320775343),(1554,591805464962424588981524570308),(1556,8117540287063193264261),(1561,7969952794534623781000),(1562,138554371768461),(1564,118761685901462),(1566,132506789355721),(1567,1153061707239088283),(1569,1032480380771010924905849700397),(1570,118761685573767),(1577,77379554490087314971697305),(1578,711647912471830561),(1580,77380661380308926490812592),(1581,9445602264932789985425),(1583,1040442026183917703),(1584,981897982155882520),(1586,72846340934460285912645768),(1588,72845344585069535083765900),(1592,5030592243528567605032049909596305),(1593,968391028141875336),(1597,9445818460804647592017),(1598,990910679572848773),(1599,16644014200),(1604,6752269527285920596103),(1607,9445746381771072995481),(1608,963883583378350217),(1609,986407080079646870),(1614,9150292209824074612856),(1615,972865490711109768),(1617,8486529194685113376822),(1619,9371954918371362455710),(1620,118209782268057),(1625,995397782834733202),(1630,8301994206003068993669),(1632,7969952794534355206277),(1634,869299743725289634),(1635,127006345191593),(1636,1843368),(1637,7969952794534355320979),(1639,7969961814378463568008),(1641,8302007711304795758728),(1645,8301940157310452310151),(1646,8264965591174996852832),(1652,8892344059559316570269),(1653,115457138711704185628008527),(1661,9150409306713055330424),(1662,631406548532790262012252012680),(1667,9150301217023463555192),(1670,9150598493085333971064),(1671,1144036915261579422),(1672,1121528813937500376),(1673,995412629462950021),(1678,1013431426018943123),(1680,702645111263600673),(1683,824253300681728150),(1684,896316942033502340),(1686,42540468476323464228437028212485521542),(1689,900820541056934020),(1695,1085494517682479270),(1697,9150490368207477612664),(1700,8264843959344669401113),(1703,8486529178192438960152),(1706,1148538315932745878),(1707,999917329071923353),(1708,1035937873579024485),(1709,1035953272043544681),(1711,12282257558),(1714,116561118437429),(1715,12282282007),(1719,1117002664724062233),(1724,1117015859333079065),(1725,116560446791705),(1727,819738703185747992),(1729,8265100695865148883040),(1730,1008906380210077749),(1731,1116992771199606837),(1732,116560447348789),(1734,131953610137653),(1735,7969862735186594308232),(1737,1116992771199508505),(1740,1116976278525108277),(1742,1116992773347541045),(1743,999917328266616985),(1745,1144019320927789214),(1749,1008889887535661109),(1750,1008906380210077721),(1751,1008906380210077761),(1757,116560447348801),(1760,116558434082869),(1761,4462664967282390910024395160354948),(1767,702640713217089569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713033 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc0e2c3b90389 0x2c8415880ef058e 0xd3c4d682b7143a 0x2bf44fa8a5f04ea) (w 0xab412287ca856f 0x174274812319fa 0x63406681f50772 0x1dd40cd87ec855b)) (q (w 0xbfe1dc87ca858f 0x3bc05e82b3092e 0x27d452f82ad058e 0x6940c98770855b) (w 0x26b415b82ad058f 0xab657e8a5f069e 0x2b5415bc49d0fe1 0x297c58b82b50436))) (q (q (w 0xade15b8454861b 0xc3407c80ef0fda 0x6940c987f50ee2 0x2bf452f8275031a) (w 0x2bbc3fe4311855a 0x3e407787ed139e 0xaa43fa87b9061a 0x159c2d6430d94be)) (q (w 0x3bc07c80151032 0x11541dc877e862b 0x26b44df832d862a 0xc44186819b069e) (w 0x2bf40c68275055a 0xac439f8bfc86b3 0x75402b8a1d15da 0x1e043e38a0f00f2)))) (q (q (q (w 0x3e407783590f9e 0x66c52f834f135a 0x2bf41568311061a 0x302213ac18d04ea) (w 0x2c5c15a821b006e 0x2bf4156831104ea 0x27243dc4037831a 0x9d601b81a1032e)) (q (w 0xdc0cb823b04ad 0x3043f6423b84ea 0x2c8424b820d07ea 0xacc4e48d5f056a) (w 0xdc0cb82750476 0x3044e487f48183 0x30601b8197035e 0x24404e805b11e1))) (q (q (w 0x1e40828c150436 0x16e1a382b119ba 0xd1c02d824507fd 0x1f3c3c087f519ba) (w 0x1d0c34f8aca80b7 0x2761a3824507fe 0x3fc04e84f1151d 0x16c28a8347020a)) (q (w 0x6bc0cb81a10182 0x95c0c680370356 0x68417f8037032e 0x7441764037806e) (w 0x7443d880370a2a 0x27601b805b8a2a 0x243c26a83490001 0x20e428a878700f2))))) (q (q (q (q (w 0x1ec40d5851503a2 0x3fc0e88743013a 0x3d428a8347071e 0x1ffa000c037031a) (w 0x2763d88001032e 0x8f429f8545187d 0x78c013844502be 0x1d0c24f830507ea)) (q (w 0x27441d8a0f029a 0xdc1a8818d1072 0x2f8411a846c804f 0x127c1828b4302be) (w 0x158c33d8a0f029a 0x10c2bf409d86a2 0x1a7c04e810f0082 0xd3c01385d516ca))) (q (q (w 0x9e0008037031a 0x19c433682470a9d 0x317c2ba84af0746 0x12ac50781ef1a52) (w 0x125c50e83b901a6 0x9c6638b451072 0xdc1a88111031a 0x20fc5a182a6804f)) (q (w 0x13fc1a8814d060a 0x63401380110156 0x64c3c74027806e 0x20ac3c6409d8342) (w 0x127419640ab813a 0x6340c9819b0f96 0x30600080270156 0x1fb40d282b70ee1)))) (q (q (q (w 0x43e055818d1766 0x3bc087867b0181 0xaa401380ab1076 0xdc2b1865f069e) (w 0x151c13340278002 0xc1434f84450812 0x13fc1a8814d16ce 0x1db4060c1d500f2)) (q (w 0x66c4d6879f08ce 0xdc0c6834f032e 0x27408581030a1a 0x401380fd0156) (w 0x217406980c0813b 0x2743c787e10fda 0x1434081810b0156 0xd3c000802701fa))) (q (q (w 0x1e9a000c037031a 0x9e53087f5032e 0x29aa04ec0fd0212 0xbc406989050302) (w 0x6bc3c08cdd00f2 0xd1c088834f0356 0x1f7c01b8001004e 0xd3c0138347198e)) (q (w 0x30600080370222 0x57c535833f1965 0x11144d08b4306da 0x13fc18283b9093e) (w 0x3bc4f78a0f029a 0xd3c0608a5f0cf6 0xd442b18111031a 0x276000809d006e)))))) (q (q (q (q (q (w 0x3060d4819f0f71 0x30438081930f9d 0xaa408a8a5f0183 0x44604e80010cbe) (w 0x5366908d490f4d 0x6000809d0222 0xdc055805b0299 0x59c1d9823080b7)) (q (w 0x12ac09b87430106 0x7440c48a81060a 0x8544e2851503ca 0x95a041c347071e) (w 0x4041809d832e 0x16c57e818d006e 0x318426d87a28107 0x6c43b6809309f6))) (q (q (w 0x36c0a587a708ce 0x2412055c027031a 0xff43e380d30a1e 0x1e04049807d015a) (w 0xc1405581ab035e 0x271406d81e50682 0x9c1a3838f042a 0x40c6805b0106)) (q (w 0x66c3804027806e 0xfb45488c550f02 0x268425c869b09c2 0x127c2408a1112ee) (w 0x3044f78a0f0772 0x28d432f818d0552 0x19ec58b8a5f022a 0x8d415982b5069e)))) (q (q (q (w 0x158c00080270e1a 0x210c68e405b806e 0x25dc26585450292 0x283c24f8481024e) (w 0x19ec58b8a5f146a 0x1f62b1870d046a 0xee43e58193021d 0x297c32f82a90162)) (q (w 0x9c02d807d1076 0xd3c0c680370002 0x540c987ec8107 0x22e2049c0cd017a) (w 0x5143e58b650326 0x1f404980830772 0x20ec386823500b6 0xdc000802714be))) (q (q (w 0x60c6834f0552 0x1dc2013c49d0549 0x1ee43f681a500ae 0x5402b876e806f) (w 0x3bc01b81930336 0x6340938c03025a 0x13416387ca802b 0x34404980dd0256)) (q (w 0x560c68027002a 0x9e00a80f50511 0x336c01389e30245 0x9e00a80f5031a) (w 0x9c1f889c1037d 0x322438b4015802a 0x12740c68cc90d7a 0x3d45078a9b037e))))) (q (q (q (q (w 0x66c3f84027802a 0x9c03180378efe 0x545078127093a 0xda02dccc9031a) (w 0x16c18a80570772 0x540a5834f135a 0x27040964027804e 0x54507818d004e)) (q (w 0x24cc2518904802b 0x322013c015033e 0x45401388010946 0x67c3f6402781ea) (w 0x315450640378f8e 0x215c58184d280b7 0x71417885010642 0x64c0cf8937122e))) (q (q (w 0x11ec1a880fd0002 0xdc02d8455004e 0x5407a80f901de 0x9e07a8257031a) (w 0x373c3c081a50f9d 0x15c0108b17093e 0x26b40c680cd0246 0xde0138015069e)) (q (w 0x48c1448a9b0f8d 0x1944784057941e 0x6943c0807d8246 0x9c01b80570f9e) (w 0x241202bc015031a 0x543fa805701a2 0x20e0d489d680af 0x6a46e780650f91)))) (q (q (q (w 0x15c041818d0246 0x82c6384093804e 0x2c0a055c8010f12 0x4f41ae87410d1e) (w 0x2c5c15983510636 0x194026806318e2 0x49c23d8123135a 0x1364f784d31566)) (q (w 0x16c1448a9b0ee9 0x24c1dc80ab009a 0x6c404181231566 0xd3c000818d00ae) (w 0x601b8027002a 0x16c3e78a0f00f9 0x40b48193033e 0x60c68015004e))) (q (q (w 0x1e4204817f02bd 0x9e16d854c802b 0x24ca01bc001069e 0x6bc13f404d9566) (w 0x1360008037009a 0x10e421f82470275 0x1e400e8bad085a 0x1b200ec09101a6)) (q (w 0x7467d8743166a 0x3fc082820704c6 0x761a182b10122 0xc1438c80d30029) (w 0x2c9c07f81050772 0x27404c4015803a 0xdc02680150772 0x1e8200ac001031a))))))) (q (q (q (q (q (q (w 0x43d987b1166a 0x1df200ec04d006e 0x6ac3c48787166a 0x13401b8015003a) (w 0x6ac5598788802b 0xdc000827f006e 0x343403f809e80af 0x295419e81b506fa)) (q (w 0x16e221883d011e 0xcf41fa84691425 0x257c41e805b0566 0x740cb8ab31002) (w 0xdc026801500ae 0x6843d94015831a 0x5401b8ab30fb6 0x187c44840018002))) (q (q (w 0x31c2848da2802b 0x76264849d03a6 0x1c8a01bc0050e2d 0x1361dd82db105e) (w 0x13201bc0370e29 0xdca026c7150b42 0xeec509405795d2 0x87c02b805b84be)) (q (w 0x1b602b837305ae 0x15c1b9804d0e85 0x20f2026c06d0e0e 0x1361b9804d134a) (w 0x2bca02bc59f105d 0x284c57481150862 0x1cdc4d6874300ae 0x16e02d8ae880af)))) (q (q (q (w 0x16a036c11515d1 0x1c1a02bc9ad00ae 0x10f4212405b8b42 0x15e008805680f3) (w 0x233a03ec02511f1 0x125414c407f8d0a 0x23e06a82728107 0x482048c49915b5)) (q (w 0xce421340938672 0x27631982fc8133 0x1c1a04fc5ab1369 0xa1438340ab8b3e) (w 0x3061438706817b 0x1c1a063c1f10e0d 0xa4438340c983de 0x34e2cc870681a3))) (q (q (w 0x1c1a06dc58b0e0d 0x164438340dd8b36 0x43e2ca8706820b 0x1c1a088c2930e0d) (w 0x88c383412184fa 0x18e03187068277 0x1c1a033c0670e0d 0x174383406980d2)) (q (w 0x16602c870680bb 0x1c1a02ac0550e0d 0x81c383413d83ea 0x5261088706828b) (w 0x1c1a0a5c20f0e0d 0x7dc383414d83e6 0x186030870682bf 0x1c1a0b3c20d0e0d))))) (q (q (q (q (w 0x8b4383417f844e 0x64e11487068303 0x86a0cbc21f0431 0x87c100419b843e) (w 0x68610f81fc833f 0x602037c21f00dd 0x1a41e341a581a2 0xa43a941a9892a)) (q (w 0xb6c16a82c90e46 0x16c0338b848357 0x22240b38722835f 0x1a402d83c68363) (w 0x6fe19a8208836b 0x1c540e2c4a10369 0x1343a1806d06ea 0x13638b83b905a6))) (q (q (w 0x74605584a91a21 0x1340eac9a51425 0x97c1668722809b 0xdc3e384831426) (w 0xaba01bc04d0f3e 0x51418041e38296 0xccc52182af06c2 0xd9a0f2c2a90212)) (q (w 0x186450941ef81a2 0x1c5c026879f05aa 0x1e7c0d581d483e3 0x12643d741ab809a) (w 0x134a0f9c8050756 0x188c48941f585aa 0x7f652081aa83ef 0x1740fe42018042)))) (q (q (q (w 0x81e10184d283fb 0x344c07a811103b1 0x51c0c08c65025a 0x6941c084a1154a) (w 0x69416788be8223 0x602010c021027a 0x7d43da820980d2 0x23fc01082070182)) (q (w 0x7dc4a1858912c2 0x81e03481788043 0x8410381f50f69 0x7dc4a1858911fe) (w 0x7d621e85268043 0x5e415880c71989 0x82e0b381aa83ef 0x83623c83ad08e5))) (q (q (w 0x83e07b8a1708e1 0x84606081210479 0x20f447e8a170bdd 0x8561eb83cf08b6) (w 0x4a464e839d10c1 0x866034849501fa 0x86e00184a10661 0x87e034805b0791)) (q (w 0x32f2111c14b1601 0x3e40d5422780ba 0x332a114cc9f0256 0xdf40d5422d81de) (w 0x19343da42318452 0x52c6b38a8a8477 0x91e3148c0b048b 0x95e11480510355)))))) (q (q (q (q (q (w 0x2af413880bb0355 0x98e07e81c717ea 0x4e2133c0c30355 0x774449427380a2) (w 0x9d616782bf115e 0x121c5ce826708b1 0x9f61bb890484cf 0x2cfc25d845712ad)) (q (w 0x177c10687c708ea 0x2e74414838106f6 0x9fe15f83b8841b 0x9b2142cd131851) (w 0x15041428bd9099e 0xb3c512812c84db 0x24c2143c0cb00d2 0xb4c143428983f6))) (q (q (w 0x11ec13e87a70772 0xacc1a2819a84fb 0x14c0d586931482 0x3f4094805f00d2) (w 0x23c413e890480a7 0xa1e12f88b084fb 0x2cfc056851d08e1 0x24ca148c2831052)) (q (w 0x9f613e829383fe 0x22c214cc2d31265 0xb4c49982410596 0x2acc16c8932854b) (w 0xa9615280251162 0x15e2109c2cf0425 0x34a20a4c39f0292 0x34fc15a811101de)))) (q (q (q (w 0xae444a814b0afa 0x17540a48d830772 0x1a4414810f1262 0x86c46b82128293) (w 0x24c2109c0691052 0xb1444a821300b6 0x14c6d741498292 0x33c5c38464855b)) (q (w 0x1a44148c73055a 0x186449941498292 0x16c20a4c8f10292 0x10ec05042ad80ba) (w 0xa9423d8148856f 0x59c1b84149920a 0xcd46c242c781f2 0x8bc101824f06c6))) (q (q (w 0x1a84068805b0436 0x188c034893103f6 0x9448b896d101e 0x22c41208933054a) (w 0x3ec14842d78292 0x85c19c821d077a 0x7ec1208933066a 0xe7410e42918d42)) (q (w 0x145c05681c307d6 0x93c0e784190cd2 0xa441b18367046e 0x16c62c8181045e) (w 0x7ec012882900d2 0x2b635080d113fe 0x23c20e1cc450439 0xa9413e847b015a))))) (q (q (q (q (w 0x24c416b81491162 0x186449983b91b56 0xa46d640ad920a 0x52614389331162) (w 0x524458825f1af1 0x83401a84588293 0x6f46538905073a 0x5243d38d9f072a)) (q (w 0xd623d80ad1162 0xd45fa8d831209 0x5243d3847b073a 0x5243d380fd08ea) (w 0x213409c403588f6 0xd447840ad8006 0x4e60018272806b 0x24cc01280351b09))) (q (q (w 0x22c40a487a70482 0x941698068806b 0x24cc01a891707d2 0x5243d388b10482) (w 0x9040988932841b 0x5243d388b10263 0x216c0a581a484e7 0x24a42c085891262)) (q (w 0x2f40fb820284fb 0x43c0a5818102f2 0x59c6c1812883ef 0x16c10d81a511ae) (w 0x20a40fb82879262 0x9cc44a847b004a 0xfa44b68623041a 0x9044998035122e)))) (q (q (q (w 0xb4c45881490f4e 0x1e9c01282411266 0x8a201ac8b10292 0x2ac32241499982) (w 0x33409e82a6841b 0x24cc2af8034819b 0x52c0fe40358c32 0xacc135819a83fb)) (q (w 0x2412135c1031482 0x3041174035806a 0xa461f2890484e7 0x84a152c1ff1266) (w 0x241447889bf00b6 0x7fc49989310ac6 0x24cc6d782a508b6 0x4c444a421383fe))) (q (q (w 0xa1a098c2131162 0x4c447889bf00d2 0x116c48285631052 0x9416982131162) (w 0x7fc49982131162 0xafc01288b08263 0x57c0bc4213858a 0x1404123858104fa)) (q (w 0x3bc07a87c70fea 0x24d433f803501f2 0x52c0ff893305e2 0x91a13ec1311256) (w 0x1fd40c085010b02 0xabc3708333017a 0x19fc01a882904fa 0xb3c458892b0296)))))))) (q (q (q (q (q (q (q (w 0xbc449a8131014e 0xad201ac1ff1266 0x14402e81ab01de 0x4c4495814b006a) (w 0xd60ff89330522 0x24cc01a82131129 0x18c091403583fe 0x52c08281808263)) (q (w 0xd41448936848f 0x940ff829884fb 0x16c10d88d6850f 0x1a425089310252) (w 0x23c41638d831052 0x24cc15f8895120a 0xd449b845b03fe 0xd6143827d004a))) (q (q (w 0x29a13ec0ef1405 0x22c40ff8933059e 0x36c2bd4035806a 0xb6c14940a78296) (w 0xad20ffc0350f4e 0x974203428782ce 0x173c331899f1796 0x97632386310aaa)) (q (w 0x7ae2dc81eb0ab5 0xa2617b85b9156e 0x84e10983c51129 0x1e9c6d680291b56) (w 0x7ec0df42138426 0x7ee01a87a71b5a 0x270a0efc03503bd 0xb5418480e9028a)))) (q (q (q (w 0x7ec01a87a71052 0x84c48b81df112a 0xbc41e8867d1262 0xd416e87a683f7) (w 0xf4410981fb122e 0xbc449a41fb85e2 0x7ee0fd88b10d1a 0x15e003800d00ad)) (q (w 0xea425880f11aa9 0x247c258421387ba 0xd8c1b486710606 0x18042ea805b0ade) (w 0x2bfa148c0d10bfa 0xdac057819b128e 0x67c115821705ce 0x19741f683f90522))) (q (q (w 0x18ec30f85c313de 0x15c11b81ab0c3a 0x35520cdc6c30132 0x3702148c2830762) (w 0x16c300829101e2 0x1714266821305a6 0x19a44f7825b0516 0x66c009851717f6)) (q (w 0x1bcc31d81ab0d86 0x31c117419b80ae 0x64a109c66901a2 0x16c33480d1018e) (w 0xafc00a429180c2 0x1b0c11b81be8527 0x1a4434580570526 0xa4e4f7867d03f6))))) (q (q (q (q (w 0x8dc59981910cb9 0x36400485c30d86 0x1bcc0cd82930baa 0x1a2c02b818b0056) (w 0x64633e81fb0d22 0x67c300805b11d9 0xfe4173822b0516 0x137c32e814307da)) (q (w 0xf4c30f85c313de 0x8dc04c8b5d0c3a 0x27bc5bb8d888133 0x145c334825b099a) (w 0x2c3798099001e 0x62c01581910006 0x19f40fd868b00ae 0xae0fd86910d86))) (q (q (w 0x69204cc0c9042d 0x50e02a805b02ce 0x1f20c5c24f0405 0x2e3c34582dd05a6) (w 0x5fa0c8c1fb0056 0x87410b819b8192 0x34407481bf06c6 0x85e0a282b0833f)) (q (w 0xa9a115c05b02f9 0x10ba149c3630132 0xa660fd868b05aa 0xe4a152c4190125) (w 0xa9e5c783350d16 0xd8a16bc05b11fd 0xa6433e807d054e 0x1a2c5c7819101a2)))) (q (q (q (w 0x5f2153c02b03f6 0x344115822f00d2 0x474590422b971e 0x7ec015817c823b) (w 0x6145ba821282fb 0x1284034820318fa 0x93c16b817d0c46 0x1ed45a382a70456)) (q (w 0x19f402b819101a2 0x2e3c345829900fa 0xac489802b03f6 0x2452015c1fb0d16) (w 0x1a1401583d10c3e 0x7ec348818703f6 0x6437288908057 0xac285807d915a))) (q (q (w 0x64614b817d8c3e 0xac0c8800511fd 0x1a3445541fb82fa 0x644015800503f6) (w 0x84e0be8b3a83f7 0x30f4402422b9156 0x1a3416784d2852f 0xa5c08c429982fa)) (q (w 0x188c1d7829905be 0x18ec420822b0322 0x7ca08cc02b02fa 0x30f4311849905a2) (w 0x14442838b6306f6 0x7ec11582990232 0x18ec420802b0322 0x31208cc17d075e)))))) (q (q (q (q (q (w 0x126414782ab0572 0x144445189130db2 0x163c53b867308da 0x1a3402b8213087a) (w 0x17540158b650cfa 0xebc08c863b1082 0x65c09d405782fa 0x18dc15583cb0aee)) (q (w 0x99445686230932 0x29453b873108da 0x204c115843d0b1e 0xebc08c85d500ae) (w 0xac33e863b1082 0x296137805782fa 0x74c113827d0461 0xda2062c335093a))) (q (q (w 0x3c0f8411983a6 0x7400d80090026 0x323c2a982e10632 0x74c0368b470232) (w 0x6e068849d004a 0x6c44782c90f41 0x15c0be802b0cfa 0xac03588ed014a)) (q (w 0x3c00481aa803b 0xfbc21580098026 0x2d9408280d116f6 0x1274629400f8baa) (w 0x1c00681f08027 0x11c00e406d8022 0x245200ec0570056 0x23fa09dc17d1616)))) (q (q (q (w 0x740be89010cfe 0x6462a98008803b 0x153c21584c90011 0x12740e980130aa6) (w 0x228c33f88a48027 0x89c12b419782fa 0x7ce24e81d3045a 0x121457281c10321)) (q (w 0x142428980088323 0x2b9c01980088383 0x323a019c1d315ca 0x4640f9817f145a) (w 0x154c0e0810501a2 0x4e0e9849d0026 0x70602b80470055 0x1e64448801b030d))) (q (q (w 0xd3c0be802b0cfa 0x1e20bec1c100ae 0x5f203cc54f0992 0x5f6015806b057e) (w 0x5f402b80471af5 0x1e42a8417d8056 0x141c00440798932 0x1e604880790a22)) (q (w 0x74015867d02fa 0x11c15f81968123 0x15c015809102fb 0x224415e87a28123) (w 0x15c04881d3008e 0x141c44640918056 0x30941bd80090992 0x16c0688c590bfe))))) (q (q (q (q (w 0x1264052843d035a 0xac33e8091000a 0x1ac036801d00ae 0x5f401540918056) (w 0x67a048c09100ae 0x3a40b6829313ee 0x3c2ff85db1042 0x29421e805b01a2)) (q (w 0x9400e802b0cfa 0x1e8a007c0570122 0x1ac007401d804a 0xee2007c13b0056) (w 0x7c2007c00f0122 0x8ba015c05100ba 0x82a028c24d04a6 0x153202bc2b5018e))) (q (q (w 0x42c15a409185aa 0xd448b40a582ce 0x2c8402b822e8217 0x6fc10b830080af) (w 0x71c533413b866a 0x3dc141800882db 0x8a20bec4950106 0x129c0e4806915de)) (q (w 0x67e2d68b20832f 0xd4402984ed1059 0x9ca029c069092a 0x9c45641c18192) (w 0x7240298dba8393 0x2084487805b115a 0x2242029c8ed1aca 0x4f40cf41c98592)))) (q (q (q (w 0x22b2064c8210192 0x734197419f9b76 0x53e4818905029e 0x1a7c2538411043d) (w 0xc1c217814f087a 0x844066849f05d2 0x3e42d685830242 0x3245908907045e)) (q (w 0x67c000835114be 0x20846b280690382 0x16c0298909115a 0x22b401388ed121e) (w 0x1582064c26f00a7 0x5342e0822f021a 0x2b3400485170cd2 0x1a8402d80d118b2))) (q (q (w 0x5fc02a821c821b 0x34402d8093045e 0x2f1c4e680088127 0x1a8462c833b07b6) (w 0x9f407e80568243 0x4740da405780d2 0x9f41178b89049e 0xd9c0a1805b00d2)) (q (w 0x47606886a1066a 0x19c0508c350c01 0x43404b81d70882 0x16c0688c590242) (w 0x92c0c140978d42 0x16c03484a703a6 0x15c1d5811c8243 0x50c0df82d50f46))))))) (q (q (q (q (q (q (w 0x34462c806d1b12 0x32435088ed00b6 0x264049406d80a6 0xa435080d106c6) (w 0x110428d81d68127 0xfbc2ff89a30012 0xc5c2ed8c2114fe 0x1a8462c803d01d2)) (q (w 0xc241858087004a 0x1b402d80d10126 0x208447680530192 0xac1088246807b) (w 0xad415880ef067e 0xe8400440538296 0xfbc2ea86a101b2 0x34435085d5020a))) (q (q (w 0x2354029809080db 0x362401e890f1042 0x4cc02182b4810f 0x10e0a580db0af6) (w 0x66a049c2c51159 0xac419f8a1d0422 0x36ec04cc1050296 0x208401e8087121e)) (q (w 0x9416487a28193 0x26444880c9115a 0x208401e8087121e 0x113405c8158810f) (w 0x118c23080170c16 0x242c07085ad04c2 0x32619a8c5a8133 0x21a06cc49511d9)))) (q (q (q (w 0xb7400e40e985b2 0x21c07488ad05a6 0x21e63989fa803b 0x3a600e827f113d) (w 0x1a40a3808708e9 0x244043c48701fa 0x3a447d83b91072 0x340d540e9803a)) (q (w 0x3a2003c011000e 0x57c117400d84de 0x3a603080dd0023 0x9b44fd8a19167d) (w 0x1c2a08487050a 0x4ce5f988a2823b 0x15ca0a7c2bf111d 0x70c14889fb01e2))) (q (q (w 0x53c243837908de 0x3414e86690466 0x53a0c1c007003a 0xee40c1801d0ab2) (w 0xee400e4183803a 0xb545bc879a8337 0x60c6ab800d059e 0xb4c00e83b9003a)) (q (w 0x33c026400d8336 0x1c0298a26809b 0xa7404388aa8307 0x1c00e82cf0122) (w 0x16c03481848337 0x6d6137819a833f 0x4e40cf8183029d 0x145c004801d0916))))) (q (q (q (q (w 0x35fa0a7c00d0a3a 0x19c08e81d7082e 0xdec21981850782 0x53c3d0805b090e) (w 0x740cd81b501a2 0x145c00485210a1a 0xee4169800d0a3a 0x741dc82d5003a)) (q (w 0x19e0a58ca8801b 0x2caa08ec14d045d 0x34480414d828a 0x60e0e38360829f) (w 0x6162e7866713e5 0x66e0d980f70255 0x9b42998a530f79 0x1c243881112fe))) (q (q (w 0x12fc4b381b591fa 0x259426287db1222 0x2a740ea41c193d2 0x30a415c88a1173a) (w 0x2a8440088fd090e 0x13143ed84bf0382 0x257c4f489651222 0x7020f8ca5b0383)) (q (w 0x219448a41fb94ae 0x124c0f880ab0c32 0x66a0f8c1c103f6 0x1fc416687a300d2) (w 0x7c45508619039a 0x7044f481fb0926 0x7360038d268337 0x27a40e0819b1551)))) (q (q (q (w 0x123c688419b8596 0xb2c0558619120a 0x64a055c19b14b6 0x1447e419382be) (w 0x66c49981c19222 0x18640b040ab8156 0x2ac0c341618156 0x290403088368337)) (q (w 0x7c6003814b03ee 0x6220fdc16113cd 0x40409b816303ce 0x752080c007036e) (w 0x23f42438c2908ee 0x13ac27c88010202 0x244405588bd097e 0x792080c4c50fb6))) (q (q (w 0xe40d24137836e 0x50c0d5403982ce 0x228447e84871852 0x173c50a4163857a) (w 0x1bd4309829b0722 0x101437b86fb089e 0x1cbc390816f09b2 0x1d9c3b480e50dae)) (q (w 0x25cc195876b0eca 0xc6c4a586310aaa 0x8140a5812f047e 0x29044ab890d0566) (w 0x58c05480c30206 0x20040cc86231282 0x116c15e88a1026e 0x191c48888e112a6)))))) (q (q (q (q (q (w 0x3444b289330d02 0x30e409f87bc8153 0x2b0c01b853306f6 0xaf44508b9d04ce) (w 0x2a423d8bd51852 0x2ac45e84bf0202 0x13143ed84c10986 0xde49989651222)) (q (w 0x30a201fc03f1019 0xfa054c8fd090e 0x6ac15d88a10666 0x1f6c0db80a9020e) (w 0x2ac45e8911098a 0x31a4037403f897e 0xc0418781a1005e 0xe140478177090e))) (q (q (w 0x147c0db80d5010a 0x1ba2017c0070a32 0xbc0d588fd090e 0xdc311803f16c2) (w 0x244426287db0336 0x22f43d981fb12ca 0x58425f89330156 0xbc0618b4e805f)) (q (w 0x259448884c50fb6 0xbe0b0893303f6 0x1f6c48884bf0151 0x23f201bc965098a) (w 0x244401b8ac306f2 0x24cc3d982bd1142 0x2cfa01bc16103f6 0x2e7429989fb027e)))) (q (q (q (w 0x2b0c47e848708ea 0x228401b888b0152 0x1f6c25f802f057a 0x259432f8911098a) (w 0x58449987b303f6 0x6d43ed402f800e 0x7ec4b28911098a 0x259c0cd84bf1266)) (q (w 0x2282017c161005e 0x33a200cc0190dca 0x144884037800e 0x97c0e0802e807f) (w 0xbe055802f02e6 0x1be0c082490405 0x30e423984bb0f79 0x49c078802a810b))) (q (q (w 0x228415d802f025a 0x122406581c704c6 0x31fc26289110fb6 0xbc08a845b1266) (w 0x23e0e080ab117a 0xce24886b50065 0x904054c6191159 0x2ac017808f01ab)) (q (w 0x42405e81cc805f 0x5341b1408f826e 0x282055c007055e 0x7a401d843b00f6) (w 0xacc561805916ee 0x105c19a82a503ae 0x20043dd89670d42 0x279c4b280d116aa))))) (q (q (q (q (w 0x1f6c49982bd1142 0x1b6a01dc95f0f66 0x33ac09a83e700ea 0x263c193815302aa) (w 0x1d5429486c70daa 0x191c31884f90ebe 0x16617c86810a5a 0x259c20b82a5012d)) (q (w 0x50c5aa880100b2 0x279c4b2803b17aa 0xbc4a582bd1142 0x257c06888e112a6) (w 0x1f6c05a89330346 0x80201dc0070f66 0x91c03ac17f10de 0x41415e88a10296))) (q (q (w 0x257c06887b30076 0x2b0c14381aa8077 0x55c12c8957018e 0x96c2e2815b02ba) (w 0x22844248363198a 0xd3c18986a51b32 0x1c01d895f01a2 0x136c267800880f7)) (q (w 0x1a84036813a812f 0x2e9c2fd406d800e 0x1d840c285cb0966 0x262c4a5863119d6) (w 0x23844a9894103e2 0x2eac17b82eb01a2 0x191c34089890b6a 0xcdc02d84f9005e)))) (q (q (q (w 0x27b438d898f11fa 0x66403689670d02 0xbe017808f1002 0xf3c44582851731) (w 0xf5c1ca83568143 0x2f614280610702 0x75404280c312ad 0x50c05080bd1586)) (q (w 0xbc23d8bd5125a 0x3664450808f00da 0x257c01d807b12ca 0x2b741b789330f66) (w 0xee003823c805f 0x2b62036c0070601 0x1c50e407b800e 0x23e0038b2a810b))) (q (q (w 0x235a050c0071659 0x1c33440c7800e 0x4060038af881cb 0x2cfa083c00714e5) (w 0x1c6624135800e 0x4ee0038a4e826f 0x2d1a0a6c0071b85 0x1c50f4153800e)) (q (w 0x56e0038a7a82af 0x15a0aec0070359 0x1c0294057800e 0x436003810c80a7) (w 0x8da0b0c00703ed 0x1c0434163800e 0x4140a58704800f 0xbe0e0802e810f))))))))) (q (q (q (q (q (q (q (q (w 0xc20b9c0bf0055 0x83c4004031832a 0x5de22d84eb09f2 0x85206ec0dd0239) (w 0x20415b411d8a3a 0x333c38681d90182 0x1b1c63f408181fa 0x1f6c4508189864a)) (q (w 0x259c27c894b0c62 0x125403485a31002 0x24420cdc02f11fa 0xbc47e819b000e) (w 0x58c36081c28337 0x204400f41638d42 0x58c152821d0006 0x6040cd810d00ae))) (q (q (w 0x257c02d80d100d2 0x22f401788fd092a 0x15e4998b19003f 0x2b40a3826b1425) (w 0x15c48880fd092a 0x7c45e802f11fa 0x3042fd401f9266 0x5140e685e70b8e)) (q (w 0x20c07b805b1952 0x324c5d387bd0596 0x3dc04182b91142 0x257c4b380711002) (w 0xbbc01788fd092a 0x2ef450940578fb6 0x27440be83290866 0x1a402d84950a42)))) (q (q (q (w 0x1a6c04087bc80e3 0x3f4654811d0506 0x1a403882b91142 0xbc47e849512be) (w 0x24cc00f8057069e 0x26e200fc01f0596 0x62202bc49501ee 0x20043ed88a10c6a)) (q (w 0xe6c4b3817700ae 0xbc47e801f1266 0xbc47e801f04f6 0x257c00f839b17b6) (w 0x7e47e803f11fa 0x4ac09380bb0055 0x140c015816c807f 0x7c0e3803f01e2))) (q (q (w 0x1a840a94057805e 0x15e02b88bc80e3 0x7c45e82631631 0xbc47e849500ae) (w 0xbc10c8d8680af 0x15c47e82cb003e 0xbe2688008803f 0x61a02bc09b1121)) (q (w 0x20e3d88081859a 0x97c4568619003d 0x7c53a82cd003e 0x15c15c80d48137) (w 0x7e00f809b0c32 0x26e0a580db0aed 0x2ae06886a50155 0x2b60db806d06c1))))) (q (q (q (q (w 0x2ee0a280610349 0xccc055808f19f6 0x11aa047c05b117a 0x1c3405083c101fe) (w 0x18441de837b07f6 0x2f1c1d58ba70f7a 0x13145ab89670fae 0xba404789650832)) (q (w 0x7c49181ef06c6 0x50c068805b0666 0x102a047c7db117a 0x1aac4b3896509e6) (w 0x1f6c0d1808f0d42 0x367447e88bd12be 0x7c49187b308fe 0x2b405d81aa811f))) (q (q (w 0x16c199808f153a 0x22f44af814301a2 0x2b744888d9d11fa 0x91c0308cfa811f) (w 0x2b7419980d103c6 0x22f447e8d9d011e 0x2fa4292408f92be 0x244435a81710932)) (q (w 0x23f404789331366 0x23e45e895f02d2 0x2861b1833512cd 0x31ea055c67d00fe) (w 0x19bc32c85350cfa 0x28205dc2f9098a 0x172c151880905d2 0x10740ac85ff03da)))) (q (q (q (w 0x248c4a9853b07c6 0x4ec4b340a1803e 0x61206ac07f0156 0x259c151850505ee) (w 0xe2c47080a10d42 0x13d41f1815903da 0x2dc00f892312a6 0x1f6c06a83e302b2)) (q (w 0x38c231860b0176 0x1c94302860709fa 0x1b8c4c28981131e 0x254c36886cf0da6) (w 0x1ecc0cc847f01ce 0x34402d880109ea 0x22f449188631296 0x23f46cc88a118fe))) (q (q (w 0x250400f895f011e 0x6bc1c082028143 0x105c11781d7049e 0x45c4b380ab0092) (w 0x1f6c05a840b0cde 0x1ecc0cc847f01ce 0x16c491880109ea 0x14c463f88bd01a2)) (q (w 0x23f4311801f011e 0x94414640ab92be 0x8bc3c482030396 0x2dc08b80490096) (w 0x3544c58159002e 0x118c1c4860b0156 0x254c30284fd01c6 0x1ecc0cc847f01ce)))))) (q (q (q (q (q (w 0x34402d880109ea 0x22f449188631296 0x23c6cc88a118fe 0x188c0508941003e) (w 0x304a00bc95f11fa 0x1cc20e81a50d36 0x19f40248c59082e 0x45c4b381550a6a)) (q (w 0x102c17c84c51512 0x11fc07387db016a 0x200427a87b30332 0x22f4068805b1246) (w 0x23c29888fd18fe 0xf62025c01f12be 0x202428285cf05ee 0x4ec0df40738c8e))) (q (q (w 0xf8c03989670d42 0x1da402580d51832 0x1c4436a89850e36 0x5c389870b1302) (w 0x238431189410142 0x1ecc0cc847f01ce 0x34402d880109ea 0x22f449188631296)) (q (w 0x23f46cc88a118fe 0x244400f895f011e 0x2bc1288164802f 0x30c04b806d026e) (w 0x1f6c0a882b1056a 0x18441b87bb1222 0x91c69f817f12ce 0x25946ce814b11aa)))) (q (q (q (w 0x16c0688017096a 0x248c23f88bd12be 0x23c40087b3003e 0x19aa00bcadd11fa) (w 0x12418d811716d2 0x17240ba805106c6 0x188c24c8c2506f6 0x39c32385011222)) (q (w 0x248c431801912ca 0x17fc2e58c17003e 0x1ad447e843d00b6 0x1f6c0c780b501a2) (w 0x3664450895f006e 0x200400b8933117a 0xf0201bc7b3011e 0x9541f980e50a86))) (q (q (w 0x105c0df83ab0f7a 0xdc4b3808918b2 0x16c0688143182e 0x10f445e86b5003e) (w 0x257c00b893311fa 0xde56e8d991142 0x188c0bf82530405 0x2284488814b010e)) (q (w 0x34460b87b3057a 0x1ad447e8037172a 0x257c45e80171266 0x1144446403795ba) (w 0xd8c19a85e7082a 0x17240ba82331b26 0x11ec00c8c2506f6 0x17fc60b89110c46))))) (q (q (q (q (w 0x24cc35a843d01a2 0x257c02d88bd002e 0x7c49180371ade 0x52c0bf40498f66) (w 0x172412982bd1142 0x1494446852f07a6 0x305c024815d0e66 0x1ad4047805b01a2)) (q (w 0x35bc4af89110c46 0x1ecc00f8923006e 0x22f400b89330032 0x5e3d982cd15ba) (w 0x267409680cf1a0d 0x3440384019837a 0x24444d38018806f 0x13940ab814c8093))) (q (q (w 0x58401c83ab0702 0x188c10f83cb1142 0x11ec488841d064a 0x1f6c3dd80310d8e) (w 0x5c03486510a62 0xb044b384f500b6 0x30ca01cc01f1246 0x71c488804b8942)) (q (w 0x1a402488010072 0x301201cc01711fa 0x1442fc40718c06 0x1a8406885d51746) (w 0x71422984bc810f 0x10402281410252 0xcd4338821d0016 0x14412785f906c6)))) (q (q (q (w 0x21c10d8203046a 0x1284311819f0f7a 0x1a41178181003e 0x1a8402d80d118b2) (w 0x244400b8037054a 0x23f403480490072 0x194445e801712be 0x1ab43ed403998fe)) (q (w 0x784020c911134e 0x7c491896709e6 0x69c0384045802e 0xa543ed8789098a) (w 0x1463508bf102b6 0x2c42044c2950191 0x13d4400801714be 0x7c49184f312ce))) (q (q (w 0x1e246838044811f 0x5c024806500be 0x5c00f892300a2 0x1ab2022c08f11fa) (w 0x1f6c0e38aef106a 0x24444d388a100a3 0x5c4b382bb0f76 0x1f6c0e3810680cb)) (q (w 0x1e240ce8071098a 0x1a8415d88a10112 0x248c022880100ca 0x23c47e8017003e) (w 0x228407a870c808b 0x5c5f8828b0576 0x248c022807f12ce 0x20d45014065803e))))))) (q (q (q (q (q (q (w 0x19dc2ec836d154a 0xcd400f89110cea 0x259c2988071802e 0x248c022867d00fe) (w 0x19415d88a1003e 0x332c509404591fa 0x64089805f1a0e 0x112c37f4019837a)) (q (w 0x263c5eb825d14fa 0x1d7419383230e56 0x14b436383e10eaa 0xa2427a84c50062) (w 0x228402886470aaa 0x254c47085850576 0x6440086231282 0xb0400b847b1222))) (q (q (w 0x7c491896700fe 0x20d402f8b7280cb 0x100c2d4823f121a 0xc9c191898f1796) (w 0x14b4363841d0eaa 0x6440084f50062 0x7c491807f002e 0x2e5415d88a100a2)) (q (w 0x259c16080651296 0x23f4022847b1222 0x14600f8923002e 0x6415d80711141) (w 0x1a8400b847b1222 0x257c47e804500a2 0x22f42988c7f0072 0x1460158122808b)))) (q (q (q (w 0x284c450814312bd 0x4a440080bf01d6 0x24444d38049028e 0x1a4070801f1246) (w 0x11445e88fd002e 0x10626280408093 0x107c21086ff013d 0x14e40b5845d00ca)) (q (w 0x1e245ee880116ae 0x128420086ad0032 0x30443ae872111c2 0x263c04e82c11796) (w 0x38402086570eaa 0x13cc03f8647002e 0x244400f892312ce 0x12402288bd18fe))) (q (q (w 0x128406f401991fa 0x2c001822501e6 0xa0417189b7012a 0x56c03d82950202) (w 0x1a840de8bf10fae 0x3ac50188a08007 0x644af80031002 0x248c02280e111fa)) (q (w 0xe45e8017003e 0x522005c2bb0071 0x2444250822d1a86 0x71c47e800b1142) (w 0xc63f82f90fb6 0xae4001c017117a 0x660a582b48017 0x14201cc0bf0099))))) (q (q (q (q (w 0x32c07a81b3153a 0x11630f89648083 0x244402087db03c2 0x7c491896709e6) (w 0x12600588a1002e 0x1e240dd89a70255 0x2c45080f50092 0x12600b88fd00d2)) (q (w 0x137406583530299 0x25943ed8911134e 0x1244008aa11436 0x259c001801700d2) (w 0xb2c47e800b1142 0x350c09240498006 0x24444d38a9d0196 0x112026c1b301ea))) (q (q (w 0x59c157831b0d8e 0xab409480bf1426 0x23f427982c100d2 0x248c024891108f6) (w 0x286c40080f5003e 0x228400b89670006 0x11600182cb0016 0x1344008aa118fd)) (q (w 0x228447e80450fb6 0xc00b89670016 0x11606981928017 0xa024c0390259) (w 0xa1c01c404d9b0e 0x86c41a80518252 0x7c034805300b6 0x12844af800b009a)))) (q (q (q (w 0xc165801711fa 0x1a8c03c40039222 0x1ad409088fc8017 0xc499801712be) (w 0xaa026cd87117a 0x1ad4090405f81de 0xabc1a5820280cb 0x188c01c8167040e)) (q (w 0x4a40328cd31222 0x129c632804d0046 0xc499801700d2 0x8e4af88fd00b6) (w 0x1c3414380c11a59 0x7c00c80230d3e 0x10f410f805b009a 0x5c47e84a712be))) (q (q (w 0x244200fc0031266 0x319400f88350702 0x23f4253806900b6 0x24cc00b804d12be) (w 0xc499806b0006 0x5e55381868007 0x5c001808109dd 0x18402a81aa802f)) (q (w 0x8e02b87a2803f 0x97c45589d51159 0x2a2026c003002e 0x5c001804d0d62) (w 0x29dc0424017859a 0xa026c4e70bb2 0x188c3d440558c32 0x22b415c802280af)))))) (q (q (q (q (q (w 0x5c001825f00aa 0x5e03e89128007 0x692011c01d1229 0x52c08280d100ea) (w 0x18600a88a280ab 0x1c6457802d1125 0x1d6490800d12c5 0x1e648380a71121)) (q (w 0x1ee178861f002d 0x2b400f81450301 0xa03ec333153a 0x53c477408185aa) (w 0x40c09f81348113 0x11c447408f9582 0x132401740959156 0x16c31182df100a))) (q (q (w 0x1e8400287a2805f 0xb3c00140058102 0xc5aa8572812f 0x27604080970f36) (w 0x155402c85b50541 0x172c3d58d4f0bf6 0x1ca43cc8bcb00aa 0x1d6c20e8325131e)) (q (w 0xc40ca86c70eaa 0x76c007852d098a 0x34402d86290f5a 0x1e3c27c80970f36) (w 0x1edc00287a7013a 0x188c02b8003001a 0x1604087b10f42 0x6ac0618355011d)))) (q (q (q (w 0x1e3405e8573173a 0x1e840018487000a 0x2043d180810f62 0x15ca002c0810f4a) (w 0x3404b879b005a 0x1e9400287b50006 0xe040d540058102 0x16c00f8c651412)) (q (w 0x52c330401f8932 0x18042da80d680ab 0x6e409d841d0f1a 0x52c158408f837e) (w 0x24402387a6813b 0x27e00180810ae6 0x15cc027809d1a9d 0x1e8a04ec0030102))) (q (q (w 0x276040809d0c46 0x24411180550f6d 0x19043a2805b0ae6 0x27c23e862d001e) (w 0x1e840028003013a 0x1f43c740558102 0x2e43c684c100e6 0x13cc323852d0e92)) (q (w 0x1e8402d857303b6 0x15c11d809101a2 0x263c3a389850f46 0x19043a687210e8a) (w 0x11f4316800f013a 0x1eac0028003013e 0x105a03ec08100aa 0x16c2b986a1011e))))) (q (q (q (q (w 0x188c11d809101a2 0x261404087a10f46 0x19043a687210e8e 0x11f4316800f013a) (w 0x1540028003013e 0x1b2c225825c811f 0x1f405c829f05d6 0x23c3db84f30c8e)) (q (w 0x1543d5855503d6 0x2614395898f0e42 0x1d143a680570e4e 0x27432087a30e8e) (w 0x18b43d681db001e 0x27c23e80810476 0xb4c04180050006 0xe0c1d340058006))) (q (q (w 0x9d4001405581f2 0xd3408c4057800a 0x272c06886b5191e 0x20615f800280fb) (w 0x5b40d540839122 0xfc07880fb0056 0x4640c58012807f 0x4e06886b5044e)) (q (w 0x23e082806903e9 0x1ad403e84190231 0xc006803301a2 0x1944455800500ce) (w 0x4ca019c005011e 0xc0c881d30c3e 0x19c00b86a9000a 0x5e04b8033000a)))) (q (q (q (w 0x363413881fd199d 0x5c04b88bb03a6 0x15c00284910006 0x22d403288f4802f) (w 0x1400b8949012e 0x24ac0338d84802f 0x140018057002e 0xce01f8004802f)) (q (w 0x64077801f0129 0x7e00280350006 0xd400f80131111 0x22ea009c0050cbe) (w 0xd4009889f03e6 0x17c0d24013800a 0x22b4082814b0032 0x25c009890f1122))) (q (q (w 0xc15f8017000a 0x3bc01581788027 0x52c02980190442 0x6a00fc105000a) (w 0x2224452801b8d46 0xc0118005003e 0x227c0628962807f 0x8c30f803f1176)) (q (w 0x5c01a80030026 0x2201fc097000a 0x67c460839716ca 0x127403480651652) (w 0x22ac00d89008013 0x187c0028009000a 0x2600182a90046 0x61a005c1d30015)))))))) (q (q (q (q (q (w 0x4c04b803f0012 0x2600b8005006a 0x104c64880770301 0x52c04d80a704d2) (w 0x188c004401381b6 0x4e02180128037 0x1409381730255 0x6402a85ac807f)) (q (w 0x10e04d8413000a 0x10c00985e50411 0x1e40a5809b0826 0x36c2ab80051122) (w 0x6c15f8003003a 0x1401a845b0012 0xeaa004c003002e 0xbc1e4804d109e))) (q (q (w 0x10f402d819f0d3e 0x2262009c069093a 0x25c45a81f3057e 0x5c01a80091212) (w 0x5ea004c0050006 0xe6c1e681a90702 0x4a200bc10f00d2 0x223c00dc0fd03fa)) (q (w 0xe400d401d8072 0x22aa00dc48b074a 0x884117402f812e 0x12a01ac0d1010e) (w 0x7c4474043838e 0x223c1118962803f 0x7e040802f003e 0x5e412480850561)))) (q (q (q (w 0x230454f88890302 0x227a025c10f00d2 0x43c0258161006a 0x20400f862300d2) (w 0x7e30f8005012e 0x31a01ac1130091 0x22ec15a8d3f0222 0x32c01784a100d2)) (q (w 0x14b432087c50b02 0x222412287550e8a 0x18a400788bf153e 0x13cc001861f08fa) (w 0x2042b18009003e 0x223a024c005012e 0x17c123404b8102 0x14068804b0032))) (q (q (w 0x2512026c8fb0092 0x1f9c0c681130072 0x1f0c3dd81e10816 0x188c03481610086) (w 0xc23e804d0942 0x158c004801f09e6 0x12602480050102 0x1d1432085810041)) (q (w 0x12445182450296 0x11f430f84f30102 0x18a42b18009001e 0xca004c003003e) (w 0x24477401f838e 0x12840de80348043 0x22bc00d88888067 0x122c09c801c8037))))) (q (q (q (q (w 0x24040801b0042 0x224a00ec005012e 0x188c00b806902c2 0x24040801b003a) (w 0xa004c005012e 0x6e00480179aca 0x640d2805d0b59 0x22440a5890f020a)) (q (w 0x1400d80810012 0xfa00cc8f50013 0x6e002814900be 0x53200eca5f1111) (w 0x1f1425f80cb154a 0x1c8427a82430a6e 0x3c23e86410e9a 0x634001861f117e))) (q (q (w 0x8600284a10292 0x8408580131175 0x2224459801d0fd2 0x20400483991182) (w 0x1a431180030c3e 0x4e04b8005005e 0x14200ec0390251 0x1a4250821b018e)) (q (w 0x8402d89608043 0x13d4121403580c2 0x105c0c687c90fde 0xc002803717e2) (w 0xfa4085890101a2 0x14009804b03e6 0x6aa01bc8fb0006 0xb1c13e802b0022)))) (q (q (q (w 0x356c47d890101a2 0xc02580370b02 0x23fc00280130012 0x13d459140118c3e) (w 0x14001810b12d6 0x1f9c3e182390016 0xc30f88a51946 0xeda005c0050c46)) (q (w 0x12fc272853d0756 0x9f40d58381154a 0x24001800f058e 0x7cc08580690086) (w 0x14250801b031a 0x1f744a7878a806f 0x1d343908037163e 0x187c1cc800f0c82))) (q (w 0x11f4250801b039e 0x10c00581f30216 0x20400880690066 0xc00280130012) (w 0x6f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,100609676443681),(1,983093),(2,1245237),(3,7933059328928937877544),(4,15502581800),(5,21011472506321949610843492111651712159502154776629),(6,17114521721),(7,1056889),(8,64685390563147261661323304),(9,64685390527118464642359336),(10,16980033590),(11,14228652085),(12,109958008315944),(13,7969952807179208007720),(14,7969952790685863182470),(15,65289927228422720554704936),(16,574473699359210129512258019368),(17,14228111481),(18,12953264180),(19,105563317805121),(20,106115153993780),(21,689131016530862120),(22,1144053406526529657),(23,13423345717),(24,38388006895676051561898013),(25,7859218305038914101384),(26,5111736737223682789426868099924008),(27,529902716763179750369050140712),(28,117108257235078),(29,12483674284),(30,1148544363044741160),(31,7969952794534153199656),(32,64382052118968643931775016),(33,7859218305038779883656),(34,72846230033291969760895016),(35,123708011634809),(37,13423263797),(39,860288144343244824),(44,1416267478904515311246736586069832860958957588),(45,132506789158952),(48,12214829110),(49,84122371432488),(50,8892344063958034096168),(52,110511187370024),(53,1843241),(54,106115557081245),(55,574473093125196682601888653352),(56,76776124561867096109613110),(57,2341937547895066642171441669351033517076581760233600622623),(58,131949852041302),(61,139096543199296),(63,1116963634611494999),(64,450613),(65,14228570165),(68,109959619485782),(69,284361451966139990237968532103827833379166192817807375),(70,708140088780875086135868735505),(73,116561118437431),(75,532533),(76,2329656651029199015403429079327669859943416007113610821719),(81,2576175538225075449395465035399212),(82,118209782013992),(92,7708187197865530131992532612743245),(99,574469467639090998014450401412),(102,846760851511083048),(104,132504104607784),(108,119311441756313),(110,8449514106052710301736),(116,1031434827398684712),(118,65289927318492512938655798),(130,132506789404712),(133,123159664861280),(141,65289927048272686871511094),(152,5903647236803349585960),(155,106115691372716),(156,65289927318514504312086568),(158,90718635196456),(161,8892235973168259457064),(162,100617059360808),(165,127005875298344),(175,125905155432488),(179,100616522227752),(193,7121298999746992775321),(203,8301940157310250983464),(213,9798992004),(216,58034601211620937035071528),(228,116560447348761),(232,1121528813467148328),(237,548888),(238,7896075758891352981590),(239,1008872843427635255),(240,314474552489441284032781590545),(249,8301994206005082398760),(252,1085491218207727668),(255,123151745474625),(259,8560194564996805632040),(260,8560194570494497988648),(262,1153058409979510824),(269,574473699359210129510244614277),(271,72845750562080487002808360),(275,8301994206003068969000),(279,1044931881580167208),(291,8892371075659052679208),(303,2040001),(311,1966273),(316,16711745600),(334,105565331071029),(377,2576175540340474259280834415018016),(381,32071195498580538706124423652719689816),(388,106115557072948),(399,14905541226988472623148),(421,1144019871287582878),(424,1876020),(447,118209782341785),(454,1135037413527888044),(460,126458199482487),(476,1744948),(504,84122639843380),(519,77380624486820780614983845),(529,3925388515712633758514657782762701783212589121),(535,1015860),(548,968358592548855860),(589,1121515616441466934),(617,16912449588),(635,38388007003778938716274776),(662,14020097521897922011165),(677,633902074024950218950148726942),(678,105563317805080),(693,38388007003775639711572030),(696,14093884498192089227295),(721,7969961819875954598024),(726,954863736585379972),(740,1135037413527748780),(875,3547423),(892,3318097),(912,3514721),(919,3449191),(968,13208413748962578186278),(974,118210252169369),(989,38388006895680449608409117),(1037,314474552120375782775898505247),(1046,574473094970082794893888102536),(1049,105565331071001),(1094,77380144799411771899814089),(1158,106115154411670),(1213,869295344537821337),(1216,3383639),(1218,3416445),(1223,3383679),(1299,69521167687169556727668870),(1369,2039860),(1383,13356163207),(1409,38388007003775639510253630),(1434,136905372737737),(1440,115457138711705833821421599),(1465,70125667490469417988456581),(1525,117655865049153),(1569,1032480380771010924905849700397),(1639,7969961814378463568008),(1641,8302007711304795758728),(1671,1144036915261579422),(1689,900820541056934020),(1708,1035937873579024485),(1709,1035953272043544681),(1735,7969862735186594308232),(1757,116560447348801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2713033 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2c01b85810041 0x10c01980810012 0x14009801100d2 0x1430f8011006a) (w 0x224005c0810012 0x16c03a40118006 0xc00480110042 0x14040800b1126)) (q (w 0x4614e80028017 0x2043f387bb0f85 0x9ba009c00308fa 0x10c009810b00ca) (w 0x1a400580110066 0x182009c0050096 0x4e0018013057e 0x2fc0d8806f040d))) (q (q (w 0x16c10d80c70252 0x188c25082a91176 0x14017800900d2 0x8600182cf0026) (w 0x60c157814500d9 0x47c0228d32805f 0x51403982af11e6 0xbec3f7806d0982)) (q (w 0x71c02081830036 0x1c8429680b90f92 0x1d143a68985131e 0x15ac320831b0e8e) (w 0x191c08a81db001e 0x13cc23e826f01a2 0x6600180050032 0x78401c81310ef9)))) (q (q (q (w 0x25ec0de87c902ce 0xce00280f50082 0x26140b7808d0115 0x1d9426184c10dae) (w 0x2d04179823f0ed6 0x674017831b026e 0x47c058877d025e 0x76c007802b00c6)) (q (w 0x9bc06888f7022a 0x32c00480191ab2 0x1eec3e481c70036 0x11f427980330fde) (w 0x34ca015c0050006 0xac091822f02be 0x1eec3e480cb038e 0x16046ad80330fde))) (q (q (w 0x2413780d10032 0x13cc001847d000a 0x86c063801c8033 0x9bc00ec05b0286) (w 0x42c00c84a100d2 0x241cc802103e6 0x14009800b0006 0x1284034801c8033)) (q (w 0x64010896111fe 0x24002861f0026 0x4a200cc8ef0027 0x16c059821b018e) (w 0x1fcc262892100b2 0x6c6c787cd031a 0x6425080690086 0x22bc040889303ba))))) (q (q (q (q (w 0x1408a81db012e 0x4c48d891d0016 0x25c03840198012 0x4c00c89250102) (w 0x2e001800b0cbe 0x24005803d1229 0x2c04140138006 0x6e00580168033)) (q (w 0x7600580091211 0x14b404c802f0f95 0x1d344c289810e42 0x190418d87470e8a) (w 0x241cc800f0ad6 0x13cc13780d10016 0xc002801908fa 0x3e00d801d0026))) (q (q (w 0x3a406e85ad1219 0x1a40078583120e 0x9bc068800b11da 0x7400180050032) (w 0x11c00c400f8036 0x14007810b0036 0xb4489400f8006 0xf400c801b001e)) (q (w 0x3e00180090016 0x2e007800b1205 0x3e005801f0009 0x3b2009c0810029) (w 0x224444f805b16e6 0x1f0c3f38031083a 0x1254034800f0b46 0x3445280050022)))) (q (q (q (w 0x4c45180030016 0x3e040888f0102 0x89c01f80f10235 0x124400881d30272) (w 0x2c040800f112a 0x3e0408891000a 0x140078007002d 0x2b3c23a40078016)) (q (w 0x24476848b144e 0x2c002800f01fa 0x122c06c4007800e 0xacc1ad840e8023) (w 0x34402d822f121a 0x9bc07e8069199e 0x140018009001a 0x36003800b001e))) (q (q (w 0x344768139144d 0x3c0058009000a 0x2c0028011000e 0xee4001c00305a6) (w 0x1e0018ab2800b 0xc22004c00306a1 0xc217400b8006 0x3e0018448801b)) (q (w 0xa2008c00309a5 0xc1f840138006 0x5e00181f8802b 0x4f200cc0030049) (w 0xc000401b8006 0xe00180cc8003 0x244200ec2c91221 0xb6c488401f8046)))))) (q (q (q (q (q (w 0x8e00c87a28043 0x36ec4884025915a 0x2442014c005115a 0xe7400a402b8392) (w 0x1a402d8129105a 0x564768009092a 0x2442016c0051b75 0xb6016802f800a)) (q (w 0x6aa018c0051159 0x3c16c80a50006 0xd2c01d82e105ca 0x9c32f879d06fe) (w 0x42416c80148007 0xc002890f004e 0x248a001c029005e 0xe018800317d6))) (q (q (w 0x3e00c80050f45 0xb2400ac0131121 0xbc001800f000a 0x24c4884003800e) (w 0x16c104400f800a 0x28c37c84228033 0x310c39080b9063e 0xc742d585cd130a)) (q (w 0x2c0c27b87470e9a 0x18cc2c185550c82 0x9e23e864709e6 0x9c014c005120d) (w 0x81a013c00903b6 0xad42d688ed0036 0x2244484814b020a 0xac200dc005121e)))) (q (q (q (w 0x1eac3cc814b009e 0xbc01880270036 0x3c001807f001a 0x3c16d8030801f) (w 0x22b2007c007005e 0x3c002891105b2 0x54488400f800e 0x3c0028023003a)) (q (w 0x22c2007c00f04be 0x56001800f03fe 0x3c49981df0005 0x6c00988948037) (w 0x97c00a800f1266 0x24014400f802a 0x2e005854a8027 0x4200ac54d0f65))) (q (q (w 0x2232008c53100f6 0x18041c685c91a1e 0x3c32f843d00b6 0xb0c24d40098012) (w 0x2cd40e8820d0f42 0x1ac298802d0d5e 0x1e44484401b801e 0x1cbc00c8247040a)) (q (w 0x15c440d876704ee 0x400180130fe2 0x334c21e821f0712 0x3c253806b00d2) (w 0x3417a89110036 0x3c03581970f96 0xd3c00a80050036 0x14010800511da))))) (q (q (q (w 0x2c0044001800e 0x197c35a801701a2 0x140124009801e 0x20cc004888e8017) (w 0x3c035845b0592 0x2447e400d8ca2 0x44328800d117a 0x2c007806b08b6)) (q (w 0x2c01580030002 0x11c00740038002 0xc00288ad1222 0x2cd413c40038002) (w 0x600780010006 0x60008005121d 0x1c0008005003d 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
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
  intro h28 h36 h42 h56 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713033 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z933,(R u37 Z1960 37),Z2911⟩,⟨⟨Z289,(R Z4046 u56 56),Z289,Z289⟩,Z1217,Z2233,Z3267⟩,⟨⟨Z551,(R Z4113 u36 36),Z551,Z551⟩,Z1529,Z2401,Z3670⟩,⟨Z763,Z1753,Z2647,Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3996 u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,Z2026,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z402,Z4062,Z402,Z402⟩,(R u28 Z1302 28),Z2264,Z3299⟩,⟨⟨Z606,(R Z4129 u56 56),Z606,Z606⟩,Z1563,Z2427,Z3762⟩,⟨Z789,Z1808,Z2692,(R Z3928 u36 36)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4014,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),Z2056,(R Z3073 u58 58)⟩,⟨⟨Z491,Z4078,Z491,Z491⟩,(R u28 Z1399 28),Z2332,Z3322⟩,⟨⟨(R Z665 u69 69),Z4145,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1595,Z2465,Z3835⟩,⟨Z811,Z1865,Z2792,Z3944⟩⟩,⟨⟨⟨Z183,(R Z4030 u56 56),Z183,Z183⟩,(R u21 Z1144 21),Z2192,Z3232⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,(R u85 Z1475 85),Z2376,Z3525⟩,⟨⟨Z719,(R Z4163 u56 56),Z719,Z719⟩,(R Z1653 u92 92),(R Z2590 u113 113),Z3880⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),Z2850,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨⟨Z305,Z4050,Z305,Z305⟩,Z1222,Z2252,Z3274⟩,⟨⟨Z557,(R Z4117 u42 42),Z557,Z557⟩,Z1537,Z2412,Z3716⟩,⟨Z773,Z1765,Z2662,Z3915⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1038,Z2044,(R u57 Z3000 57)⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,Z1341,Z2268,Z3304⟩,⟨⟨(R Z615 u92 92),Z4133,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1574,Z2431,Z3778⟩,⟨Z793,Z1814,(R u37 (R u21 Z2710 21) 37),Z3932⟩⟩,⟨⟨⟨Z141,Z4018,Z141,Z141⟩,(R u85 Z1103 85),Z2061,(R u57 Z3111 57)⟩,⟨⟨Z497,(R Z4082 u42 42),Z497,Z497⟩,(R u28 Z1404 28),Z2356,Z3339⟩,⟨⟨(R Z670 u69 69),(R Z4150 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1599,Z2476,Z3860⟩,⟨Z816,Z1869,Z2804,(R Z3949 u36 36)⟩⟩,⟨⟨⟨Z187,Z4034,Z187,Z187⟩,(R u85 Z1159 85),Z2201,Z3236⟩,⟨⟨Z521,Z4101,Z521,Z521⟩,Z1500,Z2381,Z3598⟩,⟨⟨Z724,Z4167,Z724,Z724⟩,(R Z1658 u92 92),Z2616,Z3885⟩,⟨Z896,(R u37 Z1910 37),Z2888,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3987,(R u65 Z31 65),(R u65 Z31 65)⟩,Z972,(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨Z334,(R Z4054 u42 42),Z334,Z334⟩,Z1226,Z2256,Z3283⟩,⟨⟨Z562,(R Z4121 u42 42),Z562,Z562⟩,Z1541,Z2416,Z3722⟩,⟨Z779,(R Z1787 u36 36),Z2680,Z3920⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4006,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2048,(R u57 Z3010 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4070,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2275,Z3308⟩,⟨⟨Z619,(R Z4137 u56 56),Z619,Z619⟩,Z1584,Z2435,Z3789⟩,⟨Z797,Z1849,(R u101 (R u85 Z2736 85) 101),(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z175,(R Z4022 u36 36),Z175,Z175⟩,(R u85 Z1108 85),(R u122 Z2160 122),Z3158⟩,⟨⟨Z501,Z4086,Z501,Z501⟩,(R u28 Z1408 28),Z2366,Z3433⟩,⟨⟨Z687,(R Z4155 u56 56),Z687,Z687⟩,Z1630,Z2486,Z3866⟩,⟨Z821,(R u101 Z1890 101),(R Z2829 u56 56),Z3953⟩⟩,⟨⟨⟨Z193,(R Z4038 u36 36),Z193,Z193⟩,(R u85 Z1170 85),(R Z2218 u105 105),Z3257⟩,⟨⟨Z542,(R Z4105 u36 36),Z542,Z542⟩,Z1513,Z2386,Z3620⟩,⟨Z749,(R u37 (R u1 Z1677 1) 37),Z2630,Z3897⟩,⟨Z921,(R u101 Z1936 101),Z2900,(R Z3970 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,Z983,(R u101 Z2000 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,(R u57 Z1239 57),Z2260,Z3295⟩,⟨⟨Z593,Z4125,Z593,Z593⟩,Z1551,Z2421,Z3756⟩,⟨Z784,Z1798,Z2686,Z3924⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4010 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),Z2052,(R u57 Z3015 57)⟩,⟨⟨(R Z484 u42 42),Z4074,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u28 Z1395 28),(R u101 Z2311 101),Z3312⟩,⟨⟨Z647,Z4141,Z647,Z647⟩,Z1588,Z2459,Z3824⟩,⟨Z807,Z1858,Z2771,Z3940⟩⟩,⟨⟨⟨Z179,Z4026,Z179,Z179⟩,Z1128,(R Z2165 u105 105),(R Z3183 u58 58)⟩,⟨⟨Z505,Z4093,Z505,Z505⟩,(R u28 Z1412 28),Z2372,Z3517⟩,⟨⟨Z708,Z4159,Z708,Z708⟩,Z1641,(R Z2562 u58 58),Z3875⟩,⟨Z827,(R u101 Z1896 101),Z2840,(R Z3957 u56 56)⟩⟩,⟨⟨⟨Z284,Z4042,Z284,Z284⟩,Z1213,(R (R Z2222 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨⟨Z546,(R Z4109 u36 36),Z546,Z546⟩,Z1519,Z2392,Z3663⟩,⟨Z757,(R (R Z1734 u36 36) u42 42),(R Z2643 u113 113),Z3901⟩,⟨Z926,(R u101 Z1940 101),Z2907,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3980,(R u65 Z19 65),(R u65 Z19 65)⟩,Z934,(R u37 Z1961 37),(R u57 Z2919 57)⟩,⟨⟨Z290,Z4047,Z290,Z290⟩,Z1218,Z2242,Z3268⟩,⟨⟨Z554,(R Z4114 u42 42),Z554,Z554⟩,Z1530,Z2402,Z3689⟩,⟨Z768,Z1754,Z2649,Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3997,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,(R (R Z2034 u36 36) u56 56),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z403,Z4063,Z403,Z403⟩,(R Z1313 u58 58),Z2265,Z3300⟩,⟨⟨(R Z612 u92 92),Z4130,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1569,Z2428,Z3763⟩,⟨Z790,Z1810,Z2693,(R Z3929 u42 42)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4015,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),Z2057,(R u122 Z3090 122)⟩,⟨⟨Z492,(R Z4079 u36 36),Z492,Z492⟩,(R u28 Z1400 28),Z2343,Z3327⟩,⟨⟨(R Z666 u69 69),Z4146,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1596,Z2468,Z3854⟩,⟨Z813,Z1866,Z2793,Z3945⟩⟩,⟨⟨⟨Z184,Z4031,Z184,Z184⟩,(R u85 Z1156 85),Z2193,Z3233⟩,⟨⟨Z516,Z4098,Z516,Z516⟩,(R u85 Z1481 85),Z2378,Z3564⟩,⟨⟨Z720,(R Z4164 u56 56),Z720,Z720⟩,(R Z1654 u92 92),Z2594,Z3881⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),Z2855,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u101 Z1985 101),(R u57 Z2924 57)⟩,⟨⟨Z308,Z4051,Z308,Z308⟩,Z1223,Z2253,Z3276⟩,⟨⟨Z558,(R Z4118 u42 42),Z558,Z558⟩,Z1538,Z2413,Z3718⟩,⟨Z775,Z1782,Z2677,Z3917⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1039 u92 92),Z2045,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z434 65),(R Z4067 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1367,Z2269,Z3305⟩,⟨⟨(R Z616 u92 92),Z4134,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1580,Z2432,Z3784⟩,⟨Z794,Z1817,(R u37 (R u21 Z2716 21) 37),Z3933⟩⟩,⟨⟨⟨Z152,Z4019,Z152,Z152⟩,(R u85 Z1104 85),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨Z498,Z4083,Z498,Z498⟩,(R u28 Z1405 28),Z2359,Z3341⟩,⟨⟨Z671,Z4151,Z671,Z671⟩,Z1603,Z2482,Z3861⟩,⟨Z817,Z1870,Z2806,(R Z3950 u42 42)⟩⟩,⟨⟨⟨Z190,Z4035,Z190,Z190⟩,(R u85 Z1166 85),Z2203,Z3237⟩,⟨⟨Z531,Z4102,Z531,Z531⟩,Z1507,Z2382,Z3608⟩,⟨Z736,Z1659,Z2618,Z3886⟩,⟨Z901,(R u101 Z1932 101),Z2893,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3988,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,(R u101 Z1996 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z335,Z4055,Z335,Z335⟩,Z1227,Z2257,Z3292⟩,⟨⟨Z564,(R Z4122 u42 42),Z564,Z564⟩,Z1542,Z2417,Z3724⟩,⟨Z780,(R Z1788 u36 36),Z2682,Z3921⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),Z2049,(R u57 Z3011 57)⟩,⟨⟨Z459,Z4071,Z459,Z459⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2276,Z3309⟩,⟨⟨Z621,Z4138,Z621,Z621⟩,Z1585,Z2456,Z3816⟩,⟨Z804,Z1851,(R u101 (R u85 Z2742 85) 101),Z3937⟩⟩,⟨⟨⟨Z176,(R Z4023 u42 42),Z176,Z176⟩,(R u85 Z1109 85),Z2161,(R Z3179 u58 58)⟩,⟨⟨Z502,Z4087,Z502,Z502⟩,(R u28 Z1409 28),Z2367,Z3439⟩,⟨⟨Z694,Z4156,Z694,Z694⟩,Z1634,Z2487,Z3868⟩,⟨Z822,(R u101 Z1891 101),(R Z2830 u56 56),Z3954⟩⟩,⟨⟨⟨Z247,(R Z4039 u42 42),Z247,Z247⟩,(R u85 Z1171 85),(R (R Z2219 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z543,(R Z4106 u36 36),Z543,Z543⟩,Z1515,Z2388,Z3641⟩,⟨Z751,(R u101 (R u65 Z1692 65) 101),Z2639,Z3898⟩,⟨Z922,(R u101 Z1937 101),Z2903,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3993 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,Z985,Z2009,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z360,Z4059,Z360,Z360⟩,(R u57 Z1242 57),Z2261,Z3296⟩,⟨⟨Z596,Z4126,Z596,Z596⟩,Z1553,Z2424,Z3758⟩,⟨Z785,Z1799,Z2689,Z3925⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4011,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1073 85),Z2053,Z3052⟩,⟨⟨Z486,(R Z4075 u56 56),Z486,Z486⟩,(R u28 Z1396 28),(R u101 Z2317 101),Z3314⟩,⟨⟨Z648,Z4142,Z648,Z648⟩,Z1589,Z2460,Z3825⟩,⟨Z808,Z1859,Z2773,Z3941⟩⟩,⟨⟨⟨Z180,Z4027,Z180,Z180⟩,Z1129,Z2170,(R Z3184 u58 58)⟩,⟨⟨Z506,Z4094,Z506,Z506⟩,(R u28 Z1413 28),Z2373,Z3519⟩,⟨⟨Z710,Z4160,Z710,Z710⟩,Z1642,(R Z2563 u58 58),Z3876⟩,⟨Z830,(R u101 Z1898 101),Z2841,Z3958⟩⟩,⟨⟨⟨Z286,Z4043,Z286,Z286⟩,Z1214,Z2223,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z547,(R (R Z4110 u36 36) u56 56),Z547,Z547⟩,Z1520,Z2394,Z3665⟩,⟨Z758,Z1749,(R (R Z2644 u113 113) u123 123),Z3905⟩,⟨Z929,(R u101 Z1941 101),Z2908,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3981,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u37 Z1962 37),(R u57 Z2921 57)⟩,⟨⟨Z291,Z4048,Z291,Z291⟩,Z1219,Z2250,Z3270⟩,⟨⟨Z555,(R Z4115 u42 42),Z555,Z555⟩,Z1532,Z2409,Z3694⟩,⟨Z771,Z1756,Z2651,Z3913⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3998,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1036 u92 92),Z2042,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z404,Z4064,Z404,Z404⟩,Z1331,Z2266,Z3301⟩,⟨⟨Z613,Z4131,Z613,Z613⟩,Z1572,Z2429,Z3764⟩,⟨Z791,Z1811,Z2695,Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),Z2059,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z495,(R Z4080 u36 36),Z495,Z495⟩,(R u28 Z1401 28),Z2345,Z3328⟩,⟨⟨(R Z668 u69 69),Z4148,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1597,Z2473,Z3858⟩,⟨Z814,Z1867,Z2794,Z3946⟩⟩,⟨⟨⟨Z185,Z4032,Z185,Z185⟩,(R u85 Z1157 85),Z2194,Z3234⟩,⟨⟨Z517,Z4099,Z517,Z517⟩,(R u85 Z1487 85),Z2379,Z3570⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,(R Z1655 u92 92),Z2600,Z3882⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),Z2856,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨Z309,Z4052,Z309,Z309⟩,Z1224,Z2254,Z3277⟩,⟨⟨Z559,(R Z4119 u42 42),Z559,Z559⟩,Z1539,Z2414,Z3719⟩,⟨Z777,Z1783,Z2678,Z3918⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1040 u92 92),Z2046,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z437 65),(R Z4068 u42 42),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1384,Z2270,Z3306⟩,⟨⟨(R Z617 u92 92),Z4135,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1582,Z2433,Z3786⟩,⟨Z795,Z1846,(R u37 (R u21 Z2719 21) 37),Z3934⟩⟩,⟨⟨⟨Z172,Z4020,Z172,Z172⟩,(R u85 Z1106 85),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨Z499,Z4084,Z499,Z499⟩,(R u28 Z1406 28),Z2361,Z3415⟩,⟨⟨Z674,Z4153,Z674,Z674⟩,Z1605,Z2483,Z3863⟩,⟨Z819,(R u37 (R Z1888 u5 5) 37),Z2823,Z3951⟩⟩,⟨⟨⟨Z191,Z4036,Z191,Z191⟩,(R u85 Z1167 85),Z2205,Z3246⟩,⟨⟨Z539,(R (R Z4103 u36 36) u42 42),Z539,Z539⟩,Z1510,Z2383,Z3611⟩,⟨Z747,(R u37 (R u1 Z1666 1) 37),Z2620,Z3895⟩,⟨Z903,(R u101 Z1933 101),Z2894,Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,(R u101 Z1998 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z349 u69 69),Z4056,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1228,Z2258,Z3293⟩,⟨⟨Z565,(R Z4123 u42 42),Z565,Z565⟩,Z1543,Z2418,Z3737⟩,⟨Z781,Z1796,Z2683,Z3922⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4008,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),Z2050,(R u57 Z3012 57)⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2299,Z3310⟩,⟨⟨Z622,Z4139,Z622,Z622⟩,Z1586,Z2457,Z3820⟩,⟨Z805,Z1853,Z2753,Z3938⟩⟩,⟨⟨⟨Z177,Z4024,Z177,Z177⟩,(R u85 Z1111 85),(R u122 Z2162 122),(R Z3180 u58 58)⟩,⟨⟨Z503,Z4089,Z503,Z503⟩,(R u28 Z1410 28),Z2368,Z3458⟩,⟨⟨Z697,Z4157,Z697,Z697⟩,Z1635,(R u57 Z2490 57),Z3873⟩,⟨Z824,(R u101 Z1894 101),Z2837,Z3955⟩⟩,⟨⟨⟨Z261,Z4040,Z261,Z261⟩,Z1180,(R (R Z2220 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z544,(R Z4107 u36 36),Z544,Z544⟩,Z1516,Z2389,Z3645⟩,⟨Z753,(R u101 (R u65 Z1698 65) 101),(R (R Z2641 u113 113) u123 123),Z3899⟩,⟨Z923,(R u101 Z1938 101),Z2905,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3994 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,Z988,Z2011,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z400,Z4060,Z400,Z400⟩,Z1288,Z2262,Z3297⟩,⟨⟨Z598,Z4127,Z598,Z598⟩,Z1557,Z2425,Z3759⟩,⟨Z786,Z1800,Z2690,Z3926⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4012,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2054,(R u28 Z3070 28)⟩,⟨⟨Z488,Z4076,Z488,Z488⟩,(R u28 Z1397 28),(R (R Z2325 u105 105) u125 125),Z3316⟩,⟨⟨Z650,Z4143,Z650,Z650⟩,Z1591,Z2461,Z3830⟩,⟨Z809,Z1862,(R Z2776 u56 56),Z3942⟩⟩,⟨⟨⟨Z181,Z4028,Z181,Z181⟩,(R u21 Z1140 21),Z2174,(R Z3208 u125 125)⟩,⟨⟨Z507,(R Z4095 u56 56),Z507,Z507⟩,(R u28 Z1414 28),Z2374,Z3521⟩,⟨⟨Z712,Z4161,Z712,Z712⟩,Z1647,(R Z2565 u58 58),Z3878⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),Z2842,Z3960⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,Z1215,Z2229,Z3264⟩,⟨⟨Z548,(R Z4111 u36 36),Z548,Z548⟩,Z1521,Z2395,Z3666⟩,⟨Z760,Z1751,(R Z2645 u123 123),(R Z3906 u36 36)⟩,⟨Z931,Z1958,Z2909,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,Z967,(R u37 Z1969 37),(R u57 Z2922 57)⟩,⟨⟨(R Z298 u69 69),Z4049,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1221,Z2251,Z3271⟩,⟨⟨Z556,(R Z4116 u42 42),Z556,Z556⟩,Z1533,Z2411,Z3703⟩,⟨Z772,Z1763,Z2656,(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3999,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1037 u92 92),Z2043,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z405,Z4065,Z405,Z405⟩,(R (R Z1335 u89 89) u92 92),Z2267,Z3302⟩,⟨⟨(R Z614 u92 92),Z4132,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1573,Z2430,Z3776⟩,⟨Z792,Z1813,Z2699,Z3931⟩⟩,⟨⟨⟨Z139,Z4017,Z139,Z139⟩,(R u21 Z1085 21),Z2060,(R u57 Z3106 57)⟩,⟨⟨Z496,(R Z4081 u42 42),Z496,Z496⟩,(R u28 Z1403 28),Z2349,Z3331⟩,⟨⟨(R Z669 u69 69),Z4149,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1598,Z2475,Z3859⟩,⟨Z815,Z1868,Z2795,Z3948⟩⟩,⟨⟨⟨Z186,Z4033,Z186,Z186⟩,(R u85 Z1158 85),Z2195,Z3235⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,(R (R Z1496 u89 89) u125 125),Z2380,Z3579⟩,⟨⟨Z723,Z4166,Z723,Z723⟩,(R Z1657 u92 92),Z2615,Z3883⟩,⟨Z883,(R u37 Z1909 37),Z2858,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨Z331,(R Z4053 u36 36),Z331,Z331⟩,Z1225,Z2255,Z3280⟩,⟨⟨Z560,(R (R Z4120 u42 42) u56 56),Z560,Z560⟩,Z1540,Z2415,Z3721⟩,⟨Z778,Z1785,Z2679,Z3919⟩⟩,⟨⟨⟨Z87,Z4004,Z87,Z87⟩,(R Z1041 u92 92),Z2047,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1388 u89 89) u92 92),Z2273,Z3307⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,Z1583,Z2434,Z3787⟩,⟨Z796,Z1848,(R u37 (R u21 Z2720 21) 37),Z3935⟩⟩,⟨⟨⟨Z174,Z4021,Z174,Z174⟩,(R u85 Z1107 85),(R Z2086 u42 42),(R u57 Z3118 57)⟩,⟨⟨Z500,Z4085,Z500,Z500⟩,(R u28 Z1407 28),Z2362,Z3432⟩,⟨⟨Z681,(R Z4154 u56 56),Z681,Z681⟩,Z1606,Z2484,Z3864⟩,⟨Z820,(R u101 Z1889 101),Z2824,Z3952⟩⟩,⟨⟨⟨Z192,Z4037,Z192,Z192⟩,(R u85 Z1168 85),(R (R Z2217 u105 105) u123 123),Z3247⟩,⟨⟨Z541,(R Z4104 u36 36),Z541,Z541⟩,Z1512,Z2385,Z3619⟩,⟨Z748,(R u37 (R u1 Z1672 1) 37),Z2626,Z3896⟩,⟨Z920,(R u101 Z1934 101),Z2895,(R Z3969 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,Z982,(R u101 Z1999 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z352 u69 69),Z4057,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1230,Z2259,Z3294⟩,⟨⟨Z587,Z4124,Z587,Z587⟩,Z1550,Z2420,Z3739⟩,⟨Z783,Z1797,Z2685,Z3923⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4009 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),Z2051,(R u57 Z3013 57)⟩,⟨⟨Z473,Z4073,Z473,Z473⟩,(R (R Z1393 u89 89) u123 123),(R u101 Z2304 101),Z3311⟩,⟨⟨Z645,Z4140,Z645,Z645⟩,Z1587,Z2458,Z3823⟩,⟨Z806,Z1854,Z2770,Z3939⟩⟩,⟨⟨⟨Z178,Z4025,Z178,Z178⟩,(R u85 Z1112 85),(R u122 Z2163 122),(R Z3181 u58 58)⟩,⟨⟨Z504,Z4090,Z504,Z504⟩,(R u28 Z1411 28),Z2370,Z3467⟩,⟨⟨Z701,Z4158,Z701,Z701⟩,Z1636,Z2541,Z3874⟩,⟨Z825,(R u101 Z1895 101),Z2838,Z3956⟩⟩,⟨⟨⟨Z262,Z4041,Z262,Z262⟩,Z1182,(R Z2221 u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z545,(R Z4108 u36 36),Z545,Z545⟩,Z1518,Z2390,Z3661⟩,⟨Z754,Z1712,(R (R Z2642 u113 113) u123 123),Z3900⟩,⟨Z925,(R u101 Z1939 101),Z2906,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3995 u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,Z989,Z2020,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z401,(R Z4061 u56 56),Z401,Z401⟩,(R u28 Z1289 28),Z2263,Z3298⟩,⟨⟨Z600,Z4128,Z600,Z600⟩,Z1562,Z2426,Z3760⟩,⟨Z787,Z1801,Z2691,Z3927⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4013,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z2055,(R u28 Z3072 28)⟩,⟨⟨Z489,Z4077,Z489,Z489⟩,(R u28 Z1398 28),Z2329,Z3321⟩,⟨⟨Z651,(R Z4144 u56 56),Z651,Z651⟩,Z1592,Z2462,Z3833⟩,⟨Z810,Z1864,Z2791,Z3943⟩⟩,⟨⟨⟨Z182,Z4029,Z182,Z182⟩,(R u21 Z1142 21),Z2191,Z3211⟩,⟨⟨Z510,(R Z4096 u56 56),Z510,Z510⟩,(R u21 Z1449 21),Z2375,Z3524⟩,⟨⟨Z718,(R Z4162 u56 56),Z718,Z718⟩,Z1648,(R Z2567 u58 58),Z3879⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),Z2849,Z3961⟩⟩,⟨⟨⟨Z288,Z4045,Z288,Z288⟩,Z1216,Z2230,Z3265⟩,⟨⟨Z550,(R Z4112 u36 36),Z550,Z550⟩,Z1527,Z2399,Z3668⟩,⟨Z761,Z1752,(R (R Z2646 u113 113) u123 123),(R Z3907 u42 42)⟩,⟨Z932,(R u37 Z1959 37),Z2910,(R Z3977 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
