import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3391821) (lf 548883) (lf 548883)) (lf 15906218149) (lf 6778626117) (lf 7449960527)) (node (node (lf 10256632915856673923090) (lf 92369177608216) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 6936804533563976614036) (lf 16040714443) (lf 16980549845)) (node (node (lf 14966595743) (lf 126459138850916) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 138553297895628) (lf 141304224719069)) (node (lf 56628540153895) (lf 69823216672799) (lf 108203214782563847118569510) (lf 3293453))) (node (node (node (lf 647199) (lf 3490139) (lf 647199) (lf 647199)) (lf 12819226795) (lf 6912860231) (lf 1144045712696983758)) (node (node (lf 119307280490633) (lf 1376296) (lf 119307280490633) (lf 119307280490633)) (lf 105015642841255) (lf 12544308438262711230484) (lf 17114783927)) (node (lf 105563922088092) (lf 68723839311931) (lf 7181475939) (lf 115457138711704186634616894)) (node (lf 1035927981531660455) (lf 140200551833775) (lf 860263) (lf 3408159))) (node (node (node (lf 14161207443) (lf 3391851) (lf 14161207443) (lf 14161207443)) (lf 105564995961000) (lf 12175328513094859710530) (lf 1007715)) (node (node (lf 102815008776339) (lf 105565330604086) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 9003002018649834291348) (lf 1153056760108089528)) (node (lf 12013854883) (lf 103916399665325) (lf 15772442819) (lf 9445881521099733975230)) (node (lf 8560118005452542083208) (lf 141300197744825) (lf 13355992209000575549482) (lf 3211569))) (node (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 15906480325) (lf 1859795)) (node (node (lf 10805813397) (lf 1572928) (lf 10805813397) (lf 10805813397)) (lf 12416622761) (lf 6375956507) (lf 17114816747)) (node (lf 125905692565667) (lf 9298010295745849426076) (lf 130307766132933) (lf 3195139)) (node (lf 129205167022243) (lf 6644392003) (lf 9224444022773874507946) (lf 3309887)))) (node (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 125907840311491) (lf 7449927727)) (node (node (lf 86871620378770) (lf 105563317338136) (lf 86871620378770) (lf 86871620378770)) (lf 9002857884217955877012) (lf 8781650092566125297862) (lf 16443416757)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 1135028616360984732) (lf 139104664527069)) (node (lf 10847144907794660253730) (lf 106115691405471) (lf 131407277777063) (lf 3260687))) (node (node (node (lf 1695919) (lf 3375461) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 15436726471) (lf 1144045712428351662)) (node (node (lf 7969714099905612644488) (lf 139649252048936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653869361651925142) (lf 119311307530389) (lf 17249001657)) (node (lf 2885984291) (lf 68723570860077) (lf 6913024067) (lf 141304358985967)) (node (lf 31339370061861) (lf 9371810785588483047582) (lf 7047258153) (lf 3309861))) (node (node (node (lf 15944596496403) (lf 3375473) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 113263389532354) (lf 2023669)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 12618104422856315682838) (lf 8389615723)) (node (lf 8338730055520019054755) (lf 139100906021021) (lf 13134604255219359170628) (lf 2105473)) (node (lf 58827831877675) (lf 141300197728441) (lf 131407546245323) (lf 3473717))) (node (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 6376005711) (lf 2007157)) (node (node (lf 14832345237) (lf 138551351017536) (lf 14832345237) (lf 14832345237)) (lf 12416524441) (lf 1558312547454107674) (lf 2072701)) (node (lf 125906229469349) (lf 35738356244527) (lf 9003074085041039229124) (lf 3293443)) (node (lf 3288703019) (lf 15235326147) (lf 139104127639757) (lf 3440961)))) (node (node (node (node (lf 1376393) (lf 3408215) (lf 1376393) (lf 1376393)) (lf 4228243495) (lf 125358017388738) (lf 69826438291535)) (node (node (lf 1253401) (lf 128653061865496) (lf 1253401) (lf 1253401)) (lf 30239992635415) (lf 1712334) (lf 8523800631)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 9224227824150620029082) (lf 778271) (lf 9445872513900345000124)) (node (lf 127005338443943) (lf 140200686117047) (lf 8781695141208057757862) (lf 3277077))) (node (node (node (lf 1812111379) (lf 3506533) (lf 1812111379) (lf 1812111379)) (lf 4362477615) (lf 5973352457) (lf 1657395038999150640)) (node (node (lf 1269787) (lf 116560312827956) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 121510599237829) (lf 17248887001)) (node (lf 3422871587) (lf 68723839311925) (lf 106993846205060452603936802) (lf 141304358887647)) (node (lf 89464347826477860678565896) (lf 70922862567457) (lf 128108608659625) (lf 3375401))) (node (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 6241755205) (lf 2007219)) (node (node (lf 4093911069) (lf 105565599039546) (lf 4093911069) (lf 4093911069)) (lf 12953526455) (lf 5973385241) (lf 1040507)) (node (lf 55528894275619) (lf 139101174472877) (lf 13134604253569890156580) (lf 8658067521)) (node (lf 10994736874783114616866) (lf 9445602264933595545776) (lf 131407411962027) (lf 3424567))) (node (node (node (lf 954848893111279762) (lf 3539325) (lf 954848893111279762) (lf 954848893111279762)) (lf 93091568007182266614972436) (lf 6375989319) (lf 7852564565)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665770) (lf 8389369941) (lf 114852675792889672658288700)) (node (lf 1026919682362613922) (lf 35738356211743) (lf 9003074083391570215076) (lf 3482023)) (node (lf 11879686315) (lf 14161633475) (lf 1135037413930598604) (lf 3375433)))) (node (node (node (node (lf 1417373) (lf 3539287) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 647239) (lf 140203773485263)) (node (node (lf 84628054252200188107194376) (lf 100066832859176) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407757334) (lf 116562394103954) (lf 2089207)) (node (lf 106113677910173) (lf 1548349) (lf 14966964382) (lf 2089087)) (node (lf 127005875298467) (lf 105015911309471) (lf 1908841) (lf 3490073))) (node (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681343016) (lf 1663051) (lf 958563)) (node (node (lf 10404224882845128286226) (lf 128654940913716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558569) (lf 9003002018649834406084) (lf 1153056760913527000)) (node (lf 11476967587) (lf 106115557187765) (lf 15369789603) (lf 140204310257855)) (node (lf 128104447385737) (lf 96718788228421268019740704) (lf 1925227) (lf 3506473))) (node (node (node (lf 10182981046451145187346) (lf 3473779) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12148170915) (lf 15906480331) (lf 2023603)) (node (node (lf 10805813403) (lf 128655343566906) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 14564360344) (lf 1007675)) (node (lf 10773132750418941878306) (lf 7084401006900703232156) (lf 128108474425509) (lf 17249050817)) (node (lf 129205167038635) (lf 9445602263833815416992) (lf 9224444023324234498218) (lf 3359035))) (node (node (node (lf 2080579607) (lf 3441023) (lf 2080579607) (lf 2080579607)) (lf 101716973740181) (lf 14027448519) (lf 2007269)) (node (node (lf 86441664369572614550798358) (lf 1884262) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559987) (lf 68725718556749) (lf 141304224768221)) (node (lf 30239321546787) (lf 69823216705591) (lf 56631493189671) (lf 3178765)) (node (lf 11879686309) (lf 5704818755) (lf 1135037413527748780) (lf 3162443))))) (node (node (node (node (node (lf 141841429446674) (lf 3539279) (lf 141841429446674) (lf 141841429446674)) (lf 15906349229) (lf 6778691653) (lf 7449960495)) (node (node (lf 100615582834835) (lf 98966247473176) (lf 100615582834835) (lf 100615582834835)) (lf 9002857885867424759972) (lf 14966972615) (lf 16980549813)) (node (node (lf 10671579287) (lf 128658162139236) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 121510263619740) (lf 141304224653533)) (node (lf 56628540137507) (lf 96114251527134608588390430) (lf 108203214782563297027211302) (lf 3162383))) (node (node (node (lf 148439304618014) (lf 3318163) (lf 148439304618014) (lf 148439304618014)) (lf 16040452267) (lf 127007486173379) (lf 1144045712696983726)) (node (node (lf 119309428007061) (lf 125355600674856) (lf 119309428007061) (lf 119309428007061)) (lf 105015642742935) (lf 12544308436063486509076) (lf 16577781943)) (node (lf 105563922088088) (lf 33539064504365) (lf 6778806339) (lf 115457138711704186097745982)) (node (lf 1035927981531652258) (lf 140200551833759) (lf 7047274537) (lf 3178785))) (node (node (node (lf 14161240211) (lf 3441003) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 129206509478091) (lf 1007667)) (node (node (lf 86871888846994) (lf 116560447045686) (lf 86871888846994) (lf 86871888846994)) (lf 31339638497305) (lf 1540295950055702598) (lf 1153055660596461752)) (node (lf 15235080355) (lf 103916399665309) (lf 15772442787) (lf 9445881521099197104318)) (node (lf 8560118009301034123400) (lf 141300197744817) (lf 13355938164155175485482) (lf 3375413))) (node (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 15906611405) (lf 1859763)) (node (node (lf 12684894365) (lf 125357211287616) (lf 12684894365) (lf 12684894365)) (lf 12416622745) (lf 1558312547588472906) (lf 17114816699)) (node (lf 125906229436579) (lf 9298023808193998979228) (lf 130307766132901) (lf 3219847)) (node (lf 837765199746654370) (lf 13356277955) (lf 139104127639781) (lf 3350935)))) (node (node (node (node (lf 13020446866) (lf 3473749) (lf 13020446866) (lf 13020446866)) (lf 4228259887) (lf 125908377182403) (lf 8523735119)) (node (node (lf 100065759912082) (lf 1245208) (lf 100065759912082) (lf 100065759912082)) (lf 9002857885867424645268) (lf 1712209) (lf 2023543)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 1826911) (lf 139104127525053)) (node (lf 100616656707747) (lf 140200686117051) (lf 128108608413863) (lf 3293455))) (node (node (node (lf 13825851550) (lf 3391845) (lf 13825851550) (lf 13825851550)) (lf 1450033) (lf 5436399685) (lf 1657395038999347280)) (node (node (lf 7969822186296669536392) (lf 100067638165556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076626847213796245654) (lf 121510330785989) (lf 16577667257)) (node (lf 3422855203) (lf 68723570860061) (lf 6913024035) (lf 141304358985919)) (node (lf 89464347826477860678582308) (lf 1581121) (lf 7047258153) (lf 3162407))) (node (node (node (lf 29138736029715) (lf 3408241) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 128656552321218) (lf 2056437)) (node (node (lf 2214830107) (lf 128655075131446) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 1540295950055555094) (lf 1024123)) (node (lf 1351717) (lf 106115557138605) (lf 13134604255219359170596) (lf 8658083965)) (node (lf 58827831894059) (lf 141300197728433) (lf 131407546245291) (lf 3506485))) (node (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (lf 93089501971846011145191444) (lf 7449747535) (lf 8389566565)) (node (node (lf 14832607389) (lf 139650862661696) (lf 14832607389) (lf 14832607389)) (lf 7084382990303170461848) (lf 1558312547588325402) (lf 68727329235005)) (node (lf 125906229502117) (lf 35738356244511) (lf 9003074085041039229092) (lf 3326211)) (node (lf 3020251173) (lf 13624729795) (lf 139104127639725) (lf 3473729)))) (node (node (node (node (lf 368669) (lf 3424599) (lf 368669) (lf 368669)) (lf 7449468967) (lf 125358554316997) (lf 140203773485287)) (node (node (lf 84628054252200188107210772) (lf 138548666662936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730989123407855654) (lf 1712332) (lf 974951)) (node (lf 35736342749209) (lf 9224227824150619963546) (lf 8523604047) (lf 9445872513899808129212)) (node (lf 127005875314855) (lf 140200686117039) (lf 9076843046387410583718) (lf 3211543))) (node (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (lf 3288703017) (lf 12101532535098593296452) (lf 1657395038596497456)) (node (node (lf 3959660571) (lf 1474612) (lf 3959660571) (lf 3959660571)) (lf 35737953558581) (lf 121510599237781) (lf 17248886969)) (node (lf 6644097059) (lf 68723839311917) (lf 15504023779) (lf 141304358887615)) (node (lf 97318121824421) (lf 96718788228421268288241712) (lf 15638257833) (lf 3408169))) (node (node (node (lf 46732801155093) (lf 3359091) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 12249052440094493458500) (lf 2056439)) (node (node (lf 4093878293) (lf 116560715481146) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 729113) (lf 8523833403)) (node (lf 29140078370853) (lf 139101174472861) (lf 13134604255219358924836) (lf 17249067261)) (node (lf 102816082665643) (lf 9445602264933595545760) (lf 131407411765419) (lf 3473719))) (node (node (node (lf 954862087250813074) (lf 3359103) (lf 954862087250813074) (lf 954862087250813074)) (lf 93091568025196665124454420) (lf 7449731143) (lf 7852564533)) (node (node (lf 6375596059) (lf 128657088397396) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665754) (lf 6241820701) (lf 14020102025499227422780)) (node (lf 1026919682631049378) (lf 69823350956087) (lf 9003074085041038983332) (lf 3514795)) (node (lf 11611234469) (lf 15235375299) (lf 1135037413930598572) (lf 3424585)))) (node (node (node (node (lf 1679517) (lf 3359067) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 6912860231) (lf 140203773485231)) (node (node (lf 119307280507029) (lf 102265856147496) (lf 119307280507029) (lf 119307280507029)) (lf 93696104730988573316399126) (lf 1744981) (lf 2023655)) (node (lf 106113677910169) (lf 35738222026805) (lf 17047478430) (lf 69826438225983)) (node (lf 127005875364007) (lf 140200551866551) (lf 7047274597) (lf 3522841))) (node (node (node (lf 14161191059) (lf 3506535) (lf 14161191059) (lf 14161191059)) (lf 106114751766697) (lf 7181279307) (lf 958515)) (node (node (lf 87421711769747) (lf 138550545711156) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558553) (lf 9003002018649834406036) (lf 1153056760913526968)) (node (lf 12013838499) (lf 106115557187757) (lf 15772475619) (lf 140203773386943)) (node (lf 6789194545579406164104) (lf 96718788228420168508112928) (lf 61030076801099) (lf 3162411))) (node (node (node (lf 10182981059645553156114) (lf 3506547) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12148170899) (lf 14027432133) (lf 2056419)) (node (node (lf 10537361557) (lf 138550948364346) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 6376104011) (lf 17114833147)) (node (lf 10773348923201055662114) (lf 9298023808194401697964) (lf 130307497681093) (lf 141304291885248)) (node (lf 102816082649251) (lf 1597507) (lf 8781713157805590528170) (lf 3391803))) (node (node (node (lf 3691192343) (lf 3473791) (lf 3691192343) (lf 3691192343)) (lf 99517816152213) (lf 14966989007) (lf 2007253)) (node (node (lf 10805829787) (lf 1917034) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 68725718556701) (lf 141304224768189)) (node (lf 56627600613411) (lf 69823216705583) (lf 108203214782563847118798918) (lf 3195149)) (node (lf 12685025453) (lf 6778560579) (lf 1957999) (lf 3195211))))) (node (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 55531042086981) (lf 8523735143)) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 9002857885867424759956) (lf 16040714439) (lf 16443547861)) (node (node (lf 12819095707) (lf 138553766936676) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 138553297895580) (lf 141304224653501)) (node (lf 56628540203047) (lf 106115691405495) (lf 128108608643239) (lf 3211535))) (node (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 13826056386) (lf 1076488969238724782)) (node (node (lf 119307817394313) (lf 126455112319016) (lf 119307817394313) (lf 119307817394313)) (lf 7010591510958326464662) (lf 121510599237843) (lf 17249001705)) (node (lf 105563922071704) (lf 33539064504349) (lf 6778806307) (lf 115457138711701987074490430)) (node (lf 1384489) (lf 7084410014100092207262) (lf 7047274537) (lf 3178789))) (node (node (node (lf 7748434236364146507923) (lf 3457387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 129206375243971) (lf 811059)) (node (node (lf 102265051635858) (lf 1490998) (lf 102265051635858) (lf 102265051635858)) (lf 35737953443865) (lf 1540295950055702550) (lf 2056315)) (node (lf 12013887651) (lf 139100906021045) (lf 8634112179769926238370) (lf 9445881518900173848766)) (node (lf 8560118009301034107016) (lf 141300197744801) (lf 13355992209000575352874) (lf 3391797))) (node (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 8707854109071898132676) (lf 1728691)) (node (node (lf 14832378013) (lf 126456722931776) (lf 14832378013) (lf 14832378013)) (lf 12953526441) (lf 1558312547588472858) (lf 16846250171)) (node (lf 99517413531813) (lf 1564735) (lf 134705812644037) (lf 3227907)) (node (lf 1053937981860438178) (lf 13624713411) (lf 130307900350669) (lf 3375425)))) (node (node (node (node (lf 2751668233) (lf 3490133) (lf 2751668233) (lf 2751668233)) (lf 3154468903) (lf 125908377247941) (lf 8523735087)) (node (node (lf 100066162573463) (lf 125354526933016) (lf 100066162573463) (lf 100066162573463)) (lf 1499191) (lf 663631) (lf 8523800679)) (node (node (lf 14966841503) (lf 138554169589866) (lf 14966841503) (lf 14966841503)) (lf 7010609527555859234970) (lf 778319) (lf 9445872513900345131228)) (node (lf 127004935774371) (lf 106115691372719) (lf 9076870068535266394310) (lf 3178773))) (node (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 5973352517) (lf 1657395038999347248)) (node (node (lf 7969822190145161576584) (lf 102266661453876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651826838) (lf 121510330785941) (lf 17248985321)) (node (lf 6644080675) (lf 35738221977645) (lf 7181459523) (lf 141304358953199)) (node (lf 89464347790445215167578120) (lf 35738356260897) (lf 860201) (lf 3227943))) (node (node (node (lf 46732801122323) (lf 3441009) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 1679437) (lf 2007267)) (node (node (lf 1946378261) (lf 138550679928886) (lf 1946378261) (lf 1946378261)) (lf 12416639157) (lf 1777753) (lf 8389615675)) (node (lf 29139809902627) (lf 106115557138589) (lf 13134550210374361710628) (lf 70927023841345)) (node (lf 58827831861283) (lf 141300197728417) (lf 130307900334251) (lf 3359031))) (node (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (lf 93091568025198314593337380) (lf 6375989323) (lf 8389566549)) (node (node (lf 8117414157133615939732) (lf 1736788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 1810525) (lf 14020102025499227619420)) (node (lf 810742502202319010) (lf 69823350956091) (lf 8707908163813707907236) (lf 3416479)) (node (lf 3288703013) (lf 14161600707) (lf 139104127590605) (lf 3522881)))) (node (node (node (node (lf 630813) (lf 3473751) (lf 630813) (lf 630813)) (lf 7449600047) (lf 1630279) (lf 131407411994831)) (node (node (lf 84628054252196339615170568) (lf 139648178307096) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104730989123407855638) (lf 14295916739) (lf 7986798647)) (node (lf 35736342732825) (lf 9224218816401005428890) (lf 8523604047) (lf 9335178535360133824700)) (node (lf 100617059360931) (lf 140200686117023) (lf 9076870068535266164902) (lf 3277079))) (node (node (node (lf 3422740499) (lf 3408231) (lf 3422740499) (lf 3422740499)) (lf 4362477613) (lf 12101532535097922191368) (lf 974965)) (node (node (lf 3959676955) (lf 125356405981236) (lf 3959676955) (lf 3959676955)) (lf 31339772813353) (lf 119311307415701) (lf 17248755897)) (node (lf 3422904355) (lf 68723839311901) (lf 15772459235) (lf 141304358756543)) (node (lf 128104447402149) (lf 96718788228421268288241696) (lf 15638241449) (lf 3424553))) (node (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (lf 12282405043) (lf 13758980293) (lf 2023651)) (node (node (lf 6241361941) (lf 1523770) (lf 6241361941) (lf 6241361941)) (lf 12416639145) (lf 5973385241) (lf 1007723)) (node (lf 55528357437477) (lf 139100905971885) (lf 130307766132963) (lf 141304359002305)) (node (lf 102815948431523) (lf 9445602264933595480224) (lf 129207851638955) (lf 3506487))) (node (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 93091568025198314593222676) (lf 7449862223) (lf 7852433461)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550600218) (lf 8389369933) (lf 14020088513050675216444)) (node (lf 1026919682631073957) (lf 34638576148527) (lf 1892455) (lf 3547567)) (node (lf 12684992683) (lf 8338874188302428700867) (lf 1067481769849749676) (lf 3457353)))) (node (node (node (node (lf 1679533) (lf 3391835) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 843847) (lf 140203773452495)) (node (node (lf 119307280507017) (lf 105564391079976) (lf 119307280507017) (lf 119307280507017)) (lf 101717107957927) (lf 51132995510293) (lf 2023607)) (node (lf 106113677893785) (lf 35738222026797) (lf 1859683) (lf 115457138711704186634747998)) (node (lf 819750800968704162) (lf 140200551866543) (lf 7047274597) (lf 3244315))) (node (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (lf 97318457409704) (lf 7181295691) (lf 1007735)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 31339772715033) (lf 9002984002601856041108) (lf 1153056760913395896)) (node (lf 15235063971) (lf 106115557187741) (lf 15504007363) (lf 9445881521099734106334)) (node (lf 8560118009301034123428) (lf 141300197744829) (lf 61030076801067) (lf 3195179))) (node (node (node (lf 99516071190675) (lf 3539315) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 14832771277) (lf 2056403)) (node (node (lf 12684861595) (lf 139650460008506) (lf 12684861595) (lf 12684861595)) (lf 12953526453) (lf 8255168605) (lf 16980599019)) (node (lf 99517145063587) (lf 9298023808194401697948) (lf 130307497681061) (lf 3162371)) (node (lf 129204361715875) (lf 5033730115) (lf 9224444023324234301610) (lf 3440955))) (node (node (node (lf 3691175955) (lf 3506559) (lf 3691175955) (lf 3691175955)) (lf 103916265447573) (lf 13893198023) (lf 2007221)) (node (node (lf 10805829783) (lf 2064508) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 139103053717709) (lf 139105067180253)) (node (lf 30239724216359) (lf 69823216705567) (lf 108203214782563847118798886) (lf 3244301)) (node (lf 15906250925) (lf 55531042021443) (lf 7449960551) (lf 3244363))))) (node (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 117111747289283) (lf 7449927759)) (node (node (lf 100615985488019) (lf 102264782405656) (lf 100615985488019) (lf 100615985488019)) (lf 9002839869819446395028) (lf 16040845519) (lf 16443547829)) (node (node (lf 14966579355) (lf 128658296356966) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 138553297830044) (lf 141304224522429)) (node (lf 10846928735012546469922) (lf 106115691405487) (lf 131407277777095) (lf 3244303))) (node (node (node (lf 1695903) (lf 3342691) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 15436669122) (lf 1144045712696787118)) (node (node (lf 6789122479188201341064) (lf 138549740404776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076653869361651925158) (lf 119311307530437) (lf 17249001689)) (node (lf 2617548835) (lf 68723570860085) (lf 7181492323) (lf 115457101795695841518534718)) (node (lf 26940786663461) (lf 9371810785588751483038) (lf 860261) (lf 3227941))) (node (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 129206509461699) (lf 13651140118578578866226)) (node (node (lf 102265185853586) (lf 125356540198966) (lf 102265185853586) (lf 102265185853586)) (lf 106115288719541) (lf 1540295949652901910) (lf 8523849851)) (node (lf 15235113123) (lf 139100906021037) (lf 1876069) (lf 9408965512754617893054)) (node (lf 1400875) (lf 106115557171361) (lf 13355992207350703931434) (lf 3424565))) (node (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 1695823) (lf 9224480056518695862450)) (node (node (lf 12684861589) (lf 128655746220096) (lf 12684861589) (lf 12684861589)) (lf 12953526425) (lf 12765696389844770045978) (lf 1144052860663447738)) (node (lf 125905692598437) (lf 35738356244535) (lf 130307497435301) (lf 3260675)) (node (lf 1417261) (lf 14161584323) (lf 130307900350637) (lf 3408193)))) (node (node (node (node (lf 1245321) (lf 3359063) (lf 1245321) (lf 1245321)) (lf 7449468971) (lf 116561924366530) (lf 69826438324327)) (node (node (lf 100066162565266) (lf 126454038577176) (lf 100066162565266) (lf 100066162565266)) (lf 65425170178103) (lf 663629) (lf 1040503)) (node (node (lf 8191210140627843104918) (lf 139653681234026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224227824150620029098) (lf 1040479) (lf 9445872513900345131196)) (node (lf 100617059377319) (lf 106115691372703) (lf 9076870068535266394278) (lf 3227925))) (node (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (lf 3288719401) (lf 5436383241) (lf 1657385142991847472)) (node (node (lf 7969822190145161560200) (lf 105565196386356) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653868811560468630) (lf 117112149942421) (lf 17248985305)) (node (lf 2886000675) (lf 35738221977629) (lf 7181459491) (lf 141304358953151)) (node (lf 89464347826477860678582280) (lf 35738356162593) (lf 15638257893) (lf 3309863))) (node (node (node (lf 29139004497941) (lf 3457393) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 6241755211) (lf 2007251)) (node (node (lf 2214830101) (lf 139650191573046) (lf 2214830101) (lf 2214830101)) (lf 106115288719529) (lf 729173) (lf 8523833451)) (node (lf 55528088969251) (lf 139101174472885) (lf 107598678058756990325784612) (lf 8658083905)) (node (lf 10994520702001000833058) (lf 7121298999747529801888) (lf 130307900137643) (lf 3408183))) (node (node (node (lf 810733705035423890) (lf 3473789) (lf 810733705035423890) (lf 810733705035423890)) (lf 93091568025198314593337364) (lf 7449731147) (lf 8389566517)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (lf 34638576050203) (lf 6241820749) (lf 14020102025499227619388)) (node (lf 1026915284316102818) (lf 35738356211759) (lf 9003056068993060733092) (lf 3449251)) (node (lf 4094009381) (lf 15235342531) (lf 139104127590573) (lf 3547567)))) (node (node (node (node (lf 147339658756124) (lf 3490135) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 581699) (lf 131407411994799)) (node (node (lf 84628054252200188107210760) (lf 98967321215016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104703966975552176150) (lf 14295916691) (lf 974903)) (node (lf 1297054836638056472) (lf 9224227823600260169882) (lf 17047478478) (lf 9445872510601273245884)) (node (lf 127005338427555) (lf 105015911309487) (lf 9076870067985174806694) (lf 3424537))) (node (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (lf 4362477609) (lf 12101532535098593296392) (lf 1007733)) (node (node (lf 3959644179) (lf 126455917625396) (lf 3959644179) (lf 3959644179)) (lf 31339772813337) (lf 121510330671253) (lf 15638143161)) (node (lf 11208532131) (lf 68723570810925) (lf 15369789635) (lf 140204578824415)) (node (lf 128104984289445) (lf 96718788228421268288176160) (lf 128108541542568) (lf 3457321))) (node (node (node (lf 10182836931263069331474) (lf 3424627) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12550840499) (lf 14832738507) (lf 2023635)) (node (node (lf 6241624093) (lf 126456320278586) (lf 6241624093) (lf 6241624093)) (lf 12416639129) (lf 14564368537) (lf 8255266875)) (node (lf 55528894308389) (lf 139100905971869) (lf 128108474425541) (lf 17249067201)) (node (lf 129204227498147) (lf 9445602264933327044768) (lf 9224444023324234498250) (lf 3522871))) (node (node (node (lf 1677910035) (lf 3408255) (lf 1677910035) (lf 1677910035)) (lf 101716973740197) (lf 100949364644900102929465414) (lf 2072821)) (node (node (lf 6375858207) (lf 1867876) (lf 6375858207) (lf 6375858207)) (lf 94905178115550791936065562) (lf 8389369885) (lf 14020102025498824769596)) (node (lf 1368103) (lf 34638576148511) (lf 61029808365607) (lf 3383707)) (node (lf 15906218155) (lf 1613893) (lf 1135037413930401964) (lf 3490121)))) (node (node (node (node (lf 13691617436) (lf 3440987) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 6912794691) (lf 140203773452463)) (node (node (lf 119307817394325) (lf 116559507521576) (lf 119307817394325) (lf 119307817394325)) (lf 105015777091751) (lf 12544308438262711230532) (lf 17114783975)) (node (lf 88521290514584) (lf 35738222026781) (lf 6913040483) (lf 115457138711704186634747966)) (node (lf 1035923583082487970) (lf 140200551866527) (lf 57731273498665) (lf 3277083))) (node (node (node (lf 12013723795) (lf 3359083) (lf 12013723795) (lf 12013723795)) (lf 105564995961004) (lf 7181262915) (lf 974947)) (node (node (lf 102814874558611) (lf 102266795671606) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542185) (lf 9003002017000365523092) (lf 1108019664322756792)) (node (lf 11476983971) (lf 139101174472891) (lf 15504007331) (lf 9445881521099734106302)) (node (lf 8560081976655523119240) (lf 106115691389089) (lf 13355992209000575549514) (lf 3244331))) (node (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 14832738501) (lf 2056371)) (node (node (lf 14832345243) (lf 116561118134336) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 6376103963) (lf 16980598971)) (node (lf 125905424130211) (lf 9298023808194401632412) (lf 125909316706469) (lf 3187075)) (node (lf 129205167055019) (lf 6644342851) (lf 9224435015574619766954) (lf 3522875))) (node (node (node (lf 3691241495) (lf 3539327) (lf 3691241495) (lf 3691241495)) (lf 103915996881045) (lf 14966972619) (lf 16980549861)) (node (node (lf 12819112095) (lf 2080894) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 139103053717661) (lf 141304224719085)) (node (lf 56628003282983) (lf 69823216672815) (lf 108203214755541699262988326) (lf 3260685)) (node (lf 12684992677) (lf 5704884293) (lf 8523735147) (lf 3342667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12f2489c15d050d 0x64c2c949158816 0xfa41f285d6922f 0x246e3b7886c9233) (w 0x1e1248ec7850045 0x247e011876110ca 0x15ea490c7010e81 0xcc437749238d26)) (q (w 0x1a441bc871e924b 0x198c32c8916924f 0x95c19c83109253 0x24b634087149257) (w 0x24be2f585e9003d 0x1de2498c8750f99 0xc00b875d10c6 0x24d63ae80029267))) (q (q (w 0x23f249bc5fd0af9 0x1d8c3bd4939925e 0x1dee3c28763802e 0x1e1630d86190055) (w 0x2c06086d111fe 0x177c2ee85410a86 0x1d4c386493b8d8a 0xac30d85d90c9a)) (q (w 0x23f436888ff0d8a 0x1d4c3a0493d8d96 0x24f40838699127f 0xd1c00f84570886) (w 0x24ec36282fd01ba 0x1b2c47e86d111fe 0x24f636888fe9277 0x414114802b0c32)))) (q (q (q (w 0x1b441ce88fe9283 0x1c424a1c4470056 0x23f43a989458cee 0x1b4436580df11fe) (w 0x4144a3c6c50186 0x23f24a4c6c5061e 0x1b2c08388ff127e 0x196418389470da2)) (q (w 0x1c3a49fc6c51292 0x252e32689498ea6 0x23fc47e892f0bb2 0xc3c36886cb1282) (w 0x1b1449f8265017e 0x24ec3658938927f 0x7a49cc93f01ba 0x17642f0820308b2))) (q (q (w 0x24fe132800a9277 0xd1c00f494184c6 0x23f44a7c349129b 0x254e22289518d96) (w 0x23f24aac349125d 0x25664aa89578d96 0x99400589530bbe 0xe7c189831704c6)) (q (w 0x1b4447f89390d8a 0x1e144ac85d892a7 0x1b1436888ff12a6 0x9944a1800a92b7) (w 0x256c18a831304c6 0x23fc4a987850bc2 0x250e49c86c50da2 0xe74015844312a1))))) (q (q (q (q (w 0xc5c36888ff073e 0x24e44a18663062a 0x25642ee49518d8a 0xc5418b839f0f0a) (w 0x1b1449c89430cc6 0x1ae249cc93d12a2 0x130c2bd84cd0b32 0x190431e880f1066)) (q (w 0x15a42da816c9287 0x1ddc40249518ae2 0x133c4a1849f12a7 0x23dc31b841d0806) (w 0x117c28588ed12a2 0x1c343a084ed09fa 0x17ec30988f90ea6 0x193c32b86610bae))) (q (q (w 0x14ec33349438d8a 0x174439f49598d3e 0x1b1434c87530cce 0x255400f89430cee) (w 0x7840ec8349068a 0x23fc49c82fb05fe 0x1cfa4a1c9570da2 0x199a4adc3110cb2)) (q (w 0x1c244ad83050e72 0xc42384c5d70e06 0x198c2e6870f0e6a 0x194438747398c9a) (w 0x172c39d87310622 0x1cec3a9895a8e77 0x1b144a186d111fe 0x257649c86cb11fa)))) (q (q (q (w 0x1c244ae87351289 0x23fc47e87390e76 0x24e436286d10d96 0x192439e47099286) (w 0x1bfc2eb47398e22 0x173433346ff8c9a 0x1ce439786ff0e2a 0x1ce6182839f0f0a)) (q (w 0x196438a85cb0e8d 0x1ce639c83110ca2 0xe7c18886511291 0x1b2c47e85cb0f0a) (w 0x24e44a186d111fe 0x252447e473b8d8a 0x250c36888ff0d96 0x1a6439e49458d8a))) (q (q (w 0x23f439c89450e06 0x1c2436888ff0d96 0x1cec36289391286 0x1924380873c928b) (w 0x23f439c873b128a 0x1c2436886cb11fe 0x1c064a189390d8a 0x24bc4a1894b0bad)) (q (w 0x199a384c0df0d8a 0x2482396c70f0e5a 0x1e14083872d0c92 0x37c49787090ba2) (w 0xc2418589430d8a 0x1cb2384c9390e02 0x1b142e885cb0cee 0x24e4380830b1286)))))) (q (q (q (q (q (w 0x192437f873e8e5b 0x1bfc3a987108dff 0x250c36287090e5a 0x255c49c87010612) (w 0x172c4a446ff927a 0x23fc32789430d8a 0x1bfc36588fd0da2 0x2f44a347019272)) (q (w 0x175c49789430086 0x23f436286610e02 0x23e2384c6ff0d96 0x1cb62cc859b0b1a) (w 0x152239cc953101d 0x604149473b8806 0x100c267849e9243 0x1ec14a493d8c6e))) (q (q (w 0x1dc4405893c928b 0x13b4396873b105e 0xfb447687530e22 0x1b143208637092a) (w 0x1cb633086570c9e 0x12224a3c771105d 0x1c442618735082a 0x202c49e84ed09ba)) (q (w 0x20bc3bb8771101e 0x133c2d385491052 0x125c47684930806 0xe7c015872d0016) (w 0x178c47b87090622 0x23f438085d70bd2 0x199436886cb11fe 0x250c37f864f0cc2)))) (q (q (q (w 0x1b14320863d0c6e 0x137649c81df03c2 0xbec368873f11fd 0x1b1436588fd0e26) (w 0x24e426e85d30b9e 0x1c3c39783108dff 0xc42380c6490cb2 0x1d4c39f470981d6)) (q (w 0x7c06f87010ba6 0x1b2c47e81d908ae 0x1b1449c84dd0b9e 0x11fc3a9873c8e5b) (w 0x1c04396839f0056 0x1b1422b801f01be 0x174c2e781df03b2 0x1b2c47e893909ba))) (q (q (w 0x1cb633b87148e03 0x13742e786c50e02 0x1c0636588fd1272 0x7c22b87530dfd) (w 0x1b2c47e87010692 0x1a6449c84dd03b2 0x128226ec6d111fe 0x247c00146ff808e)) (q (w 0x1cbe0c181850e03 0x1f4c41cc8511071 0x222c02988b2923f 0x1fc03e872e9273) (w 0x24f629c86668e5f 0x116438649438cfe 0x252e43a87b09293 0x55c2be81ab1066))))) (q (q (q (q (w 0x190431e82370302 0x23e24a9c2b30b36 0x1b5447d495d8bfa 0x1bba26ec4dd12bf) (w 0x258633783310e9a 0x20fa4b1c2290055 0x2596433883f90ea 0x199a4b3c5210b7d)) (q (w 0x25ae33e89698d36 0x17824b6c5210b81 0x1214015496f83c2 0x258a4b9c61f12e3) (w 0x11842074963890a 0x73a4bac56f0ad6 0x115c4a44207840e 0x25de36a86469293))) (q (q (w 0x177a1a5c34b003d 0x3ac283845708c6 0x25ee28f854a92f3 0x25f633884030a9d) (w 0x20ca4bfc45f003d 0xc9c136498190ea 0xb341554983848e 0x130a4c2c2550d3a)) (q (w 0x261e349850d0842 0x2626409886110f1 0x1b74387498b8e4e 0x1dcc3fb498d8bc6) (w 0x263e2d786b88fef 0x1af23dcc7f70f71 0x1d5438647f785a2 0x1f663bb87d89323)))) (q (q (q (w 0x9ae135863b04e9 0x1d6413ac2d10d75 0x217c3d649938cee 0x265643a88728f5b) (w 0x1afa4cbc9470f91 0x201a4ccc67d05c2 0x20943e5480790d6 0x202a4cdc80d0f97)) (q (w 0x128c417c82f10a2 0x267e3ac86bc933b 0xaaa3b9c7731019 0x7a4d0c2550592) (w 0xb1c154435186a2 0x1db441a49a384aa 0x1b8c1c5892a8edb 0x269e16e86ba934b))) (q (q (w 0x1f0a4a5c94b10e5 0x21ac43449a9932a 0x26b609c81e49357 0x16cc4d7c2e50d75) (w 0x26ce2f7801e9363 0x1c4438784fd09fe 0x1f0c43a8852936b 0x1dc43db49b78c8e)) (q (w 0x1ede19086f08ee3 0x1a7412a82cd0551 0x26ee206801e9373 0xc424dec25d0551) (w 0xb1c1e949bf868a 0x1b8c18849c1869e 0x1c8423a871e9387 0x1f3443a87e4938b))))))) (q (q (q (q (q (q (w 0x160e3078582938f 0x1ec23ccc8250f31 0x21ac41549c99262 0x1f1643587c49057) (w 0x272e33e82dd0d79 0x1f9a235c46b0e39 0x19f435e49cd8f8a 0x89401549cf859a)) (q (w 0x274e30e873c93a3 0x270a4eac50f0e41 0x163a4e1c25d0736 0xe144de49d78326) (w 0x153431c8552937b 0x181428f857a8a9b 0x276648d88088aa7 0x268a4edc91b0f8d))) (q (q (w 0x25f24eec6a10722 0x265441449df933a 0x1ed643087b493c3 0x1afa4f1c34f0e21) (w 0x184438e49e5859a 0x198c2ec46118d1a 0x1dbc43686ee93cf 0xc9c179476f8f8e)) (q (w 0x95c19c828293d3 0x11ae234846a93d7 0x15ea4f6c5350ccd 0x260441449ef883a) (w 0x27ce11b81b093e3 0x130a4fac875101d 0x218440949f78e72 0x27e64c484c29027)))) (q (q (q (w 0x27ee34883730e41 0x219a4fec8751051 0x280637689ff932a 0x280e33e82e30d75) (w 0x281633e82e30d79 0x7a0d6c1770359 0x21443fa4a0783fe 0x2826100801e8feb)) (q (w 0x191a505c34f0509 0x219c429c77710a6 0x2292507c6f5141b 0x1c42508c59d0b56) (w 0x14cc2b74a1386a6 0x16b42d388a2942b 0x286622f840e942f 0xd4250dc9490891))) (q (q (w 0x64c0e1435186a6 0xd6a50fc2cf143b 0x1fe21adc35d0032 0x14c137435d90c6) (w 0x288620e84c28ff3 0x15223afc75f1269 0x14c2504935933a 0x28962d3873a9447)) (q (w 0xa523bcc779002d 0x1ec14b4a27848a 0x7bc0f683ba9453 0x28b620a84c69457) (w 0x1d823bdc77b0045 0xc64141476190ca 0xfec20b8434945f 0x28ce20085489463))))) (q (q (q (q (w 0xa0a51ac60f0af9 0x20b251bc2cd04aa 0x1cfa48dc6ef1236 0x183c2bd4a398dc6) (w 0x1dd63ba87ec9477 0x1aea3f6c1990b2d 0xb541554a3d85c2 0x29062ff871c947f)) (q (w 0x2872521c9f50f85 0x8dc3164a4585aa 0x290e521826e948f 0x1ec3bb880f0989) (w 0x203e40287778d2e 0x30a524c07b0989 0x19d45114a4b8086 0x273e34e89ce949b))) (q (q (w 0x2922527c237035d 0x27dc2504a498d2e 0x130c39c849e93ef 0x1a4c20e840314a3) (w 0x2044435885494a7 0x205c41287d494ab 0x296629d85d694af 0x25f252dc3790e4d)) (q (w 0x19c40ab826d132e 0x20de430883694bb 0x21843e84a5f90f2 0xa4c530c8790fa3) (w 0x1d3c1b989fb14c7 0x15f43b6885494cb 0x15f23b6c1810c8e 0x69c3164a678302)))) (q (q (q (w 0x29063678a4094d3 0x1f32535c5d1062d 0x55c4bd47cd93fa 0x19414449fd8ce6) (w 0x29be05884e494db 0x15ea538c24504d9 0x1c72539c5fd0a4e 0x27fc3784a7593fe)) (q (w 0x29e603580ae94ef 0x212253dc2570621 0x21ce4398a7d90ea 0x1c7253fc98110cd) (w 0x1b343db4a818c0a 0x1b3419386f08f6f 0x2a1618c86f09507 0x1322543c6cb0dd9))) (q (q (w 0x25942e04a8980ea 0x2a3636486ec9517 0x1d0e3a186530e89 0xa4a3a2c7870045) (w 0x152a397c2950e5e 0x2424c47878a42 0x295c14a4499800a 0xaec5248373151f)) (q (w 0x27e438e4a9180f6 0x2a56302841d1527 0x9ba54bc36d0e3d 0x15ba3e5c80d0f96) (w 0x203629981690b62 0x1cf2427c851109d 0x19bc3784a998db6 0x16bc2c74a9b8662)))))) (q (q (q (q (q (w 0x2a7e3728666953b 0xd941534aa18a6a 0x2a962fd85d69547 0xe92553ca5f0e39) (w 0x20e440a4aa9868a 0x2ab6261857b1557 0x199a39dc51f0e75 0x14cc557c2550d0e)) (q (w 0x2ace367871e9563 0x1f5a55ac8390af5 0x19414247d78fde 0x21b43e88294956f) (w 0x1fce43087f29573 0x1b1c2a98a7f0dd9 0x2a6c1598ab89577 0x1d5c35e4ab9848a))) (q (q (w 0x2ad655a887a957b 0x130a3cbc8610f2d 0x21844164abf9026 0x2b06309873c905b) (w 0x127a404c8611011 0x100c561c6ed13b2 0x166c2a44ac58cda 0x18ce11b8632958f)) (q (w 0x2512564c6c70dd9 0x1a6454c4acb848a 0x2aac2614acd8ea6 0x2ab63498aac959f) (w 0x153e24f882f0a9d 0x1e52417c24704d9 0x8c0408789108e 0x191c52a84c28f13)))) (q (q (q (w 0x15ec4f885488f2b 0x29564cb826c93e3 0x241a3c1c8630f05 0x27f2483c51f0a42) (w 0x216252ac15714aa 0x100c4bb8549128e 0x91c12288be92ef 0x215642a864695a3)) (q (w 0x2b4e12583670525 0xd3c5544ad58572 0xa0c07380709553 0x741ac4ad7850e) (w 0xef41534ad98036 0x13f400f43bd8792 0x88c0f243c989fe 0xc541cc8a4a95b7))) (q (q (w 0x292e12e8667061e 0x2b7604a800d1141 0x235411b836d0765 0x1c7a56fc8a111fe) (w 0x134c2634ab5956a 0x1a8c4eb4ae180f6 0xab432c82a493af 0x1ec5478ae0854b)) (q (w 0x17d2156c63b0c6a 0xaba547c01b0032 0x1a3c4854ae38332 0x1a5c34788ce95cb) (w 0x2ba61b688c095cf 0xa9a575c5a9148d 0x18142be4aed8326 0x25b2577c51f0d1a))))) (q (q (q (q (w 0x742f94af18d92 0x178c2ec45f18be2 0xc3c06e893a8be7 0x26ac4254af3862e) (w 0x2bde31686ef15eb 0x1aea419ca7d1065 0x16d435d4a7d8cf2 0x36408f4af98cf2)) (q (w 0x19e435f4afb81f6 0x2bfe0f0830e95fb 0x15ca580c60f0e39 0x15f22b6c56d0c9a) (w 0x15ce34a81830a56 0x21a643588690ddd 0x2922581c9ff0ddd 0x19f44f54b059312))) (q (q (w 0x2c26439862c960f 0xc3a585c1e5061d 0x5ca586c141027e 0xcfc3874b0f8272) (w 0x279e4f3830e9623 0x23ba3b0c7610005 0x1b1c3774b138a3e 0x2c5e072801e962b)) (q (w 0x132258cc9ab1021 0x1ec15b829714ae 0x1bba58dc2450d2e 0x143c2614b1d8d92) (w 0x5c4118780963f 0x2c8606a826e8f03 0x85610a82130525 0x175a591c1f703c9)))) (q (q (q (w 0x1e0c0114b258886 0x2c9e341870e8f07 0xc42594c1d9061d 0x37c1884b2b820e) (w 0x175c22a8568965b 0x1a6451c4b2f8bca 0x28e634f8a389663 0x2102599c0d907a5)) (q (w 0x21843e3484190d6 0x194c32589ae8f8f 0x5dc20a8592935f 0x2cde0728502966b) (w 0x29f2422c8511089 0x19dc588485185ca 0x21cc38f4a7d8dbe 0x2ce600e83629623))) (q (q (w 0x8fa59dc25d15d9 0x5642a541f183e2 0x1e9259ec645049a 0xc0ad875d10c6) (w 0x1d7628f85290a56 0x2cfe0ae816503c9 0xa640bb8a2d0b29 0x2bf62da8afc945b)) (q (w 0x20320f4c1e9040d 0xb7458342078d0e 0x29f63ac8a7c901b 0x259a583c1f3161d) (w 0x1b1c4b04b0f8d92 0x2566370895892c3 0x260a493c6d3124d 0x1a6c4d849838cde)))))))) (q (q (q (q (q (q (q (w 0x27f62cf89fc9363 0x26fa558c6a31561 0x19bc54149bf84ae 0x2bb63518aec9507) (w 0x2b8a59dc6a31675 0x16d44284ae384be 0x278e34189e290a3 0x256a577c59b15dd)) (q (w 0x149c2c1495b8dc6 0x2d0633586ee8b07 0x2b822a9c68d0aa5 0x14d45974ae18d2e) (w 0x279e37289e6965f 0x294a5a1c66b1249 0x168439d4a538ce2 0x254633c89508e77))) (q (q (w 0x153a4f8c51f13e1 0x19cc52a454f8ce2 0x29963488a6494ab 0x2a4252ec5ab14b9) (w 0x1b945794a918d2e 0x25de290897695e7 0x2cf255dc59b1575 0x1b245074b3d8c76)) (q (w 0x1cbe34a872e941f 0x25be2a186e512dd 0xa3b2c7650005 0x1da400147678ece) (w 0xe3b580028ed3 0x5a3b5c77f002d 0x1e2c01140178efa 0x3e63d080f88047)))) (q (q (q (w 0x11da229c80108a5 0x209c29844779006 0x1df642c86468a63 0x191a3bfc8570c8d) (w 0x2174323478b90b6 0x1e8641288168c8f 0x1e6a400c8251041 0x1fbc3ef479b8fde)) (q (w 0x1fbe43a881a8fbf 0x20723edc86b0fb5 0x21ac229480390d6 0x205e435885488a7) (w 0x1eaa3bfc8610efd 0x218c3dd47ab90c6 0x1ef643287bc8f77 0x1e3a3fdc8650ff5))) (q (q (w 0x217c3d3478f90be 0x1d9642f87648f4f 0x1daa3b3c8470ecd 0x208c3b4476b908e) (w 0x8e41180228ed3 0x7c2001c7e30005 0x1b7c4df41f1842e 0x206e3518ae28fc7)) (q (w 0x2d022c1c68d0b05 0x166c2a9481d8d92 0x20863a88b428aa7 0x1cea411c4cf14a5) (w 0x167c52a473b8cda 0x209e3388976904b 0x2cf2423c74b1575 0x271c1d94855848a))))) (q (q (q (q (w 0xd9c15c81810526 0x7cc0b648578496 0x215e34a885690b3 0x216e2eb81f70bc1) (w 0x21761b382b90765 0x91c15f815704d9 0xa140ff816e90bf 0x218e0328861850e)) (q (w 0x2162432c1571305 0x216c2fc48598272 0x1dbc432486b8bae 0x218a43ac3270d9a) (w 0x218e344800504b6 0x25de1f2840710d5 0x26fe37783271165 0x96c4e3c4970ccd))) (q (q (w 0x12f407484b894a7 0x295428384b894ab 0x1b2c4df88d49577 0xb1415c8884937f) (w 0x226415d888095c7 0x257447d4ae395c6 0x2cf629e858c92bb 0x2225a0c10b011d)) (q (w 0x15043334b438216 0x1b1c46e4b45892a 0x9c28b4b478d9a 0x96433345178a36) (w 0x1c825a4c5430a37 0x22fa5a5c69106f2 0x16fa5a6c8d113f6 0x2d2c5744b4f8bfa)))) (q (q (q (w 0xde44604ae98e42 0x1a3451a4b5186da 0x134c5244a358a4e 0x2d5644588c516a7) (w 0xfd223dc47b0921 0x78a5abc48308fe 0x11fc5acc5e110b6 0x10342b84b5b8052)) (q (w 0x2d7e080811e96bb 0xa12264c07b0991 0x2d86344806d069a 0xeca5b1c1e115e5) (w 0x2d325b2c3670642 0x92c1494ae995d2 0x2d9e28788fe969b 0x2ba242fc31b10bd))) (q (q (w 0x26a43904b698da2 0x23ea4d4c36d10be 0x127a5b5c8f90c26 0x1c4400b84ed080a) (w 0x13418c83230eca 0x91c138882f00aa 0x2dbe201854c96db 0x2db415886bb0b32)) (q (w 0x23e447d869b0dba 0x147c29185250a42 0x20ac40387c5102e 0x1c325b8c677048e) (w 0x25241fa846108be 0x1c4459b83d296e7 0x9840058b7306a2 0x198c332865f04be)))))) (q (q (q (q (q (w 0x231434e82d10552 0x13145a5841500ea 0x2dc440888770986 0x23f44d4867711c2) (w 0x2cde0ab8b6711fe 0x2d2c5b9c81710ed 0x23e4462851f16eb 0xb9c35e869b0d3a)) (q (w 0x23f44d4867711c2 0x91c268888b11fe 0x2d9c59b8b77899a 0x2de612f819e966f) (w 0x22825bdc4d90d79 0x24ba59bc8f7166e 0x1b74386871106a6 0x22cc59b88ec96fb))) (q (q (w 0xb5c35d4b378db2 0x2cdc34788fe96ff 0x2e063b2879c966f 0x23f259bcb3711a9) (w 0x2cdc34c87410db6 0x22840ab8b70966f 0x2e0e43b8b7191fa 0x22cc5c1872111fd)) (q (w 0x22845bb88b29707 0x2dde36c88f71706 0x2dda5c1c2e70d79 0x205a5bbc8ed16ce) (w 0x2ddc46a4b85848e 0x147c2908b6a96ef 0x154424e827296d7 0x127627687110632)))) (q (q (q (w 0xad4149817916d9 0x8dc42b4551918a 0x2db626788ec90af 0x127c1c883fd0aa1) (w 0x1f0c42f849d11c2 0x2dac4298829100a 0x19dc56681570f9e 0x23f44508b710db6)) (q (w 0x22cc267824706ca 0x235447688f70db2 0xff659b836516ee 0x13f449783510e1d) (w 0x127636e8b7d09fe 0x148440b88771481 0x91c470849d11f6 0x23f445088b31352))) (q (q (w 0x2e0a2a8c67b11fe 0x2024d4c67b09ae 0x24ca040c7610f26 0xb5c35e4793816e) (w 0x154259bc69d09ae 0xb5c44445518db2 0x2dae34e86bd05a2 0x1dea2a8cb670aa1)) (q (w 0xff25b8c37d06f6 0x23dc28b82ed0aa2 0x1546299856887fb 0x2dde24a840b07e9) (w 0x14cc2d7869b0b19 0x2e1e24284249707 0x183c40b88770e39 0xde414a4b898a4e))))) (q (q (q (q (w 0x9d634e82749717 0xeca5c6c2b51241 0x2d525c7c237057e 0x26a44628b4b1312) (w 0x23e42d7869b04ea 0x1a1424e88fb1712 0x21fc3ba8ade96ab 0xdb418d82bf0e42)) (q (w 0x91c4508b5511c2 0x2d565b386d905da 0x22ca5c8c41d1559 0x21fa5aac8ff16aa) (w 0x2d5447e4b938eea 0x2a5447c4b5587fa 0x262438e4b958b5e 0x2e565b68b94972f))) (q (q (w 0x2e66004813712e9 0x3ac2814b9b833a 0x1c3c2b4845f173b 0x14d436e85e30e1a) (w 0x52c50a4b9f8cfe 0x9d44704ba187ee 0x1c845a5836d118a 0x23145a88b4c9747)) (q (w 0x2e9615882d705ce 0x13cc27783230ef1 0x1dc250826f0ebe 0x5dc5d2888b00a6) (w 0x14b429784150b26 0x204c3bf84c3098a 0x21e440487c70fa2 0x1a6c35d82b11746)))) (q (q (q (w 0x23ec5c488f90a66 0x19fc5b386d911da 0x22cc5b68247173e 0x23fc5b386d9172a) (w 0xff61fe8b5511fa 0x177c20584811435 0x7fc0fa85710bb2 0x1a1429a86dd0e1e)) (q (w 0xf243864a1b8bde 0x1a1436e85e31436 0x2d5611b83b29437 0x15bc2b4820102d9) (w 0x5fc0bd8700972b 0x1276340849c82f7 0x23e24c6c67f1319 0x2e9e2d78ba58c0a))) (q (q (w 0x249a5d1cba30e3a 0x24bc3874ba98bfe 0x2eb60ab854c9757 0xf525d7c00d035d) (w 0x1541374bb18202 0x2ed612383251767 0x20ba5dbc52d0efd 0x23920a9c32302a6)) (q (w 0x20a42a543238c0a 0xd9c4674bb990a6 0x4fc0f14bbb91d6 0x2efe29a856a977b) (w 0x2dfa5e0c5ff11f5 0x183c47d4b7f8d3a 0x14cc29a8bc391f2 0x14942918760978b))))))) (q (q (q (q (q (q (w 0x2f2630288b6978f 0x165a5e5c5211171 0x14540bd4bcd8d36 0x130c2c083df009a) (w 0x20dc3bf84a1093e 0x2a0c43688091026 0x27e4308417b848e 0x8cc57b43df8a2a)) (q (w 0x13ec1ef87830ef2 0x23e420e817b09f2 0x9d42cc8ba70b5e 0x130a0bdc3270cf2) (w 0x20e43be43df88e6 0x2f3e02684a088e7 0x12e25e8c04d04e5 0x5344994bd38816))) (q (q (w 0x13125eac82f02a6 0xc9c3774bd7805e 0x2f6e3ed82f297b3 0x1c8259bc67b166d) (w 0x13345b54bdd93fe 0x14c47b867902f6 0x21b43e3826f10ca 0x91c19384f11506)) (q (w 0x107455f417b91c2 0x16bc5d188f910f2 0x2afc43a88f6957f 0x9d435e84cd16ce) (w 0xb440bd88ed0cf6 0xdb446288e10d3a 0x2d1c1be837906f6 0x2d9c390417b85da)))) (q (q (q (w 0x2dae4338995157f 0x2d1c5b582ed137d 0x22841fe817b05da 0x23dc33c8ba282f7) (w 0x11bc05b891d178e 0x265427184e50e3a 0x21b4433877f0fde 0x2d9c47684f11506)) (q (w 0xdec462888b166e 0xbb41fe8b4706fa 0x5ec16182b5048e 0x13c44ff8a8288df) (w 0x2cdc5b388ed0e42 0xb0c23788c51116 0xbb41fe8b47056a 0x5ee47f88a102f6))) (q (q (w 0xff643b89ab137d 0x2472237c24b1715 0x22ca1bec37d06f6 0x1ef40e8417b82f6) (w 0xc961928b20937f 0x2c8633f85e30e29 0x12fa192c2470649 0xe40374b4781b6)) (q (w 0x3421a4b6b81b6 0x2e8e40184ea9717 0x97c5efc5430ccd 0x2f8e119862c97c3) (w 0x15c45f2c8590bbd 0x2fa61b6872097cf 0xdb45c7c31b171d 0x2b4070812097d7))))) (q (q (q (q (w 0x10542614bed8156 0x2fc63698bd897df 0x1fe25f9c9db04dd 0x276c54147f98586) (w 0x19e420785709507 0x24742ff89be97eb 0x1c7c0a680f3041e 0xbcc1788721138a)) (q (w 0x1f6c4ca8153105e 0x1fa43f387e50f8e 0xdb418d82bf15be 0x91c176875911c2) (w 0xaa2079c8a10da6 0x1fc413089f51512 0xfdc1f184350016 0x10540cc84cd172a))) (q (q (w 0x2e9c5c1858f0d7e 0xb0c006887511ee 0x23ec29d85fb0cf6 0x181447c85ad1482) (w 0x228434e86d30e3a 0x110427684e28fcb 0xfec20080470982 0x1fbc5d6827307ee)) (q (w 0x21b4433882d0f8e 0x2e9c47b81570dde 0x1f9444584d70d7e 0x182c1be87fb0b5a) (w 0x1b4c123871d1482 0x1a741b283271142 0x2c0c33d8379118a 0xb4447e83270da6)))) (q (q (q (w 0x3cc3ad8379118a 0x1dba3f2cb6702f6 0x2fba3b7c3270da6 0x2f1a3f8cb8316da) (w 0x1fc447b815717a2 0x23e440988ed0efe 0x17ec305860506fa 0x21b443389950e3a)) (q (w 0x1b4c123876f17e2 0x3cc47e83271142 0x16b45f1437d82f6 0x13e427d8b710edf) (w 0x1541ff8b7089f7 0x23b45b684a1093e 0x23b427d88090ede 0x21b4437884f0a26))) (q (q (w 0x1f941be871b17e2 0x5ec07988fd1142 0x13ee581872086fb 0xdf455f83271605) (w 0x5ec07988fd0da6 0x5ee36e8b2081e7 0x23fa1bec52d0ec9 0x1154208471b81e6)) (q (w 0x29a44bd476f87ca 0x1c6c45947e595de 0x1fc618d8b548e37 0xdb43f88b930e41) (w 0xc29847f18da6 0x1fee2028bac8a63 0x2eaa4dfc527102d 0x17b44d949c58dba)))))) (q (q (q (q (q (w 0xdec306871e9367 0x251c3be437b8da6 0x2a264f08a4094d3 0x128a3fbc69d0fed) (w 0x55c3c3499b9336 0x204c2698a2095bf 0x1fc615f87f09607 0x2b7a4c7c69b131d)) (q (w 0x80c1ac4b218b52 0x2d563b9878a86b3 0x8f25d5c7df10e1 0x19e44774bd183f6) (w 0x10645494bf18cf6 0x144c3084bf78c16 0x1b0432486c28a27 0x197c3318b588c23))) (q (q (w 0x1b0e29389368d83 0x26ea49bcb610695 0x2d6625d84bd01d6 0x2fe613686450a95) (w 0x2fee0c982d50381 0xa5a5fec417098d 0x24725ffc2950422 0x20cc3164c0181ee)) (q (w 0x1d2c108820b15de 0x562105c6050b36 0x1f043d4823912c2 0x82406b87630f02) (w 0x18b40f7812708a2 0x2bbc3f286ed0dde 0x26ac427897b0a92 0x21dc43d882d106e)))) (q (q (q (w 0x1d2c363866b10f2 0x846302859b0a3e 0x1e0a11cc2cd054d 0x35c0f7877908d6) (w 0x21344bd86ef0c56 0x20dc228882b1356 0x15ec4f88847106a 0x1c7407b820b083a)) (q (w 0x1a3430282110e3e 0x1b1c335851f0b36 0xcdc37741ef8e96 0x84626e88d48417) (w 0x29a42a4446b8d9a 0x137436c88d48f03 0x1b8c1cd830e8f53 0xdc1cc80888f83))) (q (q (w 0xb3434e8985054e 0x20b43e38bf88fcb 0x2ffc1b88782908f 0x4541dd49f1852a) (w 0x29a456f4bf9866a 0x212a534c6730a42 0x15aa56fcaeb1056 0x2c8a601c68702d2)) (q (w 0x301653d83150442 0x4be106812f039d 0x215a603c67b0981 0x7d418b4c098642) (w 0x1f2c2514c0b8622 0x1c323e5c4d100a6 0x30361e4801f08c2 0x3032607c7d70c8d))))) (q (q (q (q (w 0x25fa606c3470692 0x1c3c386835506ae 0xd541ab801e92ff 0x107c21087009823) (w 0x25c1d782989827 0x1dc43cd87d7035e 0x3457088151032 0x1ec349841d0b4a)) (q (w 0x2aac2bf41af8302 0x305634984c7075f 0xa1260bc66f1249 0x306634482e300d6) (w 0x14a414b807d0ec9 0x179400f4c1b8302 0x17f44914c1d8bce 0x28863498a209247))) (q (q (w 0x2eb237bc3310ded 0x1d5c3a04bad928e 0xa842cb4c1f8716 0x308624385188543) (w 0x3f40904c238e7e 0x309e05780ab184b 0x2992614c6971289 0x290c5244c2b8da2)) (q (w 0x290e33a84d100a6 0x248e20e85271245 0x2bda42ec23710b9 0x1af2616c6c70c0a) (w 0x266c1384c2f85d2 0x8fa4cdc4030cea 0x30c60e081c50432 0x30ce29185250ebd)))) (q (q (q (w 0x152a61ac6c71535 0x1b4c54b4c37829e 0x30e61b98292952f 0x2fda61dc1df0bb1) (w 0x85431645158a2a 0xbfc0f142158462 0x30f62fd872497ef 0x3461dc80d10765)) (q (w 0xd9461fc50b0e8d 0x17f4293876c9883 0x310e19c830e8edb 0x1cfa534c5a914d1) (w 0x1f5c14b4c458d32 0x31260ce8596988f 0x312e3378bf30ddd 0x2c6a4cdc1571335))) (q (q (w 0x203a626c181083a 0x19d42688a230a1e 0x288e36f8710901f 0x23a627c5b30d7d) (w 0x17fc5594c5181fa 0x19d41978bb298a7 0xdc403f82949767 0xa5634b82450566)) (q (w 0x30d262ac1e50629 0x1b1c278850f17ba 0x26ac60b4bdd8e9a 0x315e11483a8986b) (w 0x2a6a62cc21f0bb1 0xc5a62dc7e71356 0x4243a04c5d83be 0xeca5a0c08f1682))))))))) (q (q (q (q (q (q (q (q (w 0x7b6196826d03da 0x1bc262fc4f10941 0x318633684f10d96 0x26fa631c4d11491) (w 0xd141444c658d92 0x1f444098a2c98cf 0x21a43f34a2d8d2e 0x1b3437748698766)) (q (w 0x31ae4d587e698d3 0x19bc11b833115ed 0x31be112819e98db 0x8fa555caab098d) (w 0x16cc5fd4c718436 0x31ce325874097f7 0x31d633b87590d75 0x275263bc41d1829))) (q (q (w 0x1d4c5bd49d58da2 0x143c2624b7b8cee 0x266c322897c98f3 0x89c62c499b82ae) (w 0x1d41574c59833e 0x100c4ce899a98f7 0x199a2d5c6730b56 0x40c044499b8d02)) (q (w 0x1bbc320854a933b 0x31fe309873e98fb 0x1b9429d86171875 0x2a0e54189829877) (w 0x24a2d5c0530b55 0xe1459d409380f6 0x53c49942cf859e 0x11c42624c8182aa)))) (q (q (q (w 0xb840b74471898e 0x165a641c2850512 0x165a642c53b0d3e 0x3002643c53b0d46) (w 0x37c0614c0188d2 0x322e072811e9913 0x1c44646c65f0509 0xd3c1df80e501c2)) (q (w 0x7cc0f143bf8d06 0x7ee0fd823e991f 0x11225fbc1f517ed 0x143c38e4c9188aa) (w 0x104264ac6d11927 0x37c1894c9788c2 0xec0394c9981d6 0xaac084808880e7))) (q (q (w 0x326e3328657054e 0xa4e12282b30525 0x30a64ec0411685 0xa1264fc06500da) (w 0xa02650c06b0d12 0x26c2140c28b0ca2 0xe4c39f428b8eae 0x328e3aa86db0c3e)) (q (w 0x163a519c66b1465 0x159c14441918322 0xd5c3884ca5897e 0x1c3a653c6dd125e) (w 0x95c6504ca9868e 0x118c075801e9957 0x19e429c8570995b 0x32c62698b90995f))))) (q (q (q (q (w 0x19ac659c75115ed 0x2006400887c996b 0x266243ec4d11499 0x80c00f4a4d8b66) (w 0x15bc0738461196f 0x14e414382830ad6 0x7a65cc68704b2 0xa0c65dc3410686)) (q (w 0x39c65b4cbd84ae 0x177a65bc2870506 0x2aca65fc6e503c2 0x31bc1544cc18d1a) (w 0x1b8463f4c6f8556 0x95c1874c7f8d3e 0x6cc1e74cc3868a 0xc4409f80d902de))) (q (q (w 0x192432582a7061e 0xe1416382850502 0xb1c14286870032 0x85c4d682828367) (w 0xc341e7864b0dca 0x6cc06d80e11256 0x6ce1c282c70032 0x26b6344806b0975)) (q (w 0x1652662c6a30ccd 0xdc04745958caa 0x199a663c0af015a 0x672664c041007e) (w 0x2dcc4ea4ccb961a 0x333e4088a48999b 0x334640b87cf1289 0x2092669c3e9192d)))) (q (q (q (w 0xfa42084825856a 0x251c43786ec99ab 0x3366368871c99af 0x15ea512c6711449) (w 0x19b45614cdb906e 0x335e66b85489587 0x2b5a66ec78f00ad 0x1c4a66fc287006e)) (q (w 0x32c2389c7170c96 0x199a38bc5a10a4e 0x16c448b4ce187ce 0x338e0f185e0922f) (w 0x18aa4a2c3731289 0x1bba672c46908ea 0x2802673c6cd0642 0xb144f94ce98cda))) (q (q (w 0xf7a4f9c5ad001a 0x16bc35d43df88ea 0x1a841c8874099d7 0xaa45bc82a499db) (w 0x8d611a862c96f3 0x127a677c6e514f5 0x13e633684f907fe 0x9ba4bbc40b12ed)) (q (w 0x33c63378331048a 0x5ca679c4db0b7d 0x33d60e281c3026e 0x33de2ff8b1115d5) (w 0x21ec61c86430e3d 0x15f441e88390fae 0xdcc28f859f0302 0x5ba67cc2b90d22)))))) (q (q (q (q (q (w 0x52c1414cfb826e 0x148440e854b0632 0x95411c4cfd8cd6 0x33fe0ba81488473) (w 0x1ba2bec51f0af9 0x12542084d01800e 0x340e33d8c070976 0x28ae1998a2b18f9)) (q (w 0x278a63ec245052d 0x1cfa682c6db0eaa 0x62c1534d078716 0x342e403849e9a13) (w 0xa02686c1e10bb1 0xd1438a4d0f808e 0x4e40b74d118d06 0x345633b870c9a27))) (q (q (w 0x26a268bc84f0c65 0x1afa68cc6990eae 0x20f268dc5af0d36 0x5040ce483d988e) (w 0x347e1b982929a3b 0x348634f86e30ccd 0xa1a5ecc66f17b1 0x34960358d2385be)) (q (w 0x312a693c32110b9 0x15ba694c6cd064e 0x1b6c4c84d2b8296 0x34b633f870c9323) (w 0xa9a697c00500dd 0x34c6350825d0736 0x1362699c3f10891 0xb140d84d359406)))) (q (q (q (w 0x1d6469641b1801a 0x34e613186669a6f 0xcc4538c2b314e1 0x2b5a69ec66f1a77) (w 0x2b5e343800502c6 0xa9a69fc3791699 0x288a6a0c2c70722 0xf44ce4a23867e)) (q (w 0x323e09c8c8e933b 0x334a5fbc14517ed 0x87c5de455b8ab6 0x2dde29b8b76977b) (w 0x1f02669c69911fd 0x19e44c747c184ba 0x32163098c84931f 0x330a65fc543197d))) (q (q (w 0x19cc42f4cc38dbe 0x294e3448a5290bf 0x2ed25a5c6d31695 0x19d45e74bb58cea) (w 0x144e3688512979f 0x317a63cc68f18f1 0x1a3c4ea4c5f8cda 0x33063078cc093ab)) (q (w 0x248a512c5211449 0x19ac54649238b42 0x2f663668bd89a87 0x132251dc5271475) (w 0x121c5ad44c98d2e 0x1fe633a87f896b7 0x25ea3fdc5a90ff5 0x19bc37b497b8cd6))))) (q (q (q (q (w 0x82e337820a8def 0x30e2565c6971595 0x1b4c5f44c398d22 0x35163a8823497d3) (w 0x21d2693c7511a4d 0xfa44bb48758ce6 0x290e15b8a4292ef 0x1f2a3f2c25d0fc9)) (q (w 0x1a4c58147cb8cea 0x211e33988469607 0x320a5eec68f17b9 0x1a3c4a24c838cfa) (w 0x342e3388d0a928b 0x2e2238bc5fd0e2d 0x1c640794b898d9e 0x30b63a58c2c81e7))) (q (q (w 0x31b20d7c2b9035d 0x19ac66b4c6d8ea2 0x2b0e3648ac299af 0x14123b6c6950ed9) (w 0x188a280c5010036 0x1642282c6210052 0x36c00f45918b2a 0x18863468a3a8b2b)) (q (w 0x25ea311c6731641 0xadc565497b8b36 0x290e1228a429477 0x2e224a2c2bb1289) (w 0x9a40794acb8d1a 0x6be26981ae81e7 0x23e23b6c5a30ed9 0x89c0154b218d26)))) (q (q (q (w 0x351e08489629713 0x1cfa6a4c2290c49 0x35361d08d4b8c36 0x67a6a7c10b1711) (w 0x354616a8317027e 0xa9a6a9c0e706c5 0x11cc539418f831e 0x23f26abc6d51aab)) (q (w 0x8ac0de4d598cee 0x356e27888ec837b 0xe92563c51f158d 0x28343764d5d8212) (w 0x22b412588aa9abf 0x33e63078cf89ac3 0x274209ac13503a1 0x19342c7858d0906))) (q (q (w 0x22ca0e8c10d0c92 0x21dc3934d638cfa 0x71c2e04d65902e 0x2b243488a749acf) (w 0x133c5624a758d8e 0x1e9c42a82149ad3 0x8563bc80170f06 0x10ce24784010865)) (q (w 0x22e23d5c7ab0f49 0x13c456448558c1e 0x35b630f87469ad7 0x163a6b7c0070111) (w 0x11226b8c69b0b66 0x15fa6b9c47d07d6 0x2af26bac1810b4a 0x1a6c6274abd8d32))))))) (q (q (q (q (q (q (w 0x329e653870c989f 0x78a6bbc22103c5 0x35e62ef85d70446 0x35ee36886cb1221) (w 0x2cf46bec2270339 0x35fe32c86630b26 0x18aa595c10d1655 0x351c2c74d8195ea)) (q (w 0x351e35182ab0b26 0x339a6c1c92f0bb1 0x8041404d8598d6 0x3ac1af4d878406) (w 0x24dc6c5c1ff1b13 0x2ad249bcca1050e 0x18d431b86050b42 0x60447c4ab58c72))) (q (q (w 0x118465b4d8d918a 0x1a1c601856f1b1f 0x118c25f4d9182d2 0x364e330864d08c2) (w 0xaba6cac3c90bed 0x9ba6cbc73f1712 0xa22025c66f0096 0x30443878d998402)) (q (w 0x36760ff81729b37 0x12ea49bc06b126d 0x38c0728ca10cca 0x24126cfc06b0d12) (w 0x32226d0c6790cee 0xc541878c89820a 0x19ac33788b49b47 0xd1c0ea830e9b4b)))) (q (q (q (w 0x369e061801f020a 0x165a6d4c385054d 0x198430e87470906 0xf226d5c65d0cae) (w 0x26cc5ae4dad868e 0x2d763278661003e 0x17ca6d7c43b0ef5 0x26ca2f9c65d0cc2)) (q (w 0x36c6388870d0692 0x1034255894f0e29 0x197432786610ae2 0xcf419d801e9b67) (w 0x193c03682889b6b 0x4140614db78cca 0x26cc38a4db9862a 0x193c1448db7095a))) (q (q (w 0x2d726ddc6650cba 0x2d766dd835506ae 0x1cfa6ddc3670525 0x14643a34dbd8c3e) (w 0x37060ee802a9b7f 0x2e1e2c78b870b25 0x217c339851f136d 0x370e0ae8282936f)) (q (w 0x163c6b9813f0bc1 0x37162f285af1706 0x28d26e3c7590939 0x17d2553c60f154e) (w 0x1c3c4f1820108c6 0xd3c32c86530506 0x188c4cb88649b93 0x19dc36f86669b97))))) (q (q (q (q (w 0x1c7c61a88769b9b 0x1c3427e8c10986b 0x39c2604dcf8e1e 0x374634089b30ac2) (w 0x2ca637283471651 0x27361d989cd04d9 0x2ef26e9c5b71405 0x197433085e110b6)) (q (w 0x1dfc294872e9bab 0x21b44b04dd78fa2 0x1a442bb8c349bb3 0x30d63a686c706e6) (w 0x1eae0c487ab02b5 0x13a21a5c34d0695 0x1a8c155434d89e2 0x19c1424ddb8326))) (q (q (w 0x377e1ca873e9bbb 0xf441e9823b162d 0x85c11e423b85ca 0x1bf40fe801f1932) (w 0x2bec1894b1788c6 0x394173801f03ee 0x1d6458b83d507a2 0x8f237ec4630dfa)) (q (w 0x9640054b178432 0x7ac3d54de184b6 0x1d1a093c127041a 0x15c2106c39b0dc6) (w 0x1eae343816b196e 0xa9a505c6831415 0xa1a6f1c19b0742 0x163a6f2c68702c6)))) (q (q (q (w 0x66c1d08d6d0cb6 0x37a60fc823c9bcf 0x37ae37086190e8d 0x70c0e081f9047d) (w 0x9541648dda9bdb 0x32ce11b8cb29bdf 0x37c612a82c915d9 0xaa6b3cd67061d)) (q (w 0xaa6f9c6170c2a 0xc421c6c38f071a 0x14cc48b4df5870a 0xe8c04282a4922f) (w 0x51e0a38b229bef 0x37da4cdc6db1335 0x26c25c42d385a6 0x29540374df9897e))) (q (q (w 0xe8c015406f897a 0xd4c4d94dfb8742 0x26446fec71106a7 0x2eae5d582f29bff) (w 0x792700c32717b2 0x97418b8b2b03ea 0x2b7c3114b2b820e 0x98412f800a95bf)) (q (w 0x3816112819c9c07 0x163a3c9c0b30f25 0x1d1a703c5330b62 0x1f841c14e098dc2) (w 0x3dc67280238046 0x1f860b282808707 0xa1a705c15f12e9 0x199a706c64d0cc6)))))) (q (q (q (q (q (w 0x38463438e0f9bc2 0x214a709c6131c11 0x117c1a54e1584a6 0x7c1a58ddc9c2f) (w 0x24d633889349c33 0x319e341825718cd 0x20d26aac5271aa9 0xb641404e1b9082)) (q (w 0xddc48e42d982d2 0x2bf4008437786ea 0x196c2ed4e1d815e 0x13c448445db8bba) (w 0x40c01e808e8bbb 0x42408183169c3f 0x274e34f89d29c43 0x388e34b86931191))) (q (q (w 0x23b4268c4d11115 0x389e3a888e09c4b 0x2b924f0c9e10a91 0x1d2c47f4e298d26) (w 0x240c29389009c57 0x1a345724e2d920e 0x242c38b889495cb 0x14fc4b4490f921e)) (q (w 0x38be170828292d3 0x32826e1c2e11b85 0x1a241414e3185b6 0x240420e86209c67) (w 0xb1c1414e359206 0x36344504e378696 0x23cc29388f09c73 0x165c0a086669c77)))) (q (q (q (w 0x248c45c4e3d8d3e 0x91c4f44e3f916e 0x1a3434888c893d3 0x8a411085d89c83) (w 0x39165d2871e9c87 0xe74723c39f0055 0x8940ed81489c93 0x19ac3c341db84c6)) (q (w 0x392e11b88e28f0f 0x390446786951215 0x39363a788e89c83 0x741af4e4f9222) (w 0x38ac47e4e518036 0x282e12a8a0a9ca7 0x1a9635286ad0ccd 0x3122356c1810d85))) (q (q (w 0xa12624c5b30d36 0xf8c2124e5585be 0x241433988ba9caf 0x2c0e5818878920b) (w 0x1c9a72cc2c710c1 0x22da72dca3b14c2 0x3694482485590aa 0x397612a8286920b)) (q (w 0x24221d2c0290749 0xbca72fc9110d1a 0x2392730c2470636 0x1840224e639246) (w 0x1d2c3a888ea9ccb 0x231435688a09ccf 0x235a734c8f911f6 0xf942074e6b8c0a))))) (q (q (q (q (w 0x3cc45d4e6d88aa 0x124c24440f391b6 0x38061238e009cdf 0x3302536c25b14d9) (w 0x32ec1444cc194be 0x39ce3ac87f69ce3 0x3936726874d11c1 0x2a73ac34b0501)) (q (w 0xc844574045808a 0x95472c4e77864e 0x39e61658e5c9cb3 0x1cf271bc2551c6d) (w 0xd2c16c4e7b8452 0x2434491890885b3 0x39f603d8886921b 0xa2273fc2c91cb9))) (q (q (w 0x393a740c0e901d6 0x1d3c4704e4f9cce 0x1a845574e6791fe 0x3a162fe8c6c9d07) (w 0x39c2743c1090055 0x150c0224e7184ae 0x7642ef4e898cc6 0xe5c12e8c549d17)) (q (w 0x88410d820498ab 0x3a3e34e86669d1b 0xb741424e9184ba 0x23641b688e69d27) (w 0x218c62880aa91b3 0xde44664c51815e 0x297c3934e9591b6 0x3a661bc88c29d2f)))) (q (q (q (w 0xabc15382cb1939 0x358264ec6650cae 0x75c2ef4ad195a2 0xdcc45f4d618a86) (w 0x2f644594e9b91a2 0x3a7e0b28e329d3b 0x18a2709c69f1c25 0x2d2c4644ea1804a)) (q (w 0x177a751c60511ae 0x2a752c5d70446 0x392c4514ea7806e 0x1b0c47c4e4b8c5a) (w 0x1ec44546c391f6 0x195c0ca82ae9d53 0x28844644eab8cca 0x2cce06e8b329d5b))) (q (q (w 0x223a757c33111a1 0x27bc47c4eb19492 0x95416482829d67 0x3ade03484ba9d6b) (w 0x2392751cea30e39 0x237275cc8d706da 0xf40054bbb9776 0x23643078eb89d77)) (q (w 0xc8c38e48d98e42 0x199a75cc6d317d2 0xaa75ec6a31c06 0x3abc4564ebf810a) (w 0x3abe37888ad9cee 0x2a5a56ac18115a9 0xb8c0384ec18c0a 0x23f2761c2890506)))))))) (q (q (q (q (q (q (q (w 0x4f44304ec59c4e 0x9541668e5d0cce 0x23ac60488ce9d8f 0x237646e890b1152) (w 0x2302764c66f1165 0x31ba765c899171e 0x66c1534ecd9d4e 0x237646e89109d9f)) (q (w 0xa0a768cea50c51 0x38c2051c2890146 0xc5a718c2570672 0xdcc4644ed383c2) (w 0xdf43a24ed591ca 0x1b2454586ee86fb 0x1db6122876c9517 0x233c47581af1129))) (q (q (w 0x165a454c90b1152 0x3032475c483090e 0xdcc473490b8d02 0x2f0c38e4c0d9196) (w 0x3b4e1318ed29daf 0x224257fc26315fd 0x199a76cc8cb1486 0x1d022b2c5650aae)) (q (w 0x27ec4654edb8d32 0xc3a465ca4111ce 0x101c4a64edd9976 0x236438e494d925a) (w 0x36f634f8dbc91b3 0x239a76fce291dad 0x95c3334e639cc6 0x3b8e347871a9dc3)))) (q (q (q (w 0xa0a11cc69d0471 0x135c4d64ee585ba 0x3ba612a86669dcf 0xf3a4bfc68312fd) (w 0x222a775c3d50d66 0x27ba3e5c8b30f96 0x7cc76e4eed8a3e 0x160276ece7104ae)) (q (w 0x6044614eef883a 0x2d445dd4ef1913e 0x3bce16e886096a3 0x3bd629b85390015) (w 0x29ec18a822103c9 0x2ab63078aac9def 0x1c7a70cc2db1c31 0xe5c0154ef99402))) (q (q (w 0x9746fa4efb8732 0xcec0fb830e9beb 0x1c743028ed48677 0x36d46fa4efd8e42) (w 0x45608a877a9dff 0x1dee193824705e1 0xa022bdc5290af5 0x179465b4f0180ce)) (q (w 0x14e47664f038ac6 0x15c414386550a6e 0x2a766c2550d0e 0x1a1c7814f058106) (w 0x32ce1908cb29e07 0x1eaa783c84510f5 0xe3415447ab803a 0x2a5c11b8b089e13))))) (q (q (q (q (w 0x3c360ab87869e17 0x7a689c1f31a25 0xe140d9830f03b2 0x842787c34b04aa) (w 0x304438a42118da6 0x98c5b14f118d06 0x52c6874f138a86 0xca61948b149a1f)) (q (w 0xd040b282570505 0x97c6844f158d12 0x235412388b29a13 0x3a2c33183149e2f) (w 0x2c0278cc34703b2 0x1eec0974b018d9e 0x74e0e9830e825f 0x214a3ddc7d70531))) (q (q (w 0x8841884f1b848e 0x2ec60868bb09e3b 0x1d7a78fc2630629 0x38c1424e159c2a) (w 0x3b0446d4f2181c2 0x7840a44ec191d2 0x3954033892e9e47 0x259a792c6830e2a)) (q (w 0x62c0dd4f279082 0x2e163698b849e53 0x3cae10f813f0345 0x18242be82090c59) (w 0x2352104c839109e 0xa023dbc8e10f6e 0x3cb616f80af0372 0x3cbe32486590509)))) (q (q (q (w 0x3532634ce7718d1 0x3c4c0054d4d8d42 0xe8439f4e77873a 0x3cce51089009e63) (w 0x17ec106c6a10419 0x3c6e36b8f1a9e6b 0x1dea66dccdb10d9 0x1b34700477b8d9a)) (q (w 0x3fc08480ac9c03 0x24ec0fa835e815b 0x2d3e2938b4e9e6f 0x3ce601380250c49) (w 0x3cee45a851f116d 0x30a2228c4510a91 0x9c1d24f3d86ce 0x3cfe5478714874b))) (q (q (w 0x23427a0c1691cfd 0x15c2468c89b148e 0x3d0e33f85ef02c2 0x3d1611886091969) (w 0x2eaa774c6a11dd1 0x1b341908ce706ce 0x19d46aa4bab8496 0x2bd43794f47848e)) (q (w 0x35d257ac321148e 0x183c47a4f4988e6 0x215445e4f4b91e6 0x3a6674c88d290ab) (w 0x33f641589ab19f9 0x199c63785411d4d 0x19f45a482551d8e 0x52c4ef4f4d859a)))))) (q (q (q (q (q (w 0x100c1428283008e 0x25f468784a293bf 0x90c4298829100a 0x1e2a4bec40313be) (w 0x1eec40c478b8f42 0x1eee570807b057a 0x31424efc69d1e99 0x314603582e309ae)) (q (w 0x339a687cd810dd9 0x3a9c4304d818ea2 0x2b5e12c8ad69e9f 0x23827a8c07518dd) (w 0x3d4e45088c51812 0x15562ac85551d99 0x156633e82dd1579 0x5ac7068d870ae1))) (q (q (w 0x146e29c851a9d9b 0x3a827aac4630bf1 0x18144884ea1804e 0x22cc123877e9eaf) (w 0x147c3668c6910da 0x11cc4f74c698d26 0xad4161888488e7 0x153e201854e9eb3)) (q (w 0x22ba5aacb55093d 0x3d6e45a889715d6 0x23127aec5a51145 0x228447088fb19f2) (w 0x2d5267cc8f711fe 0xa125aac51f0806 0x1c237fc2430dfe 0x37627afc03901b6)))) (q (q (q (w 0x7bc47f4f618efe 0x23f47b1c8f711f2 0xacc15b88889ecb 0x16ae16185aa9ecf) (w 0x3cf612582bb1e79 0x1a7433e82cd0d75 0x269e33e89a69ed3 0x48a7b5c2e70c21)) (q (w 0x3940874f6d81fe 0x3dc629b85689edf 0x3dce7528c8f0bbd 0x58c4ba4f759cda) (w 0x13407a80809eef 0x288426385290a56 0x1f1c409877f04e6 0x220a040c41d0d26))) (q (q (w 0x1aea07acf670576 0xa6a7bcc6990eae 0x58c65c45798af2 0x3dee2d188a09973) (w 0x5a475a83cb0389 0x244472f80f29d6b 0x3df604d8c6e81e7 0x2e127bfceb11191)) (q (w 0x3dd42b54b858cea 0x3dd629a85e30ad2 0x2efa757ca0d1d5d 0x181c48e4bbf8cfe) (w 0x2efe2f18bbe9f03 0x3242656c2031959 0x1c645724c9187ca 0x328e34f8ca295cb))))) (q (q (q (q (w 0x346a688c6df1a21 0x9646f24d1b8cf2 0x245e35189169bcb 0x282a7c1c4830849) (w 0x1b947694a0b858e 0x2bfe3728afe9da7 0x3d0a536c68914d9 0xeac07a4f438a72)) (q (w 0x2d461768b5081eb 0xefa485c6df1215 0x9540d943bf878a 0xf16348846e8367) (w 0x360a237c683194d 0x1a7c6b64ca78dba 0x360e2318d949adb 0x38ba6cac6831b9d))) (q (q (w 0x1a846f14dcf8cfa 0x1fb629f87ec9bc7 0x27a26e1c2591b85 0x1a5456a49e98d9a) (w 0x38be3728f0e95ab 0x3a2a767c6a31d9d 0x186c73b4e8b8dca 0x146e343851a9cef)) (q (w 0x2c02787c4cf1441 0x1a1c7664b018d1a 0x2e7e50d8b9e9d9b 0x34a25acc68516b1) (w 0x9240254d29848e 0x35fe0048d7e8097 0x35d26b5c66d1ad5 0x169c2194d758d2a)))) (q (q (q (w 0xd36365834c8867 0x379a4f7c69313dd 0x1c2c6e84de78d46 0x16ae26a85aa9ba3) (w 0x1ab2744c6611d11 0x7476e46ad8d2a 0x299e34a8a669dbb 0xca2776c6931dd9)) (q (w 0x1b7478c43298cd6 0x301612b8c049e33 0x1bf26cdc01d1b35 0x1a3455346fd8e16) (w 0x2a9e0128b2a8e17 0x3b0a595c53f1c79 0x1a0475e4e3d8cfa 0x3b0e33e8ef29d7b))) (q (q (w 0x2492779c2571ded 0x1b7c4a649258d92 0x3bde3498eee929b 0x822792c6dd1e49) (w 0x14cc2aa42098b36 0x3d162cd8f448aab 0x333228ac68f0a29 0x1a846cb4ccd8d1e)) (q (w 0x37263248dc89b2f 0x3b1a062cda70189 0x1b346594da78cfa 0x3b1e38c8ede9967) (w 0x1eea760c68d1d81 0x18ec37f47bb8d2e 0x3ad61638eb48dff 0x2a5267bc6cf19ed))))))) (q (q (q (q (q (q (w 0x149c6ab4a958d1e 0x371629f8dc49aaf 0x2bd2722ce291c89 0x1a4c2394af58ea2) (w 0x306e34b8c1a88e7 0x2026ebc6971bad 0xd0c0d940818cea 0x11be36e846e8367)) (q (w 0x1fb26a6c6e11a99 0x19f46e147ed8d46 0x379e30f8de69b87 0x1ab2744c5411d11) (w 0x167477646ad8b46 0x3b7e2f58f188b3b 0x366a5f5c74f17d5 0x1bf453e4d9b8d06))) (q (q (w 0x1c2e367870a8dfb 0x2492553c10d154d 0x155c2aa49258ea2 0x33363688ccc8aab) (w 0x369a062c0050189 0x1a1c75a4da78d3a 0x24de34489369d6b 0x39126e2c69b1b89)) (q (w 0x1b3457a4e458e32 0x306e2958c1a95eb 0x202515c66b1455 0xafc0ad4081899e) (w 0x1e9c026826f04e6 0x19d43bc80170ebe 0x11d42348630809b 0x11a620f879484e7)))) (q (q (q (w 0x97c6fd8eab0ccd 0x2413344758056 0xba457c4267800e 0x225452488ce8c63) (w 0x352e1c98d4a9d57 0x23fa776c9d90dd9 0x334c35c4f19952a 0x30d661a8c389f0b)) (q (w 0x29227c3c2270e7d 0x15a7c4c24b0f16 0x2a1437f40578f1a 0x1bfe40389ab102e) (w 0x2a165248a571e79 0x7140e082190345 0x3e2e0b48cb90347 0x2dd6369824b16e9))) (q (q (w 0x3e3636686d31221 0x3d827c7c5b51805 0x3c4a7b0c6c7048a 0x1c8438e83650bf6) (w 0xabc16a819e9f23 0x35441574f938552 0x354634e825d0552 0x3d827cac2450efd)) (q (w 0x30d612282b3186a 0x107e349841f0af5 0x15ee34e825d054d 0x131a7b0cc0b03c9) (w 0x19c00f4f9780fa 0x32ec65e828502d6 0xb846c84f9984ae 0xb8c7cc4f9b8b6a))))) (q (q (q (q (w 0x19b437f4f9d8cfa 0x95c0b18f228dff 0x642fb4f9f8a6a 0x1b1c47e4fa18036) (w 0x1c927d1ce4f0e3a 0x33dc4504fa59786 0x1d927d3c8f711f6 0xe6c6844fa9849e)) (q (w 0x3eb60b48dce9f57 0x1ae47d7c2e709b1 0x3ece11d86fc9f63 0x1c7a5f9cbf30de1) (w 0x11842094a6394c6 0x3ed610183628827 0x5d27dbc21d0385 0x7fc0ba4fb98402))) (q (q (w 0x3e945808c0c9f77 0x15b2580cfa51daa 0xacc5134c0d82ce 0xacc15c8896944f) (w 0x3ef657588a49f4b 0x63a310ccc10c41 0x359a0c7c25d072e 0x1c2c4814cc18e0a)) (q (w 0x1c2c4734d679202 0xb5457c4fbf91ca 0x16842d688a495f3 0x23dc51288fa9f83) (w 0x16d41708f8a9f87 0x23447a988fc9f8b 0x2f7e1318bde91a3 0x34e278ecf1d0629)))) (q (q (q (w 0x2b544664d398a72 0x3d4e46d88e9114e 0x23844628ad51141 0x1bf45114ad591aa) (w 0x23c237ec6770eb2 0x20dc5334f4b9e96 0x3f2611385e09f8f 0x3f2e00d80190bf1)) (q (w 0x22f445d81ef1169 0xe2c3a04fcd916e 0x3f461748afc9f9f 0x224c45381af1199) (w 0xacc5f94fd39212 0x8042b44fd5848a 0x2f0c38f4fd78ade 0x10740c087ba9787))) (q (q (w 0x223c0f7888c9fb3 0x3f6e3638ef883df 0x29c270dce1b0b7d 0x21044084fdd8f86) (w 0x3f860048b949fbf 0xc5a7f1c20102e5 0x27fc58a4fe5933a 0x13ee36384fa93ff)) (q (w 0x28465088f5d1201 0x3ed27aec60514c5 0x318c4444fe79f42 0x9145b94fe99182) (w 0x3fae2d18a4696e7 0x224a7f6c5270b81 0xb540c74fef83de 0x164a7f8c02b031f)))))) (q (q (q (q (q (w 0x16327f9c58f090a 0x16327fac48108fa 0x2cea7fbc5931712 0x2f0447f4b3b85aa) (w 0x163411386269ff3 0x1d6451146278b26 0x1d644d84ffb8cee 0x3ffe33b86fd1ffb)) (q (w 0x2aca800c25712d5 0x1484559c5bf1e0e 0x2aca783c5ff0d9e 0x258c2c746cf8d9e) (w 0xc524b1cff713a2 0x11f43f64ab383aa 0xa4c4594ff78902 0x2ce2801c8e1118a))) (q (q (w 0x19e45ca4b398036 0x233c51d8894a00b 0x88c2c748cf917a 0x8642c75007843e) (w 0x3d8418b421d843a 0x120c243858c9ec3 0x1b1c53b871ca013 0x3ebe7d786ba94ef)) (q (w 0x9400582651ec1 0x4036521888aa017 0x1632807c7d1144d 0x35b2808c61d0846) (w 0x3c840904d6d873a 0x237e7f488dea027 0x234c45f8c63110d 0xb546a38aec9fd3)))) (q (q (q (w 0x19f44f250158326 0x5b400e840e93cb 0x5b633c8975200a 0x642207c67d1479) (w 0x20f46ba41918c2e 0x1a4c0c082bd00f6 0xb445bc4617883a 0x2b8241ec6990722)) (q (w 0x19bc5f94a3d883a 0x35d61c98dbc97e7 0x222444e86171181 0xb8478a4dbd91ca) (w 0x30be26b8c2e9e2b 0x176c3b7855b0bc1 0x19ec61750178ede 0x31a63358c68985f))) (q (q (w 0x333a80cc00f1f89 0x17c25e501b9356 0xac5c48fb6a03b 0x407e2cd8cd69f6f) (w 0x12ea66bc5a919ad 0x408609080e101ca 0x3a12419c8331fd5 0x135c7e84e858d92)) (q (w 0x3f561988fd4a047 0x220249ec25f1279 0xe843a35025857e 0x40a64ce82aea04f) (w 0x25a2815c1931bd9 0x98c4b4502d84be 0xd040f98314a05f 0x188a818c2571ce2))))) (q (q (q (q (w 0x40424cbc85f132e 0x199a808c69f0a7a 0x14cc2058d39127e 0x3a7446a493f8d0a) (w 0x231456988e09d3b 0x229c52388e8a067 0x170e32085c2a06b 0x242e340890b0e21)) (q (w 0x36421acca8f06b1 0x1a8449e503785be 0x1c540ff856aa073 0x15aa81dc9b3003e) (w 0x29a0b0c53902c2 0x386c491503d8022 0x386e29386c90bfa 0x11a281fc2cb0551))) (q (q (w 0x167447b44698a52 0x409e3509026a083 0x36624cdc69f1335 0x17126cccf111822) (w 0x259437745c38b86 0x74a2e2c6c90b7e 0x4143a346c9873a 0x336c37649659e72)) (q (w 0x1a246924cdb8a3e 0x65412f82ae9a4b 0x2cf2821c6a10742 0x7943e050458d3e) (w 0x384c29d8962a08f 0x412601280290d3e 0x23b2825c4a111d9 0x3c3c4764fc39f86)))) (q (q (q (w 0xd64386504d91f2 0x188c45043598e22 0x413e47d88f71166 0x378a828d03311a9) (w 0x29a26f1c2cd04aa 0x1a5c3ca50538d2e 0x1a8479850558496 0x80c07183609e63)) (q (w 0xf441eb8db50696 0x14ec2d9819086c3 0xc7618e87628323 0x2382770c6871dc1) (w 0x415e46a88c506ce 0x4166476840311ed 0x1e0c3af807d08e1 0x40fe042903ea0b7))) (q (q (w 0x25ca703c1931c0d 0x245c0c98e0705a6 0x95481f42d38d3e 0x25ce0c2857c922f) (w 0x218281fc1f303c9 0x3d0282ec64d0a7e 0x1f45ff4f418d0e 0x5c3bc876520b6)) (q (w 0x417e41c8a66a0b7 0x25ca830c13f0339 0x2b5447c49738c12 0x418e3ed8e6095ab) (w 0x131a5f9c2b717e5 0x3a0471e50658f42 0x3b2e76588aaa0cf 0x1bca834c5b3081d)))))))))) (q (q (q (q (q (q (q (w 0x14cc7084c6b98d6 0x1a7c30f873c9c23 0x1a841cd87408c3f 0x16c62d88c02a0d7) (w 0x2b02813c61b204d 0x5ac2b54ac18d3e 0x14844f08a40a0db 0x35e422b801e93c3)) (q (w 0x30742b8816b02c6 0x946df4a418a6a 0x5143608d770052 0x51632c86e10bc2) (w 0x36fe3988733021d 0x8dc3a88c5b0765 0x19445e947518662 0x1b45044c5b8cca))) (q (q (w 0x282612b8285197a 0x32f61a78759164d 0xb8c26b8d9f015d 0x408c0088d9f80da) (w 0x41c616e8b60a0df 0x41ce24a84970015 0x196c57681931a8d 0x246c4bd4aed8cbe)) (q (w 0x41d6003808e9a8f 0x41de1a587e1003d 0x323283cc4630a05 0x19941fa4c8d8c96) (w 0x42c28c507b8cc6 0x3f265de8fc8a0fb 0xecc1da822d0229 0x8b63358ce6822b)))) (q (q (q (w 0x25f2056c0ad2025 0x2746f643b58ce2 0x313c0c98ddb0b66 0x41fe2d9901492fb) (w 0x11c43050818a76 0xef405680aea107 0x1afc0da81b9054e 0x2cdc03584d71a4a)) (q (w 0x19f416b869d1832 0x193483f40ad84aa 0x16cc35d41b98ca2 0x32b46ca50858d36) (w 0x422665089ad210f 0x23f2845c52f102d 0x2a0447f508d9ab6 0x211a540c8f90f52))) (q (q (w 0x9aa423c1570b52 0x1ac4389426b8296 0x4dc5c3508f8ad2 0x424e0b5801ea123) (w 0x8dc3e487710361 0x204c51e41b18b5a 0x301c0728c248f93 0x309626b80af0156)) (q (w 0x135c33d84972039 0x2ace1318ab2a03b 0x23844628373144d 0x3c741d44a279166) (w 0xdcc8078878a12b 0x354c188500f93f6 0x181c2c04d539816 0x1c7220dc1810836))))) (q (q (q (q (w 0x425e6bd89111eae 0x2ee12d80bb1cc9 0x40f2732c3210de5 0x426633e82e32026) (w 0x1c9a84dc4031269 0x39f414c509d8a1e 0x2d4474d4e7d969a 0xd941878b519776)) (q (w 0xc3c0828c569777 0x3cf446a4e9b862a 0x427e47088c51116 0xbc218ec31f0639) (w 0x64283431f8396 0x29663708a58a143 0x3f3a851c45f0a0d 0x11b42204fcf8dc6))) (q (q (w 0x4018834d09ca 0x1a145e940018d96 0x12fc6568570869b 0x11b624a86850816) (w 0x14240fa86dd0bbd 0x15c422f83e5003e 0x142665680eb0a82 0x2bf24cfc677133d)) (q (w 0x23d25e9c69d05aa 0x1a744f250a58942 0x3a0425b850293cb 0x3292853c45f0512) (w 0x196432b868700da 0x3c742e68146994b 0x32ec7388595062a 0x51e331865b0c9a)))) (q (q (q (w 0x2e0c6becd7d0b25 0x2d92854c69b0a66 0x385c25e4b659b0a 0x385e54790789b0b) (w 0x42ae36d8d05197a 0xc326c8c2551b21 0x1af2186c3130cbe 0x76465343138eb6)) (q (w 0x143c61550ad8032 0x42be52b8c7c9857 0x60415a807b147a 0x42c6122878a947b) (w 0x2a52859c3910549 0x2e5a85ac6d10a1e 0x2e5e3478c790a1e 0x2b3e3498acf0b01))) (q (q (w 0x3e24dbc247136d 0xdac288807920c6 0x2d636c80b50226 0x3f1a07cc6e10e79) (w 0x1c7c53188790c8a 0x24bc38a436b8302 0x178c1a48b0a9f8f 0x8fa585c9b30bde)) (q (w 0x14cc2c950b783fa 0x42ee60d8744a173 0x19fc2f1853517cd 0x1b5636a89be97cf) (w 0x8f24dfc355164d 0xe4c64583d903fa 0x3945af50bd872a 0x42f685e83d31db6)))))) (q (q (q (q (q (w 0x26cc85fc5631e01 0x1d4c34c8dd32183 0xd3c36d8cbd05ba 0x32f41a78d05217a) (w 0x42f63a986db05ba 0x430e5c383ed0b25 0x37c74081631de5 0x1c444c689b30bde)) (q (w 0x95c1a286df164e 0x4140f28cc2a18b 0x17a460280c3004a 0xa14504806500da) (w 0x19dc1708dc31d3e 0x370e12b83450dbe 0x1b46dccdb91985 0xa0c14288631a26))) (q (q (w 0x218e12b83450dbe 0x412a74fc75911c1 0x19c443c880916da 0x3f0a863c8f711da) (w 0x431c2768d11125e 0x95c1428067008e 0xb8c1a28cab0cee 0x4132863c879105a)) (q (w 0x14dc20485690b5e 0x3e640b189b30016 0x19c43c8813218e 0xa1402e875316ce) (w 0x32ac33b82570506 0x175a655c2e3068a 0x29ec62a8365187a 0x2b9463780850186)))) (q (q (q (w 0x102422b85690b5e 0x26cc0058d110a6e 0x3e647d6816302d6 0x17403382830dbe) (w 0x95c1a282e3050a 0x30a572c69d0cee 0x1b7c66183150732 0x30a61ec257068a)) (q (w 0x1c8a48bcc89122e 0xd94391c7250c7a 0x175c2fd891714f6 0x15044978f25088a) (w 0x2b94689818f03ca 0x2d9c3a486df1956 0x1a7409c800b0ea6 0x17461e81f3003e))) (q (q (w 0xb8c14280670506 0x23fc33b8257068a 0x1d4c47f47258ea6 0xd1436f8db8922f) (w 0xea453d4ae584ae 0x30f612b80c31e3a 0x32266278d1b1a25 0x175c2fd8cab19b1)) (q (w 0x79449784450a82 0x2d9c5738c3d004a 0x1d643a98725122e 0x7cc00f86df0e92) (w 0x19c57281390016 0xb8c142805d0506 0x1c9633b8257068a 0x1c9459384630e21))))) (q (q (q (q (w 0x17457281f3003e 0xb8c141828500ce 0x95c1a286df0cee 0x3a409c8c828e4b) (w 0x7dc1e4801f20ce 0x118c86282571b46 0x1b7c59386770e22 0x3a46414c3d868a)) (q (w 0xe46cd4cab8032 0x32ac4e2801f180a 0x118c8628257000a 0x1b7c59386770e22) (w 0x3dc2602cc3d068a 0xa14641845f0d66 0x30f60058071003e 0x1aa4670cce10ad1))) (q (q (w 0x32ac14285370d66 0x7cc0058c3d01d2 0x23e261ed0670272 0x373429e8cab99f2) (w 0x1acc35484ad0ada 0xa24853800b059a 0x7640f981d51c66 0x368c61e83c91e2a)) (q (w 0xd1436f86770e06 0x1d643a4872504ae 0x2b920eacc050ea6 0x754688801903ee) (w 0x12ec2308594895b 0x325c60345958972 0x1ad42ca8495193e 0x30f612b8315020a)))) (q (q (q (w 0x41461e8c9f0509 0x1b7c33b8cc3062a 0x7546888257068a 0x70a61ecc05095a) (w 0x344c2f481e5043e 0xa0c504800f0272 0xd1433b86b50d62 0x1d640f8872504ae)) (q (w 0x1b449741c3980a 0x87c09f8b231906 0x340a591c257068a 0x327e49785e900da) (w 0x1acc4f28b871955 0x198432b849510c6 0x17d423084b91b86 0x1d643a48677193e))) (q (q (w 0x2c8c6028d110ea6 0x7546888c3d0386 0x159c60341c3895a 0x1b45048c670d6a) (w 0x19dc0e189b30bda 0x7546888c05068a 0x12b6409904c8387 0x218e58085f590f2)) (q (w 0x2d9c57390a9121e 0x1574005866707da 0xb3435986a902c6 0x1b7c33b828518ce) (w 0x30143a987590e92 0x75468885e30386 0x1c941a282571f5a 0x58c35989748abb))))))) (q (q (q (q (w 0x3bcc004853915ae 0x1c9436f86771ebe 0x178c1a281c3180a 0x15740ea8d110bde) (w 0x178401484488abb 0x41400d8a8f0752 0x3a6c5728009027a 0x344c0b78cc3062a)) (q (w 0x95c1a286df0402 0x17d43688efc827b 0x163c4548b671c82 0x51c2e581e1033a) (w 0x6454783151e3a 0xa2471e8f5f0036 0xb3435986a9027a 0xd1436f867705c2))) (q (q (w 0x1d643a4872504ae 0x70c0ea8d110ea6 0x2a0209ecc050aba 0x390444588c5160a) (w 0x243e5b381479c4a 0x2cf44874a099912 0x1ac4353866707da 0x39ba353c7491412)) (q (w 0x3fc474883ed0a2e 0x2c353869d0732 0x172c0f085cf1a26 0x2a3c18a8a7b0b9a) (w 0xa140388f5f0036 0x70c2ae813d0506 0x1b7c33b81d51a22 0x1d4c3928257068a)))) (q (q (q (w 0xb140d54071980a 0x22840a582370b52 0x23141668def0506 0x204c2628a4900ea) (w 0x23e44ea88790f6a 0x95c712888b11ee 0x176c7d3413d8d1e 0x3041d480290892)) (q (w 0x8040f990311d36 0x320c17082cd003a 0x95c0328a6d050a 0x1a3c00380050e92) (w 0x231458289d48387 0x4f20eace251116 0xb3414287e502ee 0x1d2412b81c303aa))) (q (w 0x3b74641413d96ce 0x1b7c33b87e30072 0x1c40028257068a 0xd9409e88fe8387) (w 0x1b7c33b8e9f0386 0x1c43ac8725068a 0x9ecc050ea6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7018530801072249304745870564171795),(1,224854557343762),(11,217708402933788),(17,38084041298201332085538846),(34,63475763668198435427893396),(37,93091900066591641365061651),(38,3434450887645073420954227084472931512695930908),(43,14314907603774008893458),(55,604180029024783603212443910290),(56,139100771754130),(57,954879131560116373),(64,69953097987194183295662227976530198552),(73,84628054252212832960716820),(81,73752481730196617297166489),(86,959367338091946137),(90,292766414929125401),(93,7748447749912277467283),(98,76473782381494341534449819),(104,96718788228421268019740701),(121,5152356030627421746718048978436212),(122,810731500172943415),(124,9445881518900173955294),(138,3568293469298277806122761130352058840492785689),(147,3763586174641670250533),(151,1751932143837470759),(154,10994736877532027912235),(158,1139536062601142374),(162,631421359792798649856881483948),(163,76775276002666045749854302),(169,93091568020694714965925929),(176,9003074085041038794915),(182,574473397570472576175874310306),(189,1139539913710731452),(199,1107988324952694953),(200,1108014716452987049),(209,574473698252265855907775398024),(214,89466672332403930195853320),(215,463906499438387225),(216,1391648021737144345),(217,869297544702107805),(220,134705678049449),(222,8560118005452542083121),(232,9039976580387847266495),(233,75564874335441879278411949),(234,64079783739035697164304446),(237,8338788611661627687075),(244,1342104578082299938),(246,53175367130502270934825016333873594413),(247,8486529178192841777176),(248,12886352043),(253,105565801291950),(259,1040457421158785193),(260,15680308988283521376303),(261,14020102025499227103277),(262,1148548761762881719),(264,1040507),(266,18481970014609814400611965709756056768261928513133869476855836),(270,9076843046387410411695),(278,14020102025497817915451),(282,13577380159482652794925),(284,104465887043750),(285,77379406835057286410895529),(307,878304194133917875),(309,11363937476332707291156),(313,1657395037992509488),(314,1153055660596273335),(320,846777897163456660),(325,1148552060901793961),(329,93696104744503220824875046),(330,1396151622304178207),(336,609138438938087850120333156531),(338,855785096552431766),(342,4316853399310570020889),(359,1040437629345521833),(361,9408879935012157595801),(364,8449527626197978390676),(390,855787295844155546),(393,76776087812561765456675000),(398,1769956439361036347),(399,777463220856599546766528233519),(401,1035933475935215680),(402,93091568173818751765356573),(404,114852675801898520173568045),(413,75566608351904455984562349),(421,112163139592373),(422,8449599696438547857603),(424,139101912703165),(425,1139541013222138045),(428,42540427933790804557328882583041687732),(429,1135012671898730676),(430,3187019),(432,633901471185425953764293410992),(437,174245675832699737576802714483072254271529),(443,1765453939111059511),(445,14093889002893308551215),(446,32342418481323986898894866),(449,7464243684878872441868266439622702),(454,113262651236535),(466,932350688801276086),(471,103669742931986839857840166),(474,332146830705148424105986920262608525918293),(478,77682560577622833787977894),(479,9334921801040624099485),(482,11437553315291949621270),(484,139103053717676),(495,1540295951196553295),(510,14131043728956844908660),(519,1153056760107802793),(521,130307430449349),(525,108203214755541697987797033),(527,1612349146718330947),(537,1477236209020936262),(552,107598678058756990325989453),(553,15384998932625117233220),(564,302093037177419966181227913266),(565,1024123),(566,69219342060632772667801748),(567,1153060608600146101),(568,1540295949652975638),(569,36876517638324430972928050),(570,42374213577185358508674587945493315734),(571,130568047225458517709766726),(573,1827025),(588,14228807843),(590,1153060608600088769),(598,231462634422366),(612,12617996333165515825177),(616,10201276501),(622,1532027),(636,1531292598688981069),(637,316951038064047621811873497148),(640,16913244372),(642,139654017663206),(644,604185772012772131452730450084),(649,1720445434923376719),(650,576530579479789647),(651,2080991),(653,9224480048271284674723),(664,32040297805993102870331410),(678,1603338648727093284),(679,31435797993686594795249700),(680,9003074085041173471428),(681,1612358492500041798),(682,70428378623756191166537896),(684,140202229637301),(685,15906660549),(690,75566940573463209871712434),(694,1062977070777794724),(697,13208364209916567019555),(700,6287839162114781811361481927049238),(701,855786745887121574),(702,108203214782563847118823462),(705,13208440772759499882534),(712,1071984270166769830),(714,604186376143618027993171329179),(718,196819964190821),(725,454910295165706265),(728,8707903660214080413865),(737,1630363545428901930),(738,316950433269060387425961459772),(749,1071986469458493610),(750,1135033556780425301),(760,138554371817700),(761,9335124487216333217962),(762,210571913494622),(776,140753059381432),(779,3800470662187575484441),(783,9445881521098727342255),(784,38690312182605197462782014),(785,1603340297994412073),(787,628947897529000667961380946118),(792,1153056759906377881),(793,13577380156182507298857),(803,15938536383718563266610),(850,9482752481901825114290),(854,1612347497383387177),(864,71939757146614470708412578),(865,13208922725540600545318),(868,77078245219249010892988589),(871,316951037805757171035387019326),(874,15385116046008651669554),(891,14020102025497213935669),(894,1139516821349032104),(895,4650037520059665097092297033055673777992171605),(896,2877989338365145890834),(900,75566018042581648525205658),(901,38690312182605197462978598),(905,1153060608667254972),(907,58830785069081),(909,76773431130070602094641211),(913,14093889002892771967038),(914,139100771754137),(918,1139548160517701820),(919,767553957074780194301421215794),(924,2810197),(925,1603350193733673045),(929,1153061708313116862),(930,217708537167902),(936,309521885453336992541565165609),(942,3800475159739217780754),(943,213859441066002),(944,216058464321554),(945,216059135492124),(946,218257487577106),(947,220456510832658),(948,222655534088210),(949,220457182003228),(950,36876517624813079113408553),(951,15302484165),(952,3481897),(953,3514709),(954,3547457),(955,1860038329056550937),(956,213310356422684),(957,11585118262331840045098),(958,15643388478539210440754),(959,15532708014096953131058),(960,302093037177424473629817077810),(961,213860246470686),(962,140203773485214),(963,13134644789265474297892),(964,23576045938027306682605586),(965,12655015938598263078962),(967,3252501),(969,2804202369217804386331),(970,302093037177397448183091085362),(971,3449113),(972,3514649),(973,3547417),(976,3514711),(979,3252517),(980,123),(981,69219341984065531151794349),(982,3252519),(986,3449129),(987,114855037250853983889555548),(988,2695465),(989,2582823423735555735577),(990,3219755),(992,1148521271623344298),(994,3416373),(995,3449141),(996,231454110310425),(997,54407270075700076314296370),(998,2924855),(1000,3449143),(1003,3547447),(1004,3383611),(1005,3416379),(1007,3547451),(1008,6936804533563641110676),(1009,1139515171880214682),(1014,1071983718196240547),(1015,3383643),(1016,316951037805685090348987490345),(1017,3449161),(1018,3481929),(1019,1153055659522531511),(1020,93090424327064095132295193),(1021,13134536690777977167913),(1024,3137883),(1025,3416411),(1027,3416405),(1028,3449173),(1030,106115422920868),(1031,4685887372620879798297),(1033,3449175),(1035,15385134061507276718130),(1037,1040435979809480854),(1038,14020102025498220863548),(1040,14020088513049668362293),(1041,463926293265350741),(1042,31133566367625808347283497),(1043,4353913543736966160434),(1045,3416421),(1046,3449189),(1047,93091568025199964062130212),(1049,13245338766155813756969),(1051,3449191),(1052,3481959),(1054,77077507372001861356028054),(1055,3383659),(1056,3416427),(1058,3481963),(1059,15532613406614914244649),(1063,3481969),(1064,1153056759906574505),(1065,15237560108917600305202),(1066,9371999958213174616116),(1067,38689426549714282846019625),(1068,98967523492005),(1069,9224444022773874507949),(1070,96718788228420168709496873),(1071,11363649248705535975465),(1072,604183654732200676539210416276),(1073,4746653363752714963155270574719070),(1074,93091900251240875556249641),(1076,2596457951153752594973328056713264),(1077,623997346445266223230250221770),(1081,3137905),(1082,38690238368582562694471721),(1086,1531274456545533977),(1108,76775275912594054276382846),(1110,864793395117137981),(1125,7748459882568478192792112924115038),(1127,93701122785877303921459262),(1128,61149599448751447226091583241909502055),(1132,63475383452087440795417745438603657310),(1134,5152356030627643134676230523060350),(1135,103370979861329241501843520),(1141,9076838540038802890918),(1154,138553767395445),(1155,128658296316003),(1157,77380587633858431631794363),(1158,1612427220769095804),(1159,9371981933919195037824),(1161,73751264213560905203736724),(1162,73752924578172770226561172),(1163,17249050750),(1164,9224444023324234260675),(1165,13171551798108588245052),(1166,215509513912350),(1167,2941239),(1168,767558491468922935149192429609),(1169,24025849959),(1170,14020088509751536132149),(1171,14093889002892771680311),(1172,8560329690579088072873),(1173,9224241336049013792922),(1174,9335178530961013514428),(1175,139104127639708),(1176,3383607),(1177,2804202360970796040210),(1178,31435797993684395570528276),(1179,5111714454000412088747987695976601),(1180,98966247743509),(1181,75566645434563579096678556),(1182,75566940623002805772673187),(1183,619044377104023640624370065595),(1184,13020651699),(1185,76473782570673566584815779),(1186,11437553318590417354777),(1187,3481957),(1188,9445872513900344877259),(1189,3137833),(1190,626468994619286449688080244892),(1191,139101912670395),(1192,71335072983970160288563362),(1193,304566498924727128411840356393),(1194,1139541013624758459),(1195,2064507),(1196,9408938485109069856946),(1197,77380661366775036589334682),(1198,15705358447),(1199,1917051),(1200,1711437685778292789),(1201,74357498236005668038893726),(1202,631424986976121907558613246107),(1203,13355992209000575574090),(1204,9224471042171541536931),(1205,9224412492627606675634),(1206,13355992209000575574058),(1207,1071985917487964323),(1208,131404995608734),(1209,108203214755541699464192047),(1210,73753035317191154599477412),(1211,76171551079744411008540867),(1212,76171551066228664860909738),(1213,1603350193733672996),(1214,4949479929624385996708058232070297),(1215,9445872513899807940789),(1216,3383655),(1217,11363757331797856657444),(1218,100617462005910),(1219,188023401283663),(1220,3137879),(1221,103670075054453207065149502),(1222,1153060608600219836),(1223,140752992379096),(1224,9408979022453854142657),(1225,1139545961225789623),(1226,3383679),(1227,3948058131074296225833),(1228,1108013066178961577),(1229,77078356093389679953068210),(1230,10403119255),(1231,1139545960152047800),(1232,9076622342514053267606),(1233,9076667383459068944534),(1234,1148524020402397338),(1235,1153056760107901109),(1236,1153056758832832665),(1237,3416445),(1238,8117540287063797440665),(1239,1153059508886970537),(1240,1153055660529164457),(1241,139104127590556),(1242,77380587633871626845200572),(1243,302093036697795597120659955753),(1244,104465887043734),(1245,1031441425878057116),(1246,9076667381809868628118),(1247,9445872513899807809709),(1248,77380587377136758183862432),(1249,1148521271623344282),(1250,9445872510601205874844),(1251,75566940623001156706517139),(1252,2548009),(1253,1153056759034159285),(1254,21270000853023623231395072899421700132),(1255,140751985369269),(1256,113262516822174),(1257,9445881521098727342287),(1258,210015311880254),(1259,8781695141208057634985),(1260,3121493),(1261,3121461),(1262,1148524020133961878),(1263,619041052521121706996013637800),(1264,2596462901704984106054075324022852),(1265,9445872513898734166197),(1266,127557845835957),(1267,71939794188723605458084010),(1268,11585118262331840045082),(1269,9002880405515030405284),(1270,75566940623006105582846130),(1271,1612349146718330978),(1272,7890624894311046394157743347220502),(1273,1333101226581327897),(1274,3383639),(1275,292188911588520834529590034452),(1276,1724943534777892934),(1277,115457138711704185023766583),(1278,1603338098971156521),(1279,14130782491041197883452),(1280,14130782489941484929116),(1281,1153056760107802777),(1282,1153056759034060953),(1283,112162870960284),(1285,1139516820879220884),(1286,14056968488200189001778),(1287,309520677413150264428423774258),(1288,126459139391593),(1289,77380587633871626241056925),(1290,9003056070092773687460),(1291,15302197353),(1292,121510263562434),(1293,1153060608600219861),(1294,70126220762173494508462216),(1295,70126220802705891154796680),(1296,188023401332824),(1297,9445872510600199282875),(1298,195720251220053),(1299,93698835389612162259271702),(1300,93696104703966975552176153),(1301,517288354856326916822034456347758291165216),(1302,69955613340273281042657909824826040342),(1303,9002839869819446394941),(1304,12101532542245955723272),(1305,13134644787616005505101),(1306,13208440772759567261734),(1307,1098981675453816996),(1308,9445881514501657313467),(1309,1396149973036736537),(1310,4353895502397200211993),(1311,9076622340864785825942),(1312,5071206586684930378109468854886556),(1313,3468370724814762450969),(1314,8560329682332281020552),(1315,13577380159482652794921),(1316,1540282755513245721),(1317,5071211541165059784675306130194588),(1318,1108012516423147689),(1319,89464347867014655371427848),(1320,292188911588520834529590034500),(1321,9224480046622218559635),(1322,9002984002601856041117),(1323,2810167),(1324,9408911464061330055370),(1325,945824577910340333719836385335),(1326,250093509754444113242552156201),(1327,3137895),(1328,3137847),(1329,21270224100671354684479123084454281254),(1330,314473645684265486637397852198),(1331,108202919607636519910039593),(1332,36876591411788274305744937),(1333,619042261631404247767808622746),(1334,959370086870974611),(1335,1558330691409395804),(1336,93091568047718511887687716),(1337,13208400240362920927302),(1338,316951038064038611314084118583),(1339,2596462903820678117891665929404476),(1340,65289853400927223680278664),(1341,9224227824150620053658),(1342,139104060186811),(1343,3121511),(1344,14094456513071877636190),(1345,38690238328050166048137252),(1346,3468384238362692083737),(1347,1711438235534524508),(1348,13171551799207831363678),(1349,316950433269060387425961345066),(1350,14020102025498824892508),(1351,130307833233565),(1352,38386863157002838720528409),(1353,316951037953367154071081517126),(1354,4722938507099443544152),(1355,115457138711701987074252859),(1356,9445881522749001547998),(1357,114852675792889671047454773),(1358,9076870067985376362662),(1359,74357940975877835846017202),(1360,74357940975879485113458866),(1361,9076626847213796245567),(1362,9224435015574619766895),(1363,75566497806546353012359327),(1364,76471605598141849628164254),(1365,1616857143318200342),(1366,314469112581547973130385555526),(1367,75566940555447162094674101),(1368,9224412494276874133685),(1369,9224218816400669827226),(1370,4722938504350664278078),(1371,73752334156245677089636499),(1372,21270183535852146717069002633824870422),(1373,76171329619724239862595780),(1374,1148552059895161016),(1375,115461787295717110116696126),(1376,9445881521098995851486),(1377,38690238395622304548298820),(1378,38690238463181247029641301),(1379,1603345245931348036),(1380,14020102026598940573788),(1381,38690312223139243376754738),(1382,140204713033950),(1383,33249297426092078462976038),(1384,102266796671027),(1385,93696104744501571624558630),(1386,11438017259179817222312),(1387,8449563650047194980504),(1388,923343489412317364),(1389,1076488965346123938),(1390,84631005875380363850858516),(1391,38689684993305039520309289),(1392,188021186420761),(1393,819747501359243321),(1395,17047142519),(1396,7748355893791789491427077635620958),(1397,13577380159482451468329),(1398,9261310487121687404713),(1399,1612358492500041766),(1400,13356005719799457685546),(1401,71939757254703061325463722),(1402,37782990615078320954892329),(1403,316950433490448339557910282288),(1404,1153056759906492585),(1405,10805797016),(1406,1108011416911544489),(1407,1058450378654703779),(1409,210563389702169),(1411,125356406562981),(1412,1724949033409904688),(1413,5132068671380819584135387197849762),(1414,9224227824150619938979),(1415,13356005719799457685578),(1416,111528129797956641816952894),(1417,1026937270186041428),(1418,14020102026598940573756),(1419,97318323159207),(1420,3121495),(1421,28413003703182972529459225),(1422,14020102025498824892476),(1423,1540300899468640326),(1424,1884279),(1426,75566645439072129009705165),(1427,9445872513899807867061),(1428,9335110951675620638893),(1429,631424986902352946211235348643),(1430,75566018042582198885171357),(1431,75566866809008213181898957),(1432,1153061708312854715),(1433,9445602264933326889115),(1434,9076843046387409543207),(1435,140751784042649),(1436,1135019818925662388),(1437,1040435980078080169),(1438,9076870068535266164931),(1439,8633891473697612832933),(1440,77380661420849018040410258),(1441,122605748281490),(1442,75566940623006104508981426),(1443,73752592523266994365243547),(1444,75566940623006104307540131),(1445,14093889002891697938487),(1446,93696104730990772742447142),(1447,1630370142498906186),(1448,1144019870952112191),(1449,188022797033497),(1450,2474746160557424394484016889897010),(1451,8338932739496235008195),(1452,69218973125759544814043284),(1453,75566534713565092133683362),(1454,9335083942723850772644),(1455,122606352302232),(1456,7859182271295569412253),(1457,71939757254703061325463715),(1458,316950433268857699051631992880),(1459,2080863),(1460,945844225316380553152719405150),(1461,98966449619093),(1462,1736793),(1463,1603338648727232548),(1464,38386272807148185243189276),(1465,115759148765143262889959477),(1466,316951037805784187685080358967),(1467,1031441426213814467),(1468,609136019573626447385972768918),(1469,9408979023551754862744),(1470,9445872510601206137025),(1471,1153055660596191385),(1472,155585324793874),(1473,130857387729094),(1474,126035202699298451493445685),(1475,9076843046387410550950),(1476,131405465313438),(1477,99135754527522178591957017),(1478,767558491468922934599302397993),(1479,96718788228421268221108265),(1480,4058752127208774156376),(1481,3137857),(1482,604184865318429929681886445730),(1483,4722938507099913256982),(1484,73753035317191154599256227),(1485,4949482416688578056012707715678375),(1486,121510263619773),(1487,1153060608600244453),(1488,9003056070092772646949),(1489,1878068121131630618),(1490,15436079215),(1491,128108473606255),(1492,14093889002892570353719),(1493,38690238436139855841255450),(1494,15680200892544266444841),(1495,89464347826477860678582297),(1496,9445737374571684036767),(1497,93090424349583742737989661),(1498,11363577187812761837597),(1499,127243944051482240653746226),(1500,302093037177424473629816930340),(1501,628949104905095595074092613695),(1502,102266125508775),(1503,1139539913912131748),(1504,15704514671),(1505,945856920660556790315524997182),(1506,125909316132975),(1507,216060813664274),(1508,1035926878865449012),(1509,1053941275630002228),(1510,1071983720075411622),(1511,12544200349672429494291),(1512,103915728519336),(1513,125908578394281),(1514,419247151394161624365811506225444573904914),(1515,12618104422856315281427),(1516,1711438235534057525),(1517,126035017979635242799349786),(1518,4686035991409254187061),(1519,75566940623006104307589283),(1520,75566940623006104307556515),(1521,13577380159482652631081),(1522,619041354937035039792900145317),(1523,626473226413129483444362313896),(1524,115457138711701986000511035),(1525,11806488200064876847145),(1526,65289078637663483025604744),(1527,1540340481887289432),(1528,16442490964),(1529,21270183535844287518604845882366173204),(1530,71335072983978957992378532),(1531,103915862737067),(1532,792320315380849827261744128025),(1533,1040432130579267720),(1534,1540295949652877334),(1535,93696104703966975552249878),(1536,1765463286167887918),(1537,8707908163813707784361),(1538,140754468430005),(1539,990910679573102740),(1540,38690238377593060685439017),(1541,9224227823600260194458),(1542,8707908163811694452905),(1543,11474424317880851775538),(1544,139101912670389),(1545,3800349060048760324114),(1546,31435871780660689401856022),(1547,14020102025499227201589),(1548,959370086871089305),(1549,983018086744087238368238649385),(1550,130307900350620),(1551,9408965512753543913659),(1552,16040845470),(1553,77380661420849020792193182),(1554,64382531882948191491096712),(1555,65289078637662383513960584),(1556,11437260579666835947545),(1557,4685765759488022167590),(1558,38388006981257641977151536),(1559,1153056758832636057),(1560,70124781916129697379680392),(1561,213861790408722),(1562,6287861451685282135046215426302005),(1563,107598678058756990325563427),(1564,93696436785893249061896230),(1565,1062978720179380399),(1567,9408965512754617630815),(1568,9408965512754616852543),(1569,75564985024913520991813802),(1570,1153061709118554302),(1571,130870573657116822674391062),(1572,589329887152247247434874732706),(1573,316950433490196108288540950548),(1574,31133308239309565979861017),(1575,1099005317168431273),(1576,68916630850763912486527112),(1577,14093889002893308944446),(1578,5071181814584447868599470671544474),(1579,9372022455321329320094),(1580,619041354937053067384743846050),(1581,8449599696438547734707),(1582,75566534551415712392798362),(1583,1531292598688981012),(1584,1711438235534270524),(1585,1540282755311919129),(1586,126035128912332053736644658),(1588,58035080745898214517678139),(1589,11843386224801500332092),(1590,37783433363964284818071593),(1591,609136019352261012152649007254),(1592,105565935509676),(1593,9445881518900643610814),(1594,1139545961225789624),(1595,3837386691975181549590),(1596,188025011896342),(1597,9076653868811560468503),(1598,93696104703966975753502742),(1599,1153061708111863998),(1600,30528181147628708391256082),(1601,68915708509054978382643348),(1602,1148547113099509926),(1603,8781708652005060698278),(1605,121506840690840),(1606,1130506872912519316),(1607,102266259726501),(1608,13826089157),(1609,14093889002893577470062),(1610,1720445434923499630),(1611,130307430326466),(1612,9224367436838580076701),(1613,7785354762053322211474),(1614,8228198220861722239142),(1615,626469297404211242196864245941),(1616,7859159753297432559769),(1617,1148557008704118959),(1618,611614016711389717366371164317),(1619,9335124487216131555484),(1620,77380587633871627314749613),(1622,15906611389),(1623,1062975419295498403),(1624,4058752127208774156313),(1625,37783212003035400303501353),(1626,309521886117595441021657251888),(1627,73753219672018809186042020),(1628,1044961019980849315),(1629,112162871140533),(1630,1139548160517480629),(1631,1062978718233223331),(1632,4036784733249144069298292252220614951111057506),(1634,75566866777478066511208626),(1635,65288783480752204265234568),(1636,9224480056518695379091),(1637,619027450555939877247706792103),(1638,4722938503800572854322),(1639,1873549127938662425),(1640,2474746160557239751383100902752281),(1641,2023550),(1642,125359560949957),(1643,316950433490380778965624717353),(1644,14093889002893308969054),(1645,174245343525700793161444583408278096805958),(1646,14646948997100780822546),(1647,604178819028922218022243074199),(1648,5071211541165428917738256555598002),(1649,5071191731404348187507836524527778),(1650,1657395038596620367),(1651,14020102025498824548411),(1652,14130782489941484732501),(1653,9445840985403546181816),(1654,9445881521098123124919),(1655,8670825501939333505178),(1656,93091900089109639636361236),(1657,109412288176132714901790813),(1658,574473093789347045242760929416),(1659,316951037805743656935755333673),(1661,1026915284316119205),(1662,69290958643848675800669308999021953125),(1663,4624948992938567546805386831249571),(1664,878300893853974677),(1666,1148557007965921461),(1667,77380661420849021798850747),(1668,9076653869361651851427),(1669,15385039471619571621956),(1670,75566645439072129009541283),(1671,316950433490448339557910544464),(1672,1139540462862295221),(1673,125355802558629),(1674,1153060609606910172),(1675,15680308980585396183081),(1676,140202028310681),(1677,127008962707640),(1678,819753550150434983),(1679,93696437024588977114882086),(1680,77078024051996352979624114),(1681,73751153519580715926364308),(1682,7859128224800700661913),(1683,11806479192865622122537),(1684,4722929465262418075668),(1685,9003056068993060732965),(1686,9445872513899808202972),(1687,810737553594581141),(1688,1148520721666203814),(1689,116012302827723),(1690,9445840978805536751797),(1691,9335178530961617551553),(1692,75566940623002805772705955),(1693,93091900318798168434581540),(1694,11363757335096324431908),(1695,93696437024585678647124006),(1696,77078097667812220531523750),(1697,14020102025498220863580),(1698,13577366648683770683437),(1699,316950433490448335709418258468),(1700,1076488969238724799),(1701,77380661420849021597524143),(1702,1153061708111470767),(1703,1076482920313839767),(1704,619039539887923000384047759510),(1705,5111786248175313583494465213120661),(1706,302093037177437986078302191666),(1707,35667591805199002915881010),(1708,2007164),(1709,14228103261),(1710,7084410014100092207255),(1711,316950433490457350055297515570),(1712,9224435015573008916643),(1713,2007092),(1714,2576168112700939595334878958698546),(1715,4746653368586056810661176993890342),(1716,4722929499900054569045),(1717,1711438235668815957),(1718,9408965504507206656175),(1719,107212988154007),(1720,1071983720075174054),(1721,13691871431),(1722,9445881521098727104687),(1723,860289794953273506),(1724,619041354937035039793302831266),(1725,17047715963),(1726,4990064567963310287395351195615394),(1727,70126220825230486764150952),(1728,1711436585662685243),(1729,1067481769380061356),(1730,4949455178078225239552047734759572),(1731,1067454278904684692),(1732,9298154414233064259756),(1733,9298154414233064259749),(1734,126456051343399),(1735,73753219640493611794448548),(1736,70126147164348934245490857),(1737,1067477920552427668),(1738,9445872513899808071861),(1739,5192928283520327812727933097984150),(1740,5132068673496107790114757729951892),(1741,77380587633836988806045844),(1742,1026924630970245282),(1743,959366236969574536),(1744,16442687588),(1746,125356406186101),(1747,75566276387068474184499348),(1748,74356059191786443801772198),(1749,9408879925118163730598),(1750,1139532216055341243),(1751,32341643704562092886704156),(1752,77380587633871626845257915),(1753,76473265985269513026232484),(1754,112163139592379),(1755,7859263338287885222045),(1757,93696104744501571557433382),(1758,569510453225987959791118975026),(1759,77682892826165798889537686),(1760,1058459173606678686),(1762,75566645443575728972800163),(1763,139103993241793),(1764,633901773785950866126254047413),(1765,37782879921084937269583913),(1766,9335160511064274591922),(1767,846776247694729380),(1768,76473302896780855383597245),(1769,77380329289373803049451673),(1770,8781708641010212880551),(1771,8539196535569588030687157965742130),(1772,1891581670873112629),(1773,8523224525002509721750),(1774,73751411801025943633633433),(1775,77380661420849021798850719),(1776,13020602547),(1777,1148544910854889647),(1778,1031425481885638804),(1779,9408884439713913954479),(1780,97318457376933),(1781,9408947492307720593598),(1782,70124781916130796891324552),(1783,1040432131384615062),(1784,1040435979809628329),(1785,131407411994782),(1786,9224241334949502181530),(1787,9408668240539762811033),(1788,73752592523266994365210775),(1789,140201558532279),(1790,633901773896676371515003601089),(1791,633902378470293668717903184065),(1792,4722929466911886843930),(1793,13020618931),(1794,860287595661549730),(1795,9076870067985376010409),(1796,9408947493957860573374),(1797,604184865318429938478919000227),(1798,1022418282630906004),(1799,75566940623001156505321653),(1800,75566940564456010616946869),(1801,1148547113099706558),(1802,8377598320535295363263108856897570),(1803,1067481769849888980),(1804,73752002137368698985742489),(1805,68726658228298),(1806,74357387487964138539524244),(1807,12215083159),(1808,9224214307853038772375),(1809,15436529783),(1810,14228324441),(1811,12885958781),(1812,17047535735),(1813,17046708349),(1814,128658297356387),(1815,8670888555082895777973),(1816,959372836052836505),(1817,7859159753297432559780),(1818,108207494967689074350817380),(1819,9002929948409399255204),(1820,126456052383783),(1821,1053968770869780564),(1823,1612417324895600692),(1824,139653413257335),(1825,9224435015574619676847),(1826,14094348370605660651582),(1827,1148531167496462510),(1828,140201558532283),(1829,911192784770064315606706749540),(1830,138551351058559),(1831,139654889734273),(1832,1135019818925662394),(1833,17047715969),(1834,73751411787513494880067732),(1835,13826056389),(1836,604183655064251078714504528020),(1837,2576168112700718162328606579531801),(1838,9002839870919159349396),(1839,1144052859253260407),(1840,94905178138070439944429594),(1841,1612417324895699008),(1842,114852675792889671047454779),(1843,17047224449),(1844,108207494967663788334956648),(1845,1035930177400332346),(1846,14228742341),(1847,8781650092016168157382),(1848,9002929945110730014868),(1849,1139544860640420023),(1850,7527140877968797368468),(1851,9408897930169482076306),(1852,9002835366218879410324),(1853,77380661420849020725092527),(1854,767579045015889507946433273894),(1855,9002835366219215044756),(1856,9003006503005659103389),(1857,77078245403918038239469749),(1858,37782879934619926011486249),(1859,113262516879511),(1860,1058470717337813140),(1861,8707921672961711890605),(1862,8707723493685574607012),(1863,9224471039422762508466),(1864,9224471039422762541239),(1865,9002880406064584867988),(1866,9297996782744386895935),(1867,108505778332911723763974206),(1868,7822257256847622438975),(1869,5152351081587569096297995543396522),(1870,1711470125062815869),(1872,139654017630367),(1873,7748449977234775180327969969061982),(1874,9224435015574619766959),(1875,106663500767381),(1876,10200997911),(1877,103372529342778942411227224),(1878,12618608874393495601206),(1879,261367765997333418324707845682310033408050),(1880,103371643763927925593407543),(1881,13208904649568903037026),(1882,636371306339701190894801985672),(1883,73752592536779443454320793),(1884,945855710332784626084155736123),(1885,106663500800151),(1886,626473226265542026104057381047),(1887,927842140230459543),(1888,945862359425053715873364148327),(1889,68915892976495715209724052),(1890,16913006721),(1891,115461049885321873817813086),(1892,12080619637),(1893,6490846497156386498695954866593846),(1894,8449491592453157134484),(1895,8523251547150365376687),(1896,5152351081589192621469306923368650),(1897,1058450378587398298),(1898,8486367065098930667583),(1899,945856920660556790315524997214),(1900,579410950118638065931195482165),(1901,1153061709118423230),(1903,9335110958272690364570),(1904,75566940555447162094706869),(1905,76773431130070602698620987),(1906,9002880406064584868004),(1907,990909030104211609),(1908,77078245471472032650027189),(1909,8597052037542956105888),(1910,12581255987749882593372),(1911,13208400242012188368934),(1912,7822239234750920949799),(1913,619040748739955637618738479258),(1914,15369789586),(1915,1612349146718330918),(1916,2596462903820825700854754469183550),(1917,113262516986039),(1918,7748449979048163909749913731121246),(1919,9224290877294182326426),(1920,6936804533563037032601),(1921,71637525831346041698820274),(1922,873798943896707223),(1923,38690312232146442497114174),(1924,74356538834153958014337174),(1925,316951037805757169383904862249),(1926,107599010113662765448470569),(1927,188023401332821),(1928,9335178530961013440693),(1929,1071985916682657955),(1931,12483723315),(1932,9371522517273877921880),(1933,124825944829288244966809653),(1934,9224218816401005469850),(1935,9224218816400468500634),(1936,9002839869819446370461),(1937,71032730672951778725888163),(1939,15385134057108626251850),(1940,55617340003330373889319048),(1941,126456052408487),(1942,576945347238037414245242708116),(1943,1112492474403037332),(1944,9445881521099196784815),(1945,12618608899682665742424),(1946,1148539963321016431),(1947,5111786262079620891676317857562780),(1948,131407344877727),(1949,1035953270701187124),(1950,1396151622572630041),(1951,626473226745193409064532934813),(1952,1031424932129874068),(1953,1139536612960870563),(1954,37783433332437438159093807),(1955,2474746157837378202842598421782581),(1956,2474746160557424380961121165000745),(1957,9371999958215322099796),(1958,5071211538445124444651609642148008),(1959,4949472502588613185226523767226519),(1960,609136019352261012152649007127),(1961,767598993767958985977455673447),(1962,1135037413527888044),(1963,1144052852139614311),(1964,819738698890780713),(1965,911192784770118380793675759668),(1966,21270224100671354426224706052520558630),(1967,116558635663509),(1968,619040748813742612264443461786),(1969,139653413634173),(1970,139654890045668),(1971,864774695164502069),(1972,140753059111093),(1973,1153049062452764825),(1974,105565935378584),(1975,67103537305263849730162838),(1977,75566571647587285131018405),(1978,626473226745197914863787737274),(1979,604184865318429938478919098531),(1980,1148552060968902840),(1981,11275149415),(1982,40878426361916597365856951300890239125),(1983,103371643899063402742136920),(1984,1765472083737165854),(1985,14966907074),(1986,1153055660596461694),(1987,77380661420849018577477799),(1988,2474746160557239895515881433128985),(1989,574473699912481836888856273032),(1990,139654889168955),(1991,1062975421308903593),(1992,7748462356936698512759575291019358),(1993,609136019573621941037566279830),(1994,127243944051482240049668149),(1995,12618104419556572717075),(1996,73752924524115279302008985),(1997,1031448571629945001),(1998,1031436477404717209),(1999,8671001141774642364579),(2000,138554371817629),(2001,945862966101599833080502009950),(2002,810740296265965623),(2004,1787965339641208866),(2005,77078097640791172657258659),(2006,1031427680909017257),(2007,77380329352426399272173761),(2008,77380329352426398936473785),(2009,633901772826585047062881468603),(2010,9298226471827102138524),(2011,72241877939066984071413896),(2012,1067478468093345957),(2013,1026924630970269861),(2014,911193388347350253501999259713),(2015,4746653357705724434129514018635814),(2016,15436415081),(2017,195728775086292),(2018,8486533698288767803528),(2019,76473782561669666536128668),(2020,619041052373430647621349114023),(2021,138554371768477),(2022,9372081023009689075764),(2023,9445881518899099869371),(2024,1108011416911421593),(2025,76170812957743045759959105),(2026,2596457951153752716572166927589396),(2027,9003056068993060733101),(2028,463904850170945561),(2029,316951038064047621812947484734),(2030,124523639357698870430048292),(2031,2974039),(2032,604184865318429929682893177000),(2033,1067478468093321378),(2034,75564874330933331311657111),(2035,9298226494917047722164),(2036,103370979834307643737620538),(2037,13577380159482585686057),(2038,13355992209000575590442),(2039,9298194966418436382744),(2041,9076843046387410657446),(2042,9076843046387410657483),(2043,1040445327000658083),(2044,17047568495),(2045,139102986444987),(2046,1139544861647052969),(2047,1139537712271311035),(2048,9224412492627606724789),(2049,93698835389612161654833190),(2050,70126147164355531113824418),(2051,9076843046387410395307),(2052,9076843046387410788559),(2053,619040748961330080599998980250),(2054,5608233583505947680821),(2055,2596462902913983654076760617033750),(2056,1148545463832142019),(2057,73751559374978533310079134),(2058,8560329705972250853545),(2059,9224444022774008684714),(2060,8486533698288767803544),(2061,1715923140980695065),(2062,117111142949011),(2063,316950433490389787814549749828),(2064,73752444949314404420427934),(2065,1108011416710095001),(2066,6198790591647723200536),(2067,9408965506706229878959),(2068,74355948493304303359058072),(2069,574474000778877679640929181832),(2070,9224471042171541577891),(2071,9224471042171541610659),(2073,93698835389578072834900006),(2074,911200038324982003382694559848),(2075,70126147164347284642406553),(2076,77078245471473681917468835),(2077,5132068673496550624587259273904284),(2078,6789158511833712345236),(2079,1053937981793280162),(2080,196827883094119),(2081,1148518522038804630),(2082,9408911461862038094019),(2083,631420149132809441467375648930),(2084,9408897951063156179119),(2085,12544740797021346791444),(2086,188031925125214),(2087,1603410125506642088),(2088,93698835407627659675893798),(2089,36876185556371766163947561),(2090,302092432050386836516707459127),(2091,105565600006207),(2092,15302557765),(2093,31243054274081722359453845054661030700003849650204),(2094,571997215297214292179675316372),(2095,128452427086181558586368041),(2096,819750801170038951),(2097,126035017993147141193113626),(2098,1932109117234135062),(2100,1153056760040693929),(2101,9445881521098123075767),(2102,73753182904656193364861101),(2103,9076829525689903587481),(2104,959372835650158749),(2105,14295916706),(2106,107214598815895),(2107,61662338072320388378099860),(2108,130306960687260),(2109,909835989534924979),(2110,14966964375),(2111,1040455771018903721),(2112,1058472918307455145),(2113,604183654732200676539210416149),(2114,1153055660529090729),(2115,77380587633858981387542709),(2116,42540427933782341301747244497777344665),(2117,126035018231867611478900771),(2118,16913170525),(2119,5132053815798116866816162259304636),(2120,74357498236005667233374371),(2121,1031436477001932956),(2122,42208059943998700112592529993692856474),(2123,945862966101311601055082799198),(2124,475423685546721169381105254548),(2125,3837377684775927193620),(2126,14093884496544902529086),(2127,1396221450084860056),(2128,138553297830061),(2129,138553297772700),(2130,841876001325591120467746029588),(2132,70126220964843724479987874),(2133,77078356106901578279559349),(2134,9335124487216131694765),(2135,103669742715787666444828694),(2136,103669890568996971142897717),(2137,9408708773487305867414),(2138,70377267847256),(2139,130305014243502),(2140,9076843046387611910310),(2141,51509674169990370095347031577532375070),(2142,77078356102399076888649896),(2143,586854006999718366107749556377),(2144,626469297330428751907319619737),(2145,9076843046387410690214),(2146,9445872510600803213493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1835613 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9470880430fc5 0xb3435488f903aa 0x4f447f80070e92 0x30143a9807116ce) (w 0x7520e1c6df0e4a 0x3bcc1b28aa10d3a 0x5ac7af803b14f6 0x1d240e18283050a)) (q (w 0x2d9c09e88ff000a 0x1c94602875300e2 0x19dc36f834504ae 0x1ad41e484ba8387) (w 0x194536828502d6 0x95c1a28677092e 0x70c0eac071180a 0xb34142413d827a))) (q (q (w 0x642818d988387 0x1b7c33b8c83003a 0x1c40028257068a 0x7dc2818d1083e7) (w 0xc547798019003a 0x140e12b83450dbe 0x1aa455088631151 0xe40218285059a)) (q (w 0x1c43ac87490cee 0x2d9c1a282571f5a 0x1d4c09e85751c52 0x15760ea8c050e4a) (w 0x1acc353ca190ad1 0x1aa6003803b050a 0x14d435486a50d4d 0x1574281817b0bc6)))) (q (q (q (w 0xd1436f867703aa 0x1c0028c0504ae 0x1a7448741d580e2 0x6d426c89988abb) (w 0xb344c289df0506 0x95c2ba855d121e 0x3d7c01d80370a06 0xd1436f867703e6)) (q (w 0x143a987490e4a 0x754602813d00e2 0x7ce01483a8827b 0x1ad400e84110979) (w 0x125c03282851906 0x1400381d5027a 0xd1412b8c0500e2 0xb744cf40718cee))) (q (q (w 0x31c09180ec827b 0x1cfc243874083ab 0x1b8439f4345874a 0x293c59a84348a07) (w 0x10d62d687710fea 0x269a2aec50f1559 0x3de2353c699217a 0xf4a354c6790b6a)) (q (w 0x1af216dc2db069e 0x1782392c6510cb2 0x262463c47e3977a 0x1c03747e593aa) (w 0x243e3ab827490c7 0x28263478e250985 0x23944648f3d111d 0x19c45aa4a1991ae))))) (q (q (q (q (w 0x2ab603684be94db 0x41ca572c4950015 0x17242c64b0182ba 0x2c8e3ac89a6960b) (w 0xaa59ac1b707b1 0x3bb42504b558712 0x1bba602c8ed11fa 0x8042fc4c3d8d96)) (q (w 0x11646b98b048403 0x18546714b058a76 0x3212633c53b0052 0x322629d86130fc6) (w 0x32ae015819d11d5 0x15ac2b4816b1375 0x3f407649bb8d12 0x338e4ce80891987))) (q (q (w 0x33e66f680251f6d 0x340e4628b4b11a9 0x344637281e11e3d 0x15aa6cccf21023d) (w 0x363e2998a151b1e 0x337c77a840b0add 0x31bc04d80371d4e 0x32e412a8e5d1b1e)) (q (w 0x4240cf82388137 0x9541668c6f004a 0x276462f4cdf8d3a 0x9540448c6e93b3) (w 0x32e40b48cdf0d3a 0x425c4844da3859a 0x1be01b806e9b73 0x203c2768ffb0bb9)))) (q (q (q (w 0x18c005480f91e2 0xcec06f801e80c7 0x1d647d9433b8622 0x263447b4dc39b6a) (w 0x1dfc36a851f11f6 0x2d9c393887910ee 0x231430282450cea 0x23e447f87a91166)) (q (w 0xd941c583851c82 0x29f4231833f0476 0x23b43ac86771362 0x23e211dc50100e2) (w 0x17ec30281771ae2 0x214c38f82930a3a 0xdcc34889951262 0x248a149c74f048a))) (q (q (w 0x914293877d1072 0x231447c88fb0cea 0x186471187a91166 0x8a41cf802b0c3a) (w 0x1a6454c906b0e82 0x140403886df16ce 0x14626b8c8ed0a16 0x1362708c4871e72)) (q (w 0x16cc84286b905d2 0x1ce46314e3d8d36 0x1ce6459888b10fa 0x25a274fca8f0e1d) (w 0x3bb61318edd8932 0x38f628086771c79 0x23dc47d85b5173d 0x107441185a11aae)))))) (q (q (q (q (q (w 0x22cc47c8675048a 0x13b471e828d1c46 0x23b46b8850100e2 0x2be634e8af89c7b) (w 0x421447b882311f1 0x13b446282d515f2 0x23b46b885010cee 0xf845c04d719c7a)) (q (w 0x200c27284e30172 0x4cc3e188771766 0x33344fd807f00fa 0xacc615829306e6) (w 0x231447f900f048a 0x2b9c5b388e10f52 0x13b4176807f8cea 0x35c43a987490476))) (q (q (w 0x3252149c8ed0a02 0x1ea478c47c38c0a 0x25f25c0cb6711f2 0x63c5b68b8105d2) (w 0x19dc149869d04ba 0x35c43a987490476 0x2a5447c42938a02 0x4141d4497d91fe)) (q (w 0x22ca54ac315061e 0xa4e28080710526 0x2a0464a90811ff1 0x97443e8805132a) (w 0xbb403f888b0d1e 0x23fc45988ed16ce 0x8ec03884ed0526 0x14046b887530e92)))) (q (q (q (w 0x8ee34a897280ff 0xa4e459807111a9 0x18ca494c9291bb5 0xa41d349738b5a) (w 0x30ae4dc8bb3804e 0x135c171806b0155 0x1a407584ba9ae3 0x1b941cb8c5c9c7b)) (q (w 0x3bce22f84bc98bb 0x2a8278acb7313f5 0x11642244f198cf2 0x177a78fc5d90bc2) (w 0x197433085d90902 0x92c6078b4c9e4b 0x303e12b8314969b 0x9144fe87cd1241))) (q (q (w 0x9c0f947cd856a 0x16bc7d7898e83e7 0x2e1c72b8fe093fb 0x16a7afcff30b26) (w 0x26604b8099005e 0x2a7b8c93f1729 0x2e541328fa78816 0x1b9429a8bdf1542)) (q (w 0x324424085d884cb 0x2429f8b869f5b 0x18d431c86ce9f5f 0x3ede3ad86ba9f67) (w 0x18d44f78a5f1929 0xfc46bc4fe18c72 0x117c5f34ff18012 0x1b742f48d151292))))) (q (q (q (q (w 0x419e5b690b4a063 0x7c0ff850917e9 0x178c4c68d1501d6 0x8f2284c6dd0a6a) (w 0xf4c5fac3d90436 0x16d40078f8aa12f 0x37761718ddc9f17 0x29ec07682dd1ed9)) (q (w 0x377403080bf050a 0x195432c8f9a9edb 0x431e3ac8850a14f 0x384676d8e110e7d) (w 0x2e5a864c6db0ea6 0x126469c50cb80ea 0x5b42118e569a73 0x433629990052152))) (q (q (w 0x2a836c5ef20d9 0x3ac52050cf80c2 0x178c237898d12fe 0xa124bfd0c50dba) (w 0x3a02165c05d0596 0x2c9c38889b30ac6 0x290605b82f2931b 0x2c9e68a8b9d0e1d)) (q (w 0x103a5cec6dd1ee9 0x1d3c54b50c58b6a 0x2aae20e8aaaa1a3 0x18d44ae88f91d66) (w 0x126463780750c72 0x155447f86db155e 0x19a44bf8f690b32 0x2db412a82cd0d3a)))) (q (q (q (w 0x245c57c50d3922e 0x43428c50d3a1a6 0x1a9c1a28d49159a 0x1a6436d90c9218a) (w 0x434c48b897f11fe 0x146a353c0710cd2 0x1ec83250d38932 0x222c84f88c50faa)) (q (w 0x1a6c69a50658c6a 0x1a9e35385af131e 0x16c44d987051e01 0x1a9a69ac53302d2) (w 0x3fd464846a7922e 0x262c52449179ee6 0x222c46288d506f2 0x1d644bf8b671ff2))) (q (q (w 0x1c433486350c6e 0x262e71286a70e32 0x391486885fb1705 0x41943e8841510f2) (w 0x18dc470909f11aa 0x1c645a88e670c6a 0x1a9c0388e251316 0x18dc4fc8ae89317)) (q (w 0x2d9c38c8e670c6a 0x2db469a90a9082a 0x1a6c2d78a031972 0xb8c353871900e2) (w 0x2d9c82650d59316 0x391443c90d79026 0x399c31b807116a2 0x435686a86a70e32))))))) (q (q (q (q (q (q (w 0x194c03389b31979 0xd3c3ac89a71e5e 0x194c4c64f2f85c6 0x2fd416d498d8cb2) (w 0x3234051809f02d6 0x267c860870f0cbe 0x1d6479785b5131a 0x262c17190d5069e)) (q (w 0x3df426c40a38cd2 0x214414185af02c6 0x1d6413a8a0b0fee 0x954166869d069e) (w 0x21e440984c485b7 0x18dc36e898b91b2 0x3fc44c5498d8c6a 0x31bc03a898d0cce))) (q (q (w 0x43040b581630016 0x18d431b82830596 0x155473382550cd2 0x2362165c71916ce) (w 0x434c36e88d98bea 0x1742b884090016 0x399c31a863704fe 0x304438c8b670aaa)) (q (w 0x16d416583571366 0x2db433482db0b5e 0x1a9c051869d059a 0x25fc46c42cb80e2) (w 0x337c8098e1d0d62 0x16d45b382cb1bca 0x1c431a86370b5e 0x399c12a82cd0d3a)))) (q (q (q (w 0x1a9c38c866905b6 0x338400542cb8146 0x4262041c0831dea 0x20c4dc80a701fe) (w 0xa1400887050df6 0x3da412a869d1e82 0x7a041c2cd1972 0x14dc83685690812)) (q (w 0x19c02e89b30016 0xb341658cb90106 0x17633480a305b6 0x28c02e84d913c9) (w 0x1a9437d82848107 0x2244e78041006e 0x155466f8c6f09b2 0x2b5c04185af0b6a))) (q (q (w 0x1a74166825500ba 0x228201bc6690146 0x247c734405d90ae 0x14e47bb408395aa) (w 0x1b744f640a38012 0xb6e0b48c308597 0x23f2352d0bf1839 0xde01b88ed0cda)) (q (w 0x16c40e281fd05b5 0xb6e29982e102d2 0x23b433a80371165 0x16c60a08edc806f) (w 0xf12284d0310a11 0x1ec15e8a4914ae 0x23b433888f6878b 0xd5c74f4037806e))))) (q (q (q (q (w 0x1c4483c870e8ce3 0xaf40c08a628d4f 0x3ba464e902691b3 0x262e16f8f00923f) (w 0x3f1a4c6cd7d0b19 0x14ec66249ed8dba 0x205c098857e9417 0x194c18741318a56)) (q (w 0x8f458b8217054e 0x32b419d421784ba 0x3f46cc433b88c6 0x1a0c12a82a91382) (w 0x2b5e1ca802a9383 0x28944584b178e82 0x2fd66b18a36944b 0x1b8c34c87571a0d))) (q (q (w 0x55c339826c9863 0x9b645588c71132 0x223a64ed03d09b1 0x21c005480f901e) (w 0x23ec41388ec810f 0x1cfc0868a98998b 0x33862708e609533 0x30a25e5cbcb1169)) (q (w 0x28844524c2986f2 0x35f674c88f49a0f 0x2c9a5a6c3671699 0x67a56cc70f15b2) (w 0xaa41538b43000a 0x10741d78a209687 0x3986269888a875f 0x1276733849d11f5)))) (q (q (q (w 0xd145ad84830fd9 0x184c560810d0a32 0x36ba74cc53b18fe 0x1b7c6d84daf887a) (w 0x3d47b388ae9b63 0x382e29c8e0a81eb 0x3dd4736807117c9 0x19dc2b48bbf0dba)) (q (w 0x22d25f2c5350bc6 0x385c56c4a25944a 0x1db447d435986b2 0x225a3b6c8c51142) (w 0x227256cc8af058a 0x2b6656c82c30582 0x2b6444490251105 0x22567f7889495b3))) (q (q (w 0x385e332866120fd 0x2a6a74fcec11211 0x382a4eccd5b13b2 0x211c4364e0b8b6a) (w 0x211e15f88210662 0x9141b9874f1399 0x2f241b9836a9d83 0x15d44578897117a)) (q (w 0x8940d0436b8d2a 0xd2401e80c29deb 0x365c11187c1062e 0x1cfc2438f390c4a) (w 0xf612e839b20d6 0x32a26cbc07f1b61 0x32a66d883c90bde 0x3c0618a8f1d03c9)))))) (q (q (q (q (q (w 0x1cfc49883651241 0x254c0d585fb0f62 0x118c6e1495382ae 0x1d4c5118a7d0716) (w 0x190c31e89529b87 0x6042d182b30d8a 0x187c7234643846e 0x421230fcedb13a6)) (q (w 0x1a4480746c585d2 0x244e170891292a7 0x391e29e853f0015 0x23ea526c69b1499) (w 0x3fc6454c5398a6 0x313a645c3d907a2 0xf4a0dcc2d50372 0x7e40b94f2f8202))) (q (q (w 0x313a0b9cbfb143a 0x3d9e33d84d705d2 0x22f645783731179 0x221445582c11181) (w 0xb540b940f581ea 0xf0c6f841738b66 0x2adc7234885943a 0x19ac48d4ab78cc6)) (q (w 0x1ac613454d8a9a 0x277e37089de9237 0x33aa613c10d12c5 0x1af2675c69b0cf2) (w 0x3d7a723c67b09ae 0x280c5ccd0cd1732 0x19e42d7853309ae 0x2dfc34d898f0c62)))) (q (q (q (w 0x11fc4b74f758b5e 0x2a641ce8cab0a32 0x184c63f8ac11d32 0x3dde36d869b0a76) (w 0x2ee612281571771 0x9140ab88531fb9 0x18746fb802a9efb 0x37de1c8873f0b12)) (q (w 0x3c527e3c06913d9 0x13fc4e24f158da2 0xf7449949c58e22 0xf7627284e3019a) (w 0x1dbc4bb8c970bad 0x3f763728e908edf 0x29e407e901d011d 0x3fbe6b882e309ae))) (q (q (w 0x10346508a07050d 0x3fbc0478c5104b6 0x367c53c8d7101fa 0xb8c26b867b0022) (w 0x3c942244a0780d6 0xf242f58d6103ae 0x314624a865d09fa 0x1e2254fc257153d)) (q (w 0x144401a82910426 0x261c26389ef0afe 0x1a4c40888351e1e 0xd632284cf083a) (w 0x37a2148c40707e9 0x216c644421b8436 0xc6413547898a76 0x3d72135c7150ada))))) (q (q (q (q (w 0x230c4788f8d0496 0x15b646988f51afa 0x234e65c90cf0509 0xdee1bd822f1611) (w 0x2b5247ac0e9014d 0x391443c89878fa2 0x393c46e8b511af6 0x298474f4b098bc6)) (q (w 0x2c226b8c9091ea6 0x2c26853869d05ba 0x37747f48ce711bd 0x21dc18c88131356) (w 0x196475184fb10f2 0x2d9c01b869d0d16 0x393c5a888dd1ae2 0x280246fc69d1af6))) (q (q (w 0x377601b8e45211a 0x86e1ec821b07a5 0x37747518ce91af9 0x35f68468b671af6) (w 0x233445383c51125 0x3aaa74fc91111b6 0x1bb46be886d1026 0x423471287491d3e)) (q (w 0xd2c70c821b16ce 0x1a2c6bd803711be 0x196479090a70d3a 0x32dc2b38aad0cf2) (w 0x30742f285e31612 0x196432b86790bce 0xdc5d28ef891bf 0x2d4446e8a551ae2)))) (q (q (q (w 0x159c16e86ab1c9e 0x32b40748e81050a 0x1a7485388df09da 0x307432b86590d16) (w 0x1aae2f18d7b0cf2 0x235c4648d271149 0x21c419187750c0a 0x23c2191c6ed1df2)) (q (w 0x3bc42b645dd8bba 0xc8c2ee84f11c82 0x2d4446e8e411ae2 0xac416e82cd1c9e) (w 0x3edc2b6c0371af6 0x23622eec6791f36 0x3a54466824b1eae 0x236c48488a71126))) (q (q (w 0x35f2464ce411222 0x21b440490a51c82 0x1846d188c90dda 0x3864142908d008e) (w 0x13343a485dd0696 0x3c0c35f8cb70d76 0x179429a8f9b0ada 0x35ec33c85e7183a)) (q (w 0x177601b86ab0bc6 0x1aec3a48d7d11fd 0x236616e8e410cf2 0x202447684d118bd) (w 0xdc84686ed10da 0x38484b87491af6 0x158c3528281008e 0x179c60e88d90b6a)))))))) (q (q (q (q (q (q (q (w 0x177412a86ab0bc6 0x23f42f2834b05ba 0x15b435d44d18bc6 0x15b633c875b218a) (w 0x23746b8908d0645 0x393c5a8856d0b6a 0x177412a8e4109a2 0x1aac2f18d7b006e)) (q (w 0x181442788d08647 0x3f0447c8e4510f6 0x35ec5a8875b218a 0x3eda268ce4f11fe) (w 0x134412a82cd1e06 0x134635586790bc6 0x3ab4683860514cd 0x26ac37686391efe))) (q (q (w 0x21e443b8813106e 0x1d245b388c91d46 0x29544d384ed099a 0x3f042b38563097e) (w 0x9541408e4120de 0xb741a582d90cca 0x1b447f84d120e2 0x30742f286ab0646)) (q (w 0xb662f18d7b0cf2 0x21b443c86ed1b71 0x1d248468b67095a 0xdc7908e410436) (w 0x41c416e880d1c5e 0x178c6bd8679183a 0x95c7cd85e51976 0x2a52191c53505b2)))) (q (q (q (w 0x7840b18aff03b6 0x76e12b86e50a6a 0x3294268cddd1151 0x35ec60e831501be) (w 0x23f472782571f36 0x178c29a86e51976 0xd942f282d91f3a 0x10a41fa456d8646)) (q (w 0x13422eec5350ace 0x2c2ee8e7100da 0x173c1d481090176 0xd940f9856d03be) (w 0x3e6c6bd8679183a 0x32ec0ed88fd1c9e 0x17947ce85e30a6a 0xb6412b8f190646))) (q (q (w 0x37c65281468177 0x307478c80bb14f6 0x32ec5b38e4f04ae 0xb647ce85e30dca) (w 0x51a05dc3230bca 0x29ec05f800b168a 0x2d9c72782570dca 0x377447f41478cae)) (q (w 0xea647e8e4f1af6 0xd941d48a5315c9 0x178c05d8657028e 0x76c7ce8679183a) (w 0x1b942f28cbb0646 0x368a05dc53505b2 0x2fd4781828500c2 0x32ec7ce80bb059a))))) (q (q (q (q (w 0x30742f282d904ae 0x1782030c2690cf2 0x1b840f1802b0c32 0xe847e4891e8177) (w 0x2c7ce83f10176 0x337c63780411b46 0xb347818cb71972 0x199c7cd85e70bca)) (q (w 0x18437086790d32 0x261c43640bb8a6a 0x23f436586ed028f 0x78e01b908d03b7) (w 0x3e7470c8ec520de 0x179c60e85e50bc6 0x18433c86991f36 0x2a16cc0bb0a6a))) (q (q (w 0x1364191ca53168a 0x19e434c86bf1972 0x14d416c80610dc2 0x22747ec88c08753) (w 0x522268c8e51112 0x234450c456d82c6 0x21b443787d1109e 0x3f0447e86cb0dda)) (q (w 0xc8c01b908d1d8a 0x186c2e581a10ada 0x14d437085e30bf6 0x78e19181e28adb) (w 0x23e420e8e6120c9 0x23f44c3886d187a 0x58c0518db70632 0xea416e8ec503c6)))) (q (q (q (w 0x199c7cd8c1d0bc6 0x18437086790d32 0x28e16c80bb0a6a 0x1cf42f0810d1b81) (w 0x3b142b681e30e7e 0x199c1a28d330bc6 0xb742f285350dc2 0x19e40518f030d66)) (q (w 0x14d47cd80610d32 0xc3a051c2d90176 0x18642e5802b073e 0x2a1a0f1c6e10c36) (w 0x3f4c25683a990da 0xc8c2688037211a 0xd9477a850b1f3e 0x1a647cd8b310e7a))) (q (q (w 0x2ec29a86e10cf2 0x78c6188ec505b2 0x28c2f185e51976 0xfc424444d180c2) (w 0x14047b6800b07da 0x1cd47cf802b0646 0x178c77a839f073a 0x1a643338f9b183a)) (q (w 0x2ec29a86e10cf2 0x28c2498cbb03c6 0x2ee26885e500c2 0x20444d584dd0dd9) (w 0x389476280371442 0x142c84688fd11f2 0x2ec57f87470646 0x1b8433c86990bc6)))))) (q (q (q (q (q (w 0x78c61882d90a6a 0x28c03085e51976 0xdc26e8c048147 0x238460488a08177) (w 0x231446a88fd11f2 0x2384542888a83c7 0x78a16cc8d5118a 0x13642ac41e39d8a)) (q (w 0x23020f1c1e3073b 0x2b8c444889d057a 0x9540f1806089a3 0x78e2f180a304ae) (w 0x387405386b11681 0x1b8434c86a501c6 0x19e1718c1d00ce 0x76a053c1471879))) (q (q (w 0x95c8468ec5006e 0x440338f7904aa 0x19e42f181e305c6 0x28c12d825500c2) (w 0xb743ab909680cf 0x36f473288d483b7 0x261c4368a870c72 0x76c76288fd0d96)) (q (w 0x135c2768cad01ca 0x1b420584bd097e 0x179c60e85e300ce 0x90c33280610cf2) (w 0x96c005825704aa 0xaa033c0a304b2 0x51430d86191b7e 0x408c2b780dd1cda)))) (q (q (q (w 0x29404e80a10502 0x3e2c57e90c50b6a 0x19c1708fc502d2 0x19e42f38c1d0a6a) (w 0x95c12a80610d32 0x7746ae40618146 0x3940a48d110152 0x12540058cad01be)) (q (w 0x295480e84c10cca 0x135c35c85630ac2 0x307429a80691a32 0x271a033c6990cf2) (w 0x17845bb800b060a 0x1cf423f848312de 0x19e429a8e490c32 0x29a051c6e10d32))) (q (q (w 0x22cc052c8ad0cde 0x178c76288fd0146 0x28847bf40a380c2 0x226c62688be814f) (w 0x22cc3bd88d7110e 0x77605388110fb6 0x1bd402384ed0981 0x1f7c3e3887104de)) (q (w 0x19bc3bd83270fba 0xac42b088b303c7 0x133446a8abd0d72 0x1a6433c86cb03ba) (w 0x28f444941dd95a2 0x22ec48488cd114e 0x11fc2f081c703ba 0xac30c873d0a16))))) (q (q (q (q (w 0x28c1c58d4b072a 0x14d41b28ef500ce 0x4437080610bc6 0x2a2033ce230d32) (w 0x1334269888b00d2 0x1a426b80a88147 0x107471c8ace83bb 0x40400880a311f2)) (q (w 0x17ec30c8c2120fa 0x19c76d873f0a16 0x1b8434c8c1d1f82 0x28e60b88b280cf) (w 0x222a12dcfd311d1 0x22cc47c88a1147a 0x22a260c8c51c46 0x29447e456d9992))) (q (q (w 0x125c0058d111166 0x36460384bb0816 0x135c03480e501c6 0x19c3a487570982) (w 0x178c60e867900c2 0x23c0848ed2814b 0x99424b84950016 0x22b437940e39c3e)) (q (w 0x13b447e82658d96 0xd6c4c380ed10da 0x2bc70f86b301c6 0x1a400880a503ba) (w 0x1d243ab84c109ae 0x19e4030869900ce 0x2352033c5e3183a 0x3b1447e88b31506)))) (q (q (q (w 0x22cc69488d4814b 0x29427680ed008e 0x48c106835b018e 0x1784224802708fe) (w 0x2382052cec50dc2 0x31e45988a118da 0x294071c5fb0d96 0x2b640a5813911fa)) (q (w 0x178c29a890f0ade 0x18433c8c1d0bca 0x3b4a0eec00b1f82 0x3f0407144c1817a) (w 0x1d1c3598b4281c7 0x1a6401283a30e7e 0x1cfc3598b788bbb 0x1ed452746a58d32))) (q (q (w 0x238474e800d10da 0x326c0bb88a11116 0xe6c56c8fc10d66 0x235478b81e28d57) (w 0xa7c0a481c71166 0xe6c36586ab0d7a 0x22482186a506ca 0x2b6447e80e30bba)) (q (w 0x199437086991d8a 0x78e24a84970016 0x78a352c7570fed 0x178c29a81dd0ac6) (w 0x19e403386a500c2 0x30920eec495092e 0x30740ee806905ae 0x19e403386a50022))))))) (q (q (q (q (q (q (w 0x375423f8c9083bb 0x19943708747055e 0x78c1d181d483c7 0x2d8a0f1c35b19c6) (w 0x23f407181e30736 0x12ac25786bf05ae 0x125400581dd0ac2 0x307429a8665092e)) (q (w 0x19c352869900c2 0x3e9a0eec5e30cf2 0x199c5f08a5504c2 0x19e460e853503ba) (w 0x77603386e10d32 0x51439f84471bf5 0x10a45bb41e38dc2 0x1ac40f186190b92))) (q (q (w 0x984005840b200a 0x14d47ee866717c2 0x1a6403086790bce 0x78e0ee80670dc2) (w 0x1ac435b8b431db5 0x38c47e45618d32 0x18646fd8561121e 0x23f2071c6e10c36)) (q (w 0x2b640a58139014a 0x178c29a890f0ade 0x18433c8c1d0bca 0xe6c6ea40a58016) (w 0x326c044847508fe 0x1adc2ee873d0e7e 0x2c07180a50d62 0x199424b8495094e)))) (q (q (q (w 0x14d40ee84d703c6 0x1a6403086790bc6 0x222a033c0670dc2 0x21b440488ed10fa) (w 0x29647088b30dee 0x3b14846806111fa 0x19c2f186790d4a 0x387408883ba81c7)) (q (w 0xafc43880470eea 0x1bb419889d9046e 0x1ea445988a111da 0x3b1484688e1006e) (w 0x38c16b811191fa 0x18433c86a516da 0x38e2f180670d32 0x204c1b28c3f2099))) (q (q (w 0xafc2fd886d0ea2 0x23f445080c70dda 0x1a6447087a91166 0x3b147e0908d006e) (w 0xe4411e836083bb 0xb5c0ee87571a96 0x179c2f285e309b2 0x19c370869900c2)) (q (w 0x2ec461040e381c6 0x1a6460f8c311b6a 0x51433341e38eae 0x30845ad847f0932) (w 0x1b846a58bb10056 0x1d0430c8ad6828b 0x1d5c34c8d4b0e7a 0x145ad43618dc2))))) (q (q (q (q (w 0xe5464e802b011e 0x8f484b83d701ce 0x352c08e82e706c2 0x136437086990eae) (w 0x23f40a38264811f 0x423404781479d8a 0x352c11e81e2811f 0x23c0ee81e38eae)) (q (w 0x30742f285e30a6a 0x1b8434c80610bce 0xea2047c0e300ce 0x23b447e849f1012) (w 0x98c80283f716da 0x19c84680370a6a 0x23c35c87490bc6 0x77603086990cf2))) (q (q (w 0x34e40b683e72009 0x199c030806702db 0x1b8433c869903ba 0x392426041dd8a6a) (w 0x140048e770056 0x181c3e890ba84cb 0x21b46af837106de 0x9142d1875118da)) (q (w 0x23e446288a11536 0xea671187a91166 0x78e370869903c5 0x1af415883a911f9) (w 0x423447080370cf2 0x4465b681108753 0x1acc08880a504b5 0x78c762908d0752)))) (q (q (q (w 0x1842f385e50bc6 0x23c07180670d32 0x42340a340a583ba 0x29c58c86f48223) (w 0x2db418c88fd0d96 0x8f4173850b028a 0x1d5c6a58abd06c2 0x19e42f385350222)) (q (w 0xdc370869900c2 0x38c2f18067211a 0x22aa033c0a5011e 0x2f8c3b1408f917a) (w 0x21bc2478c01109e 0xdfc3768d0f14ea 0x8cc19b8c2c814b 0x297c20d40e38cde))) (q (q (w 0x38c3b1891d0a26 0xdfc1c080a509ea 0x19bc47c88c50c0a 0x22cc4508fc11c82) (w 0x23f47298d7b11fe 0x19c03080c90bc6 0x9145c640a5983a 0x22cc47c88c51142)) (q (w 0x2d9c39088790fa2 0x39046bd806111fe 0x19c2f18e53014a 0x32603388fe814b) (w 0x423437690d710d9 0x178c03380371af6 0x36410b83ce81c7 0xb441c28eff1b6a)))))) (q (q (q (q (q (w 0x21244ca8c9481b3 0x168c37280d9206a 0x24244538f5701e6 0x30742f280e31cbe) (w 0x178c03380610bce 0x394c01b80c9014a 0x2352071c0670bc6 0x362088ce290e36)) (q (w 0x3b2408840d98dca 0x3ca0a2c8fd0223 0x4444848f571fc2 0x1842f38fc101b2) (w 0x19c0528e530192 0x3662f185e5183a 0x21dc4d580a311c1 0x2d1424b800b1f22))) (q (q (w 0x2d9c372825d1d22 0x14d40a288fd1c52 0x3246bd80610cf2 0x29434e80e31ca6) (w 0x19e06c85e300ce 0x29638e8eb91cd5 0x224c064c4d32169 0x222206cc9111212)) (q (w 0x29c2698883182e 0x21e443b88131356 0x23fc2878e231dfa 0x1842f18d7b01b2) (w 0x2bf41728bd32046 0x15bc25386b90e92 0x125c24a800b02be 0x16d433c86570a6a)))) (q (q (q (w 0x1f4480140e380ce 0x5dc4708c1710da 0x1864579814906ca 0x4142079c26503c2) (w 0x8fc3e881bf02ee 0x75461e802510da 0x19bc079835b115a 0x1b2c711800f0cca)) (q (w 0x1d2407188fd1166 0x2bf435c82b105ca 0x129c25784ab17a6 0x408c005815f0ade) (w 0x14d432b8497092a 0x19e42f38c1d0bc6 0x38e03385b500c2 0x222c60b87c910d9))) (q (q (w 0x23f447c88c511c2 0x3ce76287a91166 0x3a8a088c0610bc6 0x2bfc33788ff07fa) (w 0x2d9c1e583c301b2 0x68c0e28d7b1ca6 0xb9445986a90c22 0x178c52a85670222)) (q (w 0x16d40308679183a 0x388c033800f01c6 0x1aa47298b8081b3 0x133403385e305ca) (w 0x1842f180f301b2 0xb044ed898281b3 0x238444588d51d3a 0x15bc0a588b311fa))))) (q (q (q (q (w 0x199c130800b0816 0x178c3ad86e12072 0x3f7434e85b500c2 0x1d2407186790a6a) (w 0x3ce03380d915f2 0x243c6bd8b6712f9 0x2f4c3a484cd01e6 0x19e42f180d915f2)) (q (w 0xcea06cc0670b6a 0x26547518e4506ca 0x23fc3378ac910ce 0x1d6c45988fd09da) (w 0x18446bd8e5316ce 0x1a2c34c869d0976 0x1a417486590ca6 0x178c06c902309ae))) (q (q (w 0x16d40308679183a 0x2a8206cc0e300ce 0x214476240e39282 0x265454040f38e92) (w 0x1bb47148b6710ce 0xb943548d7b11fa 0x21b2088d08d006e 0x1bb447e4145895a)) (q (w 0x389449c84a0828f 0x168401a41bf806e 0x23e469d83310102 0xfdc2b7814b1166) (w 0x2444708b6d093e 0x26ac40487c7037e 0x19e447e86ed10da 0x44484680370b6a)))) (q (q (q (w 0x3ca01ac95711da 0x36401a8e530d32 0x14d42f1806100ce 0x9428c9026806b) (w 0x3c92040c6e10052 0x307479240f3806a 0x22600280888223 0x22a002c0050185)) (q (w 0x1c061408b800e 0xb6016800a800f 0x2a020c0410015 0xec00540398072) (w 0xfe01f800a8077 0x2a021c0430015 0x304005405f80be 0x2fe05f800a8183))) (q (q (w 0xd32005c0650015 0x184c52c4065892a 0x6fe1348bf48187 0x24920eac25d18b9) (w 0x166c11d41dd8cde 0x85e3478c9483c7 0x402a11dc2591225 0x1a5451e423d8182)) (q (w 0x9863668e6484b7 0x1f32132c6951241 0x92c61443378d2a 0xea60048e0a869b) (w 0x1f0a1ddc6130f11 0x1d3c67b43cb8d1a 0x106e6f08f4e87fb 0x3a1223ac69116e9))))))))) (q (q (q (q (q (q (q (q (w 0x19bc7ea44978b46 0x11a63498468895b 0x2592260c0372095 0xafc3a84513820e) (w 0x158e3488a628ac3 0xeba2aec5270ab9 0xacc76043af8d26 0x181e3228c1a8bbb)) (q (w 0x3e22308c7191f45 0x1b5c7a346ab8d2e 0x1bde3398bb88daf 0x30d23a8c6731ef9) (w 0xb1408a477b8d2a 0x1e2634a8f94822b 0x23e23e1c69720b5 0x41cc33347cd8b5e))) (q (q (w 0x16162c281991093 0x21f63a986db1889 0x68677a8f870341 0xc7a443c16100bd) (w 0x1d943b0874506ee 0x18041be431f8496 0xdde2e185c70c06 0x1b425d84ff0dcd)) (q (w 0x1974325865b1376 0x102c443801e86fb 0x1a44d98569081a 0x26ea2e3c64b0cb6) (w 0x1ebc0c44761983a 0xe946138ac08313 0x1ebe63f869f0dc2 0x221e5ae816320e5)))) (q (q (q (w 0x405c80210881 0x8636584e509c6 0x11062d3815516dd 0x236a444cde10511) (w 0x190482f489b8d96 0x60413285630fa6 0x190615f824506e6 0x1afa454c5b50ad5)) (q (w 0x3722456c67b09ae 0xb5418948bb85ba 0x2714843846e8627 0x22fe29b800a917b) (w 0x23266c88f411972 0x18142d1874f0c81 0x9943228a668c83 0x2e844f942658b46))) (q (q (w 0x342998771086a 0x16bc5ce4435858a 0x135c68048cd8cee 0x235e5a4800a91a3) (w 0x261446cc1090111 0x14f400548db854e 0x19ec34d902d0cce 0x4246b748dd84aa)) (q (w 0x236a46fc2a7130a 0xb3412a869b0332 0xb3412a88de91b7 0x2141e6812091bf) (w 0x440558d9f14f2 0x135c59b806b1832 0x2ae16682551ece 0x23a61b881130771))))) (q (q (q (q (w 0x31fa488cf67140d 0xe4474c49138722 0x14c4ec491f98fe 0x24961988c609243) (w 0x1a095c12b02b1 0x120accebb0206 0x27aa081c1590206 0x192c10f813f207e)) (q (w 0xa9c081892b061a 0x6cc1638385137a 0x3c220acc33904ae 0x934845492b84aa) (w 0x1a8c33182a092cb 0x25f63478b1e8543 0x261e28880790989 0x21ce5238873042d))) (q (q (w 0x3bec0158e211035 0x41cc65f81e11fee 0x9747ee86e51876 0x275a4e3c53b0cf6) (w 0x6045a649d78b66 0x276e2c482a693b3 0x2e524f5cb9b1ebd 0xaf44554a1987c6)) (q (w 0x142251ecf591106 0x248c481450992fe 0x294e34b8cd092ff 0x296633e82591db9) (w 0x294a531c66b1b01 0x3a1a53cc8bd006e 0x18247c04a7b8452 0x2a0e27a8bd49503)))) (q (q (q (w 0x106421e850d08ed 0xdaa20cc48d0c02 0x22bc45b88ab1f4a 0x11de073830c86d7) (w 0xdaa246c0db0205 0x225c38c874f0b46 0xdae36888b7115e 0x22fa3a7c6e3062d)) (q (w 0x1a2425b85711e86 0xf240b584ff1366 0x37842058570896f 0x5ac25b82890cc6) (w 0x1a2427f83c91366 0x323435a8712896f 0x12fc2068f111822 0x22ae44386890976))) (q (q (w 0x5ac83686b30505 0x7c6f0865b0e26 0x10342058f111822 0x2ab6455806d0d12) (w 0x423a45fc539117d 0x12e445f857104fe 0x221c34488ab155a 0x159c20588889157)) (q (w 0x26cc0368357097e 0x22ae44386891156 0x12de1e48355096d 0x11b46f048ab9156) (w 0x9540e1446d8cc6 0x107426984c88387 0xf2c52f8aee8993 0x1434288874494bf)))))) (q (q (q (q (q (w 0xa1c2368280955b 0x102c6f0446d8d0a 0x1a145ac84bd050a 0x29ca567c46d02d6) (w 0x29ce2d08a8d14fe 0x354a53fc6e31e01 0x86c1414ad796d6 0x154256cc683069e)) (q (w 0x3fe449345518b5e 0x39ca493c8c511fe 0x11fc2f04ae58cee 0x2bce7ab890895df) (w 0x12f246ec8dd1b4d 0x2c2645f85578aae 0x246a58fc6e31dc1 0x246e17184d71b3e))) (q (q (w 0x1e4448e81130131 0x554216876b0ec6 0x1e1c3198bf902ab 0x20b43cb884f0eea) (w 0x100c436886f10e2 0x148466b8d430802 0x100600682c5046e 0x1e1c2a481550c65)) (q (w 0x21bc4168797109e 0xb14290866b10da 0x10b404c4155801a 0x26641687970a92) (w 0x23141b285850471 0x19f434d88e90772 0x44c2d988a1058a 0x1fac04c8d168773)))) (q (q (q (w 0x247408983b90fd2 0x95c3b587630f22 0x207446a83330dc6 0x13dc27a815514c6) (w 0x342008d5b09e2 0x19ac1348599058a 0x8dc2d788f70a42 0x335a04cc5b31142)) (q (w 0x222c48d908d20b2 0x23dc47085210132 0x180c47e88ff1142 0x444af86010bfe) (w 0x3b144ae85af0b66 0x238442388b28133 0x26447e88a111ee 0x25742d785b312be))) (q (q (w 0x17fc47f409991f6 0x42c6b7841a8773 0xaf41258a528807 0x1d0c1b28391118a) (w 0x10b661888d50eae 0x100a2a4c2c31b95 0x1aac46289dd11b6 0x22cc16e850b0122)) (q (w 0x23dc21685491ac6 0x30c446a85af0b66 0x23dc2a488b28807 0x23da216c4cd0ab2) (w 0x10b420185498cd6 0x17ec2d78c3111aa 0xc9c6b18abc8807 0x21bc24f86f5099a))))) (q (q (q (q (w 0x3f0c41889470ee6 0xb9c84688ed20b2 0x23dc445866b1a32 0x25742d7895f0806) (w 0x2641dc8c3111aa 0x148447b40998bf6 0x22844ae85af0132 0x26647e895d0b66)) (q (w 0x23ea1dcc4d30fc9 0xe3c6cc40998132 0xe3e12a89c115b2 0x19dc26c89cf06b1) (w 0x22ca1acc7530db6 0x23ec45088e1132e 0x1fb41ac907311ba 0xe6c46a83910b6e))) (q (q (w 0x3cc4015848310fa 0x1a643a986db1532 0x2642fd8547159a 0x25742d788f686b3) (w 0x16cc4ae435986b2 0x420c459435986b2 0x41642908997126a 0x23ec47b88e111da)) (q (w 0x16bc3f682a11142 0x2cdc5b6895d0b66 0x2354241835905ae 0x3cc41c8839b0056) (w 0x21f456686770b32 0x2643a986db1532 0xa862fd8ff90d32 0xb741acc1fd1915)))) (q (q (q (w 0x2d7c388870f03b6 0x1c43388aa9068a 0x1a643a986db0cee 0x32b41ac41db8052) (w 0x91452943598792 0x10b63398403856e 0x231441484d30eed 0x14640ed904f1116)) (q (w 0x142c15085b30b5e 0x1d4c36d8a99159a 0x3fe42fd887d0d32 0x1a5c37b41db8132) (w 0x23dc46288b30a42 0x2a22c2c8a111f6 0x2a626b902100be 0xa842d985af0b09))) (q (q (w 0xd122ffc95f0b32 0x17fc0388a072156 0x16bc2d982a103b6 0x1b6c54c8acd0a32) (w 0x17ec34c80990ea6 0xd6204cc95d1ff2 0x42ac6828cbd185e 0x1b6c85e82e1218a)) (q (w 0x1a9a0edc6990ea6 0xd3c0df45ff951e 0xf1626983c48ce3 0x35aa37bc9c9149d) (w 0x27d463c476b9632 0xb747bc4777900a 0x192c39f47918cfa 0x1d5c34c8391121e))))))) (q (q (q (q (q (q (w 0x1fb60ee88fa8fd7 0x23a633b87530d71 0x10de21b87b9149d 0xdc4a3886f028d) (w 0x16120a3cfc3211a 0x9a43dcca1712be 0x24d43f58ff8926b 0x22ca3f5c0990bf6)) (q (w 0x2c82e49358f22 0x2706331853f0a7a 0x2643f589351ff1 0x24d617388ac8fd7) (w 0x26433d8f791ff1 0x2aa62418acc9393 0x2c662b781372009 0x231444587bb1141))) (q (q (w 0x395c241874306ca 0xb747fc87571632 0x10540bb89c905a2 0x1fac2998b830b1e) (w 0x1a6c49a867b0bf6 0x300a3f5c09912ba 0xa2c47f49c98a66 0x25745e0867b0fd6)) (q (w 0x1cfc0e8873c8fd7 0x3ec47bc41d18c96 0x3fe434d875703a2 0x257404c85fb0fd6) (w 0xa9c0fc8c708fd7 0x64c16a8a1d0cc6 0x7e634d8bfb13ae 0x10da50ec2d71159)))) (q (q (q (w 0x10de2c7841502ee 0x16b434d85331706 0x16b421b858c9683 0xa7c2418590886f) (w 0xe8408686bb0056 0x1a6c566887d0ea6 0x20b446e904e8743 0x10dc426865b0cc2)) (q (w 0xb1400689731682 0x1a6c50e888b1142 0x9546c789c0886f 0x5dc459858f059a) (w 0x27cc52781dd0296 0x213442587b51356 0xb1400685ad0cf6 0x1a6c50e888b1142))) (q (q (w 0x298c69088d49683 0x236c0aa89c120e6 0x22cc27b82cd04aa 0x126c47b88470802) (w 0x22842d6888b0cf6 0x1d431a84c682ab 0x1cac46a82a919ce 0x3da412a8ab1163e)) (q (w 0x77483988b3059a 0x105440a886f0332 0x14cc5c184350b1e 0x134c21b848f02aa) (w 0x222c45086030c02 0x257c47e88fb11c2 0x1a6c50e800f03f2 0x3fe433d83a11d8a))))) (q (q (q (q (w 0x1fac2fd809912ba 0x198c04e8a3e82ab 0x275c0c981f909b2 0x6b20eec69b0372) (w 0x15bc2c7842f0296 0x213c33c853312e6 0x21bc1fb90590f6a 0x2b0c11b85ad10da)) (q (w 0x238447688a1151a 0x3b1484688fd11f6 0x7745b680370d36 0x2644ae87eb02aa) (w 0x19dc1d041558bf6 0x257404c85fb02aa 0x10b444541559ff2 0x6b646288f71166))) (q (q (w 0x14fc038819d0d8a 0xd142c88b830a3a 0x146401484832012 0x21f43a98365021a) (w 0x257c33b8acd0db6 0x3104516410d8d36 0xaec03d84d3098a 0x427c44586970dc6)) (q (w 0x21b43e88813118a 0x100627a87788743 0x20746a183350666 0x10543c18b8311ee) (w 0x134c34b8ae1130e 0xcd46408214885b 0x11441b883ad1456 0x169c40e8d430f0e)))) (q (q (q (w 0x147401682990cd6 0x41140bb814311ee 0x105c2c88b830b1a 0xb634b869b082a) (w 0x44c127805b0125 0x1de43c7878313e2 0x1ec15d8697002e 0x23dc10388a080b7)) (q (w 0x114c219897307ee 0x24e21d848f09ea 0x1a6c16d84351141 0xcd4199805a8227) (w 0x24c08988f7103a 0x1e6c3eb8775005a 0x2064415884f0fea 0x134c2168811102a))) (q (q (w 0x180c30082bb00f6 0x3c47d88c51116 0x1a6c1d087ed1166 0x2644ae810d1d8a) (w 0x5547fc87eb0bf6 0x2a3447d402d8936 0xb41d08037211a 0x43476288fd0d36)) (q (w 0x5542fd809912ba 0x1fac47087eb1ff2 0x293c2188972805b 0x3d7c3da884f02ee) (w 0x1614436886f0a66 0x228445985ad0fda 0x1afc7b38a070562 0x1a6c4af84cd16da)))))) (q (q (q (q (q (w 0x43476288e1005a 0x1fac7fc81550132 0x3e5a02dc5fb12ba 0xa542c68377082a) (w 0x147429785bb0b7a 0x1dfc3e88813108a 0x19bc122886d10de 0x24e34b85fb0fda)) (q (w 0x8dc2d682b90355 0x52c2c788a102ee 0x1ed450a8533040e 0x2b0c43683f720b2) (w 0xdc84688ed0dda 0x24c45982e3115a 0x257c47d88c500b6 0x3b14470802d0d36))) (q (q (w 0x3fe40aa8099021a 0x23f42fd895d0fd6 0x25747fc8155021a 0xb63f585fb0132) (w 0x51a02dc82d1f85 0x3b14016867b0cf2 0x1fac7fc8155021a 0x257404c85fb12be)) (q (w 0x2b34613887c805b 0x14646b640938d36 0x2663718029004a 0x1a6c3ab81d10515) (w 0x41cc0cc8b86821b 0x47a089c661092a 0xf441ec80ff077e 0x47e3ac82dd069e)))) (q (q (q (w 0x51e03c80770e01 0x23e20aac2e115f9 0x3bec18741d18eda 0x2a54112858e842b) (w 0x1122112c30f1d36 0x93e2ec85df0902 0x34421b8c7490e35 0x95c19181e11276)) (q (w 0xe86082800486ef 0x2b3a1d6c05f0975 0x2c647af43bf80d6 0x2f9220bc3f707a3) (w 0x24bc4a6442d8b5e 0x125425d84b900d2 0x10c620580e2885f 0x10ce37289410ccd))) (q (q (w 0x3c942a180390979 0x2d1410a8a4b062a 0xf241a3825d03b2 0x399a21bc6dd09fe) (w 0x114638d87491ed6 0x177a229c73911d9 0x178c42c85691f5a 0x175a2c8c535177e)) (q (w 0x946f445bb9da2 0xd3c56c82831b32 0x18067018e8e8b7b 0x7fe0ff80e7003d) (w 0x180e459866f11f9 0x1c060048543049d 0x27ca3b6c05f0979 0xaa23c7d0d11296))))) (q (q (q (q (w 0x20763518ecf1d7e 0x1c4242cc67f1b61 0x252e372870d12aa 0x252c36f8dad1389) (w 0x1a0c36e88bc929b 0x9541638e328d07 0xa04343816e92bb 0x26ac5ec4973850a)) (q (w 0x1ba484686f4938b 0x26ac36683270cde 0x1ba47298bd89457 0x28fe38c8a2d9356) (w 0x28f444c82b71101 0x28fc6694a3d84d2 0x2b0e1728afc9497 0x22822abc6610aad))) (q (q (w 0x71c17b80311506 0x205c0d081490a52 0x388c32e866520e6 0x1bd427683250976) (w 0x1f6c4d586cd0aae 0x9bc02389830296 0x19bc1238abd0562 0x3e1447c87c5064e)) (q (w 0x23fc3ab898f0cf2 0x52651f8a4b1586 0x9bc0a4893911d9 0x23fc55e82b105ce) (w 0xc9c337824704d2 0x52633c8a3f0f8a 0x26ac0d0ce2717b1 0x2a8c17841498292)))) (q (q (q (w 0x68217bc1c7027e 0x19e451f88ff0d4a 0x205a0a4c1491356 0x186483e43258d26) (w 0x1b846a6873f107a 0x1a4c63288fb06c2 0x23e41c887570d3a 0xb443ab86a919d6)) (q (w 0x129c300483d8cde 0x68249cc6790816 0x23fc4d58247107a 0x19bc37a41a1947e) (w 0x20f64d586cd064e 0x261c5fe831f0a61 0x31f43ea87a108e2 0x28542058b8702ee))) (q (q (w 0x151c3ed85750b5e 0x1ec0a484cd0cf2 0x52c28e83270096 0x1f1415b8983025a) (w 0x1b341238697102e 0xd4454404b8cde 0x149c12d88fb1142 0x14740a5804b11f2)) (q (w 0x1a5c15b88171306 0x423426b88c51116 0x19bc3748247107a 0x1a640d086790f8a) (w 0x1b3451f814911fe 0x228451e88648097 0x1a64176828b123e 0x147c192412d8dc2)))))))) (q (q (q (q (q (q (w 0x91c47b812d11f2 0x12c3e286cd0cde 0x34644e287490cf6 0x12fa096ca2d1456) (w 0x4b4713414980c6 0xa2c47c412d938a 0x389c40b904f0d26 0x4b447d88f70a42)) (q (w 0x1b34337824704d2 0x28ac33d804b1056 0x1d02025c9c5145a 0x31ca096c6550cb6) (w 0xfdc60341a18c92 0x1a6c3ad9068864b 0x14c62da88c888e3 0x26b425e8e3d2145))) (q (q (w 0xba433d806b1942 0x219633284bc907b 0x1bbc0a583191b9d 0x22a641488670a96) (w 0x247e3288a191afd 0x109423e885b18cd 0x165a23ec66707da 0x245a4c1c53b1be6)) (q (w 0x15a45df86dd00e2 0x1a6c33f853b0bc6 0x245e33f86dd0b22 0x3b924c3cb330205) (w 0x279250cc67d069e 0x28ae34e82cd0136 0x246c5038759139d 0x3502516c01109ae)))) (q (q (q (w 0x36a251ec6a104aa 0x2c046924a3f84ba 0x288c19d870e9497 0xcfc32986590c92) (w 0x102c60888888677 0x222625b84bf081a 0x389a511c6612185 0x22ca541c7491f9e)) (q (w 0x41cc44590011636 0x25f2551c4cd1ece 0x2a8c476876b8ed6 0x16342c7841502ee) (w 0x3fe43728f910a76 0xa3438e8d030bf6 0x313c2668c7511fa 0x16cc7bc88ff0d22))) (q (q (w 0x1632551c69b05ca 0x133429d85b317de 0xdc84686ec959f 0x23f443b8b019356) (w 0x3d9c524888a9637 0x31d462784cd1636 0x21e440985b305ca 0x2d9c16788c51546)) (q (w 0x1aec3a482110e32 0x13345264aa38b66 0x399c34787e5144e 0x2f7447e4b1b8e32) (w 0x293462788b30cee 0x2cce7b388ed05d2 0x5dc801807108e1 0x13344be84150b26))))) (q (q (q (q (w 0x1a6c34787191666 0x2c6c75488e10b66 0x27ec43c87d11026 0x2384108828d06e6) (w 0x4202108c7191cce 0x143c108447184ba 0xb9455142118a76 0x846328869b0422)) (q (w 0x130c56784bd16d9 0x312c43680471026 0x384c3a4850b182e 0xe7c34b83311472) (w 0xacc20a83e311fa 0x23842c680930056 0x23fc14586132022 0x95c4a088b30422))) (q (q (w 0x16cc32886650486 0x14ec34d819109ba 0x212633d88488423 0x35cc2ec801d1779) (w 0x1abc33386c1160a 0x163c2c686e10f5e 0x1abe29d869b0c26 0x1a6c2c68aa90125)) (q (w 0x423437f88ec8127 0x358c459884905c2 0xa5c63e82110c8a 0x204440c87d7213e) (w 0x24c4ab86e1098e 0x1ec2c6841502ee 0x163c0c686971116 0x184c086853b13ae)))) (q (q (q (w 0x1f3a360c5b30d36 0x84463e88d5138a 0x2db452688491166 0x1ec34b86c1099a) (w 0x5dc0c686e10576 0x184c29d869b0b1e 0x434470888b0b66 0x275c46285b30c26)) (q (w 0x24c47e86130a76 0x1b062d9853b0c26 0x184c049810d1d89 0x23823d7c5b30a76) (w 0x20444d588ed124a 0x230c56288c692af 0x130a31ec63d0d2e 0x295c14d48c392ae))) (q (q (w 0x11c0228075098e 0x40442f083090176 0xd941cf802b1fea 0x142c4628e13048a) (w 0x1054370863d1186 0x184c2c781770b1a 0x23f45b6908d0a76 0x193c32886791ac6)) (q (w 0x4344eb858f031a 0x14ec049869b0322 0x1b042d986131ece 0x416452840bb8f5e) (w 0x24c4801429b806e 0x395482c849f100a 0x250421982fb0076 0xac7fa90110bc2)))))) (q (q (q (w 0x142c7098365073e 0x163420a86e10536 0x184c2c7818d02ee 0x2db431e80370a76) (w 0xa6e84688fd11da 0x25640a583ed12e9 0x231410888b31a7a 0x1bb443687c711c2)) (q (w 0x3e642c680370d96 0xba414d86e1165e 0x3d9c049908d0176 0x1a6c0c887af0d82) (w 0x14ec309810d13ae 0xf8c4ba40bb8b66 0x2ec47e42118ade 0x16cc309853b0126))) (q (w 0x11f433286ae8177 0x4343708191189e 0x163c0c6858d13ae 0x16cc29d869b0c26) (w 0x2ec3d786c105d2 0x537 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7018530801072249304745870564171795),(1,224854557343762),(2,89620802142363),(3,107212988186779),(5,959373385405841557),(11,217708402933788),(16,31608652914097814383393942521098142817010221023253),(17,38084041298201332085538846),(22,1917039),(26,130307900358885),(27,1736821),(28,106663500800149),(29,116011497177237),(30,5192928284428645743147011588710583),(31,106664641708183),(32,116011497177239),(33,116011497177243),(34,63475763668198435427893396),(37,229256563482677),(38,3434450887645073420954227084472931512695930908),(43,14314907603774008893458),(45,231462902989012),(46,50779607254203794756952119),(47,959373384130699413),(48,1067482319739986101),(49,959373384130732181),(50,1031445275444158659),(51,1067482319739986088),(55,4949442797771027277516340513136789),(56,16980074677),(57,954879131560116373),(63,121510263480489),(64,140203504623791),(65,579425458704573303732327858280),(67,873798943896756375),(68,89620802109591),(69,107214598766743),(71,9371810780640545595444),(73,9408979019155050914018),(76,140203236221103),(77,40878710352802851337680586245223547044),(81,14020336214329319702593),(82,7748449979048311483702503407534174),(83,12618608874397387964504),(84,40545774544678968415756835391469174920),(85,1040448624193347737),(86,959367338091946137),(90,292766414929125401),(93,1148547113099419817),(95,873801142919995547),(96,873801142920011931),(97,1148547663124029642),(98,76473782381494341534449819),(99,58035080926042200887640168),(100,70377267847193),(104,96718788228421268019740701),(108,1067482319739986133),(113,74357940975879485113516219),(121,8671005668466027520170),(122,864791196094103609),(124,9445881518900173955294),(129,10470252695),(134,9408911461862038053033),(136,8671001154970526761116),(137,9076843046386538274999),(138,435582698888949927505219864538331786493977),(143,1139516820744962200),(147,3763586174641670250533),(149,10773132754267501035557),(150,1153061707574919358),(151,1751932143837470759),(152,8458651206667466351385155134341155),(154,10994736877532027912235),(158,1139545960152047797),(162,209472401866846),(163,2877989338365145849879),(164,604181237950603217842558222493),(169,93091568020694714965925929),(170,1108011416911519913),(172,9076852032693327028405),(176,9003074085041038794915),(182,340323245631291266315044455527523338846376),(185,69823878622300145592844424),(189,1139539913710731452),(196,14905428604010761609250),(199,1107988324952694953),(200,1108014716452987049),(208,1153061708782878910),(209,574473698252265855907775398024),(214,68915487143608197233524798),(215,463906499438387225),(216,1391648021737144345),(217,869297544702107805),(220,127008090022057),(222,8560118005452542083121),(223,103366375415972),(225,1098981675453816980),(232,70730646769477212460449845),(233,75564874335441879278411949),(234,1058448729051619482),(237,77078356106904328266588341),(238,71939646596768712168497321),(241,1612345298225913903),(244,1342104578082299938),(246,53175367130502270934825016333873594413),(247,8486529178192841777176),(248,12886352043),(249,1144028117692047542),(252,71939646596757716448125064),(253,105565801291950),(255,112162870960277),(256,1135037413527748773),(259,1040457421158785193),(260,15680308988283521376303),(261,14020102025499227103277),(262,1148548761762881719),(264,73753035317191154599518372),(266,75565464631252238319632554),(267,210015311880302),(269,77378373745326615359168672),(270,9076843046387410411695),(274,2832534963458777038849319417614613948122153130),(278,14020102025497817915451),(282,13577380159482652794925),(284,104465887043750),(285,1098977826223448212),(286,75566497675943613354492063),(295,75566571647587285265301674),(301,463901001746030617),(304,14020102025497213935675),(306,886458763938100011655152197673),(307,878304194133917875),(309,3434659167872364314121262274754806061839327252),(310,6247546713595395000950996790067250),(313,1657395037992509488),(314,1153055660596273335),(320,846777897163456660),(325,1148552060901793961),(328,68312168067070583887151299),(329,16979017780),(330,1396151622304178207),(333,1148552061170540713),(336,128658498314351),(338,855785096552431766),(342,4316853399310570020889),(357,76473634987717077463875762),(359,1040437629345521833),(361,9408879935012157595801),(364,7084387493900918177880),(365,70126220964840425878003848),(379,427435530345985603202884599666332249055282),(390,855787295844155546),(393,628949711360505982621081591977),(398,1769956439361036347),(399,427414925750045396263407443350053695242258),(401,5071211541165391997219712259211426),(402,990910679572709445),(404,114852675801898520173568045),(411,3800484176835083935785),(413,9445872512247654760635),(418,633902378359595169533687972022),(421,112163139592373),(422,11437553315291949621273),(424,139101912703165),(425,1139541013222138045),(428,633901773416957429610569990296),(429,1135012671898730676),(430,3187019),(432,140203504943297),(437,69520318997319581516685364),(440,77682855666969668750311483),(443,340323245631306123408904614003170975383706),(445,316951037805757169383502110761),(446,42208080335360024797439923760531980469),(449,7464243684878872441868266439622702),(454,113262651236535),(455,42540427923887282730214647614357700760),(462,1148534466165514392),(464,105014300475547),(466,932350688801276086),(468,1099004217388245155),(470,604181238061297200780279038105),(471,3837386691975584612390),(474,332146830705148424105986920262608525918293),(476,576530575452741654),(477,77078245430942384246014138),(478,77682560577622833787977894),(479,69218973125759544478572697),(482,4685896365526483279897),(484,139103053717676),(485,210015311880295),(488,4990076947363703154724293171380392),(494,57491585504429792490599876843513487378),(495,1540295951196553295),(510,38387748686306561579532329),(512,1747465381137973276),(513,36876517584258142478704665),(519,1153056760107802793),(521,130307430449349),(523,4990076947363703154724292097540165),(524,28991905871),(525,604183655101149070461551001751),(527,1612349146718330947),(534,9335110974218427859112),(535,5132053815495553325479332152828057),(536,609140252474404743700266131643),(537,74357940975877835846074555),(538,70620227353021019451169398495469969433),(539,344406634034352433210123513855609042067639),(544,1603336998385721385),(552,5152306508794388547875523850567739),(553,7822230218754969272375),(564,36876517606793735016308786),(565,1024123),(566,8449568153646822359188),(567,1153060608600146101),(568,1058472918575931561),(569,36876517638324430972928050),(570,38690312223134294970163255),(571,7010605014608973611157),(573,1827025),(582,10403111061),(587,4612167960216727887913),(588,14228807843),(590,9445877019147158691946),(598,316950433490340228424553373716),(603,1139536614638919861),(608,1531340427713249300),(612,1540287703718223897),(616,864791195288797241),(622,1532027),(636,1531292598688981069),(637,316951038064047621811873497148),(640,16913244372),(641,9445881518900173955262),(642,139654017663206),(644,77380587606845081278644392),(649,77078245480483631293259931),(650,576530579479789647),(651,2080991),(653,9224480048271284674723),(664,8449568153646956716201),(676,15301845109),(678,316950433490394291412163592228),(679,31435797993686594795249700),(680,1099008066954502340),(681,1612358492500041798),(682,70428378623756191166537896),(683,73753072210679852042985620),(684,140202229637301),(685,15906660549),(686,4685954937063872331846),(688,37783433282878050847334441),(689,2596462902913688362051445386002470),(690,75566940573463209871712434),(694,75566940623001154625929367),(697,13208364209916567019555),(700,6287839162114781811361481927049238),(701,855786745887121574),(702,108203214782563847118823462),(705,13208440772759499882534),(706,70730572982507517779066984),(712,626473226745197914863787475112),(714,604186376143618027993171329179),(718,196819964190821),(725,454910295165706265),(728,9224471042171675664547),(733,628949106528620769134520156362),(734,42540427918920108436818133118082154648),(737,1630363545428901930),(738,316950433269060387425961459772),(739,76473819401111319421853845),(749,1071986469458493610),(750,314471831225602389870454898724),(760,138554371817700),(761,9335124487216333217962),(762,210571913494622),(767,5192923331761572835453658816217276),(768,9224471039422762598583),(769,16912908405),(771,119997325042002836714872873),(776,115461713796971191161700446),(779,3800470662187575484441),(783,9445881521098727342267),(784,38690312182605197462782014),(785,1603340297994412073),(787,628947897529000667961380946118),(792,1153056759906377881),(793,13577380156182507298857),(798,564564737697764353010303729752),(800,4685936901221664596009),(801,42540468488669916706724356059891671081),(803,15938536383718563266610),(824,1139516820879220900),(833,1153060608600088757),(850,1148552059895161015),(851,77380587633871625704145052),(852,1148543812014375081),(853,302092432050386836515969228825),(854,1612347497383387177),(855,347127065037824436573720244353550995800226),(864,9408897950509239042176),(865,13208922725540600545318),(866,1153055660528967833),(868,77078245219249010892988589),(871,316951037805757171035387019326),(874,15385116046008651669554),(875,292186191874411121033764888629),(891,93997819690569514776576008),(894,1139516821349032104),(895,4650037520059665097092297033055673777992171605),(896,9224435015573143109795),(900,75566018042581648525205658),(901,38690312182605197462978598),(905,1153060608667254972),(907,58830785069081),(909,76773431130070602094641211),(913,14093889002892771967038),(914,140751985377459),(918,1139548160517701820),(919,767553957074780194301421215794),(924,6641512465362020114487),(925,1603350193733673045),(929,1153061708313116862),(930,217708537167902),(935,9408695264337355686042),(936,2474746156023767941341239402995753),(942,3800475159739217780754),(943,213859441066002),(944,71032952223058239023390876),(945,216059135492124),(946,218257487577106),(947,220456510832658),(948,222655534088210),(949,4722938508747704279110),(950,604180029024783603213383516313),(951,623997346445266223230250295493),(952,3481897),(953,3514709),(954,3547457),(955,187475256082454),(956,213310356422684),(957,767561212363917027527128178741),(958,15643388478539210440754),(959,15532708014096953131058),(960,302093037177424473629817077810),(961,213860246470686),(962,140203773485214),(963,13134644789265474297892),(964,127243944042467893969346613),(965,12655015938598263078962),(967,314472437348741684015256600601),(968,140203303379125),(969,2804202369217804386331),(970,302093037177397448183091085362),(971,3449113),(972,3514649),(973,3547417),(976,3514711),(979,3252517),(980,123),(981,69219341984065531151794349),(982,3252519),(983,1148547113099272321),(986,3449129),(987,114855037250853983889555548),(988,1053967669345550504),(989,2582823423735555735577),(990,3219755),(992,1148521271623344298),(993,3813849393706768101086266714542036240373628956),(994,3416373),(995,3449141),(996,231454110310425),(997,54407270075700076314296370),(998,15638241382),(1000,3449143),(1003,3547447),(1004,3383611),(1005,3416379),(1007,3547451),(1008,6936804533563641110676),(1009,619041959399944847107890184359),(1010,576530577197875222),(1013,15705055343),(1014,1711496509650378805),(1015,3383643),(1016,316951037805685090348987490345),(1017,3449161),(1018,3481929),(1019,1153055659522531511),(1020,93090424327064095132295193),(1021,13134536690777977167913),(1024,3137883),(1025,3416411),(1027,3416405),(1028,3449173),(1030,106115422920868),(1031,4665479153754111762050819270565941),(1033,3449175),(1035,15385134061507276718130),(1037,1040435979809480854),(1038,69823066997088299727077529),(1040,14020088513049668362293),(1041,463926293265350741),(1042,31133566367625808347283497),(1043,4353913543736966160434),(1045,3416421),(1046,3449189),(1047,93091568025199964062130212),(1049,13245338766155813756969),(1051,3449191),(1052,3481959),(1054,623987069653349679364358611097),(1055,3383659),(1056,3416427),(1058,3481963),(1059,4612235513111626817577),(1060,9224480046622218535074),(1063,3481969),(1064,1153056759906574505),(1065,15237560108917600305202),(1066,9371999958213174616116),(1067,38689426549714282846019625),(1068,1153060608197492923),(1069,9224444022773874507949),(1070,96718788228420168709496873),(1071,11363649248705535975465),(1072,604183654732200676539210416276),(1073,604180029024783603213450772632),(1074,9002984002600916377748),(1076,2596457951153752594973328056713264),(1077,623997346445266223230250221770),(1081,4722938500502440648745),(1082,38690238368582562694471721),(1086,140204713033918),(1090,5213153742139295070122232398553224),(1091,1139536614102032565),(1092,626471412802967079419087454356),(1098,9372081023009688846360),(1101,138550948356154),(1108,560815418079798593382780058867313660436578),(1109,139103590588597),(1110,1108013065977659545),(1117,77380587620355330337677493),(1118,77380587633871627247853749),(1119,1031449123533267093),(1124,70126147105802139089674409),(1125,7748459882568478192792112924115038),(1126,9335110974218427859130),(1127,93701122785877303921459262),(1128,8006846301925039898773),(1129,4949482416687397356306699228954781),(1131,5071211541165391938671268708393109),(1132,105014300442775),(1133,1040432131384565912),(1134,619039843521447562077590167720),(1135,9076676386809898647704),(1140,1148557009711071448),(1141,9076838540038802890918),(1146,66799940656189649328455816),(1154,138553767395445),(1155,128658296316003),(1157,77380587633858431631794363),(1158,1612427220769095804),(1159,1148552060968902839),(1160,1040448624126238873),(1161,9445881512852389896375),(1162,73752924578172770226561172),(1163,9335110974768318029992),(1164,9224444023324234260675),(1165,959372285894140040),(1166,215509513912350),(1167,38552297681425853346640671862313779362),(1168,4300187786407644452101839103893529),(1169,24025849959),(1170,14020102025496744173621),(1171,14094456515274524852283),(1172,70126220825224439517225110),(1173,74356538834153958014361750),(1174,9335178530961013514428),(1175,139104127639708),(1176,3383607),(1177,2804202360970796040210),(1178,1108013065977733273),(1179,5111714454000412088747987695976601),(1180,75566313352632909486923959),(1181,75566645434563579096678556),(1182,75566940623002805772673187),(1183,619044377104023640624370065595),(1184,13020651699),(1185,76473782570673566584815779),(1186,11437553318590417354777),(1187,3481957),(1188,9445872513900344877259),(1189,9445872510601206137019),(1190,9445872510601206079675),(1191,139101912670395),(1192,71335072983970160288563362),(1193,316951037953259042938395467798),(1194,1139541013624758459),(1196,9408938485109069856946),(1197,77380661366775036589334682),(1198,7859182273494726910116),(1199,1917051),(1200,1711437685778292789),(1201,74357498236005668038893726),(1202,126035018231867611478941731),(1203,13355992209000575574090),(1204,9224471042171541536931),(1205,9224412492627606675634),(1206,13355992209000575574058),(1207,1071985917487964323),(1208,131404995608734),(1209,465521072037528346289912430740),(1211,76171551079744411008540867),(1212,76171551066228664860909738),(1213,1603350193733672996),(1214,188025011896390),(1215,1612417324760752228),(1216,3383655),(1217,9076856557184413384862),(1218,100617462005910),(1219,9445602264933326872727),(1220,3137879),(1221,6936791016167085154457),(1222,609136625549358428175966994594),(1223,140752992379096),(1224,9408979022453854142657),(1225,1139545961225789623),(1226,3383679),(1227,3948058131074296225833),(1228,1108013066178961577),(1229,77078356093389679953068210),(1230,10403119255),(1231,1139545960152047800),(1232,9076622342514053267606),(1233,9076667383459068944534),(1234,1148524020402397338),(1235,1153056760107901109),(1236,1153056758832832665),(1237,3416445),(1238,8117540287063797440665),(1239,1153059508886970537),(1240,1153055660529164457),(1241,139104127590556),(1242,77380587633871626845200572),(1243,302093036697795597120659955753),(1244,104465887043734),(1245,71335183677961896317067420),(1246,9076667381809868628118),(1247,9445872513899807809709),(1248,69823878820476672145793192),(1249,1148521271623344282),(1250,1878071421746765877),(1251,8707921675711229157559),(1252,8707908164913420738729),(1253,1153056759034159285),(1254,21270000853023623231395072899421700132),(1255,140751985369269),(1256,113262516822174),(1257,9445881521098727342287),(1258,210015311880254),(1259,1071983720075288745),(1260,20273120547286420528810988784975274025),(1261,609138741243352243672085618866),(1262,1148524020133961878),(1263,631420452913975509745004880040),(1264,2596462901704984106054075324022852),(1265,9445872513898734166197),(1266,127557845835957),(1267,71939794188723605458084010),(1268,11585118262331840045082),(1269,334878395210165913546763619992989775282344),(1270,9335151508813493272732),(1271,1612349146718330978),(1272,7890624894311046394157743347220502),(1273,1333101226581327897),(1274,3383639),(1275,292188911588520834529590034452),(1276,1724943534777892934),(1277,115457138711704185023766583),(1278,77380329352425850321666241),(1279,14130782491041197883452),(1280,14130782489941484929116),(1281,1153056760107802777),(1282,1153056759034060953),(1283,959366788336124057),(1284,12618527793109743157318),(1285,75566866795495213799760050),(1286,14056968488200189001778),(1287,309520677413150264428423774258),(1288,126459139391593),(1289,77380587633871626241056925),(1290,9003056070092773687460),(1291,15302197353),(1292,1139516820744978596),(1293,1153060608600219861),(1294,1108013065977651353),(1295,70126220802705891154796680),(1296,188023401332824),(1297,1108013067185840294),(1298,13135108717756554240052),(1299,93698835389612162259271702),(1300,93696104703966975552176153),(1301,73753035317167513018892452),(1302,1139527815861174425),(1303,9002839869819446394941),(1304,12101532542245955723272),(1305,13134644787616005505101),(1306,13208440772759567261734),(1307,1098981675453816996),(1308,9445881514501657313467),(1309,1396149973036736537),(1310,1148524020133961894),(1311,9076667381809868628134),(1312,94905178124558541550665747),(1313,3468370724814762450969),(1314,8560329682332281020552),(1315,13577380159482652794921),(1316,1540282755513245721),(1317,7859263334439393239193),(1318,127008090005673),(1319,89464347867014655371427848),(1320,292188911588520834529590034500),(1321,302092432050242703735438852121),(1322,9002984002601856041117),(1324,1126026914664194211),(1325,945824577910340333719836385335),(1326,250093509754444113242552156201),(1327,576530578204827686),(1328,3137847),(1329,1711436584656052283),(1330,314473645684265486637397852198),(1331,108202919607636519910039593),(1332,36876591411788274305744937),(1333,619042261631404247767808622746),(1334,302093036697795611966013349938),(1335,1558330691409395804),(1336,93091568047718511887687716),(1337,316950433342874385318899580998),(1338,316951038064038611314084118583),(1339,2596462903820678117891665929404476),(1340,23386847581884973956710693017537388505053538959385),(1341,131405465510039),(1342,139104060186811),(1343,631420149132809438718462279834),(1344,215511728971806),(1345,9408947485158545563773),(1346,3468384238362692083737),(1347,1711438235534524508),(1348,13171551799207831363678),(1349,316950433269060387425961345066),(1350,14020102025498824892508),(1351,130307833233565),(1352,38386863157002838720528409),(1353,316951037953367154071081517126),(1354,5152351067382543137367164389277866),(1355,115457138711701987074252859),(1356,77380661434362020241457311),(1357,114852675792889671047454773),(1358,9076870067985376362662),(1359,74357940975877835846017205),(1360,74357940975879485113458866),(1362,9224435015574619766895),(1363,75566497806546353012359327),(1365,1616857144324980758),(1366,26575888430),(1367,75566940555447162094674101),(1368,9224412494276874133685),(1369,9224218816400669827226),(1370,4722938504350664278078),(1371,73752998414688659489358005),(1372,21270183535852146717069002633824870422),(1373,76171329619724239862595780),(1374,1148552059895161016),(1375,115461787295717110116696126),(1376,9445881521098995851486),(1377,1108011416911618217),(1378,38690238463181247029641301),(1379,1603345245931348036),(1380,14020102026598940573788),(1381,38690312223139243376754738),(1382,140204713033950),(1384,102266796671027),(1385,93696104744501571624558630),(1386,11438017259179817222312),(1387,5111786248175313583494465213104277),(1388,633901771793477300344723931296),(1389,1076488965346123938),(1390,84631005875380363850858516),(1391,38689684993305039520309289),(1392,188021186420761),(1393,819747501359243321),(1394,139102718009527),(1395,17047142519),(1396,7748355893791789491427077635620958),(1397,13577380159482451468329),(1398,9261310487121687404713),(1399,75566645434563581378683050),(1400,13356005719799457685546),(1401,1144052859253260399),(1402,37782990615078320954892329),(1403,316950433490448339557910282288),(1404,140752857784489),(1405,10805797016),(1406,1108011416911544489),(1407,1058450378654703779),(1408,15385719581136686915706),(1409,210563389702169),(1410,9076865566584973615307),(1411,125356406562981),(1412,604185167549889347936138707125),(1413,5132068671380819584135387197849762),(1414,9224227824150619938979),(1415,13356005719799457685578),(1416,111528129797956641816952894),(1417,1026937270186041428),(1418,14020102026598940573756),(1419,633902378359595177780964761774),(1420,604184865318429929681886445735),(1422,14020102025498824892476),(1423,77078097829965448563089589),(1424,1884279),(1425,1139545961225789621),(1426,75566645439072129009705165),(1427,77380587633871627314954444),(1428,9335110951675620638893),(1429,631424986902352946211235348643),(1430,75566018042582198885171357),(1431,75566866809008213181898957),(1432,1153061708312854715),(1434,633895727164397243246023319712),(1435,140751784042649),(1436,1135019818925662388),(1437,1040435980078080169),(1438,9076870068535266164931),(1439,8633891473697612832933),(1440,61315469093538915288885418988713893953),(1442,75566940623006104508981426),(1443,73752592523266994365243547),(1445,14093889002891697938487),(1447,1630370142498906186),(1448,1144019870952112191),(1449,188022797033497),(1450,927847638929727662),(1451,8338932739496235008195),(1456,7859182271295569412253),(1458,316950433268857699051631992880),(1459,2080863),(1460,945844225316380553152719405150),(1461,98966449619093),(1462,1736793),(1464,38386272807148185243189276),(1465,115759148765143262889959477),(1467,1031441426213814467),(1468,609136019573626447385972768918),(1469,9408979023551754862744),(1470,9445872510601206137025),(1471,1153055660596191385),(1473,130857387729094),(1474,126035202699298451493445685),(1475,9076843046387410550950),(1476,131405465313438),(1477,99135754527522178591957017),(1479,96718788228421268221108265),(1480,4058752127208774156376),(1481,3137857),(1482,604184865318429929681886445730),(1483,4722938507099913256982),(1484,40878710352803456243501418456175509672),(1486,76473561160206736711909562),(1487,1153060608600244453),(1489,1878068121131630618),(1490,15436079215),(1491,128108473606255),(1492,14093889002892570353719),(1493,38690238436139855841255450),(1494,15680200892544266444841),(1495,89464347826477860678582297),(1497,1144028117692047546),(1498,11363577187812761837597),(1499,127243944051482240653746226),(1501,628949104905095595074092613695),(1502,102266125508775),(1503,1139539913912131748),(1505,945856920660556790315524997182),(1506,125909316132975),(1507,216060813664274),(1508,1035926878865449012),(1509,1053967669210669108),(1510,1071983720075411622),(1511,12544200349672429494291),(1512,103915728519336),(1513,125908578394281),(1515,12618104422856315281427),(1516,1711438235534057525),(1517,126035017979635242799349786),(1519,75566940623006104307589283),(1520,75566940623006104307556515),(1523,626473226413129483444362313896),(1524,115457138711701986000511035),(1525,11806488200064876847145),(1526,65289078637663483025604744),(1527,1540340481887289432),(1528,16442490964),(1529,21270183535844287518604845882366173204),(1531,103915862737067),(1534,1540295949652877334),(1535,93696104703966975552249878),(1539,990910679573102740),(1541,9224227823600260194458),(1542,8707908163811694452905),(1543,9224218816401206755482),(1544,139101912670389),(1545,3800349060048760324114),(1546,31435871780660689401856022),(1547,14020102025499227201589),(1548,959370086871089305),(1550,130307900350620),(1552,16040845470),(1553,77380661420849020792193182),(1557,76774427362368863667134614),(1559,1153056758832636057),(1560,140203706032315),(1561,213861790408722),(1563,107598678058756990325563427),(1564,93696436785893249061896230),(1566,1711438235534524476),(1569,75564985024913520991813802),(1571,130870573657116822674391062),(1572,589329887152247247434874732706),(1575,1099005317168431273),(1576,9335110968719795970211),(1577,14094366385004170100798),(1578,5071181814584447868599470671544474),(1579,9372022455321329320094),(1580,619041354937053067384743846050),(1581,8449599696438547734707),(1583,1531292598688981012),(1585,1540282755311919129),(1586,126035128912332053736644658),(1588,58035080745898214517678139),(1589,11843386224801500332092),(1590,37783433363964284818071593),(1591,609136019352261012152649007254),(1595,3837386691975181549590),(1596,188025011896342),(1597,9076653868811560468503),(1598,93696104703966975753502742),(1599,1153061708111863998),(1601,68915708509054978382643348),(1602,1148547113099509926),(1603,8781708652005060698278),(1604,631424986570280011743347818668),(1606,1130506872912519316),(1607,102266259726501),(1608,13826089157),(1609,14093889002893577470062),(1611,130307430326466),(1612,9224367436838580076701),(1615,626469297404211242196864245941),(1617,1148557008704118959),(1619,9335124487216131555484),(1620,77380587633871626845200571),(1621,4990044759108997645812251011334302),(1622,15906611389),(1623,1062975419295498403),(1624,4058752127208774156313),(1625,37783212003035400303501353),(1626,309521886117595441021657251888),(1627,73753219672018809186042020),(1628,1044961019980849315),(1629,112162871140533),(1630,1139548160517480629),(1631,1062978718233223331),(1632,4036784733249144069298292252220614951111057506),(1633,66497856770734982150938772),(1634,8634031054495238889522),(1635,65288783480752204265234568),(1637,619027450555939877247706792103),(1638,4722938503800572854322),(1639,1873549127938662425),(1642,125359560949957),(1644,14093889002893308969054),(1645,174245343525700793161444583408278096805958),(1646,14646948997100780822546),(1647,8486326532155280474271),(1648,777463220413936238541635280949),(1650,1657395038596620367),(1651,14020102025498824548411),(1652,14130782489941484732501),(1653,140752992379064),(1654,9445881521098123124919),(1655,8670825501939333505178),(1656,93091900089109639636361236),(1657,109412288176132714901790813),(1658,574473093789347045242760929416),(1660,591805464076872770557117251720),(1661,1026915284316119205),(1662,69290958643848675800669308999021953125),(1663,4624948992938567546805386831249571),(1664,878300893853974677),(1667,12618608866696914206760),(1668,9076653869361651851427),(1669,15385039471619571621956),(1670,75566645439072129009541283),(1671,316950433490448339557910544464),(1672,1058449279075770522),(1673,125355802558629),(1674,1153060609606910172),(1676,140202028310681),(1677,127008962707640),(1678,819753550150434983),(1679,93696437024588977114882086),(1680,77078024051996352979624114),(1681,73751153519580715926364308),(1683,11806479192865622122537),(1684,4722929465262418075668),(1685,9003056068993060732965),(1686,9445872513899808202972),(1687,810737553594581141),(1688,1148520721666203814),(1689,116012302827723),(1690,636377653274203274129148551321),(1691,9335178530961617551553),(1692,75566940623002805906923683),(1694,11363757335096324431908),(1695,93696437024585678647124006),(1697,14020102025498220863580),(1698,13577366648683770683437),(1699,316950433490448335709418258468),(1700,1076488969238724799),(1701,77380661420849021597524143),(1702,1153061708111470767),(1703,1076482920313839767),(1704,619039539887923000384047759510),(1705,5111786248175313583494465213120661),(1706,302093037177437986078302191666),(1707,35667591805199002915881010),(1708,2007164),(1709,14228103261),(1711,316950433490457350055297515570),(1712,9224435015573008916643),(1713,2007092),(1714,2576168112700939595334878958698546),(1715,4746653368586056810661176993890342),(1716,4722929499900054569045),(1719,107212988154007),(1721,13691871431),(1722,9445881521098727104687),(1723,860289794953273506),(1724,619041354937035039793302831266),(1725,17047715963),(1727,70126220825230486764150952),(1729,1067481769380061356),(1730,4949455178078225239552047734759572),(1731,1067454278904684692),(1732,9298154414233064259756),(1733,9298154414233064259749),(1734,126456051343399),(1737,1067477920552427668),(1738,9445872513899808071861),(1739,77380587606841781602705577),(1740,73751264213560904666824856),(1741,77380587633836988806045844),(1742,1026924630970245282),(1744,16442687588),(1746,125356406186101),(1749,9408879925118163730598),(1751,3947941027037617307676),(1753,76473265985269513026232484),(1754,112163139592379),(1755,7859263338287885222045),(1757,93696104744501571557433382),(1759,77682892826165798889537686),(1761,1148557009576534203),(1762,75566645443575728972800163),(1763,139103993241793),(1765,37782879921084937269583913),(1766,9335160511064274591922),(1767,846776247694729380),(1768,76473302896780855383597245),(1769,77380329289373803049451673),(1770,8781708641010212880551),(1771,8539196535569588030687157965742130),(1772,1891581670873112629),(1773,8523224525002509721750),(1775,77380661420849021798850719),(1776,13020602547),(1777,1148544910854889647),(1778,1031425481885638804),(1779,9408884439713913954479),(1780,97318457376933),(1781,9408947492307720593598),(1782,70124781916130796891324552),(1783,1040432131384615062),(1784,1040435979809628329),(1785,131407411994782),(1786,9224241334949502181530),(1787,348491517940618168620642677552338949226649),(1788,73752592523266994365210775),(1789,140201558532279),(1790,633901773896676371515003601089),(1791,633902378470293668717903184065),(1792,4722929466911886843930),(1793,13020618931),(1794,860287595661549730),(1795,9076870067985376010409),(1796,9408947493957860573374),(1798,1022418282630906004),(1799,75566940623001156505321653),(1800,77380661420849021530718398),(1801,1148547113099706558),(1802,8377598320535295363263108856897570),(1803,127007754477737),(1805,68726658228298),(1808,9224214307853038772375),(1809,15436529783),(1810,14228324441),(1811,12885958781),(1812,17047535735),(1813,17046708349),(1814,128658297356387),(1816,959372836052836505),(1818,108207494967689074350817380),(1819,9002929948409399255204),(1821,1053968770869780564),(1823,1612417324895600692),(1825,9224435015574619676847),(1826,14094348370605660651582),(1827,1153056758832758937),(1828,140201558532283),(1829,911192784770064315606706749540),(1830,138551351058559),(1831,139654889734273),(1832,1135019818925662394),(1833,17047715969),(1835,13826056389),(1836,604183655064251078714504528020),(1837,2576168112700718162328606579531801),(1838,9002839870919159349396),(1841,1612417324895699008),(1843,17047224449),(1844,108207494967663788334956648),(1846,14228742341),(1847,8781650092016168157382),(1848,9002929945110730014868),(1850,7527140877968797368468),(1852,9002835366218879410324),(1853,77380661420849020725092527),(1854,767579045015889507946433273894),(1855,9002835366219215044756),(1857,77078245403918038239469749),(1860,1058470717337813140),(1861,8707921672961711890605),(1862,8707723493685574607012),(1865,9002880406064584867988),(1867,108505778332911723763974206),(1868,633902378359595184929468055738),(1869,5152351081587569096297995543396522),(1870,1711470125062815869),(1872,139654017630367),(1874,9224435015574619766959),(1875,106663500767381),(1876,10200997911),(1879,261367765997333418324707845682310033408050),(1880,103371643763927925593407543),(1881,13208904649568903037026),(1882,636371306339701190894801985672),(1883,73752592536779443454320793),(1884,945855710332784626084155736123),(1885,106663500800151),(1886,626473226265542026104057381047),(1889,68915892976495715209724052),(1890,16913006721),(1891,115461049885321873817813086),(1892,12080619637),(1893,6490846497156386498695954866593846),(1894,8449491592453157134484),(1897,1058450378587398298),(1898,8486367065098930667583),(1899,945856920660556790315524997214),(1900,579410950118638065931195482165),(1901,1153061709118423230),(1903,9335110958272690364570),(1905,76773431130070602698620987),(1907,990909030104211609),(1908,77078245471472032650027189),(1909,8597052037542956105888),(1910,9224471042171675828387),(1911,13208400242012188368934),(1913,73752629430267590873817236),(1915,1612349146718330918),(1917,113262516986039),(1918,7748449979048163909749913731121246),(1922,873798943896707223),(1923,38690312232146442497114174),(1925,316951037805757169383904862249),(1926,107599010113662765448470569),(1927,188023401332821),(1928,9335178530961013440693),(1929,1071985916682657955),(1930,2596462901704984065516178703310901),(1931,12483723315),(1932,9076856556085707235506),(1933,124825944829288244966809653),(1934,9224218816401005469850),(1935,75566645434563580237725866),(1937,71032730672951778725888163),(1938,1062978718837366954),(1939,15385134057108626251850),(1940,55617340003330373889319048),(1941,126456052408487),(1942,576945347238037414245242708116),(1943,77379480572492335946334367),(1945,12618608899682665742424),(1946,1148539963321016431),(1947,5111786262079620891676317857562780),(1948,131407344877727),(1949,1035953270701187124),(1950,1396151622572630041),(1951,626473226745193409064532934813),(1954,37783433332437438159093807),(1956,2474746160557424380961121165000745),(1957,9371999958215322099796),(1958,5071211538445124444651609642148008),(1960,609136019352261012152649007127),(1962,1135037413527888044),(1965,911192784770118380793675759668),(1967,4990076947363703154724292097540262),(1968,619040748813742612264443461786),(1969,139653413634173),(1970,139654890045668),(1971,127007888580761),(1972,140753059111093),(1975,67103537305263849730162838),(1976,22838706407108919776096350598803924347148737773730),(1977,75566571647587285131018405),(1978,1153055660529459353),(1979,633902378470226107574183706792),(1980,1148552060968902840),(1981,11275149415),(1985,14966907074),(1991,1062975421308903593),(1992,7748462356936698512759575291019358),(1993,609136019573621941037566279830),(1996,73752924524115279302008985),(1997,1031448571629945001),(1998,1031436477404717209),(2000,138554371817629),(2002,810740296265965623),(2004,1787965339641208866),(2005,77078097640791172657258659),(2007,1108013067185471651),(2009,38690312227644492539838526),(2010,9298226471827102138524),(2012,1067478468093345957),(2013,1026924630970269861),(2014,911193388347350253501999259713),(2015,4746653357705724434129514018635814),(2016,15436415081),(2017,195728775086292),(2018,8486533698288767803528),(2019,626471413024359535150730780821),(2021,138554371768477),(2022,9372081023009689075764),(2023,9445881518899099869371),(2024,1108011416911421593),(2027,9003056068993060733101),(2029,316951038064047621812947484734),(2031,2974039),(2032,4722938504351134318695),(2033,1067478468093321378),(2034,75564874330933331311657111),(2035,9298226494917047722164),(2037,13577380159482585686057),(2038,13355992209000575590442),(2041,9076843046387410657446),(2045,139102986444987),(2046,1139544861647052969),(2047,1139537712271311035),(2048,9224412492627606724789),(2049,93698835389612161654833190),(2050,70126147164355531113824418),(2051,9076843046387410395307),(2054,5608233583505947680821),(2058,8560329705972250853545),(2059,9224444022774008684714),(2060,8486533698288767803544),(2061,1715923140980695065),(2063,316950433490389787814549749828),(2064,73752444949314404420427934),(2065,1108011416710095001),(2068,74355948493304303359058072),(2069,574474000778877679640929181832),(2070,9224471042171541577891),(2071,9224471042171541610659),(2073,93698835389578072834900006),(2075,70126147164347284642406553),(2077,5132068673496550624587259273904284),(2080,196827883094119),(2081,1148518522038804630),(2083,631420149132809441467375648930),(2084,9408897951063156179119),(2086,188031925125214),(2087,1603410125506642088),(2088,93698835407627659675893798),(2089,36876185556371766163947561),(2090,302092432050386836516707459127),(2091,105565600006207),(2092,15302557765),(2096,819750801170038951),(2097,126035017993147141193113626),(2099,116556823519335),(2100,1153056760040693929),(2101,9445881521098123075767),(2104,959372835650158749),(2105,14295916706),(2106,107214598815895),(2107,61662338072320388378099860),(2109,909835989534924979),(2110,14966964375),(2112,1058472918307455145),(2114,1153055660529090729),(2116,42540427933782341301747244497777344665),(2118,16913170525),(2120,74357498236005667233374371),(2121,1031436477001932956),(2122,42208059943998700112592529993692856474),(2123,77378373745326615627628704),(2125,3837377684775927193620),(2126,14093884496544902529086),(2127,1396221450084860056),(2128,138553297830061),(2132,70126220964843724479987874),(2133,77078356106901578279559349),(2134,9335124487216131694765),(2135,103669742715787666444828694),(2136,103669890568996971142897717),(2137,9408708773487305867414),(2139,130305014243502),(2140,9076843046387611910310),(2144,626469297330428751907319619737),(2147,1139545961024463017),(2148,9408979023553231634622),(2149,5571493240839764557912),(2152,14093884494345342033979),(2153,9224480048271418892451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1835613 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f44628dbb11c1 0x2db447e804b0f9e 0x176223ec8d5211a 0x358a31ecb071fc6) (w 0x2ec14d867908fa 0x24c3d786c11ece 0x4344eb858f02ee 0x14ec34d85b30c26)) (q (w 0x2f3c03e87768177 0x9c10a8a94821b 0x744459429b804a 0x9361268fa888fb) (w 0x17da327c69d1439 0x361c108875b1912 0x95c0508e6d08c2 0x27240b48d350cbe))) (q (q (w 0x19e481b82db040e 0x16bc34d8a030a66 0x3e62108c2e31a36 0x7f484b46518d0e) (w 0x197c4df43d987b2 0xd3c56c909707b2 0x1b0636c889a87b3 0x3c7a3bbc33919dd)) (q (w 0x2223d7c5e108fe 0xe8e4c282390746 0xa9a44dc1071841 0x1c02461c2ab11b2) (w 0x23663728cbf08ae 0x255e20e84cf13ed 0x22324bac69d1189 0x20dc40984c90b3a)))) (q (q (q (w 0xa624e4c879137f 0x229a14cc07b057a 0x20dc77748a78e96 0x275e0c0871d10f2) (w 0x23fc34589f78c0a 0x15f2501c9750d32 0x134c5cb457d9d2e 0x220252bc88f00f6)) (q (w 0x229e45388a50192 0x23fc453850f1405 0x1a6c7e086991af6 0x96e12d88a29407) (w 0x147c40b88110991 0x3d2212dc24504b6 0x2234440841d0a3e 0x311a12dc24504b6))) (q (q (w 0x2b8460a88190c8a 0x60403d84d3057a 0x190445a4181883a 0x132648088e31146) (w 0x1dea0c0c5a50301 0x823bdcdd90fa2 0xc3b387ff0f3e 0x317c27c810d00aa)) (q (w 0x200c28784f10096 0x27da001c4cf100e 0x15f202ac1a51f82 0x204c787410d86ca) (w 0x2d9c34d88f910f2 0x1a6c82644cf8d32 0x19246fe8d2c8afb 0x17bc38747ff8ca6))))) (q (q (q (q (w 0x27de27e83c906a2 0x1ffe3ff86530c92 0x23c2551c75911da 0x2a8c7168dc71626) (w 0x359439384cf0d36 0x1a645b388ff0d16 0xde419d88d4899f 0x25d434c88ff06ca)) (q (w 0x16d4284433b8eb2 0x1a6c5d248f1973e 0xcec267869911fe 0x24064bf8900899f) (w 0x240648086731165 0x1d643ff8dc71175 0x1c9c43c88371202 0xdc6e387ff005a))) (q (q (w 0x2d9c47f869b0d16 0x133c19d87590d32 0x1f42bc84ca8677 0x1f4429585290ebe) (w 0xcbc02c44cf9026 0x7b43ae8a7104e2 0xacc320807d0f1a 0x238451384cf1476)) (q (w 0x1f443e388f91166 0x1dfc24d887f0eea 0x399c77e887912ea 0x1a645b388ff0d36) (w 0x238202cc68b0d3a 0x25d402c81ed86e6 0x16619d869911fe 0x60c0c28c131569)))) (q (q (q (w 0x289c801829500fa 0x25d447c88b311c2 0x399c77e88790fa2 0x1a645b388ff0d36) (w 0xcec02c869d0d16 0x1a6447f897503da 0x1c1c84440598676 0x135c1718ee71832)) (q (w 0x427c32986590cae 0x21e43e8805900e2 0x23fc34d8e671dfa 0x1a2c19d869916ce) (w 0x17d477e40598d3a 0x60e47f8b671cce 0x1a6c345833b00b2 0x23fc36886990d3a))) (q (q (w 0x1c445940598d32 0x9141258292830b 0x29a02cc97500b2 0x1a645b3869d0d36) (w 0x135c6c28ee684e3 0x9c45808c1900d6 0x21dc32c86570c92 0x2d9c38e88791026)) (q (w 0x35ec47f8e530d16 0x24da138c69900b2 0x26b4718806b1de6 0xa4e32c86570c92) (w 0x7bc4478f9b1405 0x1a6c32c86550526 0x1a6472982dd11fe 0x13345b684d300b2)))))) (q (q (q (q (q (w 0x7be02c88fd04e2 0x7bc138cba511fd 0x7be34d86991166 0x205c632852b0005) (w 0x11a4476904d1022 0x19bc1228b6711fe 0x1a6c34588f916da 0x25d434c80591af6)) (q (w 0x1a6c47c400383de 0x1f5c2bb82968527 0x2e5c4088819102e 0x23fc34584d3098a) (w 0x1a6402c8d7b16ce 0x1ec149866f048a 0xade0f78975056e 0xadc02c86991ca5))) (q (q (w 0xcee2a38f64856f 0x93c02f81d7003d 0x23dc01a8065081a 0x12e444580690676) (w 0x195427688fb0976 0x1a6c32986570c92 0xadc001869900b2 0xf2c3378a0080cb)) (q (w 0x2d9c3378acb00ca 0x23fc4ba81ef048a 0x1a6402c8d7b0526 0x7be26b888a80cb) (w 0xadc0f78e5300c9 0x23f434c80590006 0xdcc1dc400380b2 0x23fc032c07b11c2)))) (q (q (q (w 0x1640018e4f12ea 0x281a149c88b0d32 0x196432b82b7907a 0xa4c26b80590d3a) (w 0x21e4409857c8527 0x23fc4ba88e113f6 0x1646bd80031c9e 0x1dea19dc69916ce)) (q (w 0xcec14988b30cde 0x23fc34d88f911c2 0x23f400189750d32 0x5dc086400380b2) (w 0x16634682ab0552 0x1192086c3991ec1 0xaa149c4910be2 0x431a086c25d021a))) (q (q (w 0x1a8c703433b8006 0x36dc03688888773 0x159c25f44698d0e 0x11e4248446988d2) (w 0x7c005846516ee 0x22fc2b8816b02c6 0x12dc33484bf00da 0x103423cc037110e)) (q (w 0x177a248c0371e22 0x7340a344cf8a86 0x1a407645678396 0x221c03684688aef) (w 0x11a64d980370cd2 0x1c3c2bcc4fd06a1 0xdc33487551322 0x11a4389457d8db6))))) (q (q (q (q (w 0x11a2320c037096e 0xdc25b89b306ae 0x15c2234c47906af 0x11e629a86e11ee6) (w 0x198483981630add 0x12fa324c0370cd2 0x13845ed4655995a 0x424c71b46598f9e)) (q (w 0xb2616488c88d17 0xb8410384b508d9 0x3eba103c169149a 0x169447c418d831a) (w 0x16b62d688a08d33 0x2d845de865f0bc1 0x163c3b08a9f0032 0xc33485fb005a))) (q (q (w 0xb7465c90730a66 0x3ad47e2458f806e 0x408c0078851040e 0x14c480c469b8006) (w 0x408c301820705c2 0x1a7601b80030b5a 0x41ca389c41d0559 0x195e32b875d831a)) (q (w 0x1522089c6a30225 0x23da34ec8fd0d3a 0x431c47047618b4e 0x12c4606477b8006) (w 0x39ec76d478d8792 0x1ffe00185190056 0x418a444c4e105e5 0xb64447c7cf09c2)))) (q (q (q (w 0x2e1c0bb905120ae 0x14cc32b866704ce 0x1ffc0128a990c4a 0xac446a83451166) (w 0x1aec57c8ca9099a 0x1b6c3a988e91436 0x166433486350c6e 0xc86380372046)) (q (w 0x1a743b085ad0ef6 0x22ee5b382d88c4b 0x133445d86df1951 0x408c33486b915f2) (w 0x1d842d690c70c4a 0xdc34e85990006 0x231403d8a26917f 0x24fc2b448c99116))) (q (q (w 0x232c29986570bc6 0x19a431a86371dfa 0x1b7c00190c7006e 0x21e43e888c89203) (w 0x18d45b38901126f 0x189473388ff2046 0xc3b085ad218e 0x240601b869d0b32)) (q (w 0x32fc20590730865 0x19a429a85e30ad2 0x3a340e94975806e 0x2c2c05f8c5483a7) (w 0x1b7c4d985ef0e0a 0xb0444545ef84ba 0x103425f804704d6 0x17bc3c6872d129e))))))) (q (q (q (q (q (q (w 0x62c83988490a6e 0x37b43e388371c7e 0x9745e988792056 0x240438e818f05aa) (w 0x1b7c5b38975005a 0x10e433486350c6e 0x23fc3bd9023001e 0x16b486386251cce)) (q (w 0x1a742cc80030ec2 0x1542135c8bf006e 0x168447c85331272 0x232401b866917a6) (w 0x2d9c5f488790fa2 0x23fc3bd90230c6a 0x16b486386251cce 0xdc34e80030ec2))) (q (q (w 0x23e2160c26b11aa 0x1ad445d85a115da 0x7c03184bb099a 0x59c0af840d0816) (w 0x197437c856b0ad2 0x408c33482c10cb6 0x1d842d690c70c4a 0xdc34e85990006)) (q (w 0x40aa160c26b117e 0x23e42998a45043a 0x3c45d85a105aa 0x1d842d690c72046) (w 0x1664001862504d6 0x232210ec0370d3a 0x1f4410e84cd17a6 0x178c0168a9710f2)))) (q (q (q (w 0x399c13588d50582 0x18d43bd862511fe 0x16b486380372046 0x87634e80030ec2) (w 0xdf432086b511a5 0x1b7436d8c111376 0x1034205865b0cbe 0xd5c23480710922)) (q (w 0xdc334821d096e 0x1d8434e85990872 0x3af42058b94843b 0xdc83986690772) (w 0x12dc1ab849084d7 0x9fc25f42c1806e 0x19a41a5840d0ade 0x41cc7074357806e))) (q (q (w 0x15ac2b481630816 0x41ca1bec0370cd2 0x522234c4952122 0x15bc4d983c90276) (w 0xdc33485691fae 0x5260898ebc8277 0x108c16a819319f1 0x3c5bb8b9504d6)) (q (w 0x14cc1608ebd127a 0x264c01b8a1d0cd2 0x11a2135c0370226 0x24dc38e44698a66) (w 0x1d4c47f8b670923 0x99c3888ffb0e92 0x12fc09d81ff00d2 0xb413584690cce))))) (q (q (q (q (w 0x26cc2f685e30792 0x18dc2b48fd70ade 0xdc00186690c6a 0x4ee21c82c10a66) (w 0x23841b3888f15a5 0x231416c86350c6e 0x18c25d84cd1166 0x199c5c381770282)) (q (w 0x40ec001893f11aa 0x52407a840d0cd2 0xdc299813b0816 0x284a0a0c4390582) (w 0x19a481d81410eb2 0xdc09d840d0a66 0x1d640b382ea8283 0x26cc35c86bf0ad6))) (q (q (w 0x50427f83c90962 0x10e416080030cd2 0x14cc09d840b0292 0x9c72b4141806e) (w 0x58401f898d0152 0x102c29983c90e06 0x19a426b86b9126a 0xfe01b90230022)) (q (w 0x135c01f8eb72075 0xc33486670282 0x4ec2058149081a 0x235201fc0370a66) (w 0x2a543ba85631d96 0x324c382887f1776 0x1d64158856b005a 0x4dc2c888ff0e92)))) (q (q (q (w 0x23a435c86bf02ee 0x288c32b8197027e 0xfc3329073094e 0xb0409d840b0292) (w 0x18ec31a86370a66 0xc21c80370cd2 0xdc24a8c96807f 0x23c33988e28153)) (q (w 0x18dc13685631872 0x1c4828413b8c76 0x21e43e387d10276 0x4fc2ef802d1196) (w 0x24b418c8a2302ee 0x10e431a86370152 0x23fc8398661007e 0x1d643a488e916ce))) (q (q (w 0xc35f82b10d72 0x2a601b84ab0cd2 0x3f1a09dc75d006d 0x31441d98c070632) (w 0x8dc43f88b90eea 0x23c44b872107fa 0x18d431b8673115e 0x23fc01b90730cd2)) (q (w 0x23a45b382eb11ee 0xac435c87590e92 0x50609d86690d7e 0x21e40b0c7d1213d) (w 0x50403882e316d2 0x1d243ac813b0152 0x1ae435f88ff16ce 0xc334863511d2)))))) (q (q (q (q (q (w 0x3437b40a9807e 0x40cc44588e11142 0x1c446a813b89a2 0x288c0bb821d0c6a) (w 0x2a432b84d70006 0x19cc47b40a9806e 0xfc05481419166 0x371c59185848153)) (q (w 0x87431b86570152 0x44c01b803f0006 0x3c0b940a9806e 0x7fe01f814082cf) (w 0x1d4c5d98a7b03f1 0x103c6f88def001e 0x264c0ff807111ba 0xfc0018037143a))) (q (q (w 0x133445d41ff8152 0x2664591807103fe 0x99e001840f0ea6 0x12fc35a8c971a29) (w 0x9ae01b86690976 0x10446cd86b50979 0x2c13584fd0792 0x198c29f853d1382)) (q (w 0x222a135c0370cd2 0x23844628367055a 0x2c8c03884d111aa 0x7fc12c898d082a) (w 0xfc133826b0cce 0x2a600180a90cd2 0xdc05482e31159 0xfe01f81410006)))) (q (q (q (w 0x18dc47f8e530e39 0x18542f040a98c6a 0x96601f860283ff 0x199c6f082791229) (w 0x2262133c0370cd2 0x2d442b188c110e6 0x37542fd861311fe 0x39c414482030bee)) (q (w 0x4dc0bb840d095e 0x19948398a230c92 0x1d2415882dd04ce 0x18dc35c86bf13ca) (w 0x87421c86690c76 0xc299837d007e 0x99e01b8259040e 0x9ae01b84a70c91))) (q (q (w 0x2d9c2c789f90151 0x10e431a87190eb6 0x1abc80385e084db 0x9b447f87910c26) (w 0x9ec67584bf1b06 0x10547eb856f04ee 0x2ac46f0898d0816 0x9ac33390010a36)) (q (w 0x81c1be8267099a 0x10e401b86690a66 0x96612c803f0006 0xfc133c54911f9) (w 0x16bc133403f84b2 0x2282135c03f04b3 0x3cf43e9884f148e 0x222c10e826d91c2))))) (q (q (q (q (w 0x9e6462802d04ef 0x13843ed831d05e5 0x134c54287cf123a 0x415c21d843d02fa) (w 0x2284470813b213e 0x18ec31a863711f6 0x1ffc077888b043a 0x231413c8e67068a)) (q (w 0x9ee34188d50006 0xb34171826b00e2 0x16cc01b86b305ba 0x9dc462426b807e) (w 0x175c1e48c9e84ef 0x9e413b85fb10b6 0x246c03888d50872 0x4401b8003027a))) (q (q (w 0x237446d907284f3 0x4f448d82790513 0xdc2d789c10022 0x1af43a4803f0b66) (w 0x9ae001866904d6 0x228c463850f0789 0x19ac47e4279911a 0x9e647f88d504f2)) (q (w 0xfc2d7826b04cd 0xefc6f2907284d7 0x2c25d42ad80d6 0xe6c81489c2863b) (w 0xb7e16f87e086fb 0xefe13584d7006d 0x9ee133827b006d 0x1ac413d807104cd)))) (q (q (q (w 0x16cc1df826b0512 0x9ee01b803f0b5e 0x1194149847b13a5 0x184c49d4293899e) (w 0x344c13c82930be2 0xa14143834b0672 0x129c25284a913c6 0x19a44b5884920e2)) (q (w 0xdc14489c10006 0xd2c79787408527 0x41ec3ff8407072a 0x378400185870c3a) (w 0x1cf42118518878b 0x34741e28bcd1bbe 0x270435880031aea 0x378435b85af0b66))) (q (q (w 0x278c0fe83c8878b 0x9e46ca83fd823e 0x9ec1498257078a 0x1adc35885b30512) (w 0xdc13583bf0b5e 0x1c32135c03f0872 0xdc334870f0af2 0x16bc135814084f3)) (q (w 0x19cc457403f807e 0x9ee31c8b9084d7 0x21ca00ec01d2141 0x41cc25f42938c0a) (w 0xf2438382de877f 0x13fc50942df80d6 0xdc334857d1366 0xdc33489b4878b)))))))) (q (q (q (q (q (q (q (w 0xf163aa83c488d3 0x1d4c3ff8d491531 0x32c223dc0032192 0x20d444587db19c2) (w 0xd941a289ef166e 0x18e431b90c908f6 0x1d4c001821d006e 0x23e4470802d11aa)) (q (w 0x32a450d88b3007e 0xdc3348753078a 0x1ae21e2c4390582 0xdc3348dd10e0a) (w 0x25d464744a58006 0x14d475285df177e 0x18e431a8eb2896f 0x21e4268c837099f))) (q (q (w 0xb42b1cec70a37 0x1ae43a484b70af3 0xfc10e86690c6e 0x10e45b388ff0006) (w 0x158a2f7c4a5078a 0x23fc31b8d371cce 0x292312c02d094a 0xd444a78e670a36)) (q (w 0x18dc016862509fa 0x23fc01f821d0c6a 0xd461e2803716ce 0x1f6c17b8b5105e1) (w 0x253c424887711aa 0x17ec0e38bf70e3a 0x177c3a486b3081a 0x371c7528be70bae)))) (q (q (q (w 0x16d41a885351436 0x18d431b84a50bde 0x23fc16080030c76 0xf1421c803716ce) (w 0x2fac73142f78632 0x204c41b87751a0e 0x399c052887910fe 0x9e2052c6350c6e)) (q (w 0x22cc052835186a6 0x1ac46548a1b11aa 0x133447f86690b6a 0x1d641a840a5806e) (w 0x87431b857886a3 0x399c5b388ff007e 0xd4c2f184b686a7 0xfc17b80a506a2))) (q (q (w 0x10e45b382c10006 0x331c46440a5878a 0x4443c86010fa2 0x48438e8b7720e6) (w 0x75c2da86b10d66 0xf2401385fb090a 0x175c2ef84b709fe 0x14d42f1817b0b76)) (q (w 0xc33486350c6e 0xdc5b388ff0582 0x15e423487590e92 0x2d9c05284690e92) (w 0x10e431b83c511fe 0x158a052c03f043a 0x48610e863716ce 0xc3ac89a907f9))))) (q (q (q (q (w 0x9e40ebc14102f7 0x29401b83530eb2 0xdc0eb857c84f3 0x9ea0ebc279014a) (w 0x2222160c8f9043a 0x26840da8dcf0632 0x1f6c3d084c700ea 0x10742ce88351076)) (q (w 0xc31d86350c6e 0xfc16088f904aa 0x16dc47b84cd005a 0x23541d289cf1ed2) (w 0xd943a9814100e2 0x11ec00180a52192 0x6d60eb803f04f2 0x5020ebcea1074d))) (q (q (w 0x146c38f4279814a 0x1d4c47f88f90c0a 0x18dc13c86830e92 0x6d401f821d0c6a) (w 0xdb447f4279806e 0x1c434188d50ea6 0xdc6e3814111c2 0x9ae13588e28583)) (q (w 0x6d405282c104f1 0x6d62db88ac814b 0xdc001890505c6 0xb060728f2c84f3) (w 0x22b400e85071b12 0x3354424825705c6 0x41cc25d84bd08be 0x9e411d800309ae)))) (q (q (q (w 0x2414334803700d6 0xd2c160907685ef 0x12ec25e845f05ee 0x22b413c823b20e6) (w 0x19a448282e300d6 0x9e601b84d70006 0xab626b82e30559 0x29413c80370c06)) (q (w 0x1cd42444279807e 0x11e2160cdfb0e66 0x242217bc035197e 0xc70843519fc2) (w 0x95c0f0884886a7 0x60444543a58006 0x9e401f863511f2 0x3c7e288a0874f))) (q (q (w 0xe9c1468279007e 0x2a921d3c0a504ce 0xf164f78535006a 0x2b8440a8839121a) (w 0x87421c8639083a 0x9e444983a7120a 0xff6052803f1212 0x205441c83c51c7d)) (q (w 0x22dc441841d15c2 0x10e431c83fd0cde 0x241413c803f043a 0x35ba1d3c0a5074e) (w 0x218a1e2c00b19be 0x19a429b840b155e 0x1bc2ab43fd806e 0x18042b28c6f1612)))))) (q (q (q (q (q (w 0x19a435f83fd1c06 0x1be01b90730006 0x3d821fec0a50c05 0x362c1538317043e) (w 0xb0600187570582 0x2d9c5e2827b11f1 0x7c22e82c111fe 0x70c7668f6901d6)) (q (w 0x12fc1fe85550136 0x1334052821d0872 0x180429a842700de 0x267475390730cd2) (w 0xfc0018e0318de 0xff2037c279006e 0x3a9c037855f1cba 0x19a4701860118de))) (q (q (w 0xdc01f90730006 0x14dc557860280df 0x41cc052800300de 0x14c4301406f806e) (w 0x1be01b80a500de 0x29403782cd0c05 0x4fc7f289b880df 0xd7c3ad8d310736)) (q (w 0x23e204dc2cd04be 0x2d9c0bb88fb0e16 0x26c35283bd11fe 0x12bc35e87ab0e92) (w 0x3794141806d0952 0x23f476482cd02c6 0x9e4052803f043a 0x1bc49e825f0a72)))) (q (q (q (w 0x1b601b86690006 0x230a04dc2cd1bc9 0x18646fd42c184be 0x330c04441d783ae) (w 0xd6c0eb82af133a 0x7c04d82c105a2 0x15c420684af0956 0x3a942ef8f73027e)) (q (w 0xd465f8d610bae 0x14e449e825f00da 0x10e401b866900de 0x9e40528003007e) (w 0x23f42a483a7118a 0x1e3c450403f814a 0x1b646a888b11c2 0x238410e86351e15))) (q (q (w 0x87431a808280df 0x29643c89d48107 0x2e5a12fc7191ca5 0x60447c85af0b1e) (w 0x222c450807b09a6 0x18d431b82671f36 0x97c32f865b0872 0x222a13cc03f0c06)) (q (w 0x97e13c825f00ca 0x286459181b70b79 0x23843ac811f05ba 0xfc329865f0cd2) (w 0x22cc5b38e5a84f3 0x9e438c86350c6e 0x23541bc86dd005a 0x2a4213cc03f0dbe))))) (q (q (q (q (w 0x18ec26982790a1e 0x97c46242799116 0xada12fc8c504f2 0x9e626b865f0cba) (w 0x97c01f80370c06 0x38d43398e3e856f 0x87401b90231ece 0xadc01f86dd0ca6)) (q (w 0x171c25d435b84be 0x19a44c785af0df2 0xe9e01b84d70cba 0x5021dec7591351) (w 0x1b741ad8083074e 0x194c12f83bd0dbe 0x20dc15b8037007e 0xb7c502408390f2))) (q (q (w 0x194c32e8a07135a 0x20c64942df89ae 0xb41de8e6705be 0x18dc12f82b70dba) (w 0xfc32980370c6a 0xe9c26740838e32 0x1c7443c88370282 0x18dc36e802d16ce)) (q (w 0x1c6401f821d0c6a 0xdc0418b370e92 0xade764835084bf 0xadc5e4866f15e5) (w 0x1d2412f89050b5e 0x87401b8b37143a 0x20c38c803f0ca6 0x264c733806e84bf)))) (q (q (q (w 0xb438c81410b5e 0x180c36e86df11aa 0x228401f86530106 0xb542d98aec80df) (w 0xfc041806f056f 0x399c28d8eb880df 0x222c65888f885bf 0x1c6410e863916ce)) (q (w 0xfc36e802d04be 0xe3a037c06f0c06 0x19c43ac811f036e 0x18d416f811f859a) (w 0x1bc329821d0cd2 0x235436e802d0106 0x1c6401f8b670dbe 0x6dc0568a2c836f))) (q (q (w 0x2b60378083006e 0x8745b3851b0151 0x99c5d38719015a 0x118c1ab40a9815a) (w 0x2d8434589731376 0x1d6c0b58d6f1d4e 0x3e6c5158cdf18de 0x196c33482671972)) (q (w 0xfc329865f0cba 0xdc32782cd0e32 0x20c03780a91ed2 0x1b740168120815b) (w 0x2a47b48749015a 0x20c0378719007e 0xfd44098bee8153 0x336425a800b10f2))))))) (q (q (q (q (q (q (w 0x1bec0168b67050a 0x10e433486350dba 0xfc32f865d0cb6 0x193c46d82cd0e32) (w 0xdc4f284cd0152 0x20c0378f690e92 0x37a407e83ce815b 0x66c495838d0056)) (q (w 0x2c1fa88df0846 0x19a4749895d096a 0x197432d8439006e 0xadc16686530cbe) (w 0x99a090c8db007e 0x196c01b84b306ae 0xd5a0b5c03f0cba 0x5ac76189bb195a))) (q (q (w 0x2b43ad8b610242 0x193c4f28f6911b6 0x197c32e865b006e 0xadc03782cd0e32) (w 0x2b601f80830152 0x1b20b5c0a904b2 0x2b9460881bf0296 0x162c1fa84b5080e)) (q (w 0x236c430800b11be 0x1b7436f802d0156 0xadc05685af02d6 0x20c03782cd0152) (w 0x10e401b86690c6a 0x194c32f865d0cb6 0x134c63b406d807e 0x87431c888b11f2)))) (q (q (q (w 0x4448d82670b5e 0x27942ac86db006e 0xaa403a823902ee 0x1b447f89cf0e56) (w 0xfc32f82cd0ca6 0x1bc298826680df 0x23fc36d8037059a 0x99a037c03f00da)) (q (w 0x197c32d80839f36 0x2b613688c48153 0x3b14016827711a9 0x9e42ac86e10152) (w 0x1b6c371803700de 0x1be01f806d11fe 0xd9c84f865905b1 0x23f431d86370642))) (q (q (w 0xdc26b86db099a 0x23fc01f86e311aa 0x238403788c500da 0x18d455589ee8153) (w 0x23e4754816b8c72 0x1b8410e85af005a 0x1bc26b84cd007e 0x1b447f8791006e)) (q (w 0x1b447f86db04ce 0x2a646280a9007e 0x1ca44708b41148d 0x16bc675890f0e92) (w 0x19a447c826711f6 0x133413d80a9059a 0xb436d806f006e 0xfc03688ff0dc2))))) (q (q (q (q (w 0xa4420d41b7843a 0x4842d7858b0696 0x19a43c889dd147a 0xfc32e865b0872) (w 0x236c166806d11fe 0xdc03784d70152 0x1b6c0db88fc8243 0x228401f806d11fe)) (q (w 0x1d40b588f8836f 0x133410e89dd0242 0x1b84037802d0152 0x1be01f806d11fe) (w 0x238445084db15e9 0xb40db88fd00de 0x235437086db043a 0xfc03688ff0dc6))) (q (q (w 0x1b6c32f865b0106 0x1be01f806d11fe 0x180a041c2e50d51 0x1b447f86db00de) (w 0x10742ae406d807e 0xd345308ba880df 0x42442b540a9857a 0x1eb40c341218a66)) (q (w 0x120c1dd416b8e8a 0x1264595418788fe 0xa40128518836f 0x96612b8c42843b) (w 0x23c212fd07b1281 0x75c76d42779436 0x9ee6a680030e7a 0xc29985af1ebd)))) (q (q (q (w 0x2c642538968850b 0xa144f5819d1a3a 0x14cc00188511aea 0x16bc4878791131e) (w 0xf8c58c42858cf2 0x1cdc5c18a9d1f06 0xc4288679050a 0xa162d787910a66)) (q (w 0xa46370906b04f5 0xb6c0fd8a370345 0x7040e282190cf2 0x7060b485b505c2) (w 0x57c20589411091 0x2ec06c856b0ad2 0x14d433c80030b6a 0x102403085f682bf))) (q (q (w 0x37847c7856f0406 0x8446918e0d0502 0x5540e0800f0142 0x16d41d482e102d2) (w 0x1f8a0aac6790006 0x2c143098a9d0ca2 0xc03085e70bca 0x18617185350dc2)) (q (w 0x3e62fd80f90059 0x70600182e91159 0x385c576902d02cd 0x59e2d9867b05aa) (w 0xc2fd85030059 0x11bc07286a68433 0x1d6416e834f07b2 0x33fa140c6dd0cee)))))) (q (q (q (q (q (w 0x21242f5819903c2 0x1b7c001853b138e 0x21a216dc25d00e2 0x37d216fc66b046e) (w 0xb444de8385130e 0x18341bd434b8006 0x3f3c44d8c30869b 0xd463ab8003134a)) (q (w 0x31fc1ca81870a31 0x1b843c883510b6e 0x42aa0c3c3610eae 0x1b6c65e817b0502) (w 0xd5e2ff870e82f7 0x16da1adc5b716fd 0xdee7b48b370512 0x1cba1c7c0070071))) (q (q (w 0x1ea440b43a7883e 0x193433084ba8753 0x253c0628ab28777 0x31627e83c90dbe) (w 0x222a1ded04111f1 0xb9c20a81770f76 0xc35d858d1fe6 0x222a1fac9b11142)) (q (w 0x1484662827914a6 0xfd42d788f70b0a 0x231434b88fb0b5a 0xff632589b10cb6) (w 0x222c47b8e471989 0xfd415882bd0b5e 0x26c445085ad07fa 0x18744e9865b0c96)))) (q (q (q (w 0xd8437486c10e92 0xe4c1ca802b06ca 0xe44462824b0d2e 0x142c0018a8311aa) (w 0xd8449188fa8727 0xe4c47c8c65106a 0x92c34b836111f6 0x2a0c46a8391118a)) (q (w 0x23e21c9c50b0006 0x222c45085af0c2e 0x180c68c8083134e 0xe4c31c803704ce) (w 0x1ba41c888c50496 0xc54188d50e92 0x1b46aa43938a16 0x10743498e1b0b42))) (q (q (w 0x1d460a43f58496 0xa9c154859902ee 0x1a94168890f099a 0xc20e83f5118a) (w 0x142c1b088fb0a4e 0x235437486c111f2 0x197c0d080031506 0x1d2428583931db6)) (q (w 0x1f3c0bb8a2887eb 0xb9c0258f5f1116 0x1aec45985850562 0x1ba436083610f22) (w 0x6844d885ad025a 0x1a5c1c983f50e92 0x2a0c46a88c50496 0x18ba096c50b0006))))) (q (q (q (q (w 0x1e1c2158297034e 0x20a457082bd00f6 0x1f3c408884b1116 0x1e041d4827910a6) (w 0x99c2c28521198a 0x92c09685af11ee 0x1ba436088c50d2e 0x3b6c0018a8311aa)) (q (w 0x23ec45087430bf6 0x6844d885ad06c2 0xe4c28583f50e92 0xb444ed890e825b) (w 0x1d0c32f83f5025a 0x142c1c98edb0342 0x4b65b380030e92 0x19f46ad8f17141d))) (q (q (w 0x68647d86690cf6 0x3aca096c12d1c4d 0x2c742fe886d106e 0x11ca0d3c5750642) (w 0x1cf446285fb0496 0x69c47d86e10522 0x11ac001812d0a16 0x69e2cc857511c2)) (q (w 0x60447d82911189 0x16d444588a11c36 0xdc0368267055a 0x1ba42858575034e) (w 0x8dc07c8cb4834f 0x16cc2d788a111ee 0x11ac2cc80030a16 0x16d402e88c484f3)))) (q (q (q (w 0x147c47d88f70522 0x23e4470850b0a4e 0x1fb4148905680bb 0x137c43387df05e6) (w 0x3c5c75788530c8e 0x1a4c0d388b30c06 0x142c13c88f900ba 0xc84235812d0dd2)) (q (w 0x1765b388e111aa 0x2d9c0d3c6e30c3d 0x20cc73442798a16 0x29ca148c8f91142) (w 0x107470d803f09b6 0xe7c3ff861911f6 0x142c37187410e7a 0x23e43498003025a))) (q (q (w 0xfe02e8b6704f2 0x228202ec00301f1 0x20dc45986ad081e 0x2a346af886d048a) (w 0x1b2c00180371ab6 0x21b454640f98a4e 0x386c3e4871309b6 0x1ae415884d71116)) (q (w 0x23e407c867b0d76 0x388c3ff861911f6 0x41ac1b2839f118a 0x69c37187410e7a) (w 0xc096850b16ce 0x9e62d68c6c81f3 0x3da416a88b31142 0x3e601f80f8857b))))))))) (q (q (q (q (q (q (q (q (w 0x3a741598dd710d9 0x228420788b30c06 0x143446288570496 0xd9430d81d711f2) (w 0x1b843a0873d1582 0x1ba4285850f11fe 0x1b3401f8003025a 0x238407c88d50642)) (q (w 0x13842e241d791f6 0x23dc33585211756 0x6221c9c321025a 0x18fc2968e7d0ed2) (w 0x21142e185bf039a 0x2dc11b82310fa2 0x2d94436886f09c2 0x6263668ce71756))) (q (q (w 0x1b42df81611085 0x33ac15881890c72 0x23141c986791eea 0x1d044e983651bf6) (w 0x2384001812d0a16 0xb407c88d50d9a 0x5862ba81d70b72 0x210c3e882bd213d)) (q (w 0x1b3431c806d0b7e 0x1aec2dc802d11aa 0x36ba118c0030c96 0x144444588b3009e) (w 0xb436682bc809f 0x192c00186bb0b72 0x238401f81d702c2 0x62215ec0f911aa)))) (q (q (q (w 0x8c415e88c506ce 0x2354470812d1eea 0x75c2dc802d01f2 0x192c35d82b10aea) (w 0x626001803f02c2 0x3da4118c82d209d 0x8b4462886d056e 0x5840c488f70726)) (q (w 0x235401f88e1025a 0x75c2dc802d01f2 0x6260368fb282c3 0x8b647084971165) (w 0x8b47b488571189 0x2354190803f025a 0x23e40eb88e101f2 0x294a116cb6702c2))) (q (q (w 0x18c4445860301ea 0x231456883670726 0x235436688e10dd2 0x149c2dc802d01f2) (w 0x75c5b3816111f2 0xfc11688a1081e 0x2c840d042b78006 0x228415b82d50d76)) (q (w 0x58447c8527045a 0xc840eb85b916ce 0x238400180f911aa 0x1b8c835403f807e) (w 0x77439982a481f3 0x40ac00784d7013a 0xb546f381930372 0x1a5c462409d8b66))))) (q (q (q (q (w 0xfc285809d02c3 0xbc4f841a196ce 0x79c0ad87a50ebe 0x15ac7d08461003e) (w 0x14bc47b8679142a 0x10fc507851d0a42 0x2384374843d09b6 0x1e920ebc14b11f6)) (q (w 0xa5c0ad802f0ebe 0x49c296852f03d6 0x75c4b385bf0b86 0x34f467882450342) (w 0x1f1c3e888450566 0xcc43f6886d10de 0x1b2c47088b30cde 0xb42d98575034a))) (q (q (w 0x27446280bb11f6 0xbe285803f16ce 0x28ba093c20702a9 0x148446a85c504ae) (w 0x1ba409388f70726 0x23ec01688e1025a 0x2d9c04e88c50176 0xb8433e850b007e)) (q (w 0xe7c003415b805e 0x29fc18780db0072 0x95c18c8b3f1906 0x23542e286e30132) (w 0x5a447b83930a42 0x4b40ad815d02ca 0x2ec47d802d11c2 0xfc5b3809d118a)))) (q (q (q (w 0x1e1a0adc02f0a16 0x21b4416814b0b4e 0x56c26d812d1a86 0x56e5b380bb11f6) (w 0x7ec0e280a1001d 0x95c0ad8283050e 0x151c1c988d50132 0x2ec47d802d11c2)) (q (w 0xfc5b3809d118a 0x2664170867d0a16 0x19ac2d98003005e 0x1ba4017812711ee) (w 0x351479a835e805f 0x25ec09586e903ce 0x1d14416884f0f4e 0x1bbc7a2886d10de))) (q (q (w 0x22a418c80e710a6 0x69412a8a371cfe 0x19f4134851f0cd6 0xfec563403f8b36) (w 0x1d14416877f049a 0x19ac3778f4510da 0x95c46a40998a3e 0x26418c83210506)) (q (w 0x1434349803f118a 0x2384096850b0a22 0xbc47c86cb16ce 0x100201fc2e10cfa) (w 0x21bc0f186ed0f06 0x251c19983351302 0x14344bd80991052 0x238409686950a22)))))) (q (q (q (q (q (w 0x19ac01788f90d96 0x26e204cc03f0296 0x23541cd89c3091a 0x19f418c83210386) (w 0x2644628d470143 0x2384096803f0296 0xbc47c86cb16ce 0x304c2bf403f8cd6)) (q (w 0x1e243bf816b0492 0x54441b85110d26 0x20b4427897b19ca 0xcc4436886f1e8a) (w 0xfc459859b1042 0x2384096866b0a3e 0xbc47c81a50d96 0x14d401a856a807f))) (q (q (w 0xb2480c40998cf2 0xdc33788b30382 0x127c47641278b6a 0x15a41fb89391ab6) (w 0x19e43708535006a 0x374081412b899a 0x1f0418b82a902a3 0x90c78b86e30736)) (q (w 0x2a2c4338853038e 0xb447d87ed0a4e 0x4b416a8bd30256 0x49c2da86cb0006) (w 0x23e4349803f11ee 0xcc41348b67005e 0x26447d412b91c2 0x29c43bf814b0a4e)))) (q (q (q (w 0x1f1c09588c5048a 0x49c2da86cb1012 0x23e4349803f11ee 0x4ae4708331005e) (w 0x23543c1836913d1 0x13d427b815f0ef2 0x2a6c37088ed09be 0x21b43f689250416)) (q (w 0x2384096812b0fba 0x144401f88f70d96 0x1bb2095cb670a1a 0x210c4368b4f09b6) (w 0x20dc491415b8d96 0x26447d815d82b6 0x49c09588b302d2 0x23e401f88f70b6a))) (q (q (w 0x16b4017c12d005e 0x2a34437884f0c5a 0x228411b802d025a 0xfe47d88e1005e) (w 0x210442585ad0c59 0xfc31c806d0b7e 0x8dc01686cb025a 0x23ec470802f1142)) (q (w 0x16b44258a46807f 0x26631c85bf1082 0x1a5c03d864517fd 0x1de446285bf0f06) (w 0x212c19980a11082 0x1b2c0968a4715ee 0x23ec11b8b67005a 0x2384162850d0a22))))) (q (q (q (q (w 0x222c2d6802f1142 0xb447d8099055a 0x2384365802f1142 0x9e44594099825a) (w 0x136c27a84f70132 0x1b2c470803f1ab6 0xb43e8802f1142 0x210467986ec807f)) (q (w 0x2bac290884b1356 0x23ec01f88f70cd6 0x1b2c470812d005a 0x222a01fc02f1142) (w 0x5f41b780998532 0x95c3c186971832 0x28446a8779118a 0x32d465983190666))) (q (q (w 0x22cc2d4866b046e 0x1b2c5b388e1108e 0x13d46ad802f1142 0x49e286851109ee) (w 0x1a5c60c82130131 0x1de446282570f06 0xc8419980a111aa 0x22845b388e10632)) (q (w 0x2662868511005e 0x231444580ab0369 0xb7c15882b9058a 0x17ec3a383650132) (w 0x356c27a84f7024e 0x1f44001812d0a16 0x211c459803f0dc2 0x1b2c5b388e111ee)))) (q (q (q (w 0x222a093c02f1142 0xb7c16280111236 0x211c45987d10132 0x2bac2fd874706ca) (w 0x49c376886f109e 0x23dc47086cb0cd6 0xc096802f1142 0x2d9c01f86e10a16)) (q (w 0x2646b488ec8133 0x23dc09686cb024e 0x16a424786328133 0x49c376886f109e) (w 0x23dc47086cb0cd6 0x4ae096802f1142 0x4d40b2c7bd1239 0x235417a82f3041e))) (q (q (w 0xae406588c5041a 0x4c19a80d1076e 0x16e4288812b0132 0x21c43ba88670fb2) (w 0x1d1c1b2823704e6 0x21bc4278aeb0bf6 0x1b2c33581270dda 0xbc45088f711c2)) (q (w 0x1b842858003025a 0x1d1204ccb67007e 0x32e533836f0c0e 0x384c4278feb11f1) (w 0x158454d836510de 0x1b2c096850b1166 0x238401788a116ce 0x12bc65740d1807e))))))) (q (q (q (q (q (q (w 0x337c09b90d30136 0xac4628e830472 0x23e4033861b0196 0xd947098deb0e8e) (w 0x1b8445080030a16 0x1434288853516ce 0x32e63583b28137 0xfb47028dc50241)) (q (w 0x184c7098b83153a 0x2c7c13288f90b5e 0xc8405088d5118a 0x4b4285809b0196) (w 0x228411b86cb0006 0x20dc3e888e1005e 0x14d433c8b670dc2 0x26e068803f0132))) (q (q (w 0x284156803715ed 0xae416288c51116 0x8dc365812d0136 0x2d9c470802f1142) (w 0xbc2d680d10132 0x35dc106819c8137 0x175c42d85e11b8a 0x2e0c54e8b2f1ae6)) (q (w 0x16bc3098e132092 0x14d433c86e10006 0x1de41998af68197 0x10742c0817f0f06) (w 0x13d427b85ad099e 0x8dc365812d0136 0x144441b88e11142 0x32c47c86930a1a)))) (q (q (q (w 0x2d9c017803f0132 0xb1408b409b8a16 0x2352068c3b3076e 0xbd44598117874a) (w 0x1f9c4d587db0416 0x13dc3b1833301a2 0x4b46ad84df09ea 0x238445082370d96)) (q (w 0x18243c187a31502 0xd94286851111f2 0x17640e380030e8e 0x32c033809b0bf6) (w 0x26429a802f0a16 0x49e5b3803f0dc2 0x4c068cc6b01a1 0x8dc0684013846e))) (q (q (w 0xdc059811681a3 0x26ac40186f109d2 0x2db426040b38d96 0xedc44580cf055a) (w 0x5405987e7022a 0x8dc096801301a2 0x1e0c3d185d91012 0x143428888f90c12)) (q (w 0x32c03385d70872 0x158445980990a6a 0x17ec3a38365024e 0x1b8428580030136) (w 0xbc45086cb007e 0x222a009cb6711c2 0x363422682991f3a 0x28446a8763118a))))) (q (q (q (q (w 0x4c1908333066a 0xd9409385611166 0x26c54085fb0e8e 0x144406588f90d26) (w 0x1f4401f86e10132 0x1b2c47080030a16 0x4e5b3802f1142 0x1bb200ac5ad175d)) (q (w 0xfe09686e904ce 0x4c436812d0dd9 0x14d419140678d96 0xb437182571a22) (w 0x984523831911aa 0x1b427480b10de6 0xfc2d68067006e 0xbc4508b670006))) (q (q (w 0x22cc6b1884d103e 0x4c43686cb1536 0x5201fc8e1025a 0x5614c87d30ee2) (w 0x1e0c34b817d06de 0xccc0508779118a 0xab444582c50dde 0x2d9c11b86cb025a)) (q (w 0x21b4470802f1142 0x356c27b84f50026 0x19e01f850d0a22 0x2384365812d0145) (w 0xb204cc01310da 0xd9452385fb1c12 0x1bac16283b30b5a 0x26415680671116)))) (q (q (q (w 0x8dc001812d0a16 0x238401788a116ce 0x356c009884d0fd2 0xd9400a4067807e) (w 0x1e0c34b817d1116 0x23145038ae30e8e 0xccc05086e10ef2 0x22cc37785fb005a)) (q (w 0x23dc133884715d6 0x13dc288850d00ce 0x21b401f8d5b09ea 0x228411b8013109a) (w 0x23845b386cb005e 0xc09686e90a16 0x2a1c26d8b0e8027 0x212c4d58841002b))) (q (q (w 0x19ac285805d0c5a 0x142c1b08b66805f 0x16bc7b8403f8026 0x19ec81780030a66) (w 0xe0c27089e880cf 0x2bdc3568b4f045e 0x3de4675859911f2 0x20d438c895f0756)) (q (w 0x20c45089c51096 0x1f64437884500ba 0xfc47d8b1d10ce 0x3f3c46a83270cde) (w 0x4c001850b0eae 0x18fc2df4099825a 0x26e4f48e7d09c2 0x28e27082ef0b85)))))) (q (q (q (q (q (w 0x14b427a84f70f85 0x257c02785bf09d2 0x271440887cf1a32 0x91c0a9812d1a52) (w 0x19bc193882f029a 0x28c07b84cd1166 0x2d9c3ab8fcf11aa 0x23ec00980030a16)) (q (w 0x5dc04d8375007e 0x23e43e6898f1ebe 0xac416888c50d5a 0x21143ec87ef0132) (w 0x21b443788670f8e 0x23ec4af805d163a 0x3464337867b007e 0x271441a87cf064e))) (q (q (w 0xc2858fcf11aa 0x22843ab88b3025a 0x13e0098b670106 0x23e42cc86950705) (w 0xa2c4d78a0f1c02 0x72c45084db09c2 0x17457886230b8a 0x21b4437882d108a)) (q (w 0x13c47b8bd90a42 0xfc47d83ab0cb6 0xc9c38c866f0cf6 0x23544e2884b048e) (w 0x142c5b387571f9e 0x22cc09680130006 0x149c3bf815a809f 0x1ffc30e88f91c46)))) (q (q (q (w 0x33b43a0873d072a 0x3f3c46a8247009e 0x22cc3378b670eae 0x4c001812d0a16) (w 0x13e01f88fb12be 0x210a04dc12d02b9 0x26c03685bf09a2 0xb44af88f90a4e)) (q (w 0x25204dc03f11f6 0x1de40a387650092 0x28cc518814f0352 0x20b43cb87f30f0e) (w 0x52024c00d0a42 0x1e0c024884310da 0x1444286888b155a 0x19ac0178233045e))) (q (q (w 0xa2c2d788a111ee 0x346426685990136 0x4b43ab85590f22 0xb4027867b0026) (w 0x565b3803f11f6 0xa3c3c18bb50ef1 0x3c6c4f480f70046 0x1f1c47683ab1166)) (q (w 0x10f443387d910da 0x72c2df84e10876 0x21bc42285c10392 0xdc0968d5b151a) (w 0xb447b8521002a 0x235401f88fb12be 0x143c47f87571f9e 0x8e00980030a16))))) (q (q (q (q (w 0x122c0a584651ce9 0x343c2a583f7008e 0x13342cc849f18be 0x8c16e89cb134e) (w 0x202442285bf0872 0x1484436886f105a 0x140447688f7151a 0x143c47f87571ab6)) (q (w 0xc09686e90be2 0x5401b895f0026 0x8e01f88fb005a 0x269c67585990135) (w 0x1d5c011800305ba 0xb9c445402f8026 0xc9c12387f90132 0x21b43e3802f1166))) (q (q (w 0x23b446a88a1151a 0x1d5c7e780831ab6 0x4c001812d0a16 0x5401b803f11f6) (w 0x565b380230cf2 0x1b8c012839f1ec1 0x87400187468047 0x1265e883d2805f)) (q (w 0x177a027c39b1e25 0x32dc30c81f51a66 0x39c7288f3706be 0x9543708a37050e) (w 0x4dc0cf40958cc2 0x176422c82008133 0x26411c87330bc2 0x277c33086e11a26)))) (q (q (q (w 0x67c0818ed28137 0x39c1cd8d311372 0x26c51b8287012a 0x418204ac25513be) (w 0x11242ed409b843e 0x32b40e183d08147 0xc25884b30aa2 0x2ce29985af0cf2)) (q (w 0x33e2fd90cb0549 0xb942d9888502e5 0x257c0168b9681a3 0xc19c8ab7153e) (w 0x237c20d40f78cf6 0x128406684e4822b 0x200c43c880909e6 0x13bc24f411790ee))) (q (q (w 0x7244994127880a 0x1704128843f0876 0x14441f88530b7e 0x209c84d882904a6) (w 0x151c45c8bcb144a 0xd2a028c4d5006e 0x10d2095c6df067e 0x384092412d8b5e)) (q (w 0x5361958b70826b 0x23840aa89211165 0x2b1447b86e90106 0x53e235849b1ab6) (w 0x114c3ab87f71189 0x248426c801511c2 0x23dc33c888b1166 0x38942358d5b158a)))))))) (w 0x1538936 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7018530801072249304745870564171795),(1,247),(2,89620802142363),(3,107212988186779),(5,959373385405841557),(9,12885925983),(10,1024095),(11,217708402933788),(14,16913244333),(16,31608652914097814383393942521098142817010221023253),(17,77077654918930103683768474),(22,1917039),(23,1148555359906414767),(26,130307900358885),(27,1736821),(28,106663500800149),(29,116011497177237),(30,5192928284428645743147011588710583),(31,15771607135),(32,116011497177239),(33,116011497177243),(34,63475763668198435427893396),(36,633883637795502614265554337952),(37,229256563482677),(38,3434450887645073420954227084472931512695930908),(39,9408911463508352622755),(40,2609475777585336514696047192461165662260592665),(42,4665271159877837564658090586333225),(43,14314907603774008893458),(44,2743242137651021501027802663144721432974237790),(45,231462902989012),(46,140754602934383),(47,959373384130699413),(48,77077765815597019365286041),(49,959373384130732181),(50,864761505722589209),(51,619039843558341050225277698216),(54,958539),(55,572015983528304728),(56,16980074677),(57,954879131560116373),(63,121510263480489),(64,140203504623791),(65,140203102052521),(67,873798943896756375),(68,89620802109591),(69,107214598766743),(71,9371810780640545595444),(73,9408979019155050914018),(74,23478213737685612855210422726860150151050310303912),(76,1035923583082487973),(77,100067035119783),(78,77682892790171088945864873),(80,9408663735837871579197),(81,71939794188732402624905386),(82,230906032807998),(83,12618608874397387964504),(84,38690312182580455229693977),(85,1040448624193347737),(86,475423987409061021187544932377),(89,69823915686945422770102440),(90,292766414929125401),(93,140203505017001),(95,873801142919995547),(96,873801142920011931),(97,1148547663124029642),(98,76472712510875411835805852),(99,58035080926042200887640168),(100,70377267847193),(101,9408897950513266147496),(103,4847966368105017634099689868443736),(104,636371004071352799089283842184),(108,1067482319739986133),(113,74357940975879485113516219),(121,8671005668466027520170),(122,864791196094103609),(123,314456301990118831771360430969916477866006),(124,1153061707239088311),(129,10470252695),(134,619040749404038425371928182938),(136,8671001154970526761116),(137,1044962121438879927),(138,334878395128919894864156781849309978230935),(139,115759148756123968336470045),(143,626472017819369271591794286744),(144,609140252511311752543447040163),(147,12544308443210513555533),(149,1153060605781303479),(150,8620633221804286760899963177476121),(151,1751932143837470759),(152,8458651206667466351385155134341155),(154,105563922038933),(157,475423987409169111976648335398),(158,1139545960152047797),(160,15302295669),(162,209472401866846),(163,2877989338365145849879),(164,626473226302458039396640243895),(166,314474551788383930695167729708),(167,77075256576459001402400793),(168,12684845207),(169,9408650209096272683093),(170,9298190454025400787113),(172,9076852032693327028405),(175,77078245430941285472493737),(176,1491063),(178,164382223220766),(179,69823878757409784419655832),(182,340323245631291266315044455527523338846376),(189,9408979013654875119784),(192,531481384569872409),(193,76775276002671545321209974),(194,16980074548),(195,9408897948861582450856),(196,4722938504351134343230),(198,1108013067185496227),(199,1107988324952694953),(200,1108014716452987049),(209,574473698252265855907775398024),(211,1153061707843354811),(214,68915487143608197233524798),(215,463906499438387225),(216,1391648021737144345),(217,869297544702107805),(219,631424986902352946211369566371),(220,127008090022057),(222,8560118005452542083121),(223,103366375415972),(225,1098981675453816980),(232,70730646769477212460449845),(233,619041353202865443284259807396),(234,1058448729051619482),(237,77078356106904328266588341),(244,1342104578082299938),(246,105561639608375),(247,14564368408),(248,12886352043),(249,1144028117692047542),(252,71939646596757716448125064),(253,105565801291950),(255,75566534736084739538108586),(259,1040457422299635881),(260,15680308988283521376303),(262,1148548761762881719),(264,69823915646399280080822425),(266,75565464631252238319632554),(267,210015311880302),(268,140754602672239),(269,77378373745326615359168672),(274,2832534963458777038849319417614613948122153130),(280,1896144101285724328),(282,13577380159482652794925),(284,104465887043750),(285,1098977826223448212),(286,75566497675943613354492063),(294,218257487749171),(295,75566571647587285265301674),(300,9224241336049013792938),(301,37886405701054164392597649698754846773),(303,909835989534859443),(307,16913301621),(309,1026926280237293632),(310,475419754692871775993821847577),(312,17047535727),(314,1153055660596273335),(315,1153060609204248805),(317,5192928283521397904049634763292855),(320,9335110963770651222184),(322,9445881510653232668865),(324,619039843521447547234048868504),(325,1148552060901793961),(328,4746653354684885629130135128834113),(329,4722938497203838656553),(330,1396151622304178207),(333,628949104905095597822871683231),(336,128658498314351),(338,855785096552431766),(342,125908377051289),(352,9076626847212990914712),(357,76473634987717077463875762),(359,1040437629345521833),(361,9408879935012157595801),(364,7084387493900918177880),(365,626468692793727478442363379880),(379,631423173181546101043633881251),(390,855787295844155546),(393,628949711360505982621081591977),(398,604181238061297200780279193762),(399,427414925750045396263407443350053695242258),(402,990910679572709445),(404,114852675801898520173568045),(411,3800484176835083935785),(413,139103590424745),(418,633902378359595169533687972022),(422,38690312232144790410879017),(424,140200686084277),(425,9445881521098928734398),(427,633901773896676369865668985020),(428,633901773416957429610569990296),(429,77380255502397508345462937),(430,3187019),(432,140203504943297),(437,69520318997319581516685364),(440,77682855666969668750311483),(443,340323245631306123408904614003170975383706),(445,77380476854310947268239528),(446,631423775910268285355168153752),(454,113262651236535),(455,729670011522867349),(462,1148534466165514392),(464,105014300475547),(465,9408663735840623845528),(466,75566534713559593233326251),(467,59489240630730361844751024475515314226),(468,1878065923584966706),(470,604181238061297200780279038105),(471,3837386691975584612390),(474,332146830705148424105986920262608525918293),(476,1071983720276615337),(477,1022438076189417620),(478,196828018278510),(479,9003002016999425720468),(482,4665481626611654494922750465073301),(484,139103053717676),(485,210015311880295),(492,77380587377133459514654880),(494,57491585504429792490599876843513487378),(495,1540295951196553295),(513,36876517584258142478704665),(519,1153056760107802793),(521,130307430449349),(523,4990076947363703154724292097540165),(524,28991905871),(534,9335110974218427859112),(535,5132053815495553325479332152828057),(536,609140252474404743700266131643),(537,74357940975877835846074555),(538,70620227353021019451169398495469969433),(539,344406634034352433210123513855609042067639),(544,1603336998385721385),(552,5152306508794388547875523850567739),(553,7822230218754969272375),(565,1024123),(566,8449568153646822359188),(568,1058472918575931561),(569,36876517638324430972928050),(570,38690312223134294970163255),(571,7010605014608973611157),(573,9408979025752254890190),(574,70730646769483812617273460),(584,31905163743090203600529289819236188254),(588,14228807843),(590,9445877019147158691946),(598,316950433490340228424553373716),(612,569521333927353424921450283063),(622,1532027),(636,1531292598688981069),(637,316951038064047621811873497148),(642,139654017663206),(644,77380587606845081278644392),(649,77078245480483631293259931),(650,576530579479789647),(651,2080991),(664,8449568153646956716201),(676,15301845109),(678,316950433490394291412163592228),(679,31435797993686594795249700),(680,1099008066954502340),(681,1612358492500041798),(682,70428378623756191166537896),(685,15906660549),(686,4685954937063872331846),(691,32341643664036842998800407),(694,75566940623001154625929367),(697,13208364209916567019555),(699,66498779238544706291056793),(701,855786745887121574),(705,13208440772759499882534),(706,70730572982507517779066984),(712,626473226745197914863787475112),(714,604186376143618027993171329179),(725,454910295165706265),(726,1376361),(728,9224471042171675664547),(733,628949106528620769134520156362),(749,1071986469458493610),(750,314471831225602389870454898724),(761,9335124487216333217962),(762,210571913494622),(769,16912908405),(776,115461713796971191161700446),(784,38690312182605197462782014),(787,628947897529000667961380946118),(792,1153056759906377881),(798,619041959399953867500881748130),(801,42540468488669916706724356059891671081),(810,73753219712565500490260628),(811,1044962121438879913),(837,73752924524118577769783452),(844,15435898921),(845,8560320691626841645225),(851,77380587633871625704145052),(853,302092432050386836515969228825),(865,13208922725540600545318),(866,1153055660528967833),(868,77078245219249010892988589),(871,316951037805757171035387019326),(874,15385116046008651669554),(875,292186191874411121033764888629),(894,1139516821349032104),(895,4650037520059665097092297033055673777992171605),(896,9224435015573143109795),(900,75566018042581648525205658),(907,58830785069081),(909,76773431130070602094641211),(913,14093889002892771967038),(914,140751985377459),(924,6641512465362020114487),(925,1603350193733673045),(930,217708537167902),(935,9408695264337355686042),(936,2474746156023767941341239402995753),(946,218257487577106),(947,220456510832658),(949,4722938508747704279110),(950,604180029024783603213383516313),(951,623997346445266223230250295493),(952,3481897),(953,3514709),(954,3547457),(955,8670839013837727244442),(956,213310356422684),(958,15643388478539210440754),(959,15532708014096953131058),(962,140203773485214),(965,12655015938598263078962),(968,140203303379125),(969,2804202369217804386331),(970,302093037177397448183091085362),(972,3514649),(973,3547417),(976,3514711),(980,123),(983,75566645434563581378576554),(986,3449129),(987,114855037250853983889555548),(988,1053967669345550504),(992,1148521271623344298),(994,3416373),(995,3449141),(997,54407270075700076314296370),(1000,3449143),(1003,3547447),(1005,3416379),(1010,576530577197875222),(1013,15705055343),(1015,3383643),(1016,316951037805685090348987490345),(1018,3481929),(1021,13134536690777977167913),(1023,1153061709118292126),(1024,3137883),(1025,3416411),(1027,3416405),(1028,3449173),(1030,106115422920868),(1031,4665479153754111762050819270565941),(1033,3449175),(1035,15385134061507276718130),(1037,1040435979809480854),(1038,69823066997088299727077529),(1041,463926293265350741),(1042,31133566367625808347283497),(1045,3416421),(1046,3449189),(1051,3449191),(1052,3481959),(1054,623987069653349679364358611097),(1055,3383659),(1056,3416427),(1059,4612235513111626817577),(1060,9224480046622218535074),(1063,3481969),(1064,1153056759906574505),(1066,9371999958213174616116),(1068,1153060608197492923),(1070,96718788228420168709496873),(1071,11363649248705535975465),(1072,604183654732200676539210416276),(1074,9002984002600916377748),(1077,623997346445266223230250221770),(1081,4722938500502440648745),(1082,38690238368582562694471721),(1086,140204713033918),(1091,1139536614102032565),(1098,9372081023009688846360),(1107,9298194933433087549480),(1108,560815418079798593382780058867313660436578),(1109,139103590588597),(1118,77380587633871627247853749),(1124,93698835389612163937067126),(1126,9335110974218427859130),(1127,93701122785877303921459262),(1128,8006846301925039898773),(1131,5071211541165391938671268708393109),(1132,8707921670211926048931),(1133,1040432131384565912),(1135,9076676386809898647704),(1140,1148557009711071448),(1141,9076838540038802890918),(1146,66799940656189649328455816),(1154,138553767395445),(1155,128658296316003),(1157,77380587633858431631794363),(1160,1040448624126238873),(1161,9445881512852389896375),(1162,73752924578172770226561172),(1163,9335110974768318029992),(1164,9224444023324234260675),(1165,959372285894140040),(1166,215509513912350),(1167,38552297681425853346640671862313779362),(1169,24025849959),(1170,14020102025496744173621),(1171,14094456515274524852283),(1172,70126220825224439517225110),(1173,74356538834153958014361750),(1174,9335178530961013514428),(1175,139104127639708),(1176,3383607),(1177,2804202360970796040210),(1178,1108013065977733273),(1179,115761731597579146375454838),(1181,75566645434563579096678556),(1184,13020651699),(1185,76473782570673566584815779),(1186,11437553318590417354777),(1187,3481957),(1188,9445872513900344877259),(1189,9445872510601206137019),(1190,9445872510601206079675),(1191,139101912670395),(1192,71335072983970160288563362),(1193,316951037953259042938395467798),(1194,1139541013624758459),(1195,35667591787179106110185492),(1196,9408938485109069856946),(1197,77380661366775036589334682),(1199,1917051),(1200,1711437685778292789),(1201,74357498236005668038893726),(1202,126035018231867611478941731),(1203,13355992209000575574090),(1206,13355992209000575574058),(1207,1071985917487964323),(1208,131404995608734),(1211,76171551079744411008540867),(1212,76171551066228664860909738),(1214,188025011896390),(1216,3383655),(1217,9076856557184413384862),(1218,100617462005910),(1220,3137879),(1221,6936791016167085154457),(1223,140752992379096),(1225,1139545961225789623),(1226,3383679),(1227,3948058131074296225833),(1229,77078356093389679953068210),(1230,10403119255),(1231,1139545960152047800),(1233,9076667383459068944534),(1235,1153056760107901109),(1236,1153056758832832665),(1237,3416445),(1240,1153055660529164457),(1243,302093036697795597120659955753),(1244,104465887043734),(1245,71335183677961896317067420),(1246,9076667381809868628118),(1247,127247854914344955606188087),(1249,1148521271623344282),(1251,8707921675711229157559),(1252,115763059628005978446479415),(1254,21270000853023623231395072899421700132),(1256,113262516822174),(1257,9445881521098727342287),(1258,210015311880254),(1259,21270224100671354684668300109944381481),(1260,20273120547286420528810988784975274025),(1262,1148524020133961878),(1264,2596462901704984106054075324022852),(1267,71939794188723605458084010),(1270,9335151508813493272732),(1273,1333101226581327897),(1274,3383639),(1275,633901773896676367116420161729),(1277,115457138711704185023766583),(1278,77380329352425850321666241),(1279,14130782491041197883452),(1283,959366788336124057),(1284,12618527793109743157318),(1285,75566866795495213799760050),(1286,14056968488200189001778),(1288,126459139391593),(1291,15302197353),(1294,1108013065977651353),(1295,70126220802705891154796680),(1296,188023401332824),(1297,1108013067185840294),(1299,93698835389612162259271702),(1301,73753035317167513018892452),(1302,1139527815861174425),(1306,13208440772759567261734),(1308,9445881514501657313467),(1310,1148524020133961894),(1311,9076667381809868628134),(1312,94905178124558541550665747),(1313,3468370724814762450969),(1315,13577380159482652794921),(1316,1540282755513245721),(1317,7859263334439393239193),(1318,127008090005673),(1319,89464347867014655371427848),(1320,292188911588520834529590034500),(1321,302092432050242703735438852121),(1322,9002984002601856041117),(1323,569498361975358789462149349431),(1324,1126026914664194211),(1325,945824577910340333719836385335),(1326,250093509754444113242552156201),(1327,576530578204827686),(1329,1711436584656052283),(1330,314473645684265486637397852198),(1332,36876591411788274305744937),(1333,619042261631404247767808622746),(1334,302093036697795611966013349938),(1335,1558330691409395804),(1336,93091568047718511887687716),(1338,316951038064038611314084118583),(1339,2596462903820678117891665929404476),(1340,23386847581884973956710693017537388505053538959385),(1342,139104060186811),(1345,9408947485158545563773),(1347,1711438235534524508),(1348,13171551799207831363678),(1350,14020102025498824892508),(1351,130307833233565),(1353,316951037953367154071081517126),(1356,77380661434362020241457311),(1359,74357940975877835846017205),(1360,74357940975879485113458866),(1363,75566497806546353012359327),(1368,9224412494276874133685),(1371,73752998414688659489358005),(1372,21270183535852146717069002633824870422),(1373,76171329619724239862595780),(1374,1148552059895161016),(1375,115461787295717110116696126),(1377,1108011416911618217),(1378,38690238463181247029641301),(1379,1603345245931348036),(1380,14020102026598940573788),(1382,140204713033950),(1384,102266796671027),(1386,11438017259179817222312),(1387,5111786248175313583494465213104277),(1389,1076488965346123938),(1390,84631005875380363850858516),(1391,38689684993305039520309289),(1395,17047142519),(1396,7748355893791789491427077635620958),(1399,75566645434563581378683050),(1404,140752857784489),(1405,10805797016),(1406,1108011416911544489),(1407,1058450378654703779),(1409,210563389702169),(1411,125356406562981),(1414,9224227824150619938979),(1416,111528129797956641816952894),(1418,14020102026598940573756),(1419,633902378359595177780964761774),(1420,604184865318429929681886445735),(1424,1884279),(1425,1139545961225789621),(1426,75566645439072129009705165),(1427,77380587633871627314954444),(1428,9335110951675620638893),(1430,75566018042582198885171357),(1431,75566866809008213181898957),(1432,1153061708312854715),(1434,633895727164397243246023319712),(1435,140751784042649),(1436,1135019818925662388),(1437,1040435980078080169),(1438,9076870068535266164931),(1442,75566940623006104508981426),(1443,73752592523266994365243547),(1445,14093889002891697938487),(1447,1630370142498906186),(1449,188022797033497),(1450,927847638929727662),(1451,8338932739496235008195),(1456,7859182271295569412253),(1459,2080863),(1461,98966449619093),(1462,1736793),(1465,115759148765143262889959477),(1467,1031441426213814467),(1468,609136019573626447385972768918),(1469,9408979023551754862744),(1470,9445872510601206137025),(1471,1153055660596191385),(1473,130857387729094),(1474,126035202699298451493445685),(1475,9076843046387410550950),(1476,131405465313438),(1477,99135754527522178591957017),(1479,96718788228421268221108265),(1481,3137857),(1483,4722938507099913256982),(1484,40878710352803456243501418456175509672),(1486,76473561160206736711909562),(1489,1878068121131630618),(1490,15436079215),(1494,15680200892544266444841),(1499,127243944051482240653746226),(1505,945856920660556790315524997182),(1507,216060813664274),(1510,1071983720075411622),(1515,12618104422856315281427),(1519,75566940623006104307589283),(1520,75566940623006104307556515),(1523,626473226413129483444362313896),(1525,11806488200064876847145),(1526,65289078637663483025604744),(1528,16442490964),(1529,21270183535844287518604845882366173204),(1534,1540295949652877334),(1539,990910679573102740),(1541,9224227823600260194458),(1543,9224218816401206755482),(1544,139101912670389),(1545,3800349060048760324114),(1547,14020102025499227201589),(1548,959370086871089305),(1550,130307900350620),(1552,16040845470),(1553,77380661420849020792193182),(1557,76774427362368863667134614),(1559,1153056758832636057),(1560,140203706032315),(1561,213861790408722),(1563,107598678058756990325563427),(1566,1711438235534524476),(1572,589329887152247247434874732706),(1575,1099005317168431273),(1577,14094366385004170100798),(1579,9372022455321329320094),(1580,619041354937053067384743846050),(1581,8449599696438547734707),(1583,1531292598688981012),(1585,1540282755311919129),(1588,58035080745898214517678139),(1590,37783433363964284818071593),(1591,609136019352261012152649007254),(1596,188025011896342),(1597,9076653868811560468503),(1598,93696104703966975753502742),(1599,1153061708111863998),(1601,68915708509054978382643348),(1602,1148547113099509926),(1603,8781708652005060698278),(1606,1130506872912519316),(1608,13826089157),(1609,14093889002893577470062),(1612,9224367436838580076701),(1617,1148557008704118959),(1619,9335124487216131555484),(1620,77380587633871626845200571),(1621,4990044759108997645812251011334302),(1622,15906611389),(1624,4058752127208774156313),(1625,37783212003035400303501353),(1628,1044961019980849315),(1629,112162871140533),(1630,1139548160517480629),(1631,1062978718233223331),(1632,4036784733249144069298292252220614951111057506),(1634,8634031054495238889522),(1637,619027450555939877247706792103),(1638,4722938503800572854322),(1639,1873549127938662425),(1642,125359560949957),(1645,174245343525700793161444583408278096805958),(1646,14646948997100780822546),(1652,14130782489941484732501),(1653,140752992379064),(1654,9445881521098123124919),(1658,574473093789347045242760929416),(1661,1026915284316119205),(1662,69290958643848675800669308999021953125),(1664,878300893853974677),(1668,9076653869361651851427),(1669,15385039471619571621956),(1670,75566645439072129009541283),(1672,1058449279075770522),(1676,140202028310681),(1677,127008962707640),(1679,93696437024588977114882086),(1680,77078024051996352979624114),(1683,11806479192865622122537),(1685,9003056068993060732965),(1687,810737553594581141),(1688,1148520721666203814),(1692,75566940623002805906923683),(1694,11363757335096324431908),(1695,93696437024585678647124006),(1701,77380661420849021597524143),(1703,1076482920313839767),(1704,619039539887923000384047759510),(1705,5111786248175313583494465213120661),(1706,302093037177437986078302191666),(1707,35667591805199002915881010),(1708,2007164),(1709,14228103261),(1713,2007092),(1714,2576168112700939595334878958698546),(1715,4746653368586056810661176993890342),(1719,107212988154007),(1724,619041354937035039793302831266),(1725,17047715963),(1727,70126220825230486764150952),(1737,1067477920552427668),(1739,77380587606841781602705577),(1740,73751264213560904666824856),(1742,1026924630970245282),(1744,16442687588),(1746,125356406186101),(1749,9408879925118163730598),(1753,76473265985269513026232484),(1754,112163139592379),(1759,77682892826165798889537686),(1761,1148557009576534203),(1763,139103993241793),(1765,37782879921084937269583913),(1766,9335160511064274591922),(1769,77380329289373803049451673),(1771,8539196535569588030687157965742130),(1773,8523224525002509721750),(1775,77380661420849021798850719),(1777,1148544910854889647),(1780,97318457376933),(1782,70124781916130796891324552),(1785,131407411994782),(1787,348491517940618168620642677552338949226649),(1788,73752592523266994365210775),(1789,140201558532279),(1791,633902378470293668717903184065),(1793,13020618931),(1794,860287595661549730),(1802,8377598320535295363263108856897570),(1803,127007754477737),(1808,9224214307853038772375),(1809,15436529783),(1810,14228324441),(1812,17047535735),(1813,17046708349),(1814,128658297356387),(1816,959372836052836505),(1818,108207494967689074350817380),(1821,1053968770869780564),(1825,9224435015574619676847),(1826,14094348370605660651582),(1828,140201558532283),(1829,911192784770064315606706749540),(1830,138551351058559),(1831,139654889734273),(1833,17047715969),(1836,604183655064251078714504528020),(1838,9002839870919159349396),(1841,1612417324895699008),(1843,17047224449),(1844,108207494967663788334956648),(1847,8781650092016168157382),(1852,9002835366218879410324),(1860,1058470717337813140),(1861,8707921672961711890605),(1865,9002880406064584867988),(1868,633902378359595184929468055738),(1869,5152351081587569096297995543396522),(1870,1711470125062815869),(1872,139654017630367),(1874,9224435015574619766959),(1875,106663500767381),(1876,10200997911),(1880,103371643763927925593407543),(1881,13208904649568903037026),(1885,106663500800151),(1890,16913006721),(1891,115461049885321873817813086),(1892,12080619637),(1897,1058450378587398298),(1898,8486367065098930667583),(1899,945856920660556790315524997214),(1900,579410950118638065931195482165),(1901,1153061709118423230),(1903,9335110958272690364570),(1905,76773431130070602698620987),(1908,77078245471472032650027189),(1909,8597052037542956105888),(1910,9224471042171675828387),(1913,73752629430267590873817236),(1915,1612349146718330918),(1917,113262516986039),(1918,7748449979048163909749913731121246),(1922,873798943896707223),(1923,38690312232146442497114174),(1926,107599010113662765448470569),(1929,1071985916682657955),(1930,2596462901704984065516178703310901),(1931,12483723315),(1932,9076856556085707235506),(1934,9224218816401005469850),(1935,75566645434563580237725866),(1937,71032730672951778725888163),(1938,1062978718837366954),(1939,15385134057108626251850),(1940,55617340003330373889319048),(1941,126456052408487),(1945,12618608899682665742424),(1948,131407344877727),(1949,1035953270701187124),(1951,626473226745193409064532934813),(1957,9371999958215322099796),(1958,5071211538445124444651609642148008),(1960,609136019352261012152649007127),(1962,1135037413527888044),(1965,911192784770118380793675759668),(1967,4990076947363703154724292097540262),(1968,619040748813742612264443461786),(1969,139653413634173),(1970,139654890045668),(1971,127007888580761),(1975,67103537305263849730162838),(1978,1153055660529459353),(1979,633902378470226107574183706792),(1980,1148552060968902840),(1981,11275149415),(1992,7748462356936698512759575291019358),(1993,609136019573621941037566279830),(1998,1031436477404717209),(2000,138554371817629),(2002,810740296265965623),(2005,77078097640791172657258659),(2010,9298226471827102138524),(2012,1067478468093345957),(2013,1026924630970269861),(2014,911193388347350253501999259713),(2015,4746653357705724434129514018635814),(2016,15436415081),(2017,195728775086292),(2018,8486533698288767803528),(2021,138554371768477),(2022,9372081023009689075764),(2023,9445881518899099869371),(2024,1108011416911421593),(2029,316951038064047621812947484734),(2031,2974039),(2033,1067478468093321378),(2035,9298226494917047722164),(2037,13577380159482585686057),(2038,13355992209000575590442),(2045,139102986444987),(2046,1139544861647052969),(2047,1139537712271311035),(2049,93698835389612161654833190),(2050,70126147164355531113824418),(2054,5608233583505947680821),(2058,8560329705972250853545),(2059,9224444022774008684714),(2061,1715923140980695065),(2063,316950433490389787814549749828),(2064,73752444949314404420427934),(2065,1108011416710095001),(2069,574474000778877679640929181832),(2070,9224471042171541577891),(2071,9224471042171541610659),(2080,196827883094119),(2081,1148518522038804630),(2083,631420149132809441467375648930),(2086,188031925125214),(2087,1603410125506642088),(2089,36876185556371766163947561),(2090,302092432050386836516707459127),(2091,105565600006207),(2092,15302557765),(2099,116556823519335),(2100,1153056760040693929),(2101,9445881521098123075767),(2105,14295916706),(2106,107214598815895),(2109,909835989534924979),(2110,14966964375),(2112,1058472918307455145),(2114,1153055660529090729),(2118,16913170525),(2122,42208059943998700112592529993692856474),(2123,77378373745326615627628704),(2125,3837377684775927193620),(2126,14093884496544902529086),(2127,1396221450084860056),(2132,70126220964843724479987874),(2134,9335124487216131694765),(2135,103669742715787666444828694),(2136,103669890568996971142897717),(2137,9408708773487305867414),(2139,130305014243502),(2140,9076843046387611910310),(2144,626469297330428751907319619737),(2152,14093884494345342033979),(2153,9224480048271418892451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1835613 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e20adc49b0739 0x318c0d78815025a 0x1bc2096c6790006 0xb340508d1b028a) (w 0x136400a812d118a 0x56c47088a1006e 0x23dc445814f02a6 0x38942358d5b158a)) (q (w 0xbb401040a18936 0x1e7c3fe81e71af2 0xbdc3708535006a 0x23ec3b3876507ba) (w 0x4c401880cd0872 0xffc27284e31246 0x200c41c83f707f2 0x255c408881514a2))) (q (q (w 0x23e45108693083a 0x33ac5b680150b32 0x19e43ab8f791ab6 0xb9c235866d0936) (w 0x1d941ae80008043 0xfe406980170ef2 0x13e424f86f1151a 0x19b440389ab1006)) (q (w 0x34e83388f88003 0x17ec5c184150ed5 0x419c47c8ce9042e 0x13c4235849b16da) (w 0x2db4562412d8e96 0x126c096813191ee 0x4b63a584f108d6 0x3b1409680a111fd)))) (q (q (q (w 0xccc00040a18dd2 0x26ac37f86f10a56 0x288434989571022 0x2cba000c4f10cda) (w 0x23ec3718f9d0c26 0x1ba47628a8d0f6e 0x291a0a2c5af0cfa 0xfdc2a88061005a)) (q (w 0x21bc404884f093e 0x23e42d7814510da 0x16b45b680150002 0x19b424d81551142) (w 0x4b447f84f108d6 0x19f447086e91d8a 0x126c09880a105c6 0x1ba476284f108d6))) (q (q (w 0x228405d88f88003 0x23dc7e188470e76 0x34f2030c46b0936 0x127c46283f71a56) (w 0xc7e882d3099a 0x14cc2d786790cda 0x2db420b849e8263 0x16bc33c849b0006)) (q (w 0x13c433681310a66 0x1843e388090142 0x3b14492886d105a 0x238400088b30dd2) (w 0x4132030c12d11fe 0x24944368813002a 0x22cc3748ec50936 0x208a030c06111c2))))) (q (q (q (q (w 0x403040a1802a 0x18609688fe8003 0x11ac33683270de9 0x26f42438d4e8263) (w 0xc16880f9147e 0x1ce20a2cc310eae 0x5147e788c50a16 0x2024436813111aa)) (q (w 0x1843ab8d5b18be 0x126c71280010006 0x14e445805304d2 0x126c096839d11fd) (w 0x14e02988b30002 0x126c47c8d5b0141 0x1dcc846849e8143 0x1ba482c8fc31062))) (q (q (w 0x4c624d8b6d0cda 0x4c4010c02100c1 0x14a030c0530002 0x6da010c0010042) (w 0x1a5c2618cab082a 0x14ec46288111bbe 0x16cc6fb8d0b0c26 0x3de45b680150142)) (q (w 0x23dc82c805305ce 0xd8424d8d5b0042 0x23fc3ab86e11a96 0x1840018001025a) (w 0x202c5d688a08003 0x2db4050849f0176 0x4b447f80011ac6 0x18433685a71ab6)))) (q (q (q (w 0x126c010905911ee 0x168c01682908003 0x231447c86951142 0xc406680b88043) (w 0x14e2d88e048063 0x784030c3a10629 0x10e465f40a195fe 0x175c85b81c4819b)) (q (w 0xc5cc412d8c7a 0x25f2098c5330b5e 0x2454071414f9312 0x2bfc59c870082a7) (w 0x2ba20aac6e503c2 0x1c6c025831310ee 0x19bc134800305da 0x23fc36386e91c9e))) (q (q (w 0x141c06f870882b7 0x2b5c25d84bd08be 0x10ec27784e282bb 0x1a846118cec82d7) (w 0x11043fd879282e7 0x67626c813c82ff 0xc720d0c34508f5 0x27b20d4d0730d12)) (q (w 0x12045c441b58d02 0x6de2ef85d91d42 0x2c0e0c6551919 0x233a0e5c6851972) (w 0x219c3e889950e42 0x447e41d790da 0x78e1318f2283bb 0xaba0f3c6871541)))))) (q (q (q (q (q (w 0x89c0ea830f02a2 0x40a0f5c25d0446 0x1b7c18783170692 0xa94351809883eb) (w 0x366407e80251256 0xb1c12a838d079e 0x56408187768133 0x5661c289a30366)) (q (w 0xc5a0d9c38716a9 0x80612e821502a2 0x15c40b1827f077d 0x58e3448cbb081a) (w 0x14f46fd84230b2d 0x42c0b9420b8d3e 0x1b6c1c887552166 0x8e083802282e7))) (q (q (w 0x3b4c08380dd0009 0x13fc062420f95fe 0x79e12b81e6818b 0x19fc36d87551bfd) (w 0x19fc36d875513ee 0x1a7c4e98b168427 0x87636d87551946 0x88e4f381d90791)) (q (w 0x1c0c11142278e2a 0x205a111c681129a 0x3432116cc130492 0xcbc137422f8a86) (w 0x1a542cd8cc48467 0x23dc45988f9048a 0x166c61785848493 0xc47b88f9035a)))) (q (q (q (w 0x2122129ce2d12be 0xc6978d010a8a 0xd94129824884c3 0x41ac0d38edb118a) (w 0x1b7c3a988591296 0x92627680710cee 0x8b2131c28d04a5 0x9ac2cd85530ae6)) (q (w 0xe0476a808f11c6 0x38b4131837306fe 0x324c43c883710ee 0xb43688e67051a) (w 0x1efa047c8ff0d22 0x4a46b281e9049a 0x3c1c4b6854b087e 0x62434886d10a42))) (q (q (w 0x4a647d862d11ee 0x4a450b86c51191 0x2104427808f03da 0x21dc43d882d0fa2) (w 0xa343488c9310f2 0xb447f86d11cce 0xb5450b408f96ce 0x4a600185990d76)) (q (w 0x41ca0f4c23110f1 0x152c25f814b1e52 0xb5471682611c6a 0x23ec0c481e902ce) (w 0x20dc41688ff001e 0x399c316822b10f2 0x8ae43d884f005a 0xb447f8e670e46))))) (q (q (q (q (w 0x98468483be845b 0x8c6001816705aa 0x8c4131c1e9042d 0x2cdc094822d06ca) (w 0x2d9c04788c504ba 0x1c34485802d151e 0x19dc36f82ed1296 0x13b47fd8e6700e2)) (q (w 0x399c10b408f91fe 0xe3a116c02d11fe 0xfdc18a8c070742 0x19cc4f081c70732) (w 0x38d445985c11982 0x3d9c26b8e2d1c52 0x3fec73380710dbe 0x2a3c016825d11fe))) (q (q (w 0x8aa0e3cb670e0a 0x19cc4f0836507ee 0x38a471a88b31982 0x23ec0e381671c5a) (w 0x21dc0f488371082 0x2a3c5b3822d10f2 0x399c03886770dbe 0x97447f86d11ff6)) (q (w 0xc944f041c7805a 0x38d445986b10ce6 0x59c67a8e2904c2 0x98616a88ff001e) (w 0x278421c83f708c9 0x38d445985bf0ce6 0x9847b38e2d1c52 0x18ac5b381fb0916)))) (q (q (q (w 0x2104427818f11f6 0x21dc43d81e9106e 0x399c038800310f2 0xb412e88ff1ff6) (w 0x1c541a4894f068e 0x71c11686770dbe 0x71e47f86d11ff6 0xef2130c47105b5)) (q (w 0x1c7443c8265906e 0x38a45b386d1174a 0x3fec73381c704c2 0x92404788ff09da) (w 0xc3a9803c811f 0xd94118403d8dbe 0x242c54781e90456 0x97403886df0e1a))) (q (q (w 0x3b5c33b8129166e 0x257c47f812b1cce 0x8ae01e8b671c52 0x7dc18a829b000d) (w 0xd1c424870f0a8a 0x8ac1e484ff018a 0x1b7c33b80030256 0x4320fbc03d04ba)) (q (w 0xfcc5378f1d1cde 0x314424854507de 0xc276870709fa 0x145c282825d0dbe) (w 0x1d2476b88771006 0x38a44af88ff03ee 0x12fa086c03d16ce 0xfa40fbc4b911a2))))))) (q (q (q (q (q (q (w 0xc00484951092 0x186030830e8457 0x399a118c8372081 0x4aa124c7490256) (w 0x40540b6412b8eb2 0xc29985af0cce 0x97436f80710cee 0x85c02d887882db)) (q (w 0x228202dc02d0936 0x92402d426b95be 0x126c00088fd02da 0x22cc13588fa80b7) (w 0x34a0b6c8e111ee 0x23b2069c8ff0492 0x9be47e826b8002 0x1d43a487e511fd))) (q (q (w 0x42142668d3106ca 0x6e40c98b3b1bb6 0x9bc33b82d504ba 0x1d4c4a5803c84e7) (w 0x9cc06982798cee 0x33d2139c26f00fe 0xc52141c34703f6 0xa3e2a085cd017e)) (q (w 0x1041f883e717cd 0x1acc2d78c590556 0x164416585350bc6 0x9740018d3904ee) (w 0xa4636f807104e6 0x1b7c79289550629 0xa4413985b6852f 0xc444aa85d68533)))) (q (q (q (w 0x35bc5cb81090bf6 0x1d436886df133a 0x20742f48e6e8537 0x260c6f982a30bae) (w 0xfb41f8829b010a 0x14ec36f825d0082 0x13b4076408596da 0x10e41f884e30086)) (q (w 0x6c1a484930912 0x24bc592801e8087 0x275443b88030086 0x42b45f680730246) (w 0x162c1b2839913a2 0x21415582a90b12 0x23fc5b385170da2 0x1d243a986b30d62))) (q (q (w 0x1b7c038825d0006 0x4424c853b0256 0x204c504404384e6 0x27546438879082a) (w 0x23fc1248b670c2a 0xe5c1cd829f0056 0x175a039c3650732 0x1b7c4a789551292)) (q (w 0x1b7c59686a68537 0x162463d8b96856f 0x1b4415b829b0bf6 0x1cc63f88ff0492) (w 0x14ec00184d90d7a 0x282c021894b16da 0x1ce14c825d0dbe 0xa9c15b85890535))))) (q (q (q (q (w 0xae64a5853b04ba 0xa6c35380e511e9 0x92428b8615010a 0xe5c1cd802b11fe) (w 0x1cc16b82b90732 0x126400880431296 0xc14c8a0b0a76 0x10e36f827304ba)) (q (w 0x1054039c14f13a9 0x18545b6858d0533 0xe6c4b188ff0492 0x10c00183650732) (w 0x214154429b8a76 0x16ac445408584ba 0xb5c45988ed1142 0x92428b88f7010a))) (q (q (w 0x1c413980030e32 0x184c04940858932 0x21447f40938a76 0x974505829b0126) (w 0x21602182910dbe 0x7aa049c49917c1 0x17d439141eb872e 0xe6c47f824916ce)) (q (w 0x3a846b7429b86ca 0x136433388e90082 0x15ec0fa82d70ba2 0x7ac0cf829b055e) (w 0x10c139825d0bf6 0xc36f8093010a 0x3ccc52f88f88083 0x21e4157881302ee)))) (q (q (q (w 0xc5cb871d00ea 0x38a45d286d116da 0x21f447f824916ce 0x9c414d404384ba) (w 0x21402080430736 0x1d4c07c40418522 0x16e02d88fe8087 0x28e402180231841)) (q (w 0x3bb402d87530736 0x16e02086df04ba 0x23b402d803d01a5 0x9ba020c26f0082) (w 0x106020805b8cee 0x78a042ca891e19 0x21447389c71f72 0x22742a3804104d2))) (q (q (w 0x25847ad40858332 0x21dc43d89ab109e 0x282049c74d042e 0x282c7e590731f6a) (w 0x974049802d138e 0x24e37480410cf6 0x24a050c1eb0c51 0x1b445cb40938dca)) (q (w 0x23ec67e88f681a7 0x26e41b2872310ee 0x1b9401680d300ea 0x41a426682890026) (w 0x1d6c35e8b370252 0xc1668e2b02b2 0x23fc020867b04ba 0x7a411641598dd2)))))) (q (q (q (q (q (w 0x238c04288ae83d3 0x1b9429d80931092 0xc009868f03d2 0x4a447f8e4d04ba) (w 0x1d6c59b81670cf6 0x21602081590dd2 0x24e12e86e51415 0x1bbc459833111c1)) (q (w 0x24c3f582628253 0x28fc0cc8e2b20e6 0x56404282cf05a2 0x23fc020867b0006) (w 0x24e2668b96810b 0x1fac68d8e2b00ea 0x23fc36882d1137a 0x1042d781131e32))) (q (q (w 0x23820acc00304ba 0xb42d688a110e6 0x56437488ff1c9a 0x14cc08990151e32) (w 0x97400180850b5e 0xa4c45040858082 0x1ba472688e111f2 0x2143ad8af91f82)) (q (w 0x3e4a0acc6e911fe 0x5647b241eb8006 0x3d8a0acc0850dd2 0x7840db41f5810a) (w 0x1b9406c85351092 0x366020825d0006 0x1b44001809315f9 0x1b0a049ce2b11fe)))) (q (q (q (w 0x547638879106e 0x38ac47f86d11c52 0x36401680931f82 0x26f40bb807503ea) (w 0x2140ac82d1147e 0x112c24440858006 0x1c142f682150926 0x3646d98505084e)) (q (w 0x31400486df10b2 0x145c09f81370332 0xc47e81431b9a 0x24e042804104ba) (w 0x21ec52f884f1f79 0xb47638fbf1ace 0x36650888ff0da2 0x17ec47c80591c95))) (q (q (w 0x2c427584390bc2 0x2bfc68882a3053e 0x21ec4aa8803109e 0x3647c881b710ee) (w 0x2d9c71480931422 0x6640a1813f0316 0x1b4412e800302ee 0x92409586df11fe)) (q (w 0x3b5a02cc08511fa 0x150c0f140939f22 0x5d400c81b481b3 0x5b206cc0d91f76) (w 0x4ac03880d9005a 0x21447e80c50492 0x4de02c804104ba 0x50e47e81c70081))))) (q (q (q (q (w 0x7840478a6f052d 0x1664401814317c2 0x3bec50e8b3710ee 0x145c15382c10126) (w 0x4dc16a8e2916ce 0x23fc368867b0006 0x23f406282490dbe 0x164020825d010a)) (q (w 0xb470b816c811f 0x19ec0478261205e 0x92409586df00e2 0x23e020808511fa) (w 0x3aca049c5af0291 0x4de47d88f90a4e 0x21e441b8e291f82 0xb020a1c8ff1d8e))) (q (q (w 0x52600182d52046 0x17ca0a1c02d0285 0x50c0f080f30142 0x250c5b380930292) (w 0x2402c808f0a72 0x1b44020825d0006 0x23f412486df11fe 0x20dc09b4059810a)) (q (w 0x2d9c7148ec710f2 0xb412488ff0da2 0x14cc7e090731e32 0xc12e80591092) (w 0x21447e86df0082 0x23e42d08a34811f 0x20dc6f688fb02ee 0x408c2da8879001e)))) (q (q (q (w 0x23c76382d5031e 0x4ac47f86d116ce 0x1b7c42485330492 0x10402c90731e32) (w 0x21447e800304ba 0x8140e98240811f 0xd1c36f85eb03b2 0xfa408684b88127)) (q (w 0x41cc33d80a18a8a 0x104001825d1092 0x17ec13240f38dbe 0xbec722901710f2) (w 0x50e0da81eb06ca 0x2dac0318ea703aa 0x24c1e484bb0972 0x16dc50e80f3168a))) (q (q (w 0x19ec12e800302e2 0x1b7c03888ff0da2 0x10483982490256 0x21447e8059011e) (w 0x18c75381428127 0x63c83984bb0972 0x1b7c001825d168a 0x10da079c0410cf6)) (q (w 0x3cc27e870319aa 0x212412488ff0da2 0x16404786df04ba 0xb5435e808511fa) (w 0x10433d80030126 0x2124839867b0142 0x104001825d00b2 0x23c04288fd0dbe)))))))) (q (q (q (q (q (q (q (w 0x8ac1a48f3e8127 0x1c433d8545021a 0x104001825d1092 0x63c14140a18dbe) (w 0x3ce09580710006 0x17ec221845b0911 0x34c0ea802b097e 0x1d44ce80871d4e)) (q (w 0x23fc4a780f318de 0x145c26690730492 0x1ac435a84d7001e 0x2845a28427129a) (w 0x19ec36f800304ba 0x21447e8059011e 0x12fa049c0410126 0x6d438a80630ab6))) (q (q (w 0x2d1442490730126 0x97402c808f0142 0x21447e86df0006 0x1392049c0410cf6) (w 0x2c472288771006 0x764594831506ca 0x24c27687070792 0x9745b380a1129a)) (q (w 0x23fc36880410cf6 0x21447e82490dbe 0x59a02cc08f00b2 0x135c1d640939ece) (w 0x7a2050d0730cf6 0x1c404982610256 0x23f40208059011e 0x206c5534059810a)))) (q (q (q (w 0x253430e8c2120fa 0x1d4c43e804304f2 0xe6c37180410cf6 0x3f9c2b5816c810b) (w 0x3e41be81390d66 0x36ac83e82d70402 0x6648178d310472 0x974001881b0a7e)) (q (w 0x3b141cd80410cf6 0x164371802d028a 0x2c340a8874e811f 0x832069c6e3027e) (w 0xb5c0448f390216 0xe6c12e80d31a62 0x144c002408980b2 0x410c5868d5101ba))) (q (q (w 0xc0478089055e 0x214371839b04ba 0x8f4610408980b2 0x1ad41f4906b0e7e) (w 0xb5c56b815d097e 0x51433d89b90552 0x212483980850736 0x1b8c020800304ba)) (q (w 0x2b6c01740f380b2 0x1b8c3a78c0b1ec2 0x26741f48df8805f 0x3cc839802f1d76) (w 0x97400180891092 0x1b8c1cd80410cf6 0x2ce41be402f80b2 0x12fc0408cd5033e))))) (q (q (q (q (w 0x25645508f4d15ae 0x51483988490142 0xbc5a280850736 0x164371800304ba) (w 0x552044c0410cf6 0x38844dc80f39f6a 0x3b4c0f0878501ba 0xbc044804f15fe)) (q (w 0x514371825d010a 0x25e2017c0590736 0x13e57f854303c2 0x97411c80d31371) (w 0xd8a042c0590736 0x37c002408981d6 0x21404489c30a26 0x31400e804f011e))) (q (q (w 0x514020825d0006 0xbc02c86e30736 0x67c50581e4809f 0x37c08182af043e) (w 0x1b8c12e87c11386 0x282c7b040858736 0x40c3a7821f033e 0x3ac04482391372)) (q (w 0x974001801d010a 0xe6c0a286e30cf6 0x13c839802f00b2 0x1b2401540858082) (w 0x25342438023068e 0x1d4c43e80430792 0x974017804f010a 0xe6c37180410cf6)))) (q (q (q (w 0x253401e402380b2 0x2cec020867b0ea6 0xbe02c839b0046 0x21b44098b210989) (w 0xf413386f0807b 0x141c22f84bd099a 0xc6436584ed01d6 0x23e42cd854c807b)) (q (w 0x1ac40e2814b11ee 0xf425f84bb07ee 0x1e140f883191662 0x4c3a789c3001e) (w 0x3aec78280871d4e 0x2cec33d8b4502be 0x1d40208fab20e6 0x97401182d50552))) (q (q (w 0x51476280030736 0x23f436580590dc6 0x374823402f805e 0xbc7b081030032) (w 0xb540c78fab0552 0x164371839b0046 0x12fa011c25d0006 0x303c65d845708aa)) (q (w 0x315a017c6e50baa 0x364c65d403d8f0a 0x1063728c0f0bb6 0x1040ec82fb1905) (w 0x114084802f007a 0x2f7c54f81e711ae 0xc12b8b450046 0x2c52017c67b0dca)))))) (q (q (q (q (q (w 0x23f42f28ec50a92 0x393c1338b148083 0x26ac02088d902c6 0x23fc573909d10ee) (w 0xddc2fd803d073e 0x344418c8cbb0686 0xbc3309073074a 0x1b9400183650046)) (q (w 0x1c447e86cb0cf6 0x344401d88d6805f 0x2d1401783391d26 0x19ec372800304ae) (w 0x3f342018894805f 0xd9402f88fd1b4a 0x3bcc050403b9af6 0x41cc33d808d09ae))) (q (q (w 0x135c2088aba8087 0x114021808d0cf6 0x10cc28e853b0076 0x19ec001894101c6) (w 0x371c1c49073005e 0xee01188c50716 0x7fc027c0351ec9 0x150422383050bbe)) (q (w 0x19ec3728003168a 0xec1c58dc70366 0xf41cf8ea08077 0x10cc29d803b0046) (w 0x16633d800320e6 0x7408480892129 0x8c02f80a1008a 0x6b200ec94120e6)))) (q (q (q (w 0x7447f80858da2 0x38c01783650dca 0xc83984330a3a 0x7601d80230cf6) (w 0x88478e89550bb5 0xbec2ed40878dca 0x3a24031892f036a 0xf24043802b0212)) (q (w 0x8c0f9801d1dbe 0x41cc21989410076 0x16602c867b0006 0x21e33d87531299) (w 0x2382044c0a10359 0x17c0d6408f895a 0x34e47e86cb018b 0x23426b8cd50ed9))) (q (q (w 0x8c06980450086 0x38c4a0802f06ca 0xc83984330a3a 0x164043839f0cf6) (w 0x34e55c88e080b3 0x34c45b901f1169 0x23426b876d07ee 0x231402280751c46)) (q (w 0x1b2c28e90730cf6 0x1b2c28e80c511fa 0x13b404440c591fa 0x2840424089818a) (w 0x2534043870711fe 0x10cc28e80e30046 0x21633d800320e6 0x112423f8a830111))))) (q (q (q (q (w 0x7459c86cb073e 0x175418a808511fa 0x10cc28e853b00b2 0x8c001894101c6) (w 0xbc1b2867b0dca 0x4a200ec03b20e6 0xfc7648e4f03ae 0x2b9c47e86cb09ae)) (q (w 0x392455d80598046 0xd9422283e5088e 0x7401d9073005e 0x3b247ed40858cf6) (w 0x316c48281288113 0x21dc4d5808909da 0x23fc57380591926 0x17ec01e839f1d8a))) (q (q (w 0x23f436580850bc2 0xec01783650046 0x745a283050a82 0x16633d86e50006) (w 0x3fc81084d70245 0x15dc46440858cf6 0x21e43e8867b13da 0x8c57386d10e42)) (q (w 0x2260438e6711fe 0x1c0c2ef843909c5 0x200c042808909da 0x2b9c368872110ee) (w 0x21c7338b6711fe 0xd940118059129a 0x150401d9073005e 0x745a2830505f2)))) (q (q (q (w 0x7633d86e50006 0xee0f08cad11b1 0x2b9c727860309f5 0x23f401f802311fe) (w 0xd40af80ca80b3 0x18643d780859f96 0xd947da80591c92 0x7842a18009005e)) (q (w 0x34444aa83190dca 0x18547b24009803a 0xcf4088893b00b3 0x255400481b30716) (w 0x19ec372800317be 0x7468881e10a86 0x3d9c0bb80d88013 0x1f4401188c92006))) (q (q (w 0x18a4393855110f2 0x23fc57386d116ce 0x17ec0d98e491672 0x8bc7218f2508aa) (w 0xec0048701197e 0x2f7c2a181e11a22 0x8c001802f003a 0x261b2867b0dca)) (q (w 0x1ebc0f980870109 0x414011803d1e3e 0x150c1d0801b049e 0x1b940018307168a) (w 0x7600483090cf6 0x200c43b874b1f21 0x25bc21c8b6709d6 0x23fc47e80090162))))))) (q (q (q (q (q (q (w 0xe2c5738dc71af6 0x3f2a017c023003a 0x6cc0178615006a 0x6c127801d1b8e) (w 0x2d1418485430742 0x1b940018009060e 0x1d2c666401d8cf6 0x241447e8fcd048a)) (q (w 0x371c1c58e9311fe 0xbf41b28023118a 0x2d148398aa10072 0x212429d851d0cf6) (w 0xc0048307003a 0x39247b2402f8dca 0x41cc424853b1542 0x19ec0018307003a))) (q (q (w 0x12fa042c6e50012 0x176a044c67b202e 0x21428384431b26 0xbc01e8089017e) (w 0x21245508023020a 0xc1838b450072 0xc2400e90730cf6 0x28a042c6e50012)) (q (w 0x21c49784fd03e6 0xbc01e8089010a 0x41cc01c80bf1542 0xc240828b45003a) (w 0x8c0018009060e 0x222004c67b0dca 0x198c29a8b290a0e 0x1b9400f8f1320e6)))) (q (q (q (w 0x141c25f401d8012 0x742198ca712ee 0x41cc33d86e50006 0x405a00ec0091e26) (w 0x1b9400184bf0862 0x2478990730cf6 0xbc64c801c805f 0x176a00ec0090dca)) (q (w 0x7401ec46308ae 0xe46a9401d805e 0x253c6da86630a82 0x1b944f385d91976) (w 0x24bc283402f9e26 0x1b9464c803d005e 0x11da017c01d0012 0x12e426b8d0116d6))) (q (q (w 0x95c4a085e107ca 0x41cc33d86e50cc6 0xbc00e80091e26 0x2d1401c8316805f) (w 0x1b94001801d005e 0x760048f130cf6 0xbe45990b1014d 0x23f4482803f0d96)) (q (w 0x2841dd892d099a 0x320c2e6851d118a 0x7647118aa10606 0x19ec5a28039003a) (w 0x212429d802320e6 0x1b9400180091e26 0x133426b802e807b 0x241401f84bd0d96))))) (q (q (q (q (w 0xf41e4845f11fa 0xc0c00f8c831c46 0x76446280bf0072 0x19ec8398aa1168a) (w 0x3c4c424853b0a3a 0x8c37280030012 0x10c022402f803a 0x9145f9403da0e6)) (q (w 0x30c47158fcd112a 0x11c46b805f1aa6 0x8c4628027007a 0x14ec8398aa1168a) (w 0x7c27683191092 0x1b94017831101d6 0x7641e488fd0d96 0x19ec0048f13003a))) (q (q (w 0xf3435e403d8006 0x43a021c003078e 0x30c4021805f8a2e 0x235c75384b31aa6) (w 0xbc1889073168a 0x3c4c0ec83c90dca 0xac001867b0012 0x21600e81df007a)) (q (w 0x3d92044c78b0989 0x11483e80a38e8e 0x7641e4803d010a 0x41cc5508b45003a) (w 0x3c4c424853b0cf6 0x24372802f0006 0x23408580a2807b 0xf405090731542)))) (q (q (q (w 0x212429d8023168a 0x19ec0048f130dca 0x1ec0f740858006 0x354c6188f64811b) (w 0x2a84042804511ae 0x14ec5a2802f20e6 0x2478986e51092 0xdaa022c0030cf6)) (q (w 0x1b440dd8efd16e6 0x2c1c47f8b670d6a 0x371c0a081fb1cce 0x114038887d129a) (w 0x77c4628e23001e 0x3cac28e90731542 0x7401188490a76 0xf4050802f0622))) (q (q (w 0x19ec3728003168a 0xaa022c0091e26 0x494042c489021e 0x77c43e8dc70a2e) (w 0x335422d802f0baa 0x3a9c0318aa10972 0x11421390730976 0x19ec5a280a1003a)) (q (w 0x3c4c424853b007a 0x18e37280030012 0x30c402185170109 0x3a9c21380631672) (w 0x12e425d8cd508b6 0xc4401e80450352 0x2a8429d85d5005e 0x41cc3728b451092)))))) (q (q (q (q (q (w 0x24789801d03be 0x175a017c0030cf6 0x12e455d846308ae 0x371c33d8977007b) (w 0x25046e389768087 0x3d52022c6e5005e 0x43c0158423006a 0x118c12f801f01ca)) (q (w 0x371c18581df0b9e 0x135c2b68c310a2e 0x740ec89410086 0x8c01786630dca) (w 0x19ec02284bf0006 0x18e0048f1320e6 0x111c00f8f6f0055 0x12fc03185d7088a))) (q (q (w 0x145c18581df008a 0x10c26b856d1862 0x41cc00e81d91282 0x1b9433d80091e26) (w 0xc011802f0cc6 0x108c01a886a808b 0xac22385d704be 0x340400d80e1021e)) (q (w 0x135c2b68045096a 0x371c61885170086 0x77c83986e50046 0xc33d80091e26) (w 0xc2c4a082570cc6 0x13a01ac01d005e 0x2d5c12f87470846 0x3c4c83986e512ee)))) (q (q (q (w 0x250433180030012 0x10e00e85cf005e 0x12e477e84cd029d 0x19ec20a83e30846) (w 0x23fc5738e6f0da2 0x17a45b385171cce 0x8c021887d0446 0x25040048f1320e6)) (q (w 0x173c01a802f05fe 0x135c2174043803a 0xbc12b8140808b 0x11633d8044809f) (w 0x20b44098ac71d61 0x35fc2648efd10f2 0x133435a86b1025a 0x3c08780e10976))) (q (q (w 0x145c36880450ada 0x2d9c73388ff15ce 0x231443e894d0446 0x3c4c83986e50046) (w 0x198c001867b0012 0xd418582ff04ae 0xfdc0ef80430056 0x76483d8407003e)) (q (w 0x742e78b77009e 0x41ec3b7802f1282 0x250433186e516ee 0x18e00e85cf005e) (w 0x3d54042c6b1123d 0x43c28b895b0176 0x135c07284290ada 0x8c231803d003e))))) (q (q (q (q (w 0x3c4c0ec90730dca 0x198c001867b0012 0xac18582ff04ae 0xf8c00e81df0086) (w 0xf6017894100c6 0x256c05d80850bf1 0x4d4087801b0a2e 0x135c214856d1a02)) (q (w 0x8c01e84bf0972 0x3c4c0ec90730dca 0x198c001867b0012 0xd418582ff04ae) (w 0x740ef80430056 0xbc4a0806307c6 0x3842b6810e8037 0x24bc28b84bf008a))) (q (q (w 0xf8c00d887d0446 0x8c021802b00c6 0x3c4c0ef90730dca 0x198c001867b0012) (w 0xbc18582ff1282 0x1b94113401b803a 0x10e12d88f8807b 0x71459e88b31c46)) (q (w 0x256c35a86b1047e 0x3c01188c50006 0x12fa022c8fd0d96 0x145c08780e501c2) (w 0xf447e803f008a 0xac52a84d70ada 0x111c31e804f003e 0x24644a8844507d6)))) (q (q (q (w 0x8c01a801b0bae 0x77c0ec90730dca 0xc33d80091e26 0xbfc4a082570cc6) (w 0x6e00e802f0616 0x7600c8c990b29 0x198c4a083e51d15 0x25045358432805f)) (q (w 0x1f4451340358dca 0x23fc173861110f2 0x16cc2dd403d95ce 0xf435f80af0022) (w 0x23f401f85fb0006 0x1163658128807b 0x114027c26510d9 0xd840618a83008b))) (q (q (w 0x22c013810b007a 0x17ec011807520ea 0x241447e85410036 0x1b940018b4504ae) (w 0x3b14022403d8cf6 0x1c9435c85b705ca 0xc06187851b7e 0x18e48288fd0bf6)) (q (w 0x145c08780590055 0xf24072803d00c6 0x2d1412b84bb02a6 0xd42a08ea50032) (w 0x19ec37280090036 0x43c4b8403d8006 0x16625880e504be 0x38ac042c08d172d))))))))) (q (q (q (q (q (q (q (w 0x23fc36884cd0bf6 0x145c02c892d11fa 0x2d1417f8ea5118a 0xf426b856d0bbe) (w 0x6c01a85410dca 0xc011867b0012 0x71402188b280b3 0x1d0411f86b50d62)) (q (w 0x12c407681010232 0x2ddc83d8b07120a 0x388c21486cb007e 0x30c3c2861911fa) (w 0x135c0078059010e 0x177c75282ff007a 0x95c2a08023118a 0x2400d8035168a))) (q (q (w 0x6433d86e50006 0x174c64c84be807b 0xd4372803d07ca 0xc33d80090036) (w 0xac309805e807b 0x2d1412f84850852 0xc004801b006a 0x295a021c67b0dca)) (q (w 0x38ac30a871d1392 0x2b9c28b810f0056 0x1b2c2fd88c511fe 0x12d403188fd007e) (w 0x77c2e980430816 0x384186892d0ada 0xf407380e900d2 0x2d1412b85410046)))) (q (q (q (w 0xc004801b006a 0xc32015c67b0dca 0xf638383c903b2 0x12e2021c94d085e) (w 0xc342ef897907ca 0x29d202cc5410dca 0x241446288fd1cce 0x161c314405f91fe)) (q (w 0x17ec001805f126a 0x166c66d405f890a 0x3b1404788b5116e 0x241402f86131a32) (w 0x12e44a8841509da 0x174c00f840704be 0x1a5c02c81d903be 0x10c47e803f0d96))) (q (q (w 0x23140238d0109ae 0x95c2a085fb0046 0x6c01a802b168a 0x19ec3728bdf0012) (w 0x38ac54940438006 0x10a430988ff15ce 0x111412f8415090a 0x6c2fd84b10a0e)) (q (w 0xfc01186e5168a 0xc33d88fd0d96 0xbc00f4059899a 0xf44a6402f880e) (w 0xbc25e84bf00b2 0xd45a2802b0086 0x1b9400180090036 0x39c468402b8cf6))))) (q (q (q (q (w 0xbe33d84bf0972 0xbc203840b0bf1 0xc341018cad12aa 0x2d1412b802b0b96) (w 0xc00d8009006a 0x1242015c67b0dca 0x1b444a68dc70e92 0x23fc5738b670bf2)) (q (w 0x7405e84d70f0a 0x19ec37280230032 0xc2c12b85fb0012 0x21b200cc01b0056) (w 0x31b409488a5137e 0x285c6bf88e10d96 0x1ac41e781c51166 0x23f446287490d6a))) (q (q (w 0x184200ec00f120a 0x219c47f8ae7132a 0x1b2c08381290e82 0xbe47e8003000e) (w 0x2bec00e83d51d8a 0x2401184d7007e 0xac180801b0bf6 0x2d1412b890511fa)) (q (w 0x7633d86e50006 0x26a4762803f005d 0x6c2fd80090046 0x95c680890511fa) (w 0x19ec3728003168a 0x1d6c3098044805f 0x1d2448288fd0bf6 0x1a01ac2570036)))) (q (q (q (w 0xd449a8eeb01f6 0x7425d8d01005e 0x64497801f03fa 0x101c20583e31fc6) (w 0xc0412b8bdf0012 0x19ec3728003168a 0x36c46840078056 0xac00384bf0972)) (q (w 0x1b940018b4504ae 0x118c28340078cf6 0xc2c0038c99125e 0x19ec3728003168a) (w 0x1c72003c0090056 0x2d9c36884e71002 0x21c3a488ff15ce 0x8c2768507129a))) (q (q (w 0x7dc00d85fb0cf6 0x111421c82570162 0x150400385df07ca 0x1b940018b450616) (w 0x2d1a00cc02b0cf6 0x177c1f280191932 0x2d142a0830b000e 0x2433d86e50006)) (q (w 0x394c04240078056 0x6626688ff0da2 0x295c0d180551141 0x25343a486b50d62) (w 0x17ec4628d9d0032 0x8c29d8e2301c6 0x244a085d1061e 0x1e145b388ff0da2)))))) (q (q (q (q (q (w 0xeec007801b0182 0x28401580390866 0x1b940018bdf000e 0x1c47b240198cf6) (w 0x14ec0718019003b 0x1c06087850866 0x1b940018bdf0056 0x141a00cc01b0cf6)) (q (w 0x394c53b401f929e 0x7c27e88fd120a 0x8c7118b67003a 0x64276831911fe) (w 0x14ec2e88785061e 0x38c21980bf0182 0x2f7c01580071282 0x2433d86e50006))) (q (q (w 0x3ca003c01b0bf6 0x667698aff01ba 0x1afc0f185890779 0xc603827d04fe) (w 0x58c00d85fb0cf6 0x9c64886610076 0x20dc57f80dd000a 0x32fc21c84eb103e)) (q (w 0x3b4c05886cb007e 0x76004800720e6 0xa1c67d8593014d 0x1ad435884250476) (w 0x7426684d70952 0x10e4275881f1026 0x8c0018cbf02c6 0x125433286610cf6)))) (q (q (q (w 0x1401380b10076 0xfc3658ed301ba 0x41cc57f834111fa 0x1bba002c009000e) (w 0x1d6c3098267009e 0x17ec3a48005183a 0x3b4c06e83190036 0x1b9412c88fd0d96)) (q (w 0x1c8398aff03c2 0x33427540058012 0x21dc4d588030082 0x1d0447f8ae70c22) (w 0xc12c8cbb000a 0x6c2fd86e50046 0x2c418c820f03c2 0x248398ed315fe))) (q (q (w 0x23f401f80070d96 0x21dc715871c800b 0x17ec21c84eb1006 0x7647f803f0d96) (w 0x394c6d289ff1f21 0x7465f401f983a 0xd8447f8ae7003e 0x1b2c01f80050032)) (q (w 0x83c00d802311fa 0x2bfc06e80b10632 0x2400390731da6 0x10e45d18876800b) (w 0x2d9c65f86d11926 0x24bc3a488ff15ce 0x2c4002894d010e 0x41cc57f8ed301ba))))) (q (q (q (q (w 0x2400d85fb000e 0x2f7a002c0230cf6 0x19dc37280030932 0x2f340c14007800a) (w 0x1b44462869113a2 0x31242c6400991fe 0x2401281830033 0x8c46286910006)) (q (w 0x2382004c8ff0da2 0x13ac401887713f6 0x2418680b116ce 0x3c7c2f0843907d6) (w 0x1d244aa80070dca 0x1b4401188c50eb2 0x26002875311fe 0x60a00cc0030031))) (q (q (w 0x23fc36888c50d22 0x2db40f680728037 0x6c4628019082a 0x1d24011801991fe) (w 0x240ef87590ea6 0xa3a004c007000a 0x6200ec6e50cc6 0x8c004c0090052)) (q (w 0x1d643a98749000a 0x1c4aa892f003a 0x7c2e58e9a803f 0x1d4c4aa86e50046) (w 0x104c83d401f8eb2 0x10545b6897c804b 0x324c43c8813004a 0x1b4446286910bc6)))) (q (q (q (w 0x25042e485fb11fe 0x143a48753003e 0x1d4c3ac80090046 0x7400280230e92) (w 0x260038955125e 0x7e04d8e050619 0x21f400cce670031 0x17840ef83051ffe)) (q (w 0x743728bcd07d6 0x1fc49780df003e 0x1433b80091296 0x2504011800712aa) (w 0x6cc22385e0803f 0x250437286fd060a 0xc145778e48804f 0x9c00d895b159a))) (q (q (w 0x743728023003e 0x1403f800712aa 0x19dc004894b01be 0x1864724401f925e) (w 0x21e46eb880e804f 0x359439382b11e76 0x18a484b82e708ce 0x8c4628e230036)) (q (w 0x1b442fd8071006e 0x92014cb6711fe 0x2db40d98e670532 0x17ac2f180290c2a) (w 0x250412180e500fe 0x23fc11483650b92 0x25542e5830d004e 0x19dc004894b01be))))))) (q (q (q (q (q (q (w 0x7e002801f125e 0x7cc84b82e708a5 0x62012cb67118a 0x6601180250366) (w 0x23e447b83371141 0x646188f771166 0xc5478e83650b96 0x39406f801f056e)) (q (w 0x244a584ed00fe 0x24bc2f185eb003a 0x1b9401188c512aa 0x1c0388677000a) (w 0x13743a888a0800f 0x23e447b851f11c2 0x1fc18c8f771c46 0x22cc13b894b0e1e))) (q (q (w 0x8c46287491cce 0x29f403886770dca 0x1d42004c005000e 0x228428f86950c86) (w 0x64412889c8033 0x23dc46282450006 0x15d433b82770036 0x6e2ba801a8033)) (q (w 0x6600d87530031 0x2b343a980270e81 0x1b94001850b16ce 0x1c3c18c8018803b) (w 0x22cc33b801b0ea6 0x29f403886e50046 0x2e200cc005000e 0x1d943ce80310466)))) (q (q (q (w 0x138c01980f107c2 0x4cc3e3880309ca 0x3c54532887910ee 0x91415989fb12a6) (w 0x29f4470401b8da2 0x23fc573801b000e 0xdc01188c505da 0x614004801d000a)) (q (w 0x30c4a48b26803f 0x6400f875311f2 0x1c33b80050dca 0x238400d88b28033) (w 0xdc01188c505da 0x1d4c47f8ae70037 0x2400c807f1296 0x29f403886770046))) (q (q (w 0x2600e8005000e 0x52c1d985b30379 0xacc0c182e902ee 0x22cc464900314e2) (w 0x1f1c1b98697006e 0x21fc3ba88790fa2 0x1b4446288e113f6 0x8dc450401991fe)) (q (w 0x1dd400c8fa50766 0x23841b989fb10fe 0x1d243a988ff0da2 0x13b438a894b0632) (w 0x8c462801d0012 0x1c433b80050dca 0x14137800714fa 0x1e33c8130800b))))) (q (q (q (q (w 0x267ba82eb19d5 0x9141968bb71265 0x22cc513807d12ca 0x6427784f311f6) (w 0x21dc00d87d111c2 0x399c6498b6710f2 0x19dc01b895f1ffa 0x447e802d00e2)) (q (w 0x23fc348800511da 0x413a00cc023118a 0x640028023000e 0x447e8071105a) (w 0xdcc38f887911da 0x1a44002802d12be 0x399c01188c511fe 0x27f41ab400791c2))) (q (q (w 0xc0038759067e 0x23f436f8677000a 0x1612003c8ed0002 0x8c0048019942e) (w 0x370c002807112be 0x447e87530cee 0x22ca004c00711da 0x1b143888319201a)) (q (w 0x69c285800900fe 0x1c436f80070ea6 0x23b400088fd0cee 0x2d9a003c023118a) (w 0x2241b2850b1db6 0x148434b807b035a 0x22cc47b888b048a 0x257c01188c511f6)))) (q (q (q (w 0x1ae40a084cd000a 0x3d9c2d9867b1952 0x2600380030dbe 0x23fc57389371925) (w 0xb400487490ea6 0x3d9c011800512be 0x3aa463e4009800e 0x3d445986970fa2)) (q (w 0x23f4764812910da 0x144af8023118a 0x105475484ca8037 0x9143bf851d0b26) (w 0x204c00985b30006 0x6c34b817710da 0x144af8ec90252 0x1c7b3800911fa))) (q (q (w 0x3b144598023118a 0x21446240098012 0x1334002895f0046 0x4e47f8005005a) (w 0xb941458749189e 0x1c33d80091362 0x222c03d80f68013 0x8c46287190eb6)) (q (w 0x1d2426682e11ece 0x16cc0018657081e 0x1c0048071149a 0x222c80d86ee8037) (w 0x348455b831904ce 0x195c00a801b11fe 0xb8447e84cd0e92 0x95c5268207081e)))))) (q (q (q (q (q (w 0x3d9c2d9800900e2 0x257c01188c50006 0x26003867b000a 0x204c00dc01516a5) (w 0x16b4316884d003b 0x8dc503888b118a 0x2400388e11142 0x1401688fd0046)) (q (w 0x291a00fc0711d8a 0x22842d683731622 0x21e2012c69111c2 0x1c7200ec8fd003a) (w 0x38ac445801d16ce 0xd4447f8691005a 0x144af88c5003e 0x8c0048007140e))) (q (q (w 0x161200ec07111fa 0x74002895f0046 0x6a00fc009142e 0x9e445807b215e) (w 0xa6112894f0eb5 0x1d4c7d08fe700c1 0x48433280050052 0x8c04d849520e6)) (q (w 0x2c6425386b9081a 0x2403385331446 0x1c33d8003003a 0x332a014c01f0b5e) (w 0x1afc0148db50782 0x2c6420684a70d72 0x19c8398a23032e 0x2433d80230006)))) (q (q (q (w 0x16bc0038533003a 0x5dc0134029803e 0x7445988a1056a 0xb43488025126a) (w 0x23fc36f88fd1c56 0x257c00480290dc6 0x16bc01188c5000a 0x960038003003e)) (q (w 0x14cc00e867b1ebd 0x16bc00480070006 0x3d94003c025003e 0x1c1708fc08013) (w 0x1de40978582803b 0x3fb4367844f083a 0x215445b88b90a4e 0x388c002895f05da))) (q (q (w 0x7e38c80070046 0x1664001801d0d7d 0x8c40980a6803b 0x742668015000e) (w 0xdcc00f82571832 0x45f88023118a 0x305c4208879106e 0x35c18c800512be)) (q (w 0x26ac58a83331592 0x93400b401d90ee 0x1b3c27a843f199a 0x747a588f31c76) (w 0x2b2458a80d70666 0x1c640038e23000a 0x401188c506e6 0x224200ec8771356))))) (q (q (q (q (w 0x23e200fc903055a 0x1400f81890c1e 0x8c4628373000e 0x1b3c45c401f806e) (w 0x7a012c71910aa 0x18ec0368025128a 0x26ac60b801d0c72 0x257c43c88770fa2)) (q (w 0xdcc0038e23000a 0x2f0a00ec023118a 0x8c711800512be 0x14016401f800e) (w 0x1c7118136804b 0x9400e8879106e 0x23141b9801f000a 0x62436a401d8046))) (q (q (w 0x614122802d11f6 0x388c1b98e4510ee 0x257c00e88fd000e 0x7601188c5000a) (w 0x7400fc00711f1 0x257c6cb847c803b 0x140038753006e 0x447e80710046)) (q (w 0x46d088f7004b 0xa600e88ff11da 0x1b8c3a98ca911ed 0x8c010402b8cf6) (w 0x23ea010c007000a 0x3b2445982451aaa 0x3f1471185a1083a 0xc0109023001e)))) (w 0x1c4af8023118a 0xac47e88f7000a 0x23e400e88ff0052 0x1d800e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1024085),(1,247),(2,1925307),(3,1892539),(4,139654890029243),(5,959373385405841557),(9,1144033616659439744),(10,1024095),(11,217708402933788),(12,8634103147278749728890),(13,188024877408281),(14,102812927950913),(15,1532006),(16,102815612534849),(17,1532087),(18,9408938481809259716693),(19,45943793362829882073456678),(22,1917039),(27,1736821),(36,633883637795502614265554337952),(37,229256563482677),(38,3434450887645073420954227084472931512695930908),(40,2609475777585336514696047192461165662260592665),(41,619043772641037260019610222759),(43,14314907603774008893458),(45,2007252),(46,140754602934383),(50,864761505722589209),(54,958539),(55,572015983528304728),(56,16980074677),(57,576530577197940798),(63,121510263480489),(64,140203504623791),(65,140203102052521),(73,8523422699879124074665),(74,23478213737685612855210422726860150151050310303912),(76,40545632525719967797675701433137406104),(78,77682892790171088945864873),(82,230906032807998),(84,38690312182580455229693977),(85,1040448624193347737),(86,475423987409061021187544932377),(89,69823915686945422770102440),(90,292766414929125401),(93,140203505017001),(99,58035080926042200887640168),(100,70377267847193),(103,4847966368105017634099689868443736),(104,636371004071352799089283842184),(137,1044962121438879927),(138,334878395128919894864156781849309978230935),(139,115759148756123968336470045),(143,626472017819369271591794286744),(147,12544308443210513555533),(148,114855037223832386125381748),(152,73752998423695308585599144),(155,13208922725540600594536),(157,475423987409169111976648335398),(158,1139545960152047797),(160,15302295669),(163,2877989338365145849879),(166,314474551788383930695167729708),(173,5152336219355773925185863417290805),(176,1491063),(178,164382223220766),(181,12765696396991729934413),(182,70730573027543514052821102),(185,77078356057342739045867686),(189,9408979013654875119784),(191,7220787908480039220510868528971803),(192,531481384569872409),(194,16980074548),(195,9408897948861582450856),(198,1108013067185496227),(200,1108014716452987049),(206,9335160503366552297624),(208,42540468506039465927860318935052665014),(214,68915487143608197233524798),(215,463906499438387225),(216,1391648021737144345),(220,127008090022057),(223,103366375415972),(224,5091488996892454612990775952580756),(225,1098981675453816980),(229,41709335873301198049095646175473107125),(232,70730646769477212460449845),(237,77078356106904328266588341),(238,2064469),(252,71939646596757716448125064),(260,15680308988283521376303),(261,77077802691050424759672998),(264,69823915646399280080822425),(265,1148557008570065089),(267,210015311880302),(268,140754602672239),(269,77378373745326615359168672),(270,1148557008704356545),(280,231462499369063),(282,13577380159482652794925),(297,633896030761091368286709776446),(307,16913301621),(309,1736829),(310,475419754692871775993821847577),(311,2064596),(314,1153055660596273335),(315,1153060609204248805),(317,5192928283521397904049634763292855),(320,9335110963770651222184),(322,9445881510653232668865),(324,619039843521447547234048868504),(325,1148552060901793961),(330,1396151622304178207),(336,128658498314351),(338,855785096552431766),(342,125908377051289),(352,9076626847212990914712),(364,7084387493900918177880),(399,427414925750045396263407443350053695242258),(404,114852675801898520173568045),(413,139103590424745),(418,633902378359595169533687972022),(422,38690312232144790410879017),(425,9445881521098928734398),(427,633901773896676369865668985020),(428,633901773416957429610569990296),(429,77380255502397508345462937),(432,140203504943297),(440,77682855666969668750311483),(445,77380476854310947268239528),(465,9408663735840623845528),(467,59489240630730361844751024475515314226),(468,1878065923584966706),(471,3837386691975584612390),(474,332146830705148424105986920262608525918293),(476,1071983720276615337),(478,196828018278510),(482,4665481626611654494922750465073301),(485,210015311880295),(492,77380587377133459514654880),(495,1540295951196553295),(524,28991905871),(534,9335110974218427859112),(538,70620227353021019451169398495469969433),(544,1603336998385721385),(552,5152306508794388547875523850567739),(566,8449568153646822359188),(569,36876517638324430972928050),(570,38690312223134294970163255),(573,9408979025752254890190),(588,14228807843),(590,9445877019147158691946),(644,77380587606845081278644392),(650,576530579479789647),(664,8449568153646956716201),(679,31435797993686594795249700),(682,70428378623756191166537896),(686,4685954937063872331846),(691,32341643664036842998800407),(697,13208364209916567019555),(706,70730572982507517779066984),(726,1376361),(750,314471831225602389870454898724),(769,16912908405),(784,38690312182605197462782014),(787,628947897529000667961380946118),(792,1153056759906377881),(837,73752924524118577769783452),(844,15435898921),(845,8560320691626841645225),(851,77380587633871625704145052),(853,302092432050386836515969228825),(866,1153055660528967833),(874,15385116046008651669554),(875,292186191874411121033764888629),(894,1139516821349032104),(907,58830785069081),(930,217708537167902),(946,218257487577106),(952,3481897),(953,3514709),(954,3547457),(956,213310356422684),(958,15643388478539210440754),(959,15532708014096953131058),(968,140203303379125),(970,302093037177397448183091085362),(972,3514649),(973,3547417),(976,3514711),(980,123),(986,3449129),(988,1053967669345550504),(994,3416373),(995,3449141),(997,54407270075700076314296370),(1000,3449143),(1003,3547447),(1005,3416379),(1010,576530577197875222),(1015,3383643),(1016,316951037805685090348987490345),(1018,3481929),(1023,1153061709118292126),(1025,3416411),(1028,3449173),(1030,106115422920868),(1033,3449175),(1035,15385134061507276718130),(1045,3416421),(1046,3449189),(1051,3449191),(1052,3481959),(1054,623987069653349679364358611097),(1055,3383659),(1056,3416427),(1059,4612235513111626817577),(1060,9224480046622218535074),(1063,3481969),(1064,1153056759906574505),(1070,96718788228420168709496873),(1071,11363649248705535975465),(1072,604183654732200676539210416276),(1074,9002984002600916377748),(1082,38690238368582562694471721),(1086,140204713033918),(1091,1139536614102032565),(1107,9298194933433087549480),(1108,560815418079798593382780058867313660436578),(1109,139103590588597),(1118,77380587633871627247853749),(1126,9335110974218427859130),(1133,1040432131384565912),(1135,9076676386809898647704),(1140,1148557009711071448),(1141,9076838540038802890918),(1155,128658296316003),(1160,1040448624126238873),(1161,9445881512852389896375),(1163,9335110974768318029992),(1165,959372285894140040),(1166,215509513912350),(1171,14094456515274524852283),(1172,70126220825224439517225110),(1176,3383607),(1178,1108013065977733273),(1187,3481957),(1196,9408938485109069856946),(1199,1917051),(1203,13355992209000575574090),(1206,13355992209000575574058),(1216,3383655),(1218,100617462005910),(1221,6936791016167085154457),(1223,140752992379096),(1225,1139545961225789623),(1227,3948058131074296225833),(1229,77078356093389679953068210),(1231,1139545960152047800),(1235,1153056760107901109),(1236,1153056758832832665),(1237,3416445),(1240,1153055660529164457),(1243,302093036697795597120659955753),(1245,71335183677961896317067420),(1254,21270000853023623231395072899421700132),(1258,210015311880254),(1259,21270224100671354684668300109944381481),(1260,20273120547286420528810988784975274025),(1262,1148524020133961878),(1273,1333101226581327897),(1274,3383639),(1278,77380329352425850321666241),(1286,14056968488200189001778),(1291,15302197353),(1295,70126220802705891154796680),(1296,188023401332824),(1301,73753035317167513018892452),(1302,1139527815861174425),(1310,1148524020133961894),(1312,94905178124558541550665747),(1313,3468370724814762450969),(1316,1540282755513245721),(1317,7859263334439393239193),(1318,127008090005673),(1319,89464347867014655371427848),(1321,302092432050242703735438852121),(1323,569498361975358789462149349431),(1324,1126026914664194211),(1325,945824577910340333719836385335),(1326,250093509754444113242552156201),(1329,1711436584656052283),(1332,36876591411788274305744937),(1334,302093036697795611966013349938),(1340,23386847581884973956710693017537388505053538959385),(1342,139104060186811),(1347,1711438235534524508),(1356,77380661434362020241457311),(1368,9224412494276874133685),(1374,1148552059895161016),(1375,115461787295717110116696126),(1377,1108011416911618217),(1379,1603345245931348036),(1384,102266796671027),(1386,11438017259179817222312),(1390,84631005875380363850858516),(1404,140752857784489),(1409,210563389702169),(1425,1139545961225789621),(1434,633895727164397243246023319712),(1435,140751784042649),(1445,14093889002891697938487),(1447,1630370142498906186),(1456,7859182271295569412253),(1459,2080863),(1462,1736793),(1467,1031441426213814467),(1468,609136019573626447385972768918),(1469,9408979023551754862744),(1470,9445872510601206137025),(1471,1153055660596191385),(1474,126035202699298451493445685),(1475,9076843046387410550950),(1477,99135754527522178591957017),(1479,96718788228421268221108265),(1481,3137857),(1483,4722938507099913256982),(1486,76473561160206736711909562),(1490,15436079215),(1499,127243944051482240653746226),(1507,216060813664274),(1515,12618104422856315281427),(1525,11806488200064876847145),(1534,1540295949652877334),(1544,139101912670389),(1552,16040845470),(1557,76774427362368863667134614),(1559,1153056758832636057),(1561,213861790408722),(1563,107598678058756990325563427),(1566,1711438235534524476),(1577,14094366385004170100798),(1588,58035080745898214517678139),(1591,609136019352261012152649007254),(1596,188025011896342),(1599,1153061708111863998),(1602,1148547113099509926),(1606,1130506872912519316),(1617,1148557008704118959),(1620,77380587633871626845200571),(1624,4058752127208774156313),(1625,37783212003035400303501353),(1628,1044961019980849315),(1630,1139548160517480629),(1634,8634031054495238889522),(1639,1873549127938662425),(1646,14646948997100780822546),(1653,140752992379064),(1676,140202028310681),(1677,127008962707640),(1679,93696437024588977114882086),(1683,11806479192865622122537),(1695,93696437024585678647124006),(1706,302093037177437986078302191666),(1707,35667591805199002915881010),(1708,2007164),(1713,2007092),(1719,107212988154007),(1761,1148557009576534203),(1763,139103993241793),(1765,37782879921084937269583913),(1769,77380329289373803049451673),(1777,1148544910854889647),(1780,97318457376933),(1789,140201558532279),(1793,13020618931),(1802,8377598320535295363263108856897570),(1809,15436529783),(1812,17047535735),(1813,17046708349),(1816,959372836052836505),(1826,14094348370605660651582),(1833,17047715969),(1836,604183655064251078714504528020),(1838,9002839870919159349396),(1841,1612417324895699008),(1843,17047224449),(1844,108207494967663788334956648),(1852,9002835366218879410324),(1868,633902378359595184929468055738),(1870,1711470125062815869),(1875,106663500767381),(1890,16913006721),(1891,115461049885321873817813086),(1900,579410950118638065931195482165),(1905,76773431130070602698620987),(1908,77078245471472032650027189),(1915,1612349146718330918),(1931,12483723315),(1939,15385134057108626251850),(1960,609136019352261012152649007127),(1967,4990076947363703154724292097540262),(1970,139654890045668),(1971,127007888580761),(1981,11275149415),(2016,15436415081),(2017,195728775086292),(2031,2974039),(2037,13577380159482585686057),(2038,13355992209000575590442),(2045,139102986444987),(2046,1139544861647052969),(2050,70126147164355531113824418),(2065,1108011416710095001),(2069,574474000778877679640929181832),(2070,9224471042171541577891),(2086,188031925125214),(2089,36876185556371766163947561),(2090,302092432050386836516707459127),(2091,105565600006207),(2092,15302557765),(2099,116556823519335),(2100,1153056760040693929),(2105,14295916706),(2112,1058472918307455145),(2114,1153055660529090729),(2125,3837377684775927193620),(2127,1396221450084860056),(2132,70126220964843724479987874),(2140,9076843046387611910310),(2144,626469297330428751907319619737),(2152,14093884494345342033979),(2153,9224480048271418892451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1835613 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa542b98165039d 0x8242108fed046a 0x210c42687cf106a 0x1dfc40b877d1aaa) (w 0x23ec4598141048a 0x257c46282ed00e2 0x1c48380231c46 0x1400f859b005a)) (q (w 0x21b2014c01d0a8e 0x151c1d581290462 0x292c41e402b8cd6 0x22a44c083bc805f) (w 0x23f4335802b04ae 0x1c483895f0052 0x14010859b005a 0x7600e801f0a8e))) (q (q (w 0x1f3c41a859b074d 0x19d401283a911ee 0xacc1228e230936 0x119c33b802d118a) (w 0x23e447d852708f6 0x141a983651d8a 0x8c3718749000e 0x7e00e83ab1cce)) (q (w 0x7c4768ca904a5 0x3b141a9867706ca 0x1d2400380050046 0x741d58e670dc6) (w 0x614762401f84d2 0xeac00e801f0043 0x7e1c58352803b 0x840c28e530dc6)))) (q (q (q (w 0x8600380050e92 0x143718757003d 0x2cd410d401f800e 0x295c7e089d6804b) (w 0x8c4628e23114e 0x14016800712be 0x5400f88ff1c62 0xa647e826b11fa)) (q (w 0x203401481690011 0x61400f80211166 0x3d92004c01d11c2 0x23841728ac3157a) (w 0x7400380030dd2 0xb944cf40218cf6 0x23f400e88e10006 0xd6453e40218042))) (q (q (w 0x238417287591ff6 0xa601084d7003a 0x238400f8e530025 0x4e00e80210052) (w 0x1fc4768ffb03b9 0x20d473140218026 0x8447388e50daa 0x388c0028013006e)) (q (w 0x24122801d000e 0x2382009c023118a 0x1b40e8401d803a 0x1c9c43b880309c6) (w 0x13b447f8b6706ca 0x3fec6e186fd005a 0x388c002895f0cee 0x4c0118009000e))))) (q (q (q (q (w 0x3dec7344009803a 0x3b1c43c883711f2 0x257c00f88ff1c56 0x1c0118e23000a) (w 0x23f400a801d0026 0x1d4c0d040058012 0x1e00280030db6 0x31a004c4f50299)) (q (w 0x1446a86d9005a 0x23f43a982768027 0x1c5c40888fb0096 0x1a4c00288d50986) (w 0x2d3a00ec4d3083a 0x355c41a806d1082 0x9ec02e88fb026e 0x5447e86db0ea6))) (q (q (w 0x26dc47b801d0a16 0x222c3498699083a 0x23e44508f171166 0x7600288d50db2) (w 0xb5c040836516f1 0xc4508ad5171e 0x7e470800511aa 0x23dc28f8a0d14c5)) (q (w 0x132c03a801f2046 0x1f3c3f3881111f6 0x40258d5511da 0xc47e8ec50c06) (w 0x3c5c47088d50db2 0x1a4c2ba88b3000a 0x131a00fc5a1083a 0x90c3d090d31ea2)))) (q (q (q (w 0x1b5c6ab883b1166 0x107401688fb026e 0xdc5b688ed0a12 0xc16b8b3706b6) (w 0x1a4c2ba800511aa 0x168c3a986db0cee 0x217c45940219142 0x1c13b8dd311ee)) (q (w 0x235400188a10042 0x19dc2ba88e1000a 0x2b1c47b40238ea6 0x30bc318803720b2) (w 0xc41587c50046 0x142c02e40238ea6 0x18c482683bd0053 0x2b52015c003185e))) (q (q (w 0x204441a802b0042 0x143a980230f9e 0x246a010c88b0aea 0x12c45980118022) (w 0x4476800511aa 0x7c0ad40239116 0x4445980150d26 0x135c33d800511aa)) (q (w 0x222c47e800111da 0x30bc3a48c68803f 0x3d9c47c800511aa 0x23b4001902311ee) (w 0x2194017402b8002 0x2b1c1fb802b00d6 0x23e4531886d105a 0x408c7b3826711ee)))))) (q (q (q (q (q (w 0x238400288d50006 0x447684d70cf6 0x1142015c88b11fa 0x2352017c8ff0d22) (w 0xc645080051a4e 0x1d24019c87511ed 0x231416b8b371a36 0x4445982bf0062)) (q (w 0x8c00f87e711f2 0x23b426b802b1142 0x1446a88fd0002 0x23fa008c88b11c2) (w 0x1d4c0a0801f9dc6 0xb5c59b8d1b0e92 0x8e26b800511aa 0x23fc3a486e11d31))) (q (q (w 0x265c2ee89cd11f6 0x3c5c11b800302ae 0xafc00288d50636 0xba015c8e11166) (w 0xac47b85af11d2 0x222c00288d50006 0x2172015c8a10022 0x23a43a489271726)) (q (w 0x5042d7898f122e 0x8c46290570056 0x135c45080110006 0x2384459831b1116) (w 0x4342011c00511aa 0x1a345f586051726 0xac01088fe8057 0x2354459802311f2)))) (q (q (q (w 0x228400888e1000a 0x8e008888b145a 0x23e447f8e6720cd 0x4447c80210046) (w 0x231434b8e148057 0x7342798e790ef2 0x127c023843f0392 0x11340b785bf0b82)) (q (w 0xd5441f87732136 0x20a441885211822 0x296447b905906ae 0xb47e188fb16da) (w 0x1d4c36c8e9919d6 0x1446a80030db6 0xb8c01188ed006e 0x19dc445802b0b5a))) (q (q (w 0x2f5c66e402f8022 0x110409384a3002e 0x45c41688091026 0x1a3c4ea850f10f2) (w 0x23b401b88f720b2 0x5e369836d04d2 0x10543138c2b2151 0x32e43f2807300ea)) (q (w 0x5c21685af0a66 0x8c450800316da 0x44445802b05c6 0xbc47f836d1cce) (w 0x5e00288d511c2 0x235447f8e671dc5 0x5c0118037000a 0x297467588f68057))))) (q (q (q (q (w 0x222c16b802111f2 0xc6c78b802311da 0x22cc15f800511aa 0x1d4c45088e1002e) (w 0x18fc0b080110056 0x33ac66288f6805f 0x166401088f91d32 0x222c00182d716fe)) (q (w 0x19dc36d80051e2e 0x8c008802b0ea6 0x62017c02f002e 0x8447c8e990262) (w 0x5c01186770006 0x1b6400887530db6 0xbc00288d50056 0x16d48118b9c802f))) (q (q (w 0x21e447d8837077a 0xdb45d28e450c42 0x107447f8e670da6 0x235447c80210b42) (w 0x222c00b88e1000a 0x6600886770006 0x14bc0b581c90099 0x2edc3ed880305e2)) (q (w 0x45c18d8b850f8e 0x22cc5b3887910ee 0x84447d8c531e2e 0x23b401b8547119a) (w 0x1b4c3a48f6716da 0x1446a88e106da 0x1b143a988ff0d1e 0x19dc44580170032)))) (q (q (q (w 0x30cc02b40218022 0x23140bb84751a3e 0x105403a89290b26 0x2d9c03987e517ae) (w 0x23541b685b30006 0x35447f868f000a 0x3f0c24f84a30a76 0x20b440487d11026)) (q (w 0x2db4476803705d2 0x1b143a988e10e92 0x3d9c010905911ee 0x19dc44580170032) (w 0x23fc1b680a50022 0x6436287490ea6 0x222c0088677002e 0x46470800511aa))) (q (q (w 0x5e2d982d52055 0x3c00b80651189 0x23fc73380110122 0x24a200bc0030322) (w 0x1f940398075082a 0x427c16a81b9099a 0x5c62988790fa2 0x399c2d980110122)) (q (w 0x1446a88e106da 0x7e200bc8ff0d1e 0x4214007809d0e62 0x3a7200cc5b305aa) (w 0x1f3c26689ab149a 0x3b1400c909f05b2 0x5c0088091000a 0x4476867b002a))))))) (q (q (q (q (q (q (w 0x2ff418f402191fa 0xbc417981cd016e 0x2d428687db0f42 0x1a5c3e787d50636) (w 0x3c5c45982d900f6 0x13344629057213e 0x1d4c474801920d2 0x1b6447d80210cee)) (q (w 0xc2d980170176 0x244470800511aa 0x29e40d640178022 0x1c13b88f70a3e) (w 0x23e404886db0ea6 0x231415d824b20ae 0x235436c88e10022 0x23f46ac8007800a))) (q (q (w 0x1e8446280170036 0x244002909f0faa 0x1b4c72240198022 0x21e400c88ff1cce) (w 0x235482b909f0fa2 0x5c0088091000a 0x23e406480108033 0x8600b88ff1cce)) (q (w 0x298c459853111ed 0x288440889ab0096 0x400a88ed09a6 0x8e16a800511aa) (w 0x2d3c263843f0acd 0x20ec42087a112da 0x11ec09b8467106a 0x1a4c45e82a111f6)))) (q (q (q (w 0x1b6c00288d50db2 0x23e420e85990ea6 0x11cc01487948057 0x10740158f170282) (w 0x13642cc84cd0a3e 0x2be435d86bd11ee 0x8c47e8d590ea6 0x6416a80210db2)) (q (w 0x238400288d50006 0x23e434980110122 0x211c47b4017802e 0x19dc33c8d6311fa) (w 0x23540168cb28033 0x213c7f54021800a 0x1554774402390f6 0x16dc003801d110e))) (q (q (w 0x5c008809111c2 0x3c9a014c6db0cf6 0x92c52987cf00da 0xa244629057213e) (w 0xb429089971166 0x33ac74c88f711f6 0x24476286db0052 0x238400b88a1058a)) (q (w 0x1446a86d90022 0x1d24001867b0d76 0x26141d181148053 0x4404884d88057) (w 0x447e86770d7a 0x1d24001802911da 0x45bd88fc8053 0x44048800311da))))) (q (q (q (q (w 0x1d4c1bd8006805f 0xc633d80170db6 0x31ba015c0030055 0x19ec0018861078a) (w 0x13341d7403584aa 0x1af404a80208073 0x5dc01a81950072 0x544ec88c50056)) (q (w 0x22cc01888fd04ce 0x23dc2cf851f136e 0x228416280910006 0x1b6400888e1002e) (w 0xbc33d800511aa 0x51a010c8f90d26 0x131c29585290c12 0x27d42bf858107be))) (q (q (w 0xb1452787b11302 0x1dc44f940318d26 0x131c23688150296 0x26141d18075078a) (w 0x231400e803102ee 0x3426981af083a 0x23e434980210d32 0x2284008809111c2)) (q (w 0x86017867b002e 0x12fc42f80b311ed 0x397483988b3097a 0x52c1fb80470582) (w 0x27cc5c58add213e 0x1dc43fa879b0fae 0x204440a88190f8a 0x1446a8003098e)))) (q (q (q (w 0x5c45082c50122 0x44269867b11c2 0x380c30e820a8063 0x231415282ab1bf6) (w 0xd6001807500f6 0x23540b6802b0159 0xb40148091000a 0xd40188415190a)) (q (w 0x8400b85ad0022 0x42e201cc02f0cf6 0xc420a80390b5e 0x5c01785ad0006) (w 0xc60088021006a 0x14cc5c388df1ebd 0x6c201ac0030b5e 0xac459885f02ae))) (q (q (w 0x1a5c462803511ee 0x238400288d50062 0x5c45080110122 0xae01780210cf6) (w 0x23f445986db0511 0x235447b8a6310be 0x18b2018c8a1000a 0x22cc55886e1005a)) (q (w 0x33ac3a988fd0096 0x427c0cc90730062 0x26ac3e28931109a 0x293c3d987b10f6a) (w 0x8dc006802b02ee 0x1446a80210b5a 0x5c45082c50122 0xbc014801111c2)))))) (q (q (q (q (q (w 0x314c21a887a8043 0x44001875b122e 0xdb473380171142 0x1a3c00288d511c2) (w 0x16bc33c802111fe 0xa668d84cd19d6 0x23e45d280231c89 0x399c00b88a10052)) (q (w 0x2354470836d0da6 0x8e01088ff000a 0x261446f82c11d4d 0x6fc0a581ab02ee) (w 0xecc45983190386 0x1f443ba885f213e 0x21e443f87b50f8e 0x4416280910006))) (q (q (w 0x8dc47b836d1cce 0x8447f86d30032 0x2384450800511aa 0x2afc00b8023142e) (w 0x23841b686d31cce 0x23fc347800511aa 0x212426c40218042 0x263c299829d0332)) (q (w 0xbac001801d006a 0x6401080110122 0x228400288d50db2 0x1b6c3a488e1002e) (w 0x126481640239d8a 0x23da014c533200a 0x235445989970046 0x238400b88a1000a)))) (q (q (q (w 0xae34989b68047 0x3a6413b88f911ee 0x3b1436d802311f6 0x6445980030e92) (w 0x228400288d50db2 0x23e2011c8e1002e 0xd943a98c7f0056 0x211c4e688fb11fa)) (q (w 0x23dc0a08157132e 0x22cc18d8f17046e 0xae00288d50db2 0x84048801d05d5) (w 0x1446a86d90032 0x238400b88a10022 0xfdc36d8028803b 0x23b400087cb11fa))) (q (q (w 0xa62d780051e2e 0x266c47e89590025 0x16b401a8113053a 0x742d785330052) (w 0x1b6400c80230056 0x24417588a1058a 0xc6c01080170022 0x1446a88e11166)) (q (w 0x1a3c5b387f08027 0x22cc00988ff1cce 0x2284470800511aa 0x2d9c5a54013802e) (w 0x1f4443c88ff1cce 0x23540088091213e 0x4c16688c5000a 0x29043b240198042))))) (q (q (q (q (w 0x5f404b87450762 0x2ff420c826d02f2 0x16b409d800d09a6 0x1ffc47d802d01de) (w 0x1c36c83451d32 0x23f400c86db0ea6 0x1e643d087e91a4e 0x1f543e887d70fb6)) (q (w 0x92c34b807b0f9e 0xb344629057213e 0xb1401080130cfa 0x4404880171142) (w 0x1446a800311c2 0x259c03686aa800f 0x2442006c6d90a42 0x371c0ed40118156))) (q (q (w 0x2ddc21180988027 0x70422c81cb04fe 0x26ec0cd840d1bd2 0xd43458ab11456) (w 0x2d8433d85af0a66 0x41cc003825505a2 0x33c1dc401791b6 0x3c50f80d10786)) (q (w 0x42140c9818d099a 0xc0dc8f670b66 0x19ec00382d10f52 0x29a4440401991fe) (w 0x3b6434b8a43111a 0x32341ab401d851a 0x13b45364021813e 0x23ec13b8b7d11ee)))) (q (q (q (w 0x2db4349841d0dae 0x22cc47c8f170b42 0x447e86770eb2 0x1ea400288d50936) (w 0x20445104023800e 0x222c00a804b09a6 0x23e46e389a911fa 0x235400188ed1166)) (q (w 0xa60118007000a 0x23fc02588770795 0x1d5c47e88b311f2 0x1446a87490eb2) (w 0x168447c402b800e 0x180c1098140805f 0xbc2ae88ff1aae 0x1a4c20e888b09a6))) (q (q (w 0x23e478b88fb1352 0x1c002800311da 0x8e01580290046 0x84c0168a5b11fd) (w 0x12c43c88fd1b8e 0x1446a87cf0fa2 0x23f2014c0070f52 0x34fc47f8213004e)) (q (w 0x3d7c0bb88b311aa 0x231400288510a66 0x24d467582b104ea 0x8c00380030b5e) (w 0x87447e40278cf6 0x12c285802b96ce 0x235401387cf0052 0x9d446280051166)))))))) (q (q (q (q (q (q (w 0x19ec01180070b5e 0x19ec13a88c50d2e 0x9e00380230b5e 0x2d2c43b804b1165) (w 0xa600a800511aa 0x180c00c868f06e1 0x1446a8029118a 0x1d6447e87490046)) (q (w 0x1c013875711fe 0x1400f88d48033 0x21f42c48172803f 0x9e4c98391043a) (w 0xc2c2801f05a2 0x371c00c80230f52 0x50400c8a17000e 0xcc45940318032))) (q (q (w 0x2354450803111fa 0x1a018c019000a 0xf5a013c003004e 0x346444540338092) (w 0x2284161801f006b 0x6400388b30282 0xa447e401f8062 0x24c7fe88ff118a)) (q (w 0x8c003801f0516 0x333a00fc0190cf6 0x22cc445804b09a6 0x1446a88fd002a) (w 0x1c00f87491352 0x1ee2014c8c50006 0x19ec00f87491362 0xa46e380190046)))) (q (q (q (w 0x9c47f4029800e 0x372c53488fd0d1e 0x228444588fb0586 0x23544598f1711ee) (w 0x26a400c87a9000a 0x7c3a489b10006 0x1c16880230cf6 0x371c4898e528033)) (q (w 0x64018c749000e 0x66011801f0052 0x16a00dc01b1115 0x64135401f8032) (w 0xa401388fc8053 0x9e003802305a2 0x21f4019811b1841 0x23ca014c0070eae))) (q (q (w 0x22c4477889f20a6 0x9c09887b88073 0x8c00f828b0032 0x1ffc2418c85000e) (w 0x1364014839500a6 0xa2c3ab8019157a 0x8746518027003e 0xa636d80070046)) (q (w 0x2a6402988eb0ffd 0xc29d861318fe 0x7c14587570032 0x1c011821d004e) (w 0x144441403b8db6 0xe418c801d116a 0x1a5c01d802d06ae 0x142c50b802905ce))))) (q (q (q (q (w 0x235410e86db0262 0xa2c3ab80190f52 0x2314011801f000e 0x9bc002802715a2) (w 0x64137401d8032 0x251c0bf84e4804f 0x148c402880b0fde 0x13b42a7849f0a4a)) (q (w 0x55c53488fb16fa 0x1ea400288d5048e 0x1a3c45980070eb2 0x23b447b88a120b2) (w 0x2d9c5b688ff006e 0xc4fe8a17003a 0x9c7fe87590032 0x66011801f000e))) (q (q (w 0x23b4000819d11f9 0x600380030032 0xf6465e809f1919 0x4f41a7833b2182) (w 0xb7400187591646 0x413780070032 0x474012898a803b 0x19f436d817b0d4e)) (q (w 0x1d6400e800105ba 0x9bc1a780031646 0xf6200fc0070032 0xb7433e82810042) (w 0x4f43ac801d0002 0x64137834f0006 0x7447b4001800e 0xed428f88f8803b)))) (q (q (q (w 0x42d98e29003a 0x1664266801f11da 0x9bc591813d069e 0xb7433e87a90006) (w 0x1272000c0070032 0x43a48e5300de 0x15d401780c90e32 0x4c000401d89a6)) (q (w 0x4e00c80070f22 0x415410c83911189 0x23dc28f82671962 0x1446a88a10106) (w 0x1d5c20e84d30f52 0x23f400a87910b32 0x1c00c85750026 0x19f408f8b228027))) (q (q (w 0x7e00180070032 0x4e009801d11fd 0x200ec5b50d35 0x222a010c007006a) (w 0xc00380011352 0x222c1568f648047 0x6400080230eb2 0x15d40098021000e)) (q (w 0x24d415685b68027 0x400c80070006 0x222c00981a50aea 0x8e581871c8043) (w 0x23f47148015174a 0x269c59188ff0e92 0x1c00c87a90f22 0x9601085750006)))))) (q (q (q (q (q (w 0x1ea471580150045 0x2e9438c86930042 0x22ac00c40238aea 0x8c47e40278002) (w 0x15d401285b7004e 0x3bda011c013034a 0xe4441c81770432 0x28844628815147a)) (q (w 0x8c47f87570302 0x642698693002a 0x23f401085a5000e 0x15d401285b7004e) (w 0x23e2009c013034a 0x4c00380150056 0x4c47c40158a16 0x35bc07e80328027))) (q (q (w 0x1d5c4ee83911bc6 0xa2472c86e70016 0xb7433e88db003e 0x140098011000e) (w 0x292200fc0190002 0x1446a800d1fbe 0x26c2006c4d3002a 0x231446d801f01a2)) (q (w 0x3c33e88f7001a 0x4c008888b005a 0x1c00c800111f6 0x231405488fe801b) (w 0x5c45087910e92 0x3400e85af19d6 0xb7446a888b11f6 0x140098011000e)))) (q (q (q (w 0x30da006c0190002 0x24744168147178e 0x1dc03c8879069a 0x2e5c10b868f0a2a) (w 0x99c45088f709a6 0x371c3d488d51116 0x1b8447f8a170062 0x2c1ed853b1092)) (q (w 0x4204001801710c2 0x1c16e800d04aa 0x1400888db0cfa 0x3e00080190026) (w 0x1dfc63c8251028d 0xf6c3d488d51026 0x19f416e88610016 0x420400b8dc704ce))) (q (q (w 0x134c007860d0c16 0x23fc003868f1116 0x236c12a88490dc2 0xc00c80050022) (w 0x34009853b0002 0x30f400489d4803b 0x21b443c8a870652 0x182c133803111aa)) (q (w 0x212437088ff001e 0x5c47b853b11b6 0x1400882552102 0x346e388fd0026) (w 0xc00380190002 0x31e429281468013 0x134c0048813003a 0x222c47b860b0c1a))))) (q (q (w 0x14ec42486e111fe 0x5c430800b07b6 0x3412a90810006 0x236c33e800705ba) (w 0x400c80130022 0x204c00d4003801e 0x1a44729872110f2 0x1ea446a871906f2)) (q (w 0x140098011002a 0x346e388fd0032 0xc46280070002 0xa2c14281868003) (w 0x447f875706c2 0x6433e8013001a 0xe 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h45 h48 h54 h60 h100 h107 h112 h120
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have u43 := (R (R (R Z4124 u48 48) u107 107) u112 112)
  have u56 := (R (R (R Z4143 u48 48) u112 112) u120 120)
  have u124 := (R (R (R Z4144 u48 48) u60 60) u112 112)
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1102 70),(R u36 Z1705 36),(R u56 Z2809 56)⟩,⟨⟨(R Z495 u3 3),Z4015,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1316,(R u71 Z2000 71),(R u121 Z2978 121)⟩,⟨⟨(R u71 Z721 71),Z4147,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,(R (R Z2376 u109 109) u112 112),Z3196⟩,⟨Z907,Z1553,Z2619,Z3378⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3739,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1150 71),(R u43 Z1763 43),(R Z2853 u120 120)⟩,⟨⟨Z568,(R (R Z4040 u48 48) u112 112),Z568,Z568⟩,Z1359,(R Z2140 u41 41),(R u121 Z3038 121)⟩,⟨(R (R Z789 u72 72) u112 112),Z1485,(R u57 Z2493 57),Z3234⟩,⟨(R Z949 u67 67),Z1578,(R u56 (R u36 Z2653 36) 56),Z3462⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3803,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1214 u72 72) u120 120),(R Z1875 u5 5),(R u57 Z2923 57)⟩,⟨⟨Z618,Z4064,Z618,Z618⟩,Z1387,Z2169,(R u124 Z3103 124)⟩,⟨(R u65 Z832 65),Z1512,(R u121 Z2531 121),Z3260⟩,⟨Z1001,Z1620,(R Z2722 u54 54),Z3546⟩⟩,⟨⟨⟨Z453,Z3861,Z453,Z453⟩,(R u121 Z1258 121),(R u70 Z1950 70),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z670 70),(R (R Z4094 u48 48) u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u124 Z1416 124),(R u45 Z2291 45),(R u121 Z3142 121)⟩,⟨Z878,Z1532,Z2579,Z3319⟩,⟨Z1048,(R u1 Z1659 1),Z2752,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),Z1725,(R u56 Z2813 56)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4019,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1320,Z2005,(R u121 Z2982 121)⟩,⟨⟨(R u71 Z729 71),Z4156,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,(R Z2380 u109 109),Z3201⟩,⟨(R Z921 u3 3),Z1563,Z2627,Z3386⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3775,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R (R (R Z1797 u67 67) u100 100) u107 107),(R Z2857 u120 120)⟩,⟨⟨Z575,Z4047,Z575,Z575⟩,Z1371,Z2147,(R u124 Z3085 124)⟩,⟨(R u1 Z798 1),Z1490,(R u57 Z2502 57),Z3239⟩,⟨Z962,Z1585,(R u56 Z2660 56),Z3495⟩⟩,⟨⟨⟨Z422,Z3826,Z422,Z422⟩,(R u57 Z1226 57),(R (R Z1900 u69 69) u109 109),(R u121 Z2930 121)⟩,⟨⟨Z633,Z4071,Z633,Z633⟩,Z1403,(R u43 Z2195 43),(R u57 Z3110 57)⟩,⟨Z840,Z1517,(R Z2562 u54 54),Z3264⟩,⟨Z1013,Z1626,Z2729,Z3568⟩⟩,⟨⟨⟨Z460,Z3874,Z460,Z460⟩,Z1269,(R u7 Z1967 7),Z2946⟩,⟨⟨(R u70 Z677 70),Z4100,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u124 Z1421 124),(R u45 (R Z2301 u41 41) 45),Z3158⟩,⟨Z886,Z1536,Z2588,Z3325⟩,⟨(R u6 Z1060 6),(R u65 Z1676 65),Z2787,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3718,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1127 7),(R (R Z1742 u66 66) u100 100),Z2823⟩,⟨⟨Z527,Z4027,Z527,Z527⟩,Z1336,(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),(R u57 Z3012 57)⟩,⟨⟨Z739,Z4167,Z739,Z739⟩,Z1477,(R u45 (R u43 Z2395 43) 45),Z3207⟩,⟨Z931,Z1567,Z2643,Z3417⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3782,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u56 Z1172 56),(R u36 Z1817 36),(R u56 (R Z2883 u54 54) 56)⟩,⟨⟨Z580,Z4052,Z580,Z580⟩,Z1375,Z2154,(R u124 Z3095 124)⟩,⟨(R u1 Z806 1),Z1494,Z2511,Z3245⟩,⟨Z977,Z1603,Z2677,Z3508⟩⟩,⟨⟨⟨Z434,Z3830,Z434,Z434⟩,(R u57 Z1234 57),(R u6 Z1923 6),(R u121 Z2934 121)⟩,⟨⟨(R u6 Z647 6),Z4077,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u124 Z1408 124),(R u43 Z2227 43),(R u57 (R u45 Z3117 45) 57)⟩,⟨Z854,Z1522,(R Z2566 u54 54),(R u56 Z3279 56)⟩,⟨(R Z1027 u5 5),Z1635,Z2739,Z3575⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3879,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1293,(R u7 Z1976 7),(R u57 Z2954 57)⟩,⟨⟨(R u7 Z697 7),Z4117,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1450,(R u45 Z2335 45),Z3181⟩,⟨(R Z895 u66 66),Z1540,Z2592,Z3335⟩,⟨(R u70 Z1086 70),(R u65 Z1684 65),(R Z2800 u120 120),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3724,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u43 (R u36 Z1751 36) 43),Z2846⟩,⟨⟨Z553,Z4033,Z553,Z553⟩,Z1347,(R (R Z2112 u107 107) u109 109),(R u124 (R u121 Z3026 121) 124)⟩,⟨Z768,Z1481,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3211⟩,⟨Z939,Z1572,Z2647,Z3437⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3789,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1184 u8 8),Z1852,(R u57 Z2916 57)⟩,⟨⟨(R Z601 u5 5),Z4058,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1380,Z2164,(R u124 Z3099 124)⟩,⟨(R u65 Z824 65),Z1508,(R u121 Z2523 121),Z3256⟩,⟨Z993,Z1612,Z2700,Z3514⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3839,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1251 121),(R u70 Z1941 70),(R u121 Z2938 121)⟩,⟨⟨(R u70 Z661 70),Z4085,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R (R (R Z2271 u100 100) u107 107) u112 112),(R u57 (R u45 Z3124 45) 57)⟩,⟨(R Z866 u2 2),Z1528,Z2571,(R u124 Z3303 124)⟩,⟨Z1039,Z1639,Z2748,Z3589⟩⟩,⟨⟨⟨(R u43 Z481 43),Z3883,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1298,(R u71 Z1991 71),(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z709,(R (R Z4141 u48 48) u112 112),Z709,Z709⟩,Z1455,Z2346,Z3187⟩,⟨Z900,Z1547,Z2610,Z3372⟩,⟨(R u70 Z1095 70),(R u36 Z1695 36),(R Z2805 u120 120),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3688,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1103 70),(R u36 Z1707 36),(R u56 Z2810 56)⟩,⟨⟨Z503,Z4016,Z503,Z503⟩,Z1317,(R u71 Z2002 71),(R u121 Z2979 121)⟩,⟨⟨(R u71 Z723 71),Z4148,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R (R Z2377 u109 109) u112 112),Z3198⟩,⟨Z913,Z1559,Z2620,Z3382⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3756,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1152 71),Z1784,(R Z2854 u120 120)⟩,⟨⟨Z569,Z4041,Z569,Z569⟩,Z1365,(R Z2141 u41 41),(R u121 Z3040 121)⟩,⟨(R (R Z790 u72 72) u112 112),Z1486,(R u57 Z2496 57),Z3235⟩,⟨(R Z950 u67 67),Z1579,(R u56 Z2654 56),Z3469⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3805,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1216,Z1881,(R u57 Z2925 57)⟩,⟨⟨(R (R Z628 u69 69) u109 109),Z4066,(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,Z1389,(R u43 (R Z2191 u41 41) 43),(R u124 Z3104 124)⟩,⟨(R u65 Z834 65),Z1513,(R u121 Z2532 121),Z3261⟩,⟨Z1002,Z1622,(R Z2723 u54 54),Z3563⟩⟩,⟨⟨⟨Z454,Z3866,Z454,Z454⟩,(R u121 Z1260 121),(R u70 Z1951 70),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z673 70),Z4095,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u124 Z1417 124),(R u45 (R Z2297 u41 41) 45),(R u121 Z3144 121)⟩,⟨Z880,Z1533,Z2580,Z3320⟩,⟨(R Z1051 u69 69),(R u65 Z1670 65),Z2784,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3712,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1118 7),Z1727,(R u56 Z2814 56)⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R (R Z4024 u48 48) u112 112),(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1321,Z2011,Z2999⟩,⟨⟨(R u71 Z730 71),Z4157,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,Z2382,Z3204⟩,⟨Z926,Z1564,Z2630,Z3388⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3776,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1163,(R u36 Z1800 36),(R u56 (R Z2880 u54 54) 56)⟩,⟨⟨Z577,Z4048,Z577,Z577⟩,Z1372,Z2148,(R u124 Z3088 124)⟩,⟨(R u1 Z800 1),Z1491,(R u57 Z2503 57),Z3241⟩,⟨Z973,Z1587,(R u36 Z2663 36),Z3498⟩⟩,⟨⟨⟨Z424,Z3827,Z424,Z424⟩,(R u57 Z1229 57),(R (R Z1903 u69 69) u109 109),(R u121 Z2931 121)⟩,⟨⟨(R u6 Z635 6),Z4072,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,(R u43 (R Z2196 u41 41) 43),(R u57 (R u45 Z3111 45) 57)⟩,⟨Z845,Z1518,(R Z2563 u54 54),(R u56 Z3266 56)⟩,⟨Z1019,Z1628,Z2730,Z3569⟩⟩,⟨⟨⟨Z463,Z3875,Z463,Z463⟩,Z1290,(R u7 Z1968 7),(R u57 Z2951 57)⟩,⟨⟨(R u70 Z679 70),Z4101,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1422,(R u45 (R Z2302 u41 41) 45),Z3177⟩,⟨Z889,Z1537,Z2589,Z3327⟩,⟨(R u6 Z1063 6),(R u65 Z1679 65),Z2788,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3719,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1129 7),(R (R Z1745 u66 66) u100 100),Z2843⟩,⟨⟨Z550,Z4030,Z550,Z550⟩,Z1344,(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),(R u57 (R u43 Z3013 43) 57)⟩,⟨Z745,Z1478,(R u45 Z2396 45),Z3208⟩,⟨Z933,Z1569,Z2644,Z3424⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3784,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u56 Z1176 56),(R u36 Z1820 36),(R u56 (R Z2885 u54 54) 56)⟩,⟨⟨(R u45 Z590 45),(R (R Z4055 u48 48) u112 112),(R u45 Z590 45),(R u45 Z590 45)⟩,Z1376,Z2156,(R u124 Z3096 124)⟩,⟨(R u1 Z808 1),Z1496,(R u121 Z2516 121),Z3246⟩,⟨Z978,Z1609,(R u124 Z2682 124),Z3509⟩⟩,⟨⟨⟨Z437,Z3833,Z437,Z437⟩,(R u57 Z1235 57),(R Z1926 u54 54),(R u121 Z2935 121)⟩,⟨⟨(R u6 Z650 6),Z4079,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,(R u43 (R u36 Z2232 36) 43),(R u57 Z3118 57)⟩,⟨Z856,Z1523,(R Z2567 u54 54),(R u124 Z3291 124)⟩,⟨Z1032,Z1636,Z2742,Z3577⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3880,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1294,(R u7 Z1977 7),(R u57 Z2955 57)⟩,⟨⟨(R u7 Z701 7),Z4118,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1451,(R u45 Z2336 45),(R Z3182 u54 54)⟩,⟨(R Z896 u66 66),Z1541,Z2593,Z3337⟩,⟨(R u70 Z1089 70),(R u65 Z1685 65),(R Z2801 u120 120),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3733,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u36 Z1752 36),Z2847⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,Z1348,Z2117,(R u124 (R u121 Z3027 121) 124)⟩,⟨Z771,Z1482,(R (R (R Z2431 u107 107) u109 109) u112 112),Z3231⟩,⟨Z942,Z1573,(R u56 Z2648 56),Z3439⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3791,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1200,(R u45 Z1860 45),(R u57 Z2918 57)⟩,⟨⟨Z607,Z4061,Z607,Z607⟩,Z1381,Z2166,(R u124 Z3100 124)⟩,⟨(R u65 Z826 65),Z1509,(R u121 Z2525 121),Z3257⟩,⟨Z998,Z1613,Z2712,Z3517⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3840,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u121 Z1252 121),(R u70 Z1944 70),(R u121 Z2939 121)⟩,⟨⟨(R u70 Z664 70),Z4088,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,(R u45 Z2278 45),(R u121 Z3132 121)⟩,⟨(R Z868 u2 2),Z1529,Z2573,(R (R Z3314 u112 112) u120 120)⟩,⟨Z1041,Z1640,Z2749,Z3591⟩⟩,⟨⟨⟨(R u43 Z484 43),Z3884,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1303,(R u71 Z1993 71),(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨(R u71 Z714 71),(R (R Z4142 u48 48) u112 112),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2348,Z3188⟩,⟨Z902,Z1549,Z2615,Z3373⟩,⟨(R u70 Z1097 70),(R u36 Z1696 36),Z2806,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,Z1710,(R u56 Z2811 56)⟩,⟨⟨Z506,Z4017,Z506,Z506⟩,Z1318,(R u71 Z2003 71),(R u121 Z2980 121)⟩,⟨⟨(R u71 Z726 71),Z4151,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,(R (R Z2378 u109 109) u112 112),Z3199⟩,⟨Z916,Z1561,Z2624,Z3384⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3763,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R (R (R Z1794 u67 67) u100 100) u107 107),(R Z2855 u120 120)⟩,⟨⟨Z571,Z4042,Z571,Z571⟩,Z1369,Z2144,(R u124 Z3083 124)⟩,⟨(R (R Z791 u72 72) u112 112),Z1487,(R u57 Z2497 57),Z3236⟩,⟨Z951,Z1581,(R u36 Z2657 36),Z3488⟩⟩,⟨⟨⟨Z417,Z3806,Z417,Z417⟩,(R u57 Z1220 57),Z1884,(R u57 Z2927 57)⟩,⟨⟨(R (R Z631 u69 69) u109 109),(R (R Z4069 u48 48) u112 112),(R (R Z631 u69 69) u109 109),(R (R Z631 u69 69) u109 109)⟩,Z1392,(R u43 (R Z2193 u41 41) 43),Z3105⟩,⟨(R u65 Z835 65),Z1514,Z2537,Z3262⟩,⟨Z1003,Z1623,(R Z2724 u54 54),Z3564⟩⟩,⟨⟨⟨Z457,Z3868,Z457,Z457⟩,(R u121 Z1261 121),Z1952,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z674 70),Z4096,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u124 Z1419 124),(R u45 (R Z2299 u41 41) 45),(R u121 Z3149 121)⟩,⟨Z882,Z1534,Z2581,Z3321⟩,⟨(R Z1053 u69 69),(R u65 Z1673 65),Z2785,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3713,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1122 7),Z1736,(R u56 Z2815 56)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4025,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1322,(R u56 (R u36 Z2017 36) 56),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z732 71),Z4160,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1475,(R u45 (R u43 Z2393 43) 45),Z3205⟩,⟨Z928,Z1565,Z2641,Z3412⟩⟩,⟨⟨⟨Z368,Z3778,Z368,Z368⟩,Z1168,(R u36 Z1810 36),(R u56 (R Z2881 u54 54) 56)⟩,⟨⟨Z578,Z4049,Z578,Z578⟩,Z1373,Z2150,(R u124 Z3089 124)⟩,⟨(R u1 Z802 1),Z1492,(R u57 Z2505 57),Z3242⟩,⟨Z974,Z1590,(R u56 (R u36 Z2666 36) 56),Z3501⟩⟩,⟨⟨⟨Z431,Z3828,Z431,Z431⟩,(R u57 Z1231 57),Z1905,(R u121 Z2932 121)⟩,⟨⟨(R u6 Z638 6),Z4075,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u124 Z1405 124),Z2223,(R u57 Z3112 57)⟩,⟨Z847,Z1519,(R Z2564 u54 54),Z3268⟩,⟨Z1022,Z1629,Z2733,Z3572⟩⟩,⟨⟨⟨Z466,Z3876,Z466,Z466⟩,Z1291,(R u7 Z1973 7),(R u57 Z2952 57)⟩,⟨⟨Z682,(R (R Z4115 u48 48) u112 112),Z682,Z682⟩,Z1428,Z2329,(R Z3179 u54 54)⟩,⟨(R Z892 u66 66),Z1538,Z2590,Z3331⟩,⟨(R u6 Z1069 6),(R u65 Z1681 65),Z2796,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3721,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1130 7),Z1746,Z2844⟩,⟨⟨Z551,Z4031,Z551,Z551⟩,Z1345,(R u121 Z2098 121),(R u57 Z3014 57)⟩,⟨Z751,Z1479,(R u43 Z2399 43),Z3209⟩,⟨Z935,Z1570,Z2645,Z3427⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3786,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u56 Z1178 56),(R u36 Z1823 36),(R u57 Z2914 57)⟩,⟨⟨(R u45 Z596 45),Z4056,(R u45 Z596 45),(R u45 Z596 45)⟩,Z1377,Z2158,(R u124 Z3097 124)⟩,⟨(R u1 Z809 1),Z1497,(R u121 Z2519 121),Z3247⟩,⟨Z981,Z1610,(R u124 Z2688 124),Z3510⟩⟩,⟨⟨⟨Z440,Z3835,Z440,Z440⟩,(R u121 Z1246 121),(R u70 Z1938 70),(R u121 Z2936 121)⟩,⟨⟨(R u6 Z651 6),(R (R Z4082 u48 48) u112 112),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u124 Z1410 124),(R u36 Z2238 36),(R u57 (R u45 Z3122 45) 57)⟩,⟨Z858,Z1525,Z2568,Z3294⟩,⟨Z1035,Z1637,Z2745,Z3578⟩⟩,⟨⟨⟨Z474,Z3881,Z474,Z474⟩,Z1295,(R u7 Z1978 7),(R u57 Z2956 57)⟩,⟨⟨(R u7 Z704 7),Z4122,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1452,(R u45 Z2337 45),(R Z3183 u54 54)⟩,⟨(R Z897 u66 66),Z1545,Z2594,Z3339⟩,⟨(R u70 Z1091 70),Z1687,(R Z2802 u120 120),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3735,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u43 (R u36 Z1754 36) 43),Z2849⟩,⟨⟨Z562,Z4035,Z562,Z562⟩,Z1350,Z2135,(R u124 (R u121 Z3029 121) 124)⟩,⟨Z777,Z1483,Z2488,Z3232⟩,⟨(R Z945 u67 67),Z1575,(R u36 Z2650 36),Z3445⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3792,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1212 u72 72) u120 120),(R u45 Z1866 45),(R u57 Z2919 57)⟩,⟨⟨Z609,Z4062,Z609,Z609⟩,Z1383,Z2167,(R u124 Z3101 124)⟩,⟨(R u65 Z828 65),Z1510,(R u121 Z2528 121),Z3258⟩,⟨Z999,Z1617,Z2713,Z3519⟩⟩,⟨⟨⟨Z450,Z3841,Z450,Z450⟩,(R u121 Z1255 121),(R u70 Z1946 70),(R u121 Z2940 121)⟩,⟨⟨(R u70 Z667 70),Z4089,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1414 124),(R u45 Z2279 45),(R u121 Z3136 121)⟩,⟨Z873,Z1530,Z2574,Z3317⟩,⟨Z1043,(R u1 Z1647 1),Z2750,Z3593⟩⟩,⟨⟨⟨(R u43 Z490 43),Z3885,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1307,(R u71 Z1997 71),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u71 Z717 71),(R (R Z4145 u48 48) u112 112),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2372,Z3192⟩,⟨Z903,Z1550,Z2616,Z3375⟩,⟨(R u70 Z1099 70),Z1701,(R u56 Z2807 56),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1113 7),Z1724,(R u56 Z2812 56)⟩,⟨⟨Z512,Z4018,Z512,Z512⟩,Z1319,(R u71 Z2004 71),(R u121 Z2981 121)⟩,⟨⟨(R u71 Z727 71),Z4153,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,(R (R Z2379 u109 109) u112 112),Z3200⟩,⟨(R Z919 u3 3),Z1562,Z2626,Z3385⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3774,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R (R (R Z1796 u67 67) u100 100) u107 107),(R Z2856 u120 120)⟩,⟨⟨Z574,Z4046,Z574,Z574⟩,Z1370,Z2145,(R u124 Z3084 124)⟩,⟨(R u1 Z795 1),Z1488,(R u57 Z2499 57),Z3237⟩,⟨Z952,Z1584,(R u56 (R u36 Z2659 36) 56),Z3491⟩⟩,⟨⟨⟨Z421,Z3823,Z421,Z421⟩,(R u57 Z1223 57),Z1890,(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨(R (R Z632 u69 69) u109 109),Z4070,(R (R Z632 u69 69) u109 109),(R (R Z632 u69 69) u109 109)⟩,Z1402,(R u43 (R Z2194 u41 41) 43),(R u57 Z3106 57)⟩,⟨(R u65 Z837 65),Z1516,Z2541,Z3263⟩,⟨Z1004,Z1625,(R Z2725 u54 54),Z3566⟩⟩,⟨⟨⟨Z459,Z3873,Z459,Z459⟩,Z1263,Z1958,(R u121 Z2945 121)⟩,⟨⟨(R u70 Z676 70),Z4097,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u124 Z1420 124),(R u45 Z2300 45),(R Z3155 u109 109)⟩,⟨Z884,Z1535,Z2586,Z3323⟩,⟨Z1057,(R u65 Z1675 65),Z2786,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3716,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1126 7),(R (R Z1741 u66 66) u100 100),Z2817⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4026,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1329,(R u56 (R u36 Z2023 36) 56),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z735,Z4161,Z735,Z735⟩,Z1476,(R u45 (R u43 Z2394 43) 45),Z3206⟩,⟨Z929,Z1566,Z2642,Z3415⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3780,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u56 Z1170 56),(R u36 Z1812 36),(R u56 (R Z2882 u54 54) 56)⟩,⟨⟨Z579,Z4050,Z579,Z579⟩,Z1374,Z2152,(R u124 Z3090 124)⟩,⟨(R u1 Z804 1),Z1493,(R u57 Z2506 57),Z3244⟩,⟨Z976,Z1595,(R u124 Z2675 124),Z3505⟩⟩,⟨⟨⟨Z433,Z3829,Z433,Z433⟩,(R u57 Z1232 57),(R u6 Z1914 6),(R u121 Z2933 121)⟩,⟨⟨(R u6 Z644 6),Z4076,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1406,(R u43 (R u36 Z2225 36) 43),(R u57 Z3116 57)⟩,⟨Z849,Z1520,Z2565,(R u56 Z3273 56)⟩,⟨(R Z1025 u5 5),Z1634,Z2736,Z3574⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3877,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1292,(R u7 Z1974 7),(R u57 Z2953 57)⟩,⟨⟨Z686,Z4116,Z686,Z686⟩,Z1442,(R u45 Z2334 45),(R Z3180 u54 54)⟩,⟨(R Z894 u66 66),Z1539,Z2591,Z3333⟩,⟨(R u6 Z1074 6),(R u65 Z1682 65),Z2797,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3722,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),(R u43 (R u36 Z1748 36) 43),Z2845⟩,⟨⟨Z552,Z4032,Z552,Z552⟩,Z1346,(R u121 Z2100 121),(R u57 (R u43 Z3015 43) 57)⟩,⟨(R (R Z761 u8 8) u48 48),Z1480,(R (R (R Z2429 u107 107) u109 109) u112 112),Z3210⟩,⟨Z937,Z1571,Z2646,Z3434⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3787,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u56 Z1181 56),(R u36 Z1824 36),(R u57 Z2915 57)⟩,⟨⟨(R u45 Z599 45),Z4057,(R u45 Z599 45),(R u45 Z599 45)⟩,Z1378,Z2161,(R u124 Z3098 124)⟩,⟨(R u65 Z821 65),Z1499,(R u121 Z2522 121),Z3251⟩,⟨Z990,Z1611,(R (R Z2696 u100 100) u120 120),Z3512⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3837,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u121 Z1249 121),(R u70 Z1940 70),(R u121 Z2937 121)⟩,⟨⟨(R u6 Z653 6),Z4084,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u124 Z1411 124),(R u124 Z2265 124),(R u57 Z3123 57)⟩,⟨Z860,Z1526,Z2570,(R u124 Z3297 124)⟩,⟨Z1037,Z1638,Z2747,Z3579⟩⟩,⟨⟨⟨(R u43 Z478 43),Z3882,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1297,Z1979,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u7 Z706 7),(R (R Z4140 u48 48) u112 112),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1453,(R u45 Z2339 45),(R Z3184 u54 54)⟩,⟨Z898,Z1546,Z2607,Z3341⟩,⟨(R u70 Z1093 70),Z1693,(R Z2803 u120 120),Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3737,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),(R u43 Z1760 43),Z2850⟩,⟨⟨Z566,Z4037,Z566,Z566⟩,Z1353,(R Z2138 u41 41),(R u121 Z3036 121)⟩,⟨(R (R Z787 u72 72) u112 112),Z1484,(R u57 Z2490 57),Z3233⟩,⟨(R Z947 u67 67),Z1576,Z2651,Z3446⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3801,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1213 u72 72) u120 120),(R u45 Z1869 45),(R u57 Z2920 57)⟩,⟨⟨Z612,Z4063,Z612,Z612⟩,Z1386,Z2168,(R u124 Z3102 124)⟩,⟨(R u65 Z830 65),Z1511,(R u121 Z2529 121),Z3259⟩,⟨Z1000,Z1619,(R Z2721 u54 54),Z3521⟩⟩,⟨⟨⟨Z451,Z3854,Z451,Z451⟩,(R u121 Z1257 121),(R u70 Z1949 70),(R u121 Z2941 121)⟩,⟨⟨(R u70 Z668 70),Z4091,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,(R u45 Z2280 45),(R u121 Z3138 121)⟩,⟨Z875,Z1531,Z2577,Z3318⟩,⟨Z1045,(R u1 Z1650 1),Z2751,Z3596⟩⟩,⟨⟨⟨(R u43 Z493 43),Z3886,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1312,(R u71 Z1999 71),(R u121 Z2977 121)⟩,⟨⟨(R u71 Z720 71),(R (R Z4146 u48 48) u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2374,Z3195⟩,⟨Z905,Z1552,Z2618,Z3376⟩,⟨(R u70 Z1100 70),(R u36 Z1704 36),(R u56 Z2808 56),Z3670⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
