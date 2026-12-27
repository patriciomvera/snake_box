import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 3457381) (lf 141841429446674) (lf 141841429446674)) (lf 3288719399) (lf 125908377182403) (lf 1144045712428351662)) (node (node (lf 100615985488019) (lf 116560312827956) (lf 100615985488019) (lf 100615985488019)) (lf 93696104730989123407855638) (lf 16040714439) (lf 15638143161)) (node (lf 10671579287) (lf 9224227824150620029098) (lf 8657805393) (lf 9408965512754617893054)) (node (lf 56628540153895) (lf 140200686117047) (lf 9076843046387410583718) (lf 3457325))) (node (node (node (lf 1433759) (lf 3473779) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 15436726471) (lf 2023651)) (node (node (lf 119307280507017) (lf 105565599039546) (lf 119307280507017) (lf 119307280507017)) (lf 31339772813353) (lf 121510599237843) (lf 8255266875)) (node (lf 106113677893785) (lf 68723839311917) (lf 15772459235) (lf 3260675)) (node (lf 1035923583082487970) (lf 35738356162593) (lf 13355992207350703931434) (lf 3359035))) (node (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 129206509461699) (lf 7852433461)) (node (node (lf 102815008776339) (lf 126458065109076) (lf 102815008776339) (lf 102815008776339)) (lf 12953526455) (lf 22951804950) (lf 141304224768237)) (node (lf 12013854883) (lf 139101174472861) (lf 130307766132963) (lf 3293455)) (node (lf 8560118005452542083208) (lf 141300197728417) (lf 130307900350637) (lf 3408201))) (node (node (node (lf 117110136316053) (lf 138548666662936) (lf 117110136316053) (lf 117110136316053)) (lf 101716973740197) (lf 15906480325) (lf 974951)) (node (node (lf 14832378013) (lf 139653681234026) (lf 14832378013) (lf 14832378013)) (lf 33539064487963) (lf 8389369941) (lf 115457138711704186634747966)) (node (lf 125905692565667) (lf 69823350956087) (lf 9003074085041038983332) (lf 3178785)) (node (lf 837765199746654370) (lf 15235326147) (lf 69826438324271) (lf 3473751)))) (node (node (node (node (lf 13020446866) (lf 3457383) (lf 13020446866) (lf 13020446866)) (lf 91277957943850287122169894) (lf 125358554316997) (lf 958515)) (node (node (lf 100066162565266) (lf 1474612) (lf 100066162565266) (lf 100066162565266)) (lf 101717107957927) (lf 663631) (lf 1108019664322756792)) (node (lf 14966579351) (lf 9224227823600260169882) (lf 193522637078560) (lf 8658083905)) (node (lf 10847144907794660253730) (lf 105015911309471) (lf 7047274597) (lf 3391797))) (node (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 5436399625) (lf 2056403)) (node (node (lf 7969714099905612644488) (lf 128655343566906) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772715033) (lf 121510330785941) (lf 16980598971)) (node (lf 105563922071704) (lf 106115557187757) (lf 15504007363) (lf 3547567)) (node (lf 26940786663461) (lf 96718788228421268288241712) (lf 130307900137643) (lf 3162431))) (node (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (lf 12282388643) (lf 5436448843) (lf 2007253)) (node (node (lf 1286173) (lf 139652204838996) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 188024407769110) (lf 141304224653533)) (node (lf 8338730055520019054755) (lf 9298023808194401697964) (lf 130307497681061) (lf 3277077)) (node (lf 58826892337187) (lf 9445602264933595480224) (lf 139104127590573) (lf 3195211))) (node (node (node (lf 954862087250813074) (lf 102265856147496) (lf 954862087250813074) (lf 954862087250813074)) (lf 101716973625493) (lf 5436465227) (lf 2023655)) (node (lf 8117414157133615939732) (lf 94905178124558541550665770) (lf 8389369885) (lf 14093884496544902529086)) (node (lf 125906229469349) (lf 69823216705583) (lf 108203214782563847118798886) (lf 3178789)) (node (lf 11068316686594672508964) (lf 14161633475) (lf 13503584176538181550126) (lf 3391835)))) (node (node (node (node (lf 147339658756124) (lf 3457387) (lf 147339658756124) (lf 147339658756124)) (lf 16040468655) (lf 647239) (lf 811059)) (node (node (lf 18143619768329) (lf 105565330604086) (lf 18143619768329) (lf 18143619768329)) (lf 7010591510958326464662) (lf 14295916739) (lf 8523849851)) (node (lf 35736342749209) (lf 68723839311931) (lf 6778806339) (lf 17249067201)) (node (lf 100617059377319) (lf 140200551833775) (lf 15638257893) (lf 3522869))) (node (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 1663051) (lf 1728691)) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 119311307415701) (lf 1144052860663447738)) (node (lf 6644097059) (lf 103916399665309) (lf 8634112179769926238370) (lf 3244301)) (node (lf 89464347826477860678565896) (lf 141300197744829) (lf 9224444023324234498250) (lf 3375425))) (node (node (node (lf 10182981059645553156114) (lf 100065759117336) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 6241787981) (lf 16980549813)) (node (node (lf 4093911069) (lf 138553766936676) (lf 4093911069) (lf 4093911069)) (lf 12416622761) (lf 190223699640346) (lf 9445872513900345131228)) (node (lf 55528088969251) (lf 9298023808193998979228) (lf 134705812644037) (lf 3375385)) (node (lf 10994736874783114616866) (lf 5033730115) (lf 1135037413930401964) (lf 3391829))) (node (node (node (lf 2080579607) (lf 126455112319016) (lf 2080579607) (lf 2080579607)) (lf 9002857885867424759956) (lf 7449731147) (lf 16577781943)) (node (lf 2080595991) (lf 103916399648939) (lf 138553297895628) (lf 141304358887615)) (node (lf 1026919682362613922) (lf 96111964126363120197550110) (lf 128108608643239) (lf 3309863)) (node (lf 15906218155) (lf 5704818755) (lf 140203773485263) (lf 3375457)))) (node (node (node (node (lf 13691617436) (lf 3482023) (lf 13691617436) (lf 13691617436)) (lf 12819226791) (lf 6912860231) (lf 2007267)) (node (node (lf 10330428896601853558792) (lf 128655075131446) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 9076653869361651826838) (lf 1531287651155091524) (lf 8523833451)) (node (lf 4362346525) (lf 68723570860061) (lf 6913024035) (lf 3187075)) (node (lf 127005338427555) (lf 9371810785588751548574) (lf 128108541542568) (lf 3473719))) (node (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 12175328513094859710530) (lf 8389566549)) (node (node (lf 10404224882845128286226) (lf 1572928) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974297) (lf 9002984002601856041108) (lf 114852675792889672658288700)) (node (lf 11476967587) (lf 106115557138605) (lf 13134550210374361710628) (lf 3162383)) (node (lf 128104447385737) (lf 141300197744801) (lf 9224435015574619766954) (lf 3506497))) (node (node (node (lf 117108525670547) (lf 125354526933016) (lf 117108525670547) (lf 117108525670547)) (lf 93091568025198314593337364) (lf 15906480331) (lf 2023543)) (node (node (lf 12684861595) (lf 138553901154406) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 761941) (lf 9335178535360133824700)) (node (lf 55528894341157) (lf 35738356244511) (lf 9003074085041039229092) (lf 3522841)) (node (lf 129205167038635) (lf 6644392003) (lf 69826438324327) (lf 3539285))) (node (node (node (lf 10256632915856673923090) (lf 139649252048936) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1499191) (lf 13893198023) (lf 17248985305)) (node (lf 10805829787) (lf 105015911276699) (lf 1135028616360984732) (lf 9445881521099734106302)) (node (lf 25841275035683) (lf 106115691405471) (lf 131407143297191) (lf 3457321)) (node (lf 12684992677) (lf 6778691653) (lf 1144045712696983758) (lf 3514795))))) (node (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 125908377247941) (lf 974965)) (node (node (lf 86871620378770) (lf 125356405981236) (lf 86871620378770) (lf 86871620378770)) (lf 93696104703966975552176150) (lf 16040845519) (lf 1153056760913527000)) (node (lf 12819095707) (lf 9224227824150620029082) (lf 193522637176912) (lf 2105473)) (node (lf 56628540137507) (lf 140200686117039) (lf 9076870068535266164902) (lf 3440943))) (node (node (node (lf 1695903) (lf 3506547) (lf 1695903) (lf 1695903)) (lf 35737416622121) (lf 5436399685) (lf 2023635)) (node (node (lf 119307280490633) (lf 116560715481146) (lf 119307280490633) (lf 119307280490633)) (lf 31339772813337) (lf 119311307530437) (lf 1007675)) (node (lf 88521290514584) (lf 68723570810925) (lf 15369789635) (lf 3449251)) (node (lf 1035927981531660455) (lf 70922862583857) (lf 131407546245323) (lf 3391803))) (node (node (node (lf 29138736029715) (lf 3408255) (lf 29138736029715) (lf 29138736029715)) (lf 12148170915) (lf 113263389532354) (lf 13724936101521842143284)) (node (node (lf 86871888846994) (lf 128657088397396) (lf 86871888846994) (lf 86871888846994)) (lf 101717107875993) (lf 22952198166) (lf 141304224768221)) (node (lf 15235080355) (lf 139100905971885) (lf 128108474425541) (lf 3178773)) (node (lf 8560118009301034123400) (lf 7121298999747529801888) (lf 139104127639757) (lf 3424585))) (node (node (node (lf 117110136348821) (lf 139648178307096) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740181) (lf 15906611405) (lf 7986798647)) (node (node (lf 12684861589) (lf 2064508) (lf 12684861589) (lf 12684861589)) (lf 33539064422427) (lf 8389369941) (lf 14093889002893577470014)) (node (lf 125906229436579) (lf 69823350956079) (lf 1892455) (lf 3211553)) (node (lf 1053937981860438178) (lf 13624729795) (lf 69826438291535) (lf 3490135)))) (node (node (node (node (lf 2751668233) (lf 3539303) (lf 2751668233) (lf 2751668233)) (lf 11879702699) (lf 1630279) (lf 1007735)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 105015777091751) (lf 663629) (lf 1153056760108089528)) (node (lf 14966841503) (lf 1548349) (lf 1859683) (lf 8658067521)) (node (lf 10847144912193109418018) (lf 140200551866551) (lf 57731273498665) (lf 3424565))) (node (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 97318457409704) (lf 7047094341) (lf 2056371)) (node (node (lf 7969822186296669536392) (lf 1523770) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542185) (lf 117112149942421) (lf 17114816747)) (node (lf 2617548835) (lf 106115557187741) (lf 15504007331) (lf 3383707)) (node (lf 89464347826477860678582308) (lf 96718788228421268288241696) (lf 131407411962027) (lf 3244351))) (node (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 5167996997) (lf 2007221)) (node (node (lf 2214830107) (lf 126459138850916) (lf 2214830107) (lf 2214830107)) (lf 106115288703129) (lf 14564368537) (lf 141304224653501)) (node (lf 1351717) (lf 9298023808194401697948) (lf 125909316706469) (lf 3162391)) (node (lf 58827831877675) (lf 9445602264933327044768) (lf 1135037413930598604) (lf 3244363))) (node (node (node (lf 954862087519273109) (lf 105564391079976) (lf 954862087519273109) (lf 954862087519273109)) (lf 103915996881045) (lf 5436465223) (lf 2023607)) (node (lf 1302559) (lf 94905178124558541550665754) (lf 68725718556749) (lf 141304358985967)) (node (lf 125906229502117) (lf 69823216705567) (lf 108203214755541699262988326) (lf 3162407)) (node (lf 11879686315) (lf 15235375299) (lf 140203773485287) (lf 3440987)))) (node (node (node (node (lf 1417373) (lf 3162479) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 6912860231) (lf 13651140118578578866226)) (node (node (lf 31338296188951) (lf 116560447045686) (lf 31338296188951) (lf 31338296188951)) (lf 9076653869361651925158) (lf 14295916691) (lf 8389615723)) (node (lf 2214846489) (lf 33539064504365) (lf 6778806307) (lf 17249050817)) (node (lf 127005338443943) (lf 140200551833759) (lf 128108608659625) (lf 3359031))) (node (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 7181279307) (lf 9224480056518695862450)) (node (node (lf 3959660571) (lf 125357211287616) (lf 3959660571) (lf 3959660571)) (lf 11511056563710617518104) (lf 121510330671253) (lf 2072701)) (node (lf 6644129827) (lf 139100906021045) (lf 1876069) (lf 3260685)) (node (lf 97318121824421) (lf 106115691389089) (lf 9224444023324234498218) (lf 3408193))) (node (node (node (lf 99516071190675) (lf 102264782405656) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834789) (lf 6241755205) (lf 16443547861)) (node (node (lf 6241361941) (lf 139653278580836) (lf 6241361941) (lf 6241361941)) (lf 12416622745) (lf 1558312547454107674) (lf 9445872513900345131196)) (node (lf 29140078370853) (lf 1564735) (lf 128108474179749) (lf 3424537)) (node (lf 102816082665643) (lf 6644342851) (lf 9298226494919463764140) (lf 3424597))) (node (node (node (lf 3691192343) (lf 128654135607336) (lf 3691192343) (lf 3691192343)) (lf 9002839869819446395028) (lf 7449731143) (lf 17249001705)) (node (lf 4228112411) (lf 103916399648923) (lf 121510263619740) (lf 141304358756543)) (node (lf 1026919682631049378) (lf 96114251527134608856825886) (lf 131407277777095) (lf 3375401)) (node (lf 11879686309) (lf 6778560579) (lf 140203773485231) (lf 3408225)))) (node (node (node (node (lf 385055) (lf 3359091) (lf 385055) (lf 385055)) (lf 16040452263) (lf 127007486173379) (lf 2007251)) (node (node (lf 10330428900450345598984) (lf 1490998) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 9076653868811560468630) (lf 1531274456545656852) (lf 1040507)) (node (lf 4362346521) (lf 35738221977645) (lf 7181459523) (lf 3195139)) (node (lf 127005875298467) (lf 9371810785588751483038) (lf 1925227) (lf 3506487))) (node (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (lf 3691405347) (lf 113813212455107) (lf 8389566517)) (node (node (lf 87421711769747) (lf 138551351017536) (lf 87421711769747) (lf 87421711769747)) (lf 12416639157) (lf 9003002017000365523092) (lf 14020102025499227422780)) (node (lf 12013838499) (lf 106115557138589) (lf 107598678058756990325784612) (lf 3211535)) (node (lf 128104984289417) (lf 106115557171361) (lf 9224444022773874507946) (lf 3522881))) (node (node (node (lf 117110136283283) (lf 126454038577176) (lf 117110136283283) (lf 117110136283283)) (lf 93091568007182266614972436) (lf 14027432133) (lf 8523800679)) (node (node (lf 14832345243) (lf 139653412798566) (lf 14832345243) (lf 14832345243)) (lf 7084382990303170461848) (lf 761933) (lf 9445872510601273245884)) (node (lf 10773348923201055662114) (lf 69823350956091) (lf 8707908163813707907236) (lf 3162395)) (node (lf 102816082649251) (lf 13356277955) (lf 61030076833871) (lf 3359063))) (node (node (node (lf 87421443301523) (lf 100067638165556) (lf 87421443301523) (lf 87421443301523)) (lf 34638441930775) (lf 14966972619) (lf 17248887001)) (node (lf 10805829783) (lf 105015911211163) (lf 17047478478) (lf 9445881521099733975230)) (node (lf 56627600613411) (lf 140200686117051) (lf 9076870068535266394310) (lf 3506473)) (node (lf 15906218149) (lf 55531042086981) (lf 1144045712696983726) (lf 3375461))))) (node (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 116561924366530) (lf 1007733)) (node (node (lf 100065759912082) (lf 126455917625396) (lf 100065759912082) (lf 100065759912082)) (lf 93696104730989123407757334) (lf 8781650092566125297862) (lf 1153056760913526968)) (node (lf 14966579355) (lf 9224227824150619963546) (lf 193520221159456) (lf 8658083965)) (node (lf 56628540203047) (lf 140200686117023) (lf 9076870067985174806694) (lf 3178801))) (node (node (node (lf 1695919) (lf 3539315) (lf 1695919) (lf 1695919)) (lf 35737416605737) (lf 4765294601) (lf 2023603)) (node (node (lf 119307817394313) (lf 125356808634426) (lf 119307817394313) (lf 119307817394313)) (lf 35737953558569) (lf 119311307530389) (lf 17114833147)) (node (lf 105563922088092) (lf 68723570810909) (lf 15369789603) (lf 3482023)) (node (lf 1035927981531652258) (lf 70922862567473) (lf 131407546245291) (lf 3440955))) (node (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 128656552321218) (lf 2072821)) (node (node (lf 102265185861787) (lf 1736788) (lf 102265185861787) (lf 102265185861787)) (lf 12416639145) (lf 188024407769110) (lf 141304224768189)) (node (lf 12013887651) (lf 139100905971869) (lf 128108474425509) (lf 3195157)) (node (lf 8560118009301034107016) (lf 9445602264933595545776) (lf 139104127639725) (lf 3457353))) (node (node (node (lf 810733705035423890) (lf 98967321215016) (lf 810733705035423890) (lf 810733705035423890)) (lf 99517816152213) (lf 8707854109071898132676) (lf 974903)) (node (node (lf 14832345237) (lf 2080894) (lf 14832345237) (lf 14832345237)) (lf 34638576115739) (lf 6241820701) (lf 14093889002893577404478)) (node (lf 99517413531813) (lf 69823350956063) (lf 56631493189671) (lf 3277089)) (node (lf 1417261) (lf 14161600707) (lf 69826438291503) (lf 3539287)))) (node (node (node (node (lf 1245321) (lf 3391851) (lf 1245321) (lf 1245321)) (lf 11879702695) (lf 581699) (lf 974899)) (node (node (lf 18143619768341) (lf 139650057355316) (lf 18143619768341) (lf 18143619768341)) (lf 101717107859607) (lf 1712334) (lf 1153055660596461752)) (node (lf 8191210140627843104918) (lf 35738222026805) (lf 6913040483) (lf 17249067261)) (node (lf 100616656707747) (lf 140200551866543) (lf 7047274537) (lf 3473717))) (node (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (lf 105564995961004) (lf 1477237857080344584) (lf 1859795)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953542169) (lf 121510599237829) (lf 17114816699)) (node (lf 6644080675) (lf 139101174472891) (lf 15772442819) (lf 3178765)) (node (lf 89464347826474012186542088) (lf 96718788228421268019740704) (lf 131407411765419) (lf 3277119))) (node (node (node (lf 10182836931263069331474) (lf 92369177608216) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12550824099) (lf 6241755211) (lf 16980549861)) (node (node (lf 1946378261) (lf 128658162139236) (lf 1946378261) (lf 1946378261)) (lf 12953526453) (lf 14564360344) (lf 141304224522429)) (node (lf 24741763391523) (lf 9298023808194401632412) (lf 130307766132933) (lf 3211543)) (node (lf 58827831894059) (lf 9445602263833815416992) (lf 1135037413930598572) (lf 3260747))) (node (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 6936804533563976614036) (lf 7449747535) (lf 17114783975)) (node (lf 2214846487) (lf 105016045559979) (lf 139103053717709) (lf 141304358985919)) (node (lf 810742502202319010) (lf 69823216672815) (lf 108203214782563847118569510) (lf 3211559)) (node (lf 11611234469) (lf 8338874188302428700867) (lf 131407411994831) (lf 3490139)))) (node (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 843847) (lf 2023669)) (node (node (lf 31338296188949) (lf 125356540198966) (lf 31338296188949) (lf 31338296188949)) (lf 9076653869361651925142) (lf 116562394103954) (lf 1024123)) (node (lf 4362346527) (lf 68723570860085) (lf 7181492323) (lf 141304291885248)) (node (lf 127005875314855) (lf 7084410014100092207262) (lf 15638257833) (lf 3408183))) (node (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 7181295691) (lf 2007157)) (node (node (lf 3959676955) (lf 126456722931776) (lf 3959676955) (lf 3959676955)) (lf 106115288719541) (lf 9003002018649834406084) (lf 14020102025499227619420)) (node (lf 87650737709102135901454371) (lf 139100906021037) (lf 13134604255219359170628) (lf 3293453)) (node (lf 128104447402149) (lf 141300197744825) (lf 8781713157805590528170) (lf 3440961))) (node (node (node (lf 117108257235091) (lf 105563317338136) (lf 117108257235091) (lf 117108257235091)) (lf 93089501971846011145191444) (lf 13758980293) (lf 16443547829)) (node (node (lf 10805813403) (lf 128658296356966) (lf 10805813403) (lf 10805813403)) (lf 12953526441) (lf 190223699492890) (lf 9445872513900345000124)) (node (lf 55528357437477) (lf 35738356244535) (lf 130307497435301) (lf 3473689)) (node (lf 102815948431523) (lf 5033746499) (lf 1135037413527748780) (lf 3473749))) (node (node (node (lf 3691175955) (lf 1376296) (lf 3691175955) (lf 3691175955)) (lf 9002857884217955877012) (lf 14027448519) (lf 17249001657)) (node (lf 4228112407) (lf 103916399583387) (lf 138553297895580) (lf 140204578824415)) (node (lf 1026919682631073957) (lf 106115691405495) (lf 131407277777063) (lf 3408169)) (node (lf 12685025453) (lf 5704884293) (lf 140203773452495) (lf 3440993)))) (node (node (node (node (lf 647199) (lf 3391859) (lf 647199) (lf 647199)) (lf 16040583343) (lf 13826056386) (lf 2007219)) (node (node (lf 10330428900450345582600) (lf 138550679928886) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1515577) (lf 1531287651155091476) (lf 8523833403)) (node (lf 10625612834976808796184) (lf 35738221977629) (lf 7181459491) (lf 3219847)) (node (lf 127005875364007) (lf 9371810785588483047582) (lf 61030076801099) (lf 3522871))) (node (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (lf 3959840803) (lf 129206509478091) (lf 7852564565)) (node (node (lf 102815008792731) (lf 139650862661696) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 9003002018649834291348) (lf 14020088513050675216444)) (node (lf 15235063971) (lf 139101174472885) (lf 13134604253569890156580) (lf 3244303)) (node (lf 6789194545579406164104) (lf 141300197728441) (lf 139104127639781) (lf 3547567))) (node (node (node (lf 99516339658901) (lf 128653061865496) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025196665124454420) (lf 14832771277) (lf 1040503)) (node (node (lf 10805813397) (lf 1917034) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 1024093) (lf 2089087)) (node (lf 99517145063587) (lf 35738356211759) (lf 9003056068993060733092) (lf 3277083)) (node (lf 129205167055019) (lf 13624713411) (lf 61030076833839) (lf 3408215))) (node (node (node (lf 100615582834835) (lf 102266661453876) (lf 100615582834835) (lf 100615582834835)) (lf 34638307680295) (lf 16040714443) (lf 17248886969)) (node (lf 12819112095) (lf 102816351084699) (lf 14966964382) (lf 9445881521099197104318)) (node (lf 30239724216359) (lf 106115691372719) (lf 9076870068535266394278) (lf 3162411)) (node (lf 15906349229) (lf 117111747289283) (lf 1076488969238724782) (lf 3391845))))) (node (node (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (lf 7449600047) (lf 125358017388738) (lf 958563)) (node (node (lf 100066162573463) (lf 128654940913716) (lf 100066162573463) (lf 100066162573463)) (lf 93696104730988573316399126) (lf 1712209) (lf 1153056760913395896)) (node (lf 12819095703) (lf 9224218816401005428890) (lf 193522637176864) (lf 70927023841345)) (node (lf 10846928735012546469922) (lf 105015911309487) (lf 1908841) (lf 3375413))) (node (node (node (lf 13825851550) (lf 3342709) (lf 13825851550) (lf 13825851550)) (lf 1369129474381430828) (lf 7047094343) (lf 2056419)) (node (node (lf 6789122479188201341064) (lf 126456320278586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558553) (lf 121510330785989) (lf 16980599019)) (node (lf 105563922088088) (lf 106115557187765) (lf 15772475619) (lf 3514795)) (node (lf 1384489) (lf 70922862469153) (lf 130307900334251) (lf 3522875))) (node (node (node (lf 29139004497941) (lf 3473791) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 1679437) (lf 2007269)) (node (node (lf 102265051635858) (lf 138552693194836) (lf 102265051635858) (lf 102265051635858)) (lf 12416639129) (lf 188024407769110) (lf 139105067180253)) (node (lf 15235113123) (lf 7084401006900703232156) (lf 130307497681093) (lf 3227925)) (node (lf 1400875) (lf 9445602264933595545760) (lf 139104127590605) (lf 3162443))) (node (node (node (lf 954848893111279762) (lf 100066832859176) (lf 954848893111279762) (lf 954848893111279762)) (lf 103916265447573) (lf 1695823) (lf 2089207)) (node (node (lf 14832607389) (lf 139654889193596) (lf 14832607389) (lf 14832607389)) (lf 32439015923739) (lf 8389369933) (lf 14093889002893308969022)) (node (lf 125905692598437) (lf 69823216705591) (lf 108203214782563847118798918) (lf 3522851)) (node (lf 3288703013) (lf 15235342531) (lf 13503516619794991923246) (lf 3359067)))) (node (node (node (node (lf 1376393) (lf 3441003) (lf 1376393) (lf 1376393)) (lf 12819243183) (lf 6912794691) (lf 1007667)) (node (node (lf 13745439023113) (lf 102266795671606) (lf 13745439023113) (lf 13745439023113)) (lf 105015642742935) (lf 1712332) (lf 2056315)) (node (lf 1318945) (lf 35738222026781) (lf 7181475939) (lf 141304359002305)) (node (lf 127004935774371) (lf 140200551866527) (lf 7047258153) (lf 3506485))) (node (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (lf 105564995961000) (lf 1477237857751449608) (lf 1859763)) (node (node (lf 7969822190145161560200) (lf 139650460008506) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638497305) (lf 121510599237781) (lf 16846250171)) (node (lf 3422871587) (lf 103916399665325) (lf 15772442787) (lf 3195149)) (node (lf 89464347826477860678582280) (lf 96718788228420168508112928) (lf 129207851638955) (lf 3350935))) (node (node (node (lf 10182981046451145187346) (lf 98966247473176) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12550824083) (lf 5436448837) (lf 16980549845)) (node (node (lf 2214830101) (lf 1867876) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 190223699640394) (lf 139104127525053)) (node (lf 29139809902627) (lf 9298010295745849426076) (lf 130307766132901) (lf 3277079)) (node (lf 58827831861283) (lf 1597507) (lf 1067481769849749676) (lf 3375445))) (node (node (node (lf 1677910035) (lf 125355600674856) (lf 1677910035) (lf 1677910035)) (lf 9002857885867424759972) (lf 5302214727) (lf 17114783927)) (node (lf 4228128799) (lf 105016045559963) (lf 139103053717661) (lf 141304358887647)) (node (lf 1026915284316102818) (lf 69823216672799) (lf 108203214782563297027211302) (lf 3227943)) (node (lf 12684992683) (lf 1613893) (lf 131407411994799) (lf 3318163)))) (node (node (node (node (lf 1679533) (lf 3309935) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 6912794691) (lf 2056437)) (node (node (lf 10330428900450345598996) (lf 126456051843126) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 9076626847213796245654) (lf 1744981) (lf 8389615675)) (node (lf 2214830105) (lf 68723570860077) (lf 6913024067) (lf 3162371)) (node (lf 100617059360931) (lf 9371810785588751548590) (lf 15638241449) (lf 3424567))) (node (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 7181262915) (lf 8389566565)) (node (node (lf 3959644179) (lf 128655746220096) (lf 3959644179) (lf 3959644179)) (lf 101717107974313) (lf 9003002018649834406036) (lf 14020102025499227619388)) (node (lf 11208532131) (lf 139100906021021) (lf 13134604255219359170596) (lf 3326221)) (node (lf 128104984289445) (lf 141300197744817) (lf 9224444023324234301610) (lf 3473729))) (node (node (node (lf 99516339626131) (lf 116558433779736) (lf 99516339626131) (lf 99516339626131)) (lf 93091568025198314593337380) (lf 14832738507) (lf 16443416757)) (node (node (lf 10537361557) (lf 1884262) (lf 10537361557) (lf 10537361557)) (lf 12953526425) (lf 1810525) (lf 9445872513899808129212)) (node (lf 55528894308389) (lf 35738356244527) (lf 9003074085041039229124) (lf 3490073)) (node (lf 129204227498147) (lf 6644359235) (lf 1957999) (lf 3490133))) (node (node (node (lf 3691241495) (lf 138549740404776) (lf 3691241495) (lf 3691241495)) (lf 9002857885867424645268) (lf 14966989007) (lf 17248985321)) (node (lf 10551816850933027127318) (lf 105015911276715) (lf 138553297830044) (lf 9445881521099734106334)) (node (lf 1368103) (lf 106115691405487) (lf 128108608413863) (lf 3424553)) (node (lf 15906250925) (lf 6778626117) (lf 140203773452463) (lf 3490145)))) (node (node (node (node (lf 148439304618014) (lf 3424627) (lf 148439304618014) (lf 148439304618014)) (lf 1450033) (lf 15436669122) (lf 2056439)) (node (node (lf 119307280507029) (lf 139650191573046) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558581) (lf 1531287650685190164) (lf 1007723)) (node (lf 106113677910173) (lf 68723839311925) (lf 15504023779) (lf 3227907)) (node (lf 819750800968704162) (lf 1581121) (lf 13355992209000575549482) (lf 3178809))) (node (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 129206375243971) (lf 7852564533)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719513) (lf 22952198214) (lf 14020102025498824769596)) (node (lf 11476983971) (lf 139101174472877) (lf 13134604255219358924836) (lf 3260687)) (node (lf 8560081976655523119240) (lf 141300197728433) (lf 130307900350669) (lf 3375433))) (node (node (node (lf 117108525703317) (lf 1245208) (lf 117108525703317) (lf 117108525703317)) (lf 93091568025198314593222676) (lf 14832738501) (lf 8523800631)) (node (node (lf 12684894365) (lf 138554169589866) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 761885) (lf 14093889002893577470062)) (node (lf 125905424130211) (lf 35738356211743) (lf 9003074083391570215076) (lf 3408159)) (node (lf 129205167022243) (lf 14161584323) (lf 69826438324303) (lf 3424599))) (node (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (lf 93696104730989123407855654) (lf 14966972615) (lf 17248755897)) (node (lf 14966595743) (lf 7010609527555859234970) (lf 17047478430) (lf 9445881518900173848766)) (node (lf 56628003282983) (lf 106115691372703) (lf 8781695141208057757862) (lf 3244331)) (node (lf 8707709976289488486564) (lf 125907840311491) (lf 1144045712696787118) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12e2474c15d04e5 0x16c25c48eb8802 0x23be0ca858091db 0x23c61f083dd0b61) (w 0x7a391c723106d 0x23d638e88f38e76 0x7c38d882f0e75 0x23e618f86b691ef)) (q (w 0x23ee317862511dd 0x23f612083270605 0x6247fc64f0db1 0x1e4a480c5c50b86) (w 0x20b439649039082 0x241600080110e2e 0x1cba38bc7170001 0x1cec38ec0110e3a))) (q (q (w 0x7f422c80188e77 0x2402483c5b30b76 0x165c0b64909866e 0x1f3a485c55f0aae) (w 0x149c319490d8e56 0x189437c490f8cda 0x24343ed49118606 0x24560c0827e9227)) (q (w 0xa0248bc3f90931 0x1c94400491980e6 0x247607383029237 0x248fc0410939) (w 0x60c0c288f791ee 0x202640c88088307 0x1d40c149218f32 0x1494319418380ee)))) (q (q (q (w 0x1b42492c64d1247 0x1c1c35b492788b2 0x9a494c63b063e 0x19a4319492b843a) (w 0x167a497c64b125b 0x77c2dd49318a1e 0x24d624080269267 0x120449549378bee)) (q (w 0x156423084049257 0x115c49349398aba 0x115c23185b8924f 0x14da49dc0e709ee) (w 0xfe429d493d8a1a 0x117c00c493f8c7a 0x200e42088029283 0x250e11a831504ad))) (q (q (w 0x8fc33582bb052d 0x1f7c4158844928b 0x1b4a4a4c6e9128f 0x1a0a4a5c5bd0d4e) (w 0xb04343494d8b22 0x254638786d0929f 0x97a3d0c72b0f41 0x1a1212ac2550c12)) (q (w 0x1914389825f8582 0x1dbe414876e92a7 0x20fa4aac4dd0d71 0x246c3c649579082) (w 0x192c168868892b3 0x257641a87d092b7 0x1f5c4afc7f90f1d 0x200440c87d492c3))))) (q (q (q (q (w 0x1a1a4b2c49f12c7 0x1c9c3eb49678e26 0xcfe19f80188e4f 0xa523c8c7290f21) (w 0x23f24b4c23f056a 0x1a124b5c6ad06f6 0x255c3c3496d859a 0x20ce41a883292df)) (q (w 0x1a124b8c13903c5 0x624b9c59505aa 0x13b427789758b92 0x206a4bbc6d50da6) (w 0x25e630987871082 0x1ae23bcc7250ef1 0xaec14a497b8622 0x624bec66b047e))) (q (q (w 0x91c14a497f8806 0x260e19983029303 0x261619e82b5078d 0x261e395883f0dc5) (w 0x262625f84730dbd 0x1d6a4c5c6ad0605 0x21043d8475b905a 0x1fe43ab47938f26)) (q (w 0x1ec641a87fc8eaf 0x1b7a3c4c8350f11 0x5dc4a247fd88da 0xaec3258686931b) (w 0x264626e8506931f 0x9a486c90d107d 0x255c3f849938432 0x265e2fa86f6932b)))) (q (q (q (w 0x262a4ccc65d0dc5 0x15f24c5c2470716 0xdd44c0499b832a 0x14e4303853e9303) (w 0x14fe286856a8a73 0x1e2a4cec7230fa5 0xe044b4499f8e46 0x259449f49a18cde)) (q (w 0x26964cf86b89347 0x1b523bbc82b0eed 0xaec34449a7867a 0x196c2f186de9353) (w 0x1f4441a87f29357 0x26b61a9897c8fa3 0x16ca4d7c7730359 0x1fc44c849b18c5e))) (q (q (w 0x9ba395c83f0e56 0x1d8241fc241064e 0x18ca3a5c74b105a 0x10542b349918a42) (w 0x1cfc40a87ac9367 0x1fea3d6c01f06e2 0x21043ed49b59006 0x26de48984be8fb7)) (q (w 0x12fa3efc82b0fbd 0x26ee4cc89b9928e 0x26f632f83610dc5 0x26fe2ab86c90969) (w 0x1ad44e0c9571061 0x27160bb82969387 0x271e32582d30d09 0x272632582d30d0d)))))) (q (q (q (q (q (w 0x26624e5c1f90031 0x20643e249cd86ce 0x273e11481c48f8b 0x26f24e8c1fb0031) (w 0xcf413849d38d36 0xe0435286fa93ab 0x16242c7887093af 0x276e2c7887493b3)) (q (w 0x15724eec3410da9 0x276c46749df8a3e 0x278622f840493b7 0xa4a4f1c9270885) (w 0xd0419f49e5857a 0x279e0ca81c2867f 0xa3413949e9857a 0x4c1a449eb826e))) (q (q (w 0x20b43e343498696 0x55c157825a8697 0x183630686030092 0x24123e3c9590a6d) (w 0x2cc05b84370866 0x72c0e784d1099e 0x1d043f788168397 0x12624f6c01f0bce)) (q (w 0x12fa4f7c53512c6 0x1c6438b49f1882a 0x1c6647a872e8e2f 0x42397c0490939) (w 0x8cc14048f58e5a 0x27d627e86f693e7 0x1c6a39dc73b003d 0x8e4309471b905e)))) (q (q (q (w 0x143c29a49f78d42 0xfee1fd853493f3 0x10b24fdc3ef0975 0x14d24fec3f3081a) (w 0x17642b449ff87ee 0xaec11f826e9403 0x1c8e39187fe9407 0x1be2502c2390501)) (q (w 0xac404e4a078d5a 0x14d2504c11b0016 0x1af2392c7251002 0x137435e4801933a) (w 0x28362ec85669417 0x1b8a394c7290f75 0x66c2c247bb86b6 0x284626e86b4941f))) (q (q (w 0xa5a509c2d10d09 0x1c244de4a15858a 0x28663ed8786942f 0x96250dc2c513cd) (w 0x1cc2614a199432 0x287e01e80c2943b 0x263a510c6410e5d 0x199450e498f8cd6)) (q (w 0x28960ab82549447 0x12624dbc9b70939 0x10541fc84bf1226 0x20d440e4a278cc2) (w 0x1fe43cd4a298fba 0x149c2d84a2b8fc6 0x28be1b386e8945b 0x28c642487270931))))) (q (q (q (q (w 0x2114403c82b100d 0x1e5e41587969467 0x28de13f8a35908a 0xc2251cc11b0a0d) (w 0x55c49e4a3b8b56 0xfbc25c493d8c7e 0x28fe02d8274947b 0x29061a985d70df1)) (q (w 0x134251ec0411479 0x8cc12b4a438162 0x291e28a8566948b 0x1ae4524c8330fe5) (w 0x270436f4a4b8a0e 0x293e4e086b8949b 0xc0a528c061015d 0x1e4412b4a538482))) (q (q (w 0x295635c8157107a 0x25ea52bc7db0fe1 0xc5435c497b8d2e 0x295c2834a598d2e) (w 0x297608d8a2314b7 0x1ad252fc6950d69 0x1fe43fb4a618d26 0x275e38789d68fef)) (q (w 0x1bfa4cac9950a0d 0x7a37ec6fd0c3e 0x60c13f46ff8e7a 0x143c29b473d8502) (w 0xc003849494c7 0xd84515828094cb 0x299e03982a71446 0x962534c35b0dc1)))) (q (q (q (w 0x15723ebc7d712be 0x257e28f81690b26 0x1ae2535c6a50ded 0x15f2536c31f0c76) (w 0x1abc3194a6f8b22 0xa4a539c52114e3 0x28cc36f4a7586a6 0x29e6199839494ef)) (q (w 0x159c53dc8090fc1 0x19543194a7d897e 0x2a0628f8a7f847e 0x159a541c6990dc1) (w 0x1ef43ce4a859012 0x2a1e02d82708f3b 0x1a1a3e1c82b0f85 0x2a144234a898e22))) (q (q (w 0x1d4e4158752950b 0x1bda3ffc82b0ffd 0x20ac3e94a8b8bd6 0x2a3634886b48fa7) (w 0x2462547c6910dbd 0x199c5354a918466 0x29ec25f4a938e1a 0x29f63308a7c952b)) (q (w 0x258e24c89630a75 0x1d3a54bc23504ad 0x7c03c873f102a 0x204e41688129533) (w 0x1cb600885e70e5a 0x2a6e3098a29097d 0x26d62b389b50a69 0x288a39cc82d0e71))))))) (q (q (q (q (q (q (w 0x27de33289f71452 0x2356286850f11a9 0x28a611a8233111d 0x6ba54ec9171145) (w 0x10942828503074e 0x207430943a78846 0x8e41aa827e884b 0xcf453c481d854a)) (q (w 0x2a7e3858a6c94f3 0x2a861bf807f0529 0x9cc13780e300cd 0x5400b83469547) (w 0xef41d88292954b 0x13bc2768018877b 0x2aa610b81e2954f 0xc041838389143d))) (q (q (w 0x131250fc2470c66 0xdbc3714aab80e6 0x1ae40688506955b 0x2abe41b87f509d2) (w 0xa424cdc6711335 0xe5a148c2990c4a 0x173a14cc3990042 0xa6a1cbc0150026)) (q (w 0x197446d43998336 0x199432e889e9563 0x2ad61ad88909567 0x173255bc1950525) (w 0x16ca2e5c5cb002e 0x36448345cd8b7a 0x1a1255cc3090602 0x165c3424abb8c8e)))) (q (q (q (w 0x3540914abd8c8e 0x191c34440f981f2 0x2b060ef8300957f 0x1582561c5d90dbd) (w 0x1ada2adc55b0c32 0x251c51145619382 0x2b1e34a8a10958b 0xc02564c64b107d)) (q (w 0x5ca565c141027e 0xcb43694acd8272 0x26c64d88300959f 0x22fa38dc71b0001) (w 0x1a4435b4ad18a1a 0x2b5641987dc95a7 0xa8c1418a2b098d 0x2b5e119866500e6))) (q (q (w 0x1cd600887ef0e69 0x11e023832504b1 0x2b66103820504fd 0xc9419184e70021) (w 0x1ae256dc6b70d6a 0x291a56ec4e9064a 0x7c40f14a47882a 0x2b8621e85b095bf)) (q (w 0x1b4a39cc739003d 0x1c6456d4ae38ca2 0x2b6e0ec83008e33 0xc0a572c1050605) (w 0x11542ab4ae781b6 0x1c62574c5bf0b62 0x281a38cc6910bbe 0x3541e34a078cce))))) (q (q (q (q (w 0x203641a880c95d7 0x13ca3c5c82b0f15 0x20644084aed81c2 0x2aee16a8aba9023) (w 0x2b3e3548645159d 0xeaa577c01706a1 0x2ada578c11b055a 0x7ac1164af3848e)) (q (w 0x5740b281e283d7 0x2afe2cb8abe95eb 0x257a4ebc66f13ad 0xb34564495f8caa) (w 0x2b3e3898ace9593 0x24a2566c1ed1599 0x1aac48749298d22 0x250e31d8942921f))) (q (q (w 0x24f24b9c66912e5 0x19c4540458b8b16 0x260e1208982927b 0x2a8252cc63b14b1) (w 0x19c455b42bf857e 0x2a863388af29503 0x2aea1ccc2490731 0x19444d34ab78b2e)) (q (w 0x24463568910934f 0x1ada55dc69d1399 0x9244f54af38c6e 0x2a3e32e8a8e93d7) (w 0x2ba2555c6651555 0x18ec56e4ae98a42 0x2ab632f8aac95bb 0x26c2023c63b008d)))) (q (q (q (w 0x18f451349b18d5e 0x242e323890a944f 0x26d24dfc64d137d 0x18f44b149b58a1a) (w 0x299e3328a6692c7 0x72a55cc6af1571 0x198c39e41cb8d42 0x14bc35789328e7b)) (q (w 0x2bde23180189267 0x238fc71f0001 0x1ccc00840018e42 0x1cc639880108e43) (w 0x7a008c7370021 0x1d0400f47338e7e 0x3de3af80f6803f 0x7a209ac7670269))) (q (q (w 0x1e0c10441e98f02 0x1cde41086128413 0x184a39fc81b0c25 0x208c3094741903e) (w 0x184e41286128ebf 0x7a2321c8270c85 0x1fe43f141e99032 0x1e063fc87ec8ecf)) (q (w 0x1e9a3acc7bd0eb1 0x1ef409a47838f7a 0x1e9e42087e6826b 0x1e8a39fc8410e7d) (w 0x20d43f447a3906a 0x109641a84248f7b 0x1daa3a0c82b0e81 0x20b43be476b905a)))))) (q (q (q (q (q (w 0x1ea641687a88efb 0x1f223a2c82f0e89 0x20a43a347c9905e 0x1c7e414871e8e8f) (w 0x23e6c8150f99 0x20543904001902a 0x1cce40a87328e43 0x4200fc7ef003d)) (q (w 0x82c0f540118f5e 0x1ebe354898283d7 0x2bca1ccc6710731 0x1c1454747e38d26) (w 0x100c22185b08fcf 0x5b23f4c8f10a42 0xac41d747ed83da 0x7c42dd43af8236))) (q (q (w 0x55c12b47ef8b62 0x5ba3fcc2350556 0x2056139827103f2 0x198425f481980b6) (w 0x1f7c40fc4151037 0x118423184bc9043 0x208e2d887ef0baa 0x1fb2412c1571285)) (q (w 0x1fbc2ea47ed8272 0x91440c48278b62 0x209a40cc6570006 0x18ca414c3dd07fa) (w 0x12d2415c2450926 0x12d2416c4b901ca 0x22417c82d09ee 0x16ea41ac52d0a5e)))) (q (q (q (w 0x210600381450886 0x23c64508a3910a5 0x260e15882a510a1 0x260c43382a71099) (w 0x9dc121816e9307 0x14a42bd4a8f84e2 0x2be6515828295e7 0x18ca57dc1090105)) (q (w 0x22ba57ec4910a5a 0x13ea57fc6970d22 0x18ca27dc4ff0046 0x2c0629784ff8486) (w 0x2c0e45089bd111d 0x226a582c8d50a69 0x273455a4b07939a 0xd9c4484ab58dc6))) (q (q (w 0x196c44b4b0986b6 0x2c2e5818ab5139a 0x280628a865b1401 0x226223bc4770919) (w 0x21a586c8a9139a 0x11ec1f64b0f8212 0x1a4c4544b1188fe 0x1fbc0f04b138d2e)) (q (w 0x9423d8b158b76 0x2c66201855e962f 0x9c258dc0ff0245 0x2c7632b80630676) (w 0x2c0a58fc1df1571 0x8e413f4ab5956a 0x1fe618687f89607 0x23da590c69b1569))))) (q (q (q (q (w 0x25bc3714b238a26 0x1faa592c35b0ff2 0x33c268849d0fa6 0x1ccc3b2811d0196) (w 0x136428185070ffa 0x2ca63b0811c964f 0x2c8a595c3131209 0x1c7c3e54b238a22)) (q (w 0x10e43e68764965b 0x257448b4b2f823a 0x1d92599c4d91663 0xc4c390c11d0e42) (w 0x2a5c05984490092 0x1344267849d0ff2 0x184c3f587270f22 0x55c11a87410ebe))) (q (q (w 0x2dc2248b2a966b 0x13442678a970166 0x1f3c3ec87a70f22 0x2cd42888513122e) (w 0x1d2c03c4b3582ae 0x3b405980b7023a 0x1fac3e989168e97 0xaac157874b09a2)) (q (w 0x141c0768b350542 0x1f743f984c30a06 0x1b42599c4d91666 0x249c1f6846108be) (w 0x1b5457683c6966b 0x92c0048b35067e 0x18bc318862b0492 0x2bb633582c1052a)))) (q (q (q (w 0x273459bc4251085 0x2cee26686869673 0x2cf633582c10116 0xd6c4338b2710d6) (w 0x1b8c4e680ed06d2 0x1fcc42184c30a0e 0x191459884d90fba 0x2ccc43c887709b2)) (q (w 0x161c0bb81ae967f 0x2443428291043e 0x19ac16083cb055e 0xd6c44a88b3164e) (w 0x1b408780ed06d2 0x130c28386e3139a 0x1dd43ee87f31086 0xda454c409189b2))) (q (q (w 0x1fc44ab86e3139a 0x130c23784230a06 0xd6c5934b41897e 0x21243f886e306d2) (w 0x2d45a087670fb6 0x13442678049008a 0x25743de8499093a 0x234c32284d90122)) (q (w 0x24659f88d110de 0x102c0368aed1125 0x210c25f84c3139a 0x2402576c6450fba) (w 0x1b4436a8b3f8682 0xfdc29c4b418d4e 0x2d0e23784390b1e 0x1b7c1b4847111e5)))))))) (q (q (q (q (q (q (q (w 0x12fc3b388490dc6 0x1c6c38f87cb1686 0x134426780b5016e 0x143c4618b4109ae) (w 0x1ef421285110a26 0x22c43228aed0f62 0x21b44638b2502ae 0x8d404888c9117e)) (q (w 0x2c9c59e887e8123 0x3b41b4835b10f6 0x130c28386e3139a 0x13643ee87f31086) (w 0x13643228b311102 0x223444088831116 0x1a12048c6a30122 0x7340f44aed858e))) (q (q (w 0xf54185821f0872 0xf2c1a587390e3a 0x1d843b184c1078e 0x1124234811d0e96) (w 0x1fcc2818507021e 0xd2e05980b50fba 0x183445e82c112ba 0x1e4426884cf0ff2)) (q (w 0x1f3c3ea87d90f4e 0x21e426c8157122e 0x183655982790cba 0x232259ec65d11a5) (w 0x19744464b458cba 0x24459e8b450c1a 0x32c05c40918d46 0x2a72306c0ed005e)))) (q (q (q (w 0x183426887eb0fa6 0x3b410387330eba 0x141c37186df08d6 0x210c25f84c30a06) (w 0x1a6c26c87dd0fe6 0x2a7259ec8a30cba 0x136459e8b4792ba 0x2cf645188af114a)) (q (w 0x1a9447140918122 0x24604886670df6 0x21143e984d9122d 0x1b8c59988789693) (w 0x2d243714b4b9692 0x140a5a4cb4b111a 0x2d3625f8b4b8846 0x1f7c3fb8b4f8932))) (q (q (w 0x2d4642288490fa6 0x2d2446984d90dc6 0xb5c3434b498d46 0x1f2c5a184be96a7) (w 0x134426780b70e3e 0x230c5a084d716ab 0x1ef428885130a1e 0x22c43ff87df0e82)) (q (w 0x8d432288451086 0x231c3718157164a 0x232445f886d1102 0x109245fc6a31692) (w 0x22fc59e4b49846a 0x21c42f58872917f 0x245a59ec50d0a1e 0x2cf45abc75f0e4e))))) (q (q (q (q (w 0x8d459988771526 0x17ac4434b3389b2 0x221e286850f110a 0x1cc4110815503d1) (w 0xb9c38d871f11e6 0x11243af823d05c2 0x133c05980b707aa 0x1f5439387a709a2)) (q (w 0x11ac07689170f9e 0x12fc26185030a0e 0x2cc426c87dd0fe6 0x21944458a93110e) (w 0x7a646284d91666 0x233a110c4230931 0x88428141e983d2 0x7a635181e88443))) (q (q (w 0x143c45385eb1151 0x1f3c54e42e18a1a 0xb9e45184d90e7e 0x161c0bb83a712c5) (w 0xaac1638685052e 0x28a44eb88a111e2 0x130c03682e70462 0x1dd43ee87f3097e)) (q (w 0x199c451815709b2 0x2d1c54982e10c8a 0x229a170c8a309b2 0x22a4173c5eb144e) (w 0x136454982e10d3e 0x229443e88ad1146 0xd4c45f81e910d2 0xcfc36940918122)))) (q (q (q (w 0x2d0427784ed1202 0x2cd419f41e98d4e 0x18ac12586d50012 0x192416082950c62) (w 0x1b445c83990cd6 0x23540f488b485c3 0x142c3248b2505c2 0x135c20588e50a1a)) (q (w 0x2c840f48b0c85c3 0xd5445e43a785ba 0xe9c470889f1682 0x192435184d705c2) (w 0x130c25f88430a1e 0x27b436f42e18fba 0xbc26843a786d2 0x1e1c47987a70e36))) (q (q (w 0x7a445e87f906ae 0x140c23583a711c2 0x12fc26180f505c2 0x1a8c3ee87f31086) (w 0x144c288850d0c92 0x7a446a42e18a1e 0x4741578a9686af 0x7a444c43a785be)) (q (w 0x221e1b38b0910d3 0x226632481e911b9 0xabc34384cb10a9 0x1b541858a97053a) (w 0x19ac44c88b70d4e 0x143c0ab8649110e 0x22f2443c4d70ff2 0x1d0a45fc8e103d2)))))) (q (q (q (q (q (w 0xabc478c04f0e2e 0x2dc16f825d152e 0x22fc44384d10166 0xb843c487bd0ff2) (w 0x8d432484970d46 0x143c289851102ae 0xabc02742e191c6 0xc4c12e8a970056)) (q (w 0x8d426f84db11ea 0x141c05983a6910f 0x1d243b2888709a2 0x1b7c23987330e72) (w 0x14da1d3c0f506d2 0x1d2616086850b0e 0x1d1c39848878cd6 0x2a5c12d804f0626))) (q (q (w 0x227c1508a2300ea 0x8d426f84db110e 0x221e3fc88bd02ae 0x23414e82a10695) (w 0x141c16f825d152e 0x55c11a84d1099e 0xe9c45e88870ff2 0x1e0442187f90986)) (q (w 0x1fec3f887870ece 0x1d7c21287371536 0x125c35182e10e7e 0xb860ab82350c92) (w 0xd0429c806513f5 0x18c4315824b0daa 0x1a1414a84cb0b0e 0x192433582c10d0e)))) (q (q (q (w 0xe9e0f4885c8697 0xd5e324866906ad 0x275e32484cb16a5 0x275c1d38a2310d1) (w 0x143c324834b06ae 0x1c6c3a680788697 0xac15082af016a 0xc2c12e8a9705d6)) (q (w 0xd2c45b86a70daa 0x1f7c3d184c300da 0x211442187ff0f16 0x8d43248999164a) (w 0x143c289851102ae 0x2cac54b434b91ca 0x130c434c2af00de 0x275c3c587df10c2))) (q (q (w 0x2c9433488451176 0xd2c47388d91332 0x55c28685110a26 0x27b626d84df09ae) (w 0x210c26186e3110d 0x10943fd87870ece 0x125c4f6873f0ebe 0x2d0a443c2350c92)) (q (w 0x1ef45aa49ed965a 0x211442187ff0fbe 0x27ee28785130a22 0x7bc26784310b71) (w 0x24043c386d30f4e 0x238455387f90d4e 0x13bc4fd86e3117e 0x1924285850f0696))))) (q (q (q (q (w 0x5e4104434b82ae 0x1ce438b889f15b2 0x23d414e82c1043e 0xc2c18983c70792) (w 0xf5445f81cb05d2 0x3b445e80b3016e 0x1b8c2358449021e 0x1fe426184d1099e)) (q (w 0x210c3d285030a0e 0x1e1c3b387810f2a 0x10943a08a9b0fe2 0x19241a5873f0ebe) (w 0x27ec3a04179846a 0x5e44738999108a 0x1a8c0ab82e1110e 0xa7412c4179846a))) (q (q (w 0x132c3a18687009e 0x2cc05b884d0e2e 0x1e8c39482eb15e2 0x2114421884b0f16) (w 0x21ac1ad830d1332 0x21c4439866903d2 0x143428885130a1e 0x82611a8649092e)) (q (w 0x5e6444817910e9 0x19241ab89d7074d 0xb1c343421f8a1e 0xd2e33584cb05c3) (w 0x21a410f829910aa 0x1f7c26f84db0986 0x266442289fb0f16 0xd4c32482dd164a)))) (q (q (q (w 0x87e0ab85130a22 0x89438f877f03a1 0xba41d480b70446 0x1e243d087b305d6) (w 0x1fe4155830d0f0e 0xd4c324821f117e 0x143c2898511046a 0x87c1048878843f)) (q (w 0x288c3a4889e8413 0x55c32489d710c6 0x236a10fc7f9117a 0x21e410f86690b16) (w 0x1e1c3b388430dc6 0x1cfc3af84250ff6 0x22241a982350412 0x21a44eb88608413))) (q (q (w 0x236426f84db0cd2 0x1434288851313f6 0x1e2c3ef87410986 0x2c944cc88bb108a) (w 0x21dc473823502ae 0x5e41a982091116 0xb1c42a41798d46 0x82633586870582)) (q (w 0x1cea10fc66b05c1 0x24214cc36b06d2 0x233c27d82dd02f2 0x5e628f85568123) (w 0xb86248840107d9 0x147c2c886690af5 0xe9e2ec88d686af 0xf5646e81e91171))))))) (q (q (q (q (q (q (w 0x1b7c2eb8357074e 0x2a6c212840b1086 0xf521d3c2350ca6 0x145446b43d58ca6) (w 0x288c44d43a7874e 0x22e442f82c108d7 0x175c36f88450fbe 0x22e22c5c40b06ae)) (q (w 0x1d9c4248b070582 0x10722c5c58b097e 0x132c2c547498902 0x164433486830d0a) (w 0xe9e32983d5074e 0x23c21eac743009d 0x53c01583d70166 0x12fc26182eb15e2))) (q (q (w 0x1e8c3948a9704b2 0x212c3c587df0e82 0xc344cc88451086 0x125c1d3835b0556) (w 0x210c36f43a7846a 0x162e28a85d9084a 0x21344338ac51399 0x19a434289d70582)) (q (w 0x21cc2c588710b22 0x9623bfc65303d2 0x1d3c0278079053e 0x2dc38b80010e86) (w 0xf5c09980b50166 0x130c17482eb15e2 0x1d043d18729097e 0x210c425878b0fbe)))) (q (q (q (w 0xd6c1868999108a 0x125c1d3877f10d6 0xd9c1404133846a 0x4ce3518132874f) (w 0x29f212fc66b04bd 0x4cc444474f882a 0x1ca4425413391ca 0x21a64cc8af10eff)) (q (w 0x4ce048813311c5 0x2312439c59111ad 0x221e1b58369164e 0x1f6c42487f10dc6) (w 0x1fdc11048bf8ece 0x88642288490fa6 0x124478c4d90939 0x1b8c1ad88bf118a))) (q (q (w 0x1f743b3895d1092 0x27ee43988bf93e2 0x222254ec9470dbd 0x97c45a4ad993f6) (w 0x1b8c4e6835b112e 0x230426c8221160f 0x1c09b89388443 0xb1c593c19f161b)) (q (w 0x1a0c342821b099a 0x147c33483570b02 0x88625f840b0442 0x133416b82c71641) (w 0x2c1c33486830d0a 0xb7411087671092 0x13ca110c64d0d46 0x155c22f8b0781ce))))) (q (q (q (q (w 0x1a9c2de86d10da6 0x882595c64d0a42 0x21fa110c6a3117e 0x27341ad887b04be) (w 0x220426c8b510dc6 0x19343518ad90442 0x1fac0e582e88443 0x88447247a58f4a)) (q (w 0x22fe3e884988443 0x22ec32389fb04bd 0x1b8c4e6835b113a 0x222c47384d916a2) (w 0x2440998221118e 0x11f44f140918d46 0x157c2d985b90802 0x1a9c36981f903de))) (q (q (w 0x4ce2e486530a42 0x1b42110c1811401 0x1a9c2de8133154e 0x4ac0c541338ca6) (w 0x5b2095c1b1035e 0x62e2ae855703f6 0x136c4e6c48b0a05 0x23da4fdc8f513c7)) (q (w 0x10920bdc17f02f6 0x28f412d417f8a36 0x146e3d887890a76 0x134a0f4c64f03d1) (w 0x252a171c5a105c6 0x1e0c42545a18c9a 0x252e48086d28f07 0x213251ec1570a71)))) (q (q (q (w 0x4541d54ad980e6 0x1c842834b2d861a 0xc4c0a98a969663 0x2cce3fe85028627) (w 0x2cd639f87fb0a6d 0x2cf645e8355113d 0x15625a1c13f03c1 0x19ac5764b478a42)) (q (w 0x144c288871a95db 0x135c18586d496a7 0x2d66334858496ab 0x1d841a780c90239) (w 0xf1c1e5873903ea 0x1b7c281810f08da 0x26e44d540c98a0e 0x11b64048736869f))) (q (q (w 0x23d25adc0450939 0x3bc283475b8eb6 0x2d7e01784c296bb 0x1ff427387210a11) (w 0x122428447219666 0x1ff63b188f3023a 0x1c8638e872111e5 0x1ada5b0c02b0985)) (q (w 0x2d840274b63862a 0x1ff40a9874504ba 0x32427384e90e42 0x1e2c3ef89570fee) (w 0x2d8c41b88311076 0xb7410484cb10aa 0xd4c11a83150d66 0x19241ad836906d6)))))) (q (q (q (q (q (w 0x97627389cc8413 0x139e41d87f70a0d 0x11e56e899f008d 0x23da1a5c6490695) (w 0x20c23a2c47107b2 0x1ff626e8a59130e 0x23cc38e8449099d 0x2ca24e6cb330a06)) (q (w 0x2ccc2838739019e 0x20ec3fb883112ae 0x11c4e640cf94b2 0x1e9c4ab87f7019e) (w 0x137452c88311076 0x8d418a831304b2 0x33e1ad836906d6 0x33c3c8883d158d))) (q (q (w 0xb740488aff0ffa 0x133c0968744819f 0x130a3a2c0450e82 0xd2c4268507011a) (w 0x96436f874510da 0x1e9c4ab87f7152e 0x20ec433878b0fbe 0xd9c1b488371062)) (q (w 0x13743fe8a5906d6 0xc5416e8aff019e 0x2cba046c2350122 0x12642838503089e) (w 0x11c42ce83d90166 0x8d43a084cf09a2 0x22c2067c7d306d6 0x1fdc36f80cf0192)))) (q (q (q (w 0x20c441d87a712ae 0x1acc26e8a59106e 0xdac1a982dd15fe 0x32458440cf86d2) (w 0xd4c35982dd0412 0x255c24b836906d6 0x296441d87f71062 0x24457f80cf09ba)) (q (w 0xabc155829d05ba 0x2bfc3fe40c9811a 0x32604880c905ba 0x11c439c879f0565) (w 0x33e36f872f099e 0x213428380930985 0x1fdc067886d0696 0x1f4c3ef87a712ae))) (q (q (w 0x20dc418883b10ce 0xdac1b3836906b6 0x32426e87fd14b2 0xb740488aff011a) (w 0x46c1d5408d91ca 0x1d02049c3110123 0x2dc17284711646 0x20c43d384d1099e)) (q (w 0x20cc56340c9906e 0x8261ad8092819f 0x1ad2159c239074d 0x104421742e59066) (w 0x23444443a78912 0x19342de86d8811b 0xbac3d187b2889f 0x1d1606b84ba8b3b))))) (q (q (q (q (w 0x1e7e06b803300c9 0x1612433c1970525 0x1144283486d833a 0x1ccc3b244518a12) (w 0x1ef426a4733823a 0x134422684d48ecb 0x2bfe05984d0889b 0x924591c52f0c65)) (q (w 0x2cbe1868af09653 0x137c57f4b6186b6 0x157c3f685b895ff 0x1c4c1ad88b896cb) (w 0x2d9c34e86e296cf 0x2da638988b896cf 0x212c3948b611171 0x2dae046871316ce))) (q (q (w 0x2db634e87bb1171 0x7425b3cb670119 0x1d0c3be871702fe 0x88c016814f009e) (w 0xbac17483130232 0xeac1d48259152e 0x22e41ad830d0556 0x1ca43d1869d046a)) (q (w 0x2114421884b0f16 0x2343898b6b16ce 0x16e20bfc8e3092e 0x237421886a70b7a) (w 0xba40e584cf038e 0x1e8c3de88cf0a16 0xc344218b25084a 0x22e45b684d906b6)))) (q (q (q (w 0x1c4c34e8235118a 0x21d4046817f11c6 0x2b406e812482ff 0xc4c4e641cb8156) (w 0x1e2c3d389570fee 0xda441b88311076 0x13743fe8a5906d6 0x1a7411a82af008e)) (q (w 0x7465248502808f 0x324467882110e5 0x255c33586df0d12 0xda441b88311136) (w 0x1ff452c836b06ce 0x217c26582d709ba 0x5fc02386490d3a 0x3261b387fc808f))) (q (q (w 0x178c2098a851355 0x234023871486d3 0x2d8a023c17f0d66 0x124462408d8d3a) (w 0x23441b878b04b2 0x178e18a8235055e 0x20ec3fb835b110d 0x23434e883112ae)) (q (w 0x267c12c408d8bc6 0x1df64cf8a588bc7 0x221e32384050abd 0x1a74023808d0ff9) (w 0x1b8a023c87502fe 0x1e2c12c408d8ac2 0x113e353844e82ff 0x34e08c80d30a0d))))))))) (q (q (q (q (q (q (q (q (w 0x23922b0c40d097d 0x139c52c47fd808e 0x2461ad8090933f 0x27361ee8455080d) (w 0x2926158811b0759 0x23d23fec7fd1111 0x2a163fa8aaf04ba 0x1ae2433c24910cd)) (q (w 0x822274c4e90632 0x145421242098562 0x252e353894a952f 0x1cda4bac5c712e9) (w 0x19ac4a747379236 0x25864b0849e929f 0xd1a4a6c6691299 0x1c9c3af4b2583fa))) (q (q (w 0x2d9e0fa822a96c7 0x2dae04d87590fc9 0x1a2e34586150d19 0x1a36315862f1629) (w 0x12dc25c80e712fd 0x95c3088536962b 0x65416281c096df 0xa04101828296e3)) (q (w 0x2dd615d829296e7 0x2dde28982370849 0x18dc5bcc3230d6d 0x144c11b874096f7) (w 0x2df60718018846f 0x17042df826f04e6 0x14d25c0c16916ff 0x14d631e83f90e6e)))) (q (q (q (w 0x1cde356838b0601 0x2dba5c1c61104ad 0x55c5b7c7ff0f16 0x2e1631b831f0556) (w 0x2e1e32a81690ab1 0x294c183821515bd 0x2e2e32484bc9713 0x2e3618181ef0611)) (q (w 0x1b442ac80e71395 0xd144a04b8f8da6 0x250636986d10686 0x2e461a183450031) (w 0x2e4e20b841911ed 0x6bc04d83a10509 0x1f943bc87590f3a 0x16340058aab0fc2))) (q (q (w 0x6040398661082a 0x2e5653d856a8743 0x23e25cbc661098a 0x4c2e948f98c76) (w 0x18413845d3802a 0x1c7a5ccc65705a6 0x60428b828300ea 0x17042df80189737)) (q (w 0x5660ac8a62973b 0x29f25cfc0ff0249 0x244c3974ba18a2a 0x246c51e49139446) (w 0x13f25d2c7d51747 0x2ea637c8ba78906 0x4923e8c7d10a0d 0x2bc0558bab81f6))))) (q (q (q (q (w 0x24663328918975b 0x19040248a191445 0x144428989049433 0x2ec616c8686975f) (w 0xfe4320896104b5 0x1444289871692c3 0x2ed63488a6c9767 0x9fa534c69d14d1)) (q (w 0x7742d94bb786c2 0x2eee17881e09773 0xea25dec5d70dcd 0x1b8a1d6c3ad01a2) (w 0x2cb21b5c69d06d6 0xc9c1804b2d86b2 0x2f0603b84c2977f 0xa0a5e1c6670df1))) (q (q (w 0x143454d4bc58f3a 0xd4c0588302978f 0x2f2634d86e309a2 0x114e51e84530d69) (w 0x161251ec5df0e71 0x55c4b04bcb833e 0x60420a8ad692c3 0x1ae41858bc8979b)) (q (w 0x1f7c41987bd108a 0x19044894bcf8fba 0x2f4635486d49227 0x1cbe02487d70e5d) (w 0x1f5e34f85150ebd 0x2225e9c5950d11 0x2ac0578bd581f6 0x2f6620884be97af)))) (q (q (q (w 0xa7c1af80770501 0xc1a5edc6650466 0x1c1c1d44bdd83c6 0xe725efc1a9063e) (w 0x84c2d94be1843a 0x2f960ee830897c7 0xc6c12b81e70751 0xc6c0a9825683cf)) (q (w 0x2fa6270849c97cf 0x18e427086950d71 0x2fb6199827497d7 0x80610182010751) (w 0x1312101c2190341 0x83c1164a7b94f6 0x3be07786e297df 0x130a5b8c59516e1))) (q (q (w 0x185c37d4bf18cba 0x1914389868497e7 0x2fde271849897eb 0x2cea5fcc69b0dc5) (w 0x1b44e24bfb8e1a 0xfcc288853a938b 0x2584308893e87e7 0x136424c496182ae)) (q (w 0x68410d8be297fb 0x8940aa81aa97c7 0x2ffe036829a8357 0x163c1fc896512c1) (w 0x193c31949618c7e 0x3006080808292cb 0x2ee2601c5eb0df1 0x2ee635785270bde)))))) (q (q (q (q (q (w 0x25823bec77d1285 0x1cc04b49438092 0xe0415e8290980b 0x5540a88904857b) (w 0x9d4168816e980f 0x19b42c24c0984e2 0x19c42c24c0b8a4e 0x36c0614c0d8a4e)) (q (w 0x30460708122981f 0x1b54609c62b04e1 0xcf41d980e101ba 0x7b40f043b38ca2) (w 0x305e0fa822c982b 0x110a5ddc1ef1775 0x1a6c36f4c1988aa 0x307623084069837))) (q (q (w 0x307e07380db0609 0xa040c0807310b5 0x2e0a610c66504fe 0xd40344b838c0e) (w 0xa5c08380829847 0x309631886230526 0x309e08c84e50a0d 0x30a6119829f04fd)) (q (w 0x8cc332863f178d 0x30ae01d8afa978f 0x1f3621c87cd0eb9 0x30b602d80630185) (w 0x30be030865704e1 0x9b613b861d04d9 0x16140cf895f0ba9 0x1a3422c83dd07c6)))) (q (q (q (w 0x90c004823f0482 0x9de12285270c4a 0x1be2618c71112e5 0x1c3c35285f70706) (w 0x1224068873a9867 0x34612e85030a0e 0xc8c1b887a911e9 0x18dc4ff4371862a)) (q (w 0x64e0c9857c8f53 0x27fe25d855504e9 0x1a9c48083450da9 0x30de19a86d2986b) (w 0x6261cc241185d 0x212261dc46301ce 0x1f6c25f4c3d8f02 0x31062ca895a987f))) (q (q (w 0x934621c24f0011 0x311e0fe8018988b 0x15642ae80e308c2 0x90c292827304de) (w 0xcc400c4c498caa 0x9041378c4b865e 0x9bc0718c46989b 0x77c2dc4c4784e6)) (q (w 0x196c5414c4f8d5e 0xa5c10182949507 0x19b43558c028407 0xccc12083009807) (w 0x55c3e387f898a3 0x6cc1e147c78b1e 0xc0c09f80d502de 0x185430b82930602))))) (q (q (q (q (w 0xdd415a827104da 0xad413886550026 0x82c4b8826e98a7 0xbfc1e186170d5e) (w 0x314c06b80dd11fa 0x25c61ba82b50026 0x314e32b8061096d 0x160a62ac6710c65)) (q (w 0x5dc2c045838c42 0xec01c863298af 0x316e565819e98b3 0x307262ecb3717f1) (w 0xf842034c5f87c2 0x318e08d899498c3 0x211e40488470fcd 0x141a632c177037d))) (q (q (w 0xc45514c678226 0xd9451e4c6984e6 0x185c36b436386c6 0xf7c31946d78db6) (w 0x23be2c988ee8db7 0x28f634b83110d6d 0x2622635c6391385 0x130a4c4c7db12ae)) (q (w 0x16443424c6d80e2 0x19bc1c086fa98df 0x31ce3578a5298e3 0x18e427583f50931) (w 0x20a6200882889d7 0x31d63ef8845142d 0x5ca4e9c70913a5 0x31de0e281c3026e)))) (q (q (q (w 0x31e64e989c11519 0x9ba63dc13702dd 0x1f8c29b830b0296 0x2dd263ec6370a1e) (w 0x5d40a44b75847e 0x3206286856898ff 0x2a32641c16f04dd 0x138c25f8c8595aa)) (q (w 0x138c5464c878cba 0x322e00280649913 0x2e2c25b8491080d 0xe044f24c8d8c92) (w 0x3246185898a991f 0x2a8a649c2330505 0x1c3c4d34c95826e 0xc64a4c978d4a))) (q (q (w 0x32661bd86f8992b 0xa4a502c3551409 0x1041364c9b831a 0x194419986d8993b) (w 0x328609c816e993f 0x275a651c6450da1 0x1a22652c6670e22 0x202a653c5910cd2)) (q (w 0x5040cf480b978a 0x32ae1b08c289953 0x322656c66d0c65 0x197c064c6910e0a) (w 0x32c61678272995f 0x1c145464cb380c2 0x285e3488a16996b 0x1b424a8c6a512a1))))))) (q (q (q (q (q (q (w 0xc1014cb78c9a 0x32e611f8aa318d2 0xa4a65dc00300c9 0x32f633782470716) (w 0x32fe00582b10361 0x18ca660c713196d 0xa7c5224cc3849a 0x26c4e281ac948b)) (q (w 0x2a8a662c7530eee 0x331e32a800302c6 0xa4a581c3671605 0x2f42664c2b50702) (w 0x15401f4bd1865a 0x300601b8c009997 0x2eea60ac1391829 0x151c62f4bbb828a))) (q (q (w 0x2d0e1098b428a8f 0x2392170c52305c1 0x91c39b4c5f8cce 0x2536323894c8e6f) (w 0x313a605c5eb1815 0x1aa46284c4f8a5e 0x1fe631f87f898a3 0x2d6a415c6571055)) (q (w 0x1c1c5da4b5b8c82 0x2fa631c8be8976b 0x2a0a5fcc65d17f1 0x18dc5304a838bb2) (w 0x283628a8a0c94c3 0x2bfa58bc483162d 0x1c245b04aff8d46 0x2dde31f8b7696c3)))) (q (q (q (w 0x13a20acc63f02b1 0x18fc11b44e98d2e 0x2f9e1558be6846f 0x2a425ecc65d17b1) (w 0x197c5db4a918cca 0x1eee34e87ba976f 0x2c12666c65d18d9 0x18bc4204b058c6e)) (q (w 0x20a61f088289083 0x242049c70b0125 0xa8c50c40918e12 0x82638482089433) (w 0x1cba5b7c63f16dd 0x192c604472f8c82 0x262632e89889813 0x245a2c5c6990b15))) (q (q (w 0x1b740234ccf8c7a 0xe8615283a0808f 0xdc2229c63b08a5 0x18fc28d4371864a) (w 0x1c8634887208a37 0x13c6278801509e9 0x13d62fc80250bf5 0x622bfc5830afd)) (q (w 0x196c506458381ae 0x17ee1518a908bf3 0x2102506c59b1609 0x8cc50c48418c56) (w 0x162e32d858a9433 0xdc2023c251008d 0x1c143904371863e 0x2a4633088d68e43))))) (q (q (q (q (w 0x24aa582c21b004d 0x8742fe4cd1820e 0x33562f986f899a7 0x68266bc1091609) (w 0x33661628309027e 0xa4a66dc0e306a1 0x1f4451041918322 0xd5404947d18236)) (q (w 0x8e443d4cdd854e 0x27043dd487d90fa 0x15ec23f899299bf 0x42c30a86190afa) (w 0x109442186e899c3 0x424085829499c7 0x22672c61d0c2a 0x8e4143407b80f6))) (q (q (w 0x192c4444ce786ce 0x1da63b5876899d3 0x20a3b5c5f70e01 0x16542be4ceb800a) (w 0xf8c2214ced8cd2 0x16342b54cef88f2 0x199c5444cf18302 0x2f4e3348bd29513)) (q (w 0x22aa61acc350da1 0x8540f04cf38d46 0x33de5328b0099eb 0x1a3c369833319e5) (w 0x16c410b81e099f3 0x135c1734cfb8b72 0x1a6c45785bd114a 0x33e448084ef1146)))) (q (q (q (w 0xb9e351868f186a 0x9c23d868d1811 0xb9c37c86f70216 0x16f407285c50d9e) (w 0x33e4480869b115e 0xb9e351868f186a 0x9401085f313e9 0x1a3c34d88af05ce)) (q (w 0x24042778cf70d46 0x199c3478c3519f2 0xb9e351869b115e 0x90418381df1811) (w 0x171406d80e505ce 0x33e42de86cf1202 0x2392173c68f186a 0x299a4fac8e30d22))) (q (q (w 0xd84373460f8c1e 0x33de10d819e94cf 0x1894317858115e6 0x104c244842e95e7) (w 0x2b960858ae48827 0xa5c2c08cd10af9 0x1c146444cd18ce2 0x24042d94cf98c72)) (q (w 0x33fe2718a6099fb 0x34060fe81fb04d9 0x340e0fc80e70699 0x22e2682c63b008d) (w 0x34264728d0786c2 0x1574685c461188d 0x34360b48655170e 0x343e23084630975)))))) (q (q (q (q (q (w 0x1742688c62d0c32 0x2c1414d4d13954e 0x7ec13a4d158df2 0x34665c886d31a2f) (w 0x12da68dc1f902e5 0x37c0708c2f0c62 0x303a68ec0610cae 0xc1c1808c0f8206)) (q (w 0x255634a89549a3f 0x348631b863b1105 0x40c19a81d50601 0xa4a691c0c30032) (w 0x11fc2c24d2586ea 0x188c31685f50e02 0xcd45534d278c52 0x644ba8b189a53))) (q (q (w 0x173258cc61b0c5a 0x25d22e6c6290c5a 0x34ae36a86d1066e 0xcdc696c3350031) (w 0x100c25386d91a5f 0x18a430d862d0abe 0xcac19480189a63 0x186c03182748657)) (q (w 0x13745e44d338c62 0xc1c08180c29a6b 0x12a44ba86d89a6f 0x18a430d82751a66) (w 0xd1458c4d398c62 0x1be258ccd390686 0x13f43804d398bee 0x34f60f886d29a77)))) (q (q (q (w 0x160269fc4dd0d75 0x25e23a4c57d0e92 0x25e63fc863f0a1a 0x16ea6a0c15d04dd) (w 0xd5c2be8cef027e 0x7a26a1c5bf0b22 0x29dc5004d458e26 0x118c2e74a018bb2)) (q (w 0x9bc36989a703f6 0x29de19e86250c3e 0x18bc47d89371335 0xe0415e89e500fe) (w 0x18ca15ec1950ce2 0x140a47dc6450d52 0x22fe26c83f9117e 0x1b4c36884ed1721))) (q (q (w 0x153407184bc93cb 0x2b6a6a3c64f12ea 0x271a56dc6af066a 0x1fbc5a14d498b32) (w 0x18a43168d4b8b76 0x1d0428b873c9a9b 0x20dc494473d8f2e 0x6243b4815a9253)) (q (w 0x18ec12b81e70352 0x56e18f82010752 0x6a619d83390031 0x8060ca8671052d) (w 0x1be219cc05d04e1 0x38400c433b870a 0xb541e283c70452 0x307c105822a8453))))) (q (q (q (q (w 0x118c36381f70032 0x7c407c83048753 0xf1407082d70032 0x1b1c38983a90792) (w 0x83411543a988c6 0x91412180088d8f 0xe2c35687008ed3 0x5ac623855e9a9f)) (q (w 0x19444ea4d518caa 0x17d42fb802693ab 0x6741c882929aa7 0x19540b182729aab) (w 0x1dac313857c9aaf 0x8aa6acc19d0722 0x4c0b74d5b83e6 0x22551caa300ce))) (q (q (w 0x8b26aec52b0a52 0x357e0e181c103e6 0x24c3d9883312a9 0x116c1f640938622) (w 0x80221dc43b090a 0x2a026b0c23f056e 0x9a6b1c23f056e 0x9a6b2c5ef0bda)) (q (w 0xc0a1bec37f06fa 0x147c4774d6786ea 0xe4c03f829091df 0x35ae23f87009ad3) (w 0x25920a3c14715bd 0xb0c6b449658d4a 0x12ec04f84b48587 0x12e441680649adb)))) (q (q (q (w 0xe441c9802680cb 0x35c626c8a209adf 0xd0636a834112e9 0x7bc0f1495192a2) (w 0x414123830915ca 0x92c124800895cb 0x35d630189169ae7 0x15f26bbc219033d)) (q (w 0x1c026bcc51f0b26 0x5941364d7b8d56 0x186431782729afb 0x36063b486329aff) (w 0x17ac6bd4d838caa 0x640d483389af7 0x19441208bec9b0b 0x5a4164826c97db))) (q (q (w 0x16dc31385b49b0f 0x16de27088d88b6b 0xc22673c65f19cd 0x265a6c4c1070202) (w 0x198444b49978cda 0x19845584d8b8cca 0x1a4434988e09b1b 0x239438388b88d27)) (q (w 0x363e38288e491c3 0x235446685151195 0x235632d8ab0919b 0x2372558c41511ad) (w 0x280647288d71402 0x2ac45d0c5d91741 0x23946c8c8d711ba 0x24b6295892c9b27)))))))) (q (q (q (q (q (q (q (w 0x35026cac2d104dd 0xb2c6174d4185a2 0x366632b826e9b2f 0x237e348869911bd) (w 0x6a46cdc2b504dd 0x367e28a85689b3b 0x19b42c281410c65 0x196c32f88968283)) (q (w 0x1a4c46f88e69b43 0x237e1c780268d27 0x76c0a44da3871a 0x298a0edc24d0432) (w 0x1dfc1044a638c6e 0x226c5e6885e8413 0x236a5e6c8d710ea 0x36866d0889f0cc6))) (q (q (w 0x18ca6d2cd8f11c5 0x2f2a339c6730cee 0x9c233bc5950cd2 0x1c2c45c42cf859e) (w 0x369e1ed841c9797 0x222a104c2090f75 0x2052468c8d10c7e 0x10544da4da9856a)) (q (w 0x234669088d0936b 0x1ba26d5c23f04e5 0x941ca4dad8bb2 0x8d418682ea872b) (w 0x36be02b803e85d7 0x36c622a83dd0809 0x28fa6d9c48f0909 0x28cc5414a3f848a)))) (q (q (q (w 0x36d662582749507 0x9c26dbc713129d 0x1c144714db9856a 0x36f60d482709b77) (w 0x36a201fc03f0011 0xae46d54da9847e 0x367611f8d9c9b7f 0x361a6e0c21d0ded)) (q (w 0xadc6d54d878352 0x39407382749b87 0x238647088e29b8b 0x223445e87d110c5) (w 0x1c2445c488d9192 0x9a6e4c8e51b8f 0x9046da4dcb820e 0x37360ec85b89b6b))) (q (q (w 0x2f761c3824717b9 0x373e10a820f03fd 0x91c6e8c66b0c65 0x375616682709ba7) (w 0x375e46b85d911b9 0x22a6454835b116d 0x2bc40c8bd50155 0x22b41b3889c97ab)) (q (w 0x376e51986e89bb3 0x30aa6eec3671125 0x188c14d82930572 0x28a443e4ddf8c62) (w 0x14bc0eb85b890fb 0x22841b0888e9453 0x37860b28d989143 0x18026bdc66d1af5))))) (q (q (q (q (w 0x2aec4554de38042 0x85c2dc4de59136 0xb241394de78b62 0x37ae1aa88b09bd3) (w 0x2e4a6f6c0310011 0x224a6f7c18500ea 0xd5444d4deb9bd6 0x207c4604df19172)) (q (w 0x188c0cb829a9be7 0x207c44b4df58c62 0x2bae06c8aea9bef 0x217c44d8ab11555) (w 0x37ee511885a9bf3 0x37f611f82b704dd 0x22d26ffc05f096d 0x22ba700c8a706b6))) (q (q (w 0xdc00448af967a 0x22ac0238888967b 0x22a42ec8e00808f 0x35cc31945d98dc6) (w 0x1fc01348a98ce2 0x20760c0881c9c03 0x19a66fccdf12f5 0x380e13a826f05a6)) (q (w 0x238a702c4e311c5 0x2f344444e079796 0x18cc09e8814979b 0x382611f82bb1b56) (w 0x80a705c63b1111 0x6741494e0d9bda 0x38466f386009c1f 0x1f8e50687230fc5)))) (q (q (q (w 0x283612083271b2d 0x2312709c1df0611 0xd8444b4e059c0a 0x342444d4e15916a) (w 0x22f41d088629c2f 0x21e646d8879113e 0x161270ccdd71499 0x1b7a70dc47f0906)) (q (w 0x9347094e1d9bae 0x2b061268ac09c27 0x15462a885430c65 0x381444d891310bd) (w 0x1bea70fc889118a 0x1fd42834e218cce 0x389670b86e29c47 0x34b2713cc4b0601))) (q (q (w 0x1b7a696c8ff07fa 0x19c443645d98bb2 0x34e63368d3890db 0x217a714cd8d1c39) (w 0x38ae462889b1432 0x314a5bac66b16e9 0x2e1441b4e2d8996 0x38be11f8632970b)) (q (w 0xf0a4a0c6511281 0x29ea718c3c90cfa 0x38ce5238a7b882a 0x217c0ab82af0ef9) (w 0x238c46788ab1112 0x18dc4674e3590ea 0x280271cc8e31c6f 0x21d446b889b0302)))))) (q (q (q (q (q (w 0x7bc2dc4e3b9b42 0x38ce3308e329c7b 0x389a71fc50d1365 0x389e6da824103da) (w 0x22ba720c4150ad9 0xb3440a4b099612 0x148c29280089c87 0xc1c10a81e29c8b)) (q (w 0x1e141134e4794a6 0xb2c6c242278e72 0x8cc4908bb68597 0x9a110c1810442) (w 0x2a7a3c2c389070e 0x91c6b34d8595aa 0xca40f883009acf 0x39264fa8e248653))) (q (q (w 0xba2725c32b1acd 0x5ea726c315046a 0x20b45ce4e4f8086 0x394e02e826c9ca3) (w 0x38325bfc54f16fd 0x9cc31085230a4a 0x383611f86550abe 0x2dfa72ac07d0011)) (q (w 0x2e042af4b7f8caa 0x2e060b486550a42 0xa526a8c0171aa1 0x55c5314e5786fa) (w 0x32860f68ca09cb3 0x1b6214cc4e90531 0x2c7a274c6511722 0x327258fc52f049a)))) (q (q (q (w 0xc5c5694c9d8296 0x594120826e9cb7 0xa6272ec657065e 0x92464d42999cb6) (w 0x1a6634c8ac29937 0xa120e9c1d30601 0x8d439f42858f3a 0x85610a83029587)) (q (w 0x9c272dc24d060d 0x52206fc0dd01be 0x1744804e5f83be 0xb3e32886d9059e) (w 0x6925a4c69d1691 0x9c2730c213027e 0x1be2731c6150c4a 0x19bc6a74e658722))) (q (q (w 0x2b0e3508ac29a9f 0x33c2726c6971c99 0x36f2490c81d1242 0x5741364dbd8592) (w 0x41c0564e678592 0xb245c04e6981fa 0x8c01085fc9703 0x22e418688889cd7)) (q (w 0x220c28688849cdb 0xd561aa89189cdf 0x1b621cac0230729 0x5a46e14919872e) (w 0x226c40e88749b87 0x39c646b881d9172 0x19342e481610abd 0x38be3378e2e9ce7))))) (q (q (q (q (w 0x27e26eecddd1145 0x31f267fccff0e46 0x37b273ac7b11066 0x382431982030a5a) (w 0xaec3258b01047e 0x39e620a89ba9cef 0x4dc0044e7b8cb6 0x1040a589a29cfb)) (q (w 0x268e1fc827104de 0x1f3c49f8c9d093d 0x268c118873f0ff6 0x1d9c3af493f87f2) (w 0xaa414287e49347 0x39da142caab00e6 0x146c4024c9d8cd6 0xb4c2658bd48a37))) (q (q (w 0x1046d54bd580c2 0x37b440a4e7f8296 0x331e1218cc69d03 0x15062a285411c19) (w 0x151632582cd1511 0x5ac6bf8d010abd 0x13fe29284fe9aff 0x1cbe462872f10bd)) (q (w 0x378a706c4630ba9 0x11b44d94de38046 0x3a0e5b1849888db 0x1b4a742c77f16c1) (w 0x8d43974e8783f6 0x222445c8e6d0556 0x21ba397c8751156 0x14345ab4e898b1a)))) (q (q (q (w 0x247e48f827096af 0x3a2e01980d700cd 0x1f8a746cb491085 0x5fc49447e38b12) (w 0xa7c151885482ff 0x3a4667486849d1f 0xd524a1c2af1285 0x1a121aac239054e)) (q (w 0x3a4e335864b0576 0xd524b6c64b12d9 0x3f409347938f26 0x3a5e070810c9d2b) (w 0x16e274cc5230aad 0x36c474dcde7182a 0x3a7e0b189389d3b 0x3a8674782a7109d))) (q (q (w 0x3a8e33387110d09 0x2aea143c565050d 0x58c6244565928e 0x3a962c688749893) (w 0x37f41dfc3bf0389 0x37ec44b4dfd82d2 0x11ae235885e9bf7 0xd6c534878305d5)) (q (w 0x155c74e85588f07 0x367a74ec5210b7a 0x2d1a0c2c5dd030a 0x4542834b478c9a) (w 0x2d1e2de8b46822b 0x306261dc1fd1875 0x1b7446a4c1987ba 0x30ce3368c3291ab))))))) (q (q (q (q (q (q (w 0x329a64fc6a9193d 0x19441734ca78c8e 0x355e1218d5685cf 0x1072477c67111dd) (w 0x1abc7094ea788fe 0x2b063578ac09c27 0x39ca51fc657147d 0xe7c7504e738a4a)) (q (w 0x2c2616e8b089d43 0x25c21d9c3b90765 0x197c15943b9847e 0x25c63288c348567) (w 0x1daa61ac6a719f9 0x124c665476b8cda 0x33f62318d129997 0x2792647c66f191d))) (q (q (w 0x192c6ca49e58ca2 0x35563378d549a27 0x3502507c52b141d 0x19c47074d418486) (w 0x37363578dcc9b2b 0x1a6227fc65509fd 0x19546bf46998cb6 0x2cae0998b2a9aff)) (q (w 0x2bca58ac6531629 0x18e46444af3800e 0x33c63318cf09913 0x35624d9c6611365) (w 0x1b3c6a34d598ce2 0x2fde31c8bf69a8f 0xfea707c0171c4d 0x198471f43fb8c6e)))) (q (q (q (w 0x291e3308a469c4f 0x2e225c7c64d171d 0x18fc3e34b898482 0x31e63838c788f8f) (w 0xea268cc0171a31 0x8457243a98d9e 0x50629581408d9f 0x380a383c70719bd)) (q (w 0x193c4544ae58c96 0x337e3258e429153 0x882701c2411c8d 0x1aa469642218556) (w 0x38fe3308e409a5b 0x1502167c6a7059d 0x198c49045418a3e 0x1e0e34e87829243))) (q (q (w 0xd3a1b4c65b06d1 0x197462e434f8832 0x31763828c868833 0x29da643c66f1a29) (w 0x348c0634a778c2a 0x2c4e58986b4818f 0x82268ac64b1c11 0x19844da42098e0a)) (q (w 0x348e36e8e28936b 0x37f2142c6650509 0x14ac6a14dfd856a 0x24e38580929a87) (w 0x3892704cd8d0dc5 0x19842364e298dba 0x2e6e3328b9a88db 0x1e9238cc7050e31))))) (q (q (q (q (w 0x198461f47a58d3e 0xa663828298987f 0x1cf25a8c64116a1 0xcc41dc473d8cca) (w 0x25c635389708773 0x3502507c671141d 0x17dc6ac4d418c96 0x389e2c48e269ab3)) (q (w 0x2b3a68cc6511a31 0x42c36743a98752 0x15062a185408d9f 0x10621a7c661069d) (w 0x18e462e44198d36 0x31e00180c698bb 0x26d268ac66b1a29 0x19546fe49b58b12))) (q (q (w 0x350e3348d429bfb 0x2e6a704c6dd1c11 0x178438c4b9b8a32 0xa6631b82988e33) (w 0x190402584e50939 0x105e20b8a9a89cb 0x9246b78df50c65 0xb6455e4df5804e)) (q (w 0x28645aa89129c83 0x2d567468b6c9433 0x390e4318a23113d 0x17ea66ac38319a9) (w 0x317c3414e479456 0x3aa64a3881e9d1b 0x288a755c17716e9 0xd52756c2391346)))) (q (q (q (w 0x33c2757ca231456 0x8340d24eb1900a 0x31240d2c1c50382 0x138c1724eb382d2) (w 0x1a7411c8b3885cb 0xd4c2eb8b1e9673 0x12fa75ac6e30dbe 0x2f6c61482811bde)) (q (w 0x37be14f87970fbe 0xa5414d82c50341 0xa5466c829a9d6f 0x285266cc66b048e) (w 0x141a75cc66b048e 0x8cc3a04117822e 0x299e53388e69d77 0x3af633582470525))) (q (q (w 0x6275fcb8d03c5 0x3134138816b00ba 0x3432760c2411896 0x3b02761c59705a2) (w 0x397a762c64b05a6 0x3b1e290824102c6 0x3b2600a80130ba1 0x238445d8a671139)) (q (w 0x299e47086df0d22 0x344a765c38b1935 0xb5c2664d1382d2 0x2436486849c9d9b) (w 0x18e434884e30dc6 0x3b4611483a89d9f 0x288257acaf51941 0x178c35c4a2196c6)))))) (q (q (q (q (q (w 0x28de51b86e08bc7 0xd42204c4610811 0x8440e14b6383fa 0x3b560fc81749da7) (w 0x21924f9c29f13e5 0x17e276bc29f054a 0xe1c0c845f99506 0xb1455e4191848e)) (q (w 0x3b6675288d69507 0x3aca3c7c7f70f1d 0x224a76dc59705a2 0x3b764588857054e) (w 0x2c8a738ce711155 0x8541834b23849a 0x330e2928cc2842b 0x2f4276fc62f0535))) (q (q (w 0xea632287130752 0x32d2770c4630ba1 0x86c2dd4e199c32 0x5400985d49dc7) (w 0x3b9e1bd86fa9dcb 0x2272774c2d9157d 0x236443088770742 0x8cc14f85e29dd7)) (q (w 0x15740fd85569ddb 0x10540c082849ddf 0x3bc62cc8682850b 0x2152779c0070315) (w 0x7ec0b94ef580e6 0x3be660083089def 0x232569c9c115a5 0x3a24465408d8d22)))) (q (q (q (w 0x3b245b149d993b2 0x224451188549d13 0x64616281909df7 0x10545e34efd804e) (w 0x15f424085809dff 0x11f423c857a9e03 0x1604582857a9e07 0x2a861628aa09e0b)) (q (w 0x16042bd821b0bfd 0x19143898bd08bff 0x3c2638989729e0f 0x24ba785c6450752) (w 0x24ac2be4f0d8482 0xc1a495cf051326 0x11e45074f0583aa 0x545774f0f88fa))) (q (q (w 0x3c46323818a95df 0x233c42f894310e9 0x15f24a1c889118a 0x15f2789c213042e) (w 0xc22106c211041a 0x120c2bd4ebf9d7e 0xd8444e4f1588fe 0x293c36f4f179176)) (q (w 0x3b343424a4f8d22 0x241278ebe9d9b 0x1e5c4f9424f8042 0x1dae1c6876a9e33) (w 0x214a78dc0df0249 0x2052429c88f1446 0x3344540488f9546 0x26a2551c195058a))))) (q (q (q (q (w 0x5c20249a98c96 0x191c49c8f1102da 0x10163258a1282db 0x24ba0c9c5ef0325) (w 0x202c67845ef848a 0x19840c082a900e6 0x1054555480b882a 0x178e31d85e29427)) (q (w 0x21d269cc3831a71 0xe8642f889b0742 0x2ec272ec2d11cb9 0x151c2dd4f1d8996) (w 0x27342da8f1f939a 0x3c763248f1c9e43 0x337252bca570a11 0x217c44d88ab0f26))) (q (q (w 0x33760068eda8f27 0x3b4a791c0550971 0x146a769c027160a 0x14341198cf102ae) (w 0x37407084b68a37 0x132c7744f25824a 0x3bb618f8eec9e4f 0x2132491c2491245)) (q (w 0xe443804f298556 0x3cb6600829a9e57 0x24b2797c1951abd 0x9344964f318492) (w 0x238c3c988b89e67 0x3cd6294841c8f27 0x18ca08cc1190755 0x147c2008cc31886)))) (q (q (q (w 0x3cd42bf4c438ca6 0x2c961cb8b249e6b 0x6436c81f90ab1 0x5842ac4f3792ea) (w 0x3c05341618a4a 0xae615c82949e73 0x3caa20bc517082d 0x32b44664f2b8cde)) (q (w 0x2e4468b4cad8a16 0xc544554d1789d2 0x301279dc8e31112 0x74a153c11b054e) (w 0x40c3804c05871a 0x195c6594f3d9cd6 0x65c124829a9967 0x1cda0cbc66f0722))) (q (q (w 0x149c4954f3f83c6 0x84012866d1af6 0x1b5459286d09e83 0xaec11f8d54964b) (w 0x3d0e3328a9a9aab 0x226a4fbc50f13ed 0x8e47a14f458cca 0x39963378e649e87)) (q (w 0x1a86350850f1535 0x3d1e38b80750985 0x35e215cc07f0571 0xb0c49b4f49832a) (w 0x19b447781951e92 0xae611f82b88587 0x205249bc1ed03c5 0x370a7a5c6190a56)))))))))) (q (q (q (q (q (q (w 0x4fc0cf4dc38caa 0x3d3e3d182ea9e9b 0x2b922f1c2a30bc5 0x16542024f519b8a) (w 0x56e0ad8c289ea7 0x1bda6c1c51f1b05 0x1bea2fbc66d0bee 0x2e1a7aac66f0716)) (q (w 0x17cc7954f578b26 0x2a2e3368a8a9e57 0x15fa7acc16b0ab1 0x115c00c4f5b82ee) (w 0x157c0b5816319f6 0x34ea67dc521173a 0x1a3467a80250042 0x189435585bb028a))) (q (q (w 0x1bbc378810c9a77 0x95c5ef8bb69ebb 0x20f43c587970e52 0x18ec1b08bb51252) (w 0x11642dd4929863e 0x18ac31788410b66 0x137452e4841828a 0x313403189d097bf)) (q (w 0x2eba4e8c24104e2 0x258c4b080450096 0x1c4c571404582ae 0x3474057404b867a) (w 0x258603182d30996 0x2c725d7cf27001e 0x124c0044c4d859a 0x6546684d1d8922)))) (q (q (q (w 0x18ac3138a819502 0x3d8600280889ebf 0x35f60d48d7d0031 0x304a7b1c46309e5) (w 0x18c41f64c138c2e 0x42427e4f658c5e 0x3b8e5a18ee29ecf 0x2ff273fce7f093d)) (q (w 0x132c46283f90c7a 0x3c6e7348f1a9ed3 0x130c036897d015a 0x3dae15d823f001e) (w 0xd8e37183630dbd 0x23d47b587df108a 0x239445c869f034e 0xc1c57a826e9edb))) (q (q (w 0x2c43548333042a 0x2bd657f84d11156 0x2bfe32587dd1ed5 0x24fa57ac4df15e9) (w 0x2314199893f8c7a 0x1eec57f88ab0996 0x192c16388b91b8e 0x1974421869f0a1e)) (q (w 0x231257fc53313b6 0x2bfc19e8d97127e 0x192c163853313b6 0x197434f850f047e) (w 0x130c036820095ff 0x8fc163881f11ae 0x3dbe03684c29b2f 0x3694371835312fa))))) (q (q (q (q (w 0x1b7432e8d9715fe 0x2bfe42187dd0d3e 0x2d2c2658cff1189 0x1b44d08e071ed6) (w 0x1fcc32584c3097e 0x137471c8aff11ca 0x1f746cb89db11c6 0x29444624cff8a66)) (q (w 0x43c3e98d751ed2 0x13745638507106e 0x2dd44f588149aeb 0x87c4d08381013e) (w 0x3c6ba87031796 0x192c11f82c70a66 0x16540508d5e93d7 0x35d65e981950402))) (q (q (w 0x235c6aa89eb1862 0x238c71c8cff0cc2 0x8fc32582c70a66 0x33fe57f88e50fe6) (w 0x1f5431e83f90e49 0xd2c7b48587118a 0x33fc386821f138e 0x192c3358aff11ca)) (q (w 0x111c5c847258a1e 0x52c0aa826f1eda 0x1ef434f859b15ea 0x239432e87130a66) (w 0x161c63e88e30e1a 0x192c16387b10d12 0x27243818833047e 0x19ac392895d1ed2)))) (q (q (q (w 0x18436684bc888f 0x18f41f788c51732 0x143c22385370a72 0x1a242c38c7d11c6) (w 0x8fc32582c70f62 0x3da44e487031066 0x111e335872512ba 0x111c43a8bd31b25)) (q (w 0x1c0c63e88e30e1a 0x3da434489c90b0e 0x1c943d8895d1066 0x192c163866b0b36) (w 0x3aac2b54447847e 0x1f8473d880906a6 0x23946cb850d0d36 0x1c346c688d71562))) (q (q (w 0x27245e985870e06 0x19ac32582c70d12 0x14de2ca8aa2897b 0x289c46b85398a4e) (w 0x12f426588c509b2 0x12f622388dd047e 0x17ac4728dc917f1 0xfa402583530b62)) (q (w 0x27c24a890112fa 0x299440a805300ba 0x289c46b8527125e 0x23143e784d912ae) (w 0xb1c29984cb1ed2 0x2374353823f0c96 0x320a24ac4bd088e 0x175c58f8adb0666)))))) (q (q (q (q (q (w 0x1eec36f83531156 0x1b45f847258dc6 0x3daa57fc97d15eb 0x197439288450fbe) (w 0x1c4c47288b90d36 0x12544e487030e1a 0xb1c3358533097a 0x111c46e823f0c96)) (q (w 0x2d4c1fd8438892b 0x3c403c874d0f92 0x26dc2618b5f08de 0x1f5448d87cf0fb6) (w 0x27ac4724079893a 0x133c26880790cba 0x1f3c4ae87a70fe6 0x2314004849d079e))) (q (q (w 0x2054020806100a6 0x192c16382790116 0x1a5471c8447047e 0x276c24a88e309ba) (w 0x1f6c57f40798a66 0x127476787cf06a6 0xd4c4c343fb8cba 0x39f45f582931062)) (q (w 0x10460982730616 0x23946d2865d07f6 0x231453286330d56 0x8fc32582c70cd6) (w 0x238c26e86951c72 0xfee29780070006 0x1aac37884311045 0xef43d38715099e)))) (q (q (q (w 0x1ae473e88310526 0x132c185870304e6 0xfec5cc834b00c2 0x1e400180070a5e) (w 0x8fc32582c70cd6 0x14cc71c844711ba 0x125447184dd0d2a 0xef478d80ae80f3)) (q (w 0x1a240da81b90526 0xd2c03084cb1966 0x192c163866b1732 0x165454043fb847e) (w 0x231451388d70a4e 0x238c26e807907f6 0x8fc22388dd092a 0x186429b4079858e))) (q (q (w 0x289c46b44478c3a 0x1654342446f89b2 0x30ec4f244958cd2 0x1c966178c53097b) (w 0x1cc20bfc31f02fd 0x5f411181ab075a 0x1d438f86ff06ba 0x137c08b417d9782)) (q (w 0x155c33d86d6822f 0xeb609b87488357 0x2eaa398c16b0031 0x2bc0558b8b01c2) (w 0x124c791474d8996 0x623e4c4cb0c92 0x93478248239bc2 0x201c2b388d6930f))))) (q (q (q (w 0x23346eb8c1b108a 0x3c6442249eb9b42 0x38a2540c9bd06c2 0x2bfe34882790cbe) (w 0x2d4e5c68cdb0605 0x2ee12280bb1b5d 0x12fa5d5c3110d75 0x2c244504c7d8fbe)) (q (w 0xd4c18088a1915e 0xc040818be0915f 0x26744bd4b09860e 0x336e26c8a5c9907) (w 0x288c005807316d5 0x21dc45d889d0236 0x2b144de4cff90c2 0x285a4dec8e70c1e))) (w 0xc44474ac5958a 0x26f444e488f902a 0x9bd9176 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(8,224855228514332),(15,222656339492894),(31,63475763668198435427893396),(34,17282012696380534872850466675821477929),(35,56221692196621906728632436),(37,1139548160517480629),(50,604180029024783603212443910290),(60,100617461899365),(61,873787398823288983),(70,38690312263677688209195068),(72,96718751334932021290401817),(73,37783211800350326924967961),(93,7748447749912277467283),(99,76473782381494341534449819),(100,4686036009550793334837),(103,229256765350004),(104,871548477895235764793872056350),(105,1585337441940906005),(111,9002839869819446370461),(119,115457138711704186634117151),(123,15347970310097510547478),(124,10805797016),(138,1585337443753140255),(139,193522636660761),(140,96718788228421268288241693),(149,49187399129987718734583328971937882120),(153,1153060608600219861),(154,130869835760325128897200163),(160,631424986902352946211235348643),(163,1067481769782395051),(172,13134563722822712467501),(173,1961826289983548836083240261371482267703074891827346030626),(176,9003074085041038794915),(182,574473397570472576175874310306),(188,9003074085041173471428),(189,31132717844412317951049746),(190,17176112163815456377350605790072939628582444298164662465478679),(191,314474553190286936852364935188),(193,3800380596242677555223),(194,108203214769053048236335151),(197,604184865318429929681886445730),(200,1107988324952694953),(201,74357608920976460044689577),(203,1148518522038804630),(210,574473698252265855907775398024),(212,112163139592373),(213,5132053815798116866816162259304636),(229,65289078637663483025604744),(232,209465555779664),(233,75564874335441879278411949),(237,8338788611661627687075),(243,53175367130502270934825016333873594413),(244,1153060608600088769),(245,12886352043),(256,8523224525002509721750),(257,609136019352261012152649007254),(260,38388006990243397802205209),(262,9076843046387410411695),(266,9224218816401005469850),(271,1153055659522449561),(272,314469112581547954985826164777),(275,2877980332815964012574),(276,77379406835057286410895529),(283,15532708014095946129443),(295,619040748961330080599998980250),(298,11363464596172608667668),(302,193522637447245),(303,1153055660596273335),(310,846777897163456660),(315,5111756551216446610158013136617644),(322,463904850170945561),(323,6287839162114781811361481927049238),(328,855785096552431766),(332,940872817863802698275437928507),(339,1261043633482833940),(345,11437553315291949621270),(348,9076653868811761737881),(350,77077581330120440196440217),(351,9076667379610442522777),(353,9408879935012157595801),(357,73752002137368698985742489),(359,626468692387718947242868285593),(368,1031441426213814467),(369,7343088967905275719500444815827003),(370,15385161086953734438997),(371,1153060608599826555),(373,94905178138070439944429594),(393,93091568020694714965925929),(404,75566608351904455984562349),(405,112163139592379),(412,73751411801025943633633433),(413,77380661420849021798850719),(415,139101912703165),(416,633901773896676371515003601089),(420,1135012671898730676),(421,140751784042649),(423,576530579479912527),(426,1396151622572630041),(427,130857387729094),(433,963232807702737558058153369665),(436,38690312250159191873568847),(437,14093889002893308551199),(440,309507981736482249234144673822),(446,113262651236535),(458,932350688801276086),(459,130307833233565),(460,1040435979809480854),(464,819747501359554625),(467,180326886924296),(468,1139516821349032104),(470,74357498236005667233374371),(471,96718788228420167971184665),(473,9334921801040624099485),(476,869297544702107805),(478,77682560577622833787977894),(479,636371305011517603738155253896),(490,14315051718962084749330),(505,13134604255219358916644),(509,959367338091946137),(514,1153056760107802793),(516,130307430449349),(521,1477237859295027208),(523,4501537042519747485746),(524,4722938503800572854322),(530,15385134061507276718130),(541,589327771199949475862355165379),(547,134705678049449),(550,190223699517466),(551,1139539913710731452),(552,193522637053984),(553,63145550654552837447996051997541703721),(565,22952722584),(566,36876517638324430972928050),(567,15435866197),(571,1827025),(586,1153055660529090729),(606,77380587633858981387542709),(626,186922681409565),(627,209465555779616),(628,9335178530961013440693),(629,186925366026317),(632,16913244372),(634,139654017663206),(637,2080991),(639,9224480048271284674723),(653,2720984953580710665412603689548572587727429673),(666,36876591398277478443819058),(667,1040455771018903721),(668,1058472918307455145),(671,108203214755541699464314918),(672,70428378623756191166537896),(674,140202229637301),(675,15906660549),(680,75566940573463209871712434),(685,1062977070777794724),(688,22952198211),(690,1544805049455566903),(703,1071984270166769830),(705,112161730027669),(709,4722938503801177169970),(718,97020798308884142606401562),(720,1153060608600219836),(730,1071986469458493610),(731,1135033556780425301),(741,138554371817700),(742,9335124487216333217962),(745,1135037413930598557),(748,7748459894053642675221892753735798),(753,21270183535844287518604845882366173204),(759,9224412492627606675603),(763,9445881521098727342255),(764,38690312182605197462782014),(765,1396149973036736537),(767,628947897529000667961380946118),(774,1270046982970499095),(775,572024777003687961),(777,15938536383718563266610),(801,15053101674828929859636),(825,9482752481901825114290),(827,589329887152247247434874732706),(837,140753059381432),(838,71939757146614470708412578),(841,139654890078331),(844,1720445434923409511),(848,35667591805197351433756722),(867,97318323159207),(871,75566497806546353012359327),(875,1153060608667254972),(877,75566940623001155632914610),(894,1153061708313116862),(895,217708537167902),(899,38388006990271437563502651),(907,213859441066002),(908,940872817863870270413870637086),(909,216058464321554),(910,216059135492124),(911,218257487577106),(912,4259921471596003727852695785986885505108901912),(913,3121509),(914,42540427933782341301747244497777344665),(915,3514709),(916,3547457),(917,210565067677728),(918,274854729019061322292947943452),(919,64080152827068148740194396),(920,1031436477001932956),(921,23576414872910430543773720),(922,222656205258780),(923,1148521271623344298),(924,213860246470686),(925,2878034374362090684444),(926,8539196535569588030687157965742130),(927,15237560108917600305202),(928,15532708014096953131058),(930,73752592523266994365243547),(931,3252501),(932,9076843046387410550950),(933,19344990072847288154390551),(934,64382531882948191491096712),(935,60480119693410),(937,3449113),(939,3514649),(940,3547417),(941,155585995964444),(943,15790962431128886853682),(946,229256362278938),(947,3514711),(948,13020602547),(949,9408965504507206656175),(951,3252519),(955,3449129),(956,3481897),(958,38690238328050166048137252),(959,3137857),(960,3514715),(961,316951037805757147943025418266),(962,113262516986039),(964,3416373),(965,3449141),(967,2892085),(968,3547445),(969,1135012671697371288),(971,3449143),(974,3547447),(975,98966449619093),(976,3383611),(977,3416379),(978,126941159077133091793756210),(979,3383643),(980,13134644787616005505101),(982,23576414949485369715179550),(983,1139515171880214682),(984,3416421),(989,14093889002893308600379),(990,3416411),(993,3449161),(994,3481929),(995,3726683691390899494953),(996,117111142949011),(998,10441334570166161858626),(1000,4722780860768969990169),(1001,3449173),(1003,15790944415630261805106),(1005,3383639),(1007,3449175),(1009,569491108309670554806331670588),(1011,210015244755054),(1012,619041959436878882497174814917),(1014,98967523492005),(1015,9224444022773874507949),(1019,3514721),(1020,11363649248705535975465),(1022,76773431130070602094641211),(1023,3449189),(1024,12581242475301330190396),(1025,3383655),(1027,3449191),(1028,3481959),(1029,3800470662187575484441),(1030,3416427),(1032,3481963),(1033,3187055),(1034,604183654732200676539210416276),(1036,8412674665499403288723),(1037,22952075334),(1038,93698835389605564585402427),(1039,2801767),(1040,3448935),(1041,527424118889176876758913589404),(1042,93091900251240875556249641),(1043,623997346445266223230250221770),(1044,76171551079744411008540867),(1045,9224480046622218559635),(1046,9002984002601856041117),(1047,76171329619724239862595780),(1049,3416445),(1050,15772442770),(1055,9002880405515030405284),(1056,1071985917756334243),(1059,197370861035630),(1065,1540333339357151290),(1075,9076653869361651900579),(1076,316951037953128436900269826073),(1078,8781690634857772146863),(1081,15638241382),(1084,76775275912594054276382846),(1086,102266796671027),(1091,71335072983978957992378532),(1094,628937620109773210803883720796),(1095,40546078785771760627649372597488124055),(1100,1153060607123529834),(1104,1144019870952112191),(1108,626473226265542026104057381047),(1111,628949104905095595074092613695),(1119,576524530756526160),(1126,128658297356387),(1128,138553767395445),(1130,15436079223),(1135,1148531167496462510),(1136,139654889734273),(1140,73751264213560905203736724),(1141,73752924578172770226561172),(1142,73752444949314404689027219),(1143,1040457421293019305),(1144,186924762046484),(1145,215509513912350),(1146,213310356422684),(1147,2877989338365145890834),(1148,14020102025499227201589),(1149,9335160511064274591922),(1150,9224241336049013792922),(1151,9335178530961013514428),(1152,139104127639708),(1153,3383607),(1154,2804202360970796040210),(1155,75566645434563579096678556),(1156,1139541013624758459),(1157,71335072983970160288563362),(1158,1724942435132022804),(1159,9408938485109069856946),(1160,77380661366775036589334682),(1161,414377898653687833),(1162,767558491468922935149192429609),(1163,1531287651759128661),(1164,626473226745193409064532934813),(1165,3481957),(1166,75566018042581648525205658),(1167,6896623436807041948672309410365525),(1168,31133455732202860324511785),(1169,75566940623002805772673187),(1170,76473782570673566584815779),(1171,9445872513900344877259),(1172,2576175532481275669007898214023209),(1173,74357498236005668038893726),(1174,9224471042171541536931),(1175,9224412492627606675634),(1176,13355992209000575574058),(1177,1071985917487964323),(1178,131404995608734),(1179,1053937981793280162),(1180,73753035317191154599477412),(1181,76171551066228664860909738),(1182,9224412494276874133685),(1183,40545267420062063489500356477369204821),(1184,9445872513899807940789),(1185,1026937275353989272),(1186,100617462005910),(1187,3137879),(1188,12655038458795557503038),(1189,9445872510601205874844),(1190,140752992379096),(1191,1153055659522531511),(1192,633902378470293668717903184065),(1193,1139545961225789623),(1194,1711438235534524476),(1195,3383679),(1196,2924853),(1197,1108013066178961577),(1198,3416405),(1199,1040457421158785193),(1200,959366236969574536),(1201,31435797993686594593783844),(1202,77078356160943674363625650),(1203,9335160520960281944248),(1204,9076667383459068944534),(1205,1148524020402397338),(1206,1153056760107901109),(1207,3137845),(1208,1153060608600146101),(1209,1153055660529164457),(1210,139104127590556),(1211,77380587633871626845200572),(1212,2474746156628341531612446357602345),(1213,114852675792886372512571451),(1214,104465887043734),(1215,1031441425878057116),(1216,9076667381809868628118),(1217,819747501359243321),(1218,77380587377136758183862432),(1219,9224218816400669827226),(1220,1860057023372017743),(1221,1148521271623344282),(1222,100617461874727),(1223,140751985369269),(1224,75566940623006105582846130),(1225,113262516822174),(1226,210565067407392),(1227,9445881521098727342287),(1228,1720445434923532350),(1229,8781695141208057634985),(1230,3121493),(1231,4722929483404561260576),(1232,1148524020133961878),(1233,12655015938598263078962),(1234,93394242494730004807254076),(1235,9445872513898734166197),(1236,1108013066178977973),(1237,14093889002893577347151),(1238,100617461874751),(1239,124523196595298258253021192),(1240,71939794188723605458084010),(1241,1612349146718330978),(1242,522478036827545668),(1243,4353954069535468863508),(1244,25703661638),(1245,4722938507100449980478),(1246,76776087569333294812069913),(1247,5213205735924504865740070982402244),(1248,3137917),(1249,14130782489941484929116),(1250,9076626847213795205143),(1251,1153056760107802777),(1252,1153056759034060953),(1253,112162870960284),(1254,15302484165),(1255,70124818809618394554597512),(1256,604186375885309554020270407861),(1257,210015244263479),(1258,9334921797192333541524),(1259,1153056758832832665),(1260,126459139391593),(1261,15302197353),(1262,77380587633871626241056925),(1263,9003056070092773687460),(1264,121510263562434),(1265,23623368781),(1266,9445872513899808071861),(1267,70126220762173494508462216),(1268,70126220802705891154796680),(1269,5152311464787557008515553167212614),(1270,59152795997933301335783861002327834642),(1271,35062686146509022262108228),(1272,22952198247),(1273,93696104744503220824875030),(1274,17047715963),(1275,4280126565790041694233),(1276,13134604256868827963460),(1277,1747590178056536092),(1278,1477237859160711176),(1279,40546261369559036341498396033770995860),(1280,628944270603499437192301576230),(1281,1098981675453816996),(1282,93696104744501571624558614),(1283,1153061708312854715),(1284,1261043632543309844),(1285,1711436586065756220),(1286,959372836052836505),(1287,1071983718196240547),(1288,1711438235534573684),(1289,188023401013273),(1290,9076622340864785825942),(1291,1720444885033033783),(1292,633901773896676287940441579545),(1293,8560329682332281020552),(1294,188024407646233),(1295,5071211541165059784675306130194588),(1296,2474746160557239886507032508252185),(1297,22951682073),(1298,93091014622876103306715156),(1299,56631627579477),(1300,9224435015573008916643),(1301,2810167),(1302,9224444023324234539210),(1303,115457101795695841518247991),(1304,1724942435132022852),(1305,3137895),(1306,3137847),(1307,21270224100671354684479123084454281254),(1308,1585337443753140249),(1309,619042261631404247767808622746),(1310,14020102025498824548411),(1311,959370086870974611),(1312,9445881521099733065791),(1313,190225914478684),(1314,93091568047718511887687716),(1315,1612349146919665767),(1316,96718788228421267482812441),(1317,38690238463189493366620192),(1318,14056995514746158366830),(1319,316951038064047621812947484732),(1320,65289853400927223680278664),(1321,9224227824150620053658),(1322,174245343525695836867151337361440202178601),(1323,188574834753568),(1324,14020102025497213886517),(1325,188574834851872),(1326,576511334200827929),(1327,1711438235534524508),(1328,14020102025498220863580),(1329,13134644789265474297892),(1330,14228807843),(1331,945862966101599863317675819118),(1332,115457138711701987074252859),(1333,9445881522749001547998),(1334,114852675792889671047454773),(1335,9076870067985376362662),(1336,74357940975877835846017202),(1337,74357940975879485113458866),(1338,9076626847213796245567),(1339,633901773785950866126254047413),(1340,76471605598141849628164254),(1341,197370256875542),(1342,495453140528414790),(1343,75566940555447162094674101),(1344,316951037953367129329452359702),(1345,1153056759906492585),(1346,126951526309466741924593708),(1347,73752334156245677089636499),(1348,1148552059895161016),(1349,9445881521098995851486),(1350,14020102026598940573788),(1351,604183654879788141577304866964),(1352,1884279),(1353,140204713033950),(1354,24093048902),(1355,126035018231867611479334962),(1356,23576045938027306682605586),(1357,4501537042519411966002),(1358,12655042965144232444014),(1359,14020088513049064382517),(1360,1040435980078080169),(1361,8560329705972250853545),(1362,923343489412317364),(1363,139103053717676),(1364,1076488965346123938),(1365,188021186420761),(1366,14093889002893576953887),(1367,15495841551395991748637),(1368,1884231),(1369,17047142519),(1370,945844225316380553152719437942),(1371,1153056759906574505),(1372,71939757254703061325463722),(1373,1720445434923016247),(1374,1153056759906500777),(1375,1108011416911544489),(1376,1058450378654703779),(1377,124825944829288244966809653),(1378,572025876515315737),(1379,208915800236148),(1380,106115422920868),(1381,9224227824150619938979),(1382,125356406562981),(1383,139104060186811),(1384,1026937270186041428),(1385,14130782491041197883452),(1386,3121495),(1387,315282214042779673),(1388,756688303973269527),(1389,9335110951675620638893),(1390,14020102025499227103261),(1391,1067481766225600674),(1392,75566645439072129009705165),(1393,9445872513899807867061),(1394,64080005230596461146898578),(1395,75566018042582198885171357),(1396,75566866809008213181898957),(1397,9445602264933326889115),(1398,1153055660596191385),(1399,1135019818925662388),(1400,96718788228421268288217113),(1401,70126220825230486764150952),(1402,22952468607),(1403,130306960359580),(1404,103669742715787666243502102),(1405,122605748281490),(1406,75566940623006104508981426),(1407,14094177233819820597303),(1408,75566940623006104307540131),(1409,93696437024585678647124006),(1410,131405465313438),(1411,121510263619773),(1412,5152351081587569096297995543396522),(1413,945855710333045865099784347770),(1414,73753035317191154599256227),(1415,122607761555607),(1416,8338932739496235008195),(1417,114856586777356175491891292),(1418,69218973125759544814043284),(1419,75566534713565092133683362),(1420,9335083942723850772644),(1421,122606352302232),(1422,7859182271295569412253),(1423,1071985916682657955),(1424,115459500160690985492275318),(1425,75566940623006104307589283),(1426,42540427933790804557328882583041687732),(1427,4949482416688578056012707715678375),(1428,75566940623006104307556515),(1429,1153060608600244453),(1430,96718788228419618752339999),(1431,96718788228421268221108249),(1432,7139725120943543091070048919584792),(1433,945892580209095124490755211343),(1434,302093037177424473629816930340),(1435,14130755464495027208242),(1436,38690312232151390097989687),(1437,9445840985402270744728),(1438,106663500800151),(1439,1139541013624791229),(1440,9445872510601206137025),(1441,102266125508775),(1442,139652204781652),(1443,1139539913912131748),(1444,126035202699308347970510901),(1445,1585337443753189445),(1446,12988048129340748824645),(1447,871613163358847260077190774869),(1448,14130782486091180711989),(1449,5111786248175313583494465213120661),(1450,475407665397818176951361691701),(1451,302093037177419970029787193394),(1452,1071983720075411622),(1453,1531274456545533971),(1454,1585337443753123871),(1455,188024407416851),(1456,11806488200064876847129),(1457,9298226471827102138524),(1458,41543324360600643420055973318064767144),(1459,103915728519336),(1460,17249050688),(1461,12654718653737749102600),(1462,14094177233819820539963),(1463,127243279892103603696345124),(1464,1040432130579267720),(1465,93696104703966975552249878),(1466,104465887043750),(1467,15385134061506269716515),(1468,114852675792889672657969197),(1469,114852675792889671651336237),(1470,112162871017621),(1471,71637525831346041698820274),(1472,71032841393956864973488297),(1473,11363640238757300838436),(1474,115154796472741747224911913),(1475,8707908163813707784361),(1476,619041657131425310270664491162),(1477,990910679573102740),(1478,9224227823600260194458),(1479,633901773896640339969205616844),(1480,139101912670389),(1481,3800349060048760324114),(1482,103669742931986839857840166),(1483,3837386691973973590038),(1484,959370086871089305),(1485,983018086744087238368238649385),(1486,130307900350620),(1487,122608432717980),(1488,572015983528304710),(1489,15680200892544266444841),(1490,12581147888161061773353),(1491,16040845470),(1492,77380661420849020792193182),(1493,114852675792889671047454779),(1494,65289078637662383513960584),(1495,9076829525689903587481),(1496,9445840985402539057305),(1497,213861790408722),(1498,14020097521897586565173),(1499,93696436785893249061896230),(1500,1062978720179380399),(1501,103915862737067),(1502,14094388903002306953278),(1503,75564985024913520991813802),(1504,188024407646239),(1505,1153061709118554302),(1506,130870573657116822674391062),(1507,4501469480276785029173),(1508,63477655131479442465219492576416940124),(1509,12885958781),(1510,1035927981934313624),(1511,466908949583647191719938433702907192705116),(1512,9445872510600199282875),(1513,1099005317168431273),(1514,68916630850763912486527112),(1515,65288783480748355303391368),(1516,22952271951),(1517,1396151622304178207),(1518,5071181814584447868599470671544474),(1519,576529476142686233),(1520,9372022455321329320094),(1521,619041354937053067384743846050),(1522,75566534551415712392798362),(1523,93091568047714663261380649),(1524,186925366026260),(1525,1711438235534270524),(1526,1139513522209980564),(1527,105565935509676),(1528,22952271894),(1529,9445881518900643610814),(1530,1139545961225789624),(1531,186925366026308),(1532,210015311880254),(1533,77078356160953569900953752),(1534,186924762046532),(1535,9076653868811560468503),(1536,10403119255),(1537,1153061708111863998),(1538,77078245219249010892988589),(1539,30528181147628708391256082),(1540,68915708509054978382643348),(1541,1148547113099509926),(1542,8781708652005060698278),(1543,121508853932178),(1544,121506840690840),(1545,1130506872912519316),(1546,102266259726501),(1547,105565801291950),(1548,13826089157),(1549,1720445434923499630),(1550,130307430326466),(1551,9224367436838580076701),(1552,767592343199653063989620260905),(1553,954879131560116373),(1554,7785354762053322211474),(1555,1585337443283378205),(1556,93696104744503220824875046),(1557,122609707712663),(1558,959366237036699797),(1559,7859159753297432559769),(1560,1148552060901793961),(1561,1148557008704118959),(1562,9335124487216131555484),(1563,77380587633871627314749613),(1564,7859159754946901352601),(1565,15906611389),(1566,3137883),(1567,27716804678),(1568,1108012516423147689),(1569,619044377104023640624370065595),(1570,13020651699),(1571,73753219672018809186042020),(1572,1044961019980849315),(1573,112162871140533),(1574,959372835650158749),(1575,1062978718233223331),(1576,1139515171880214698),(1577,8117540287063797440665),(1578,75566866777478066511208626),(1579,9076843046387410583591),(1580,9224480056518695379091),(1581,619027450555939877247706792103),(1582,69827377668166),(1583,2023550),(1584,125359560949957),(1585,1724949032201625625),(1586,8560081976655388672039),(1587,1585337443752861721),(1588,604178819028922218022243074199),(1589,14130782489941484732501),(1590,188024407449625),(1591,9445840985403546181816),(1592,9445881521098123124919),(1593,8670825501939333505178),(1594,1544804499364257847),(1595,574473093789347045242760929416),(1596,4686036008453496381495),(1597,1026915284316119205),(1598,28253798470),(1599,4624948992938567546805386831249571),(1600,108203214782563847118823462),(1601,103065649051643738059186235),(1602,12655042965144433754204),(1603,5192928283520327812727933097984150),(1604,1711438235668815957),(1605,878300893853974677),(1606,8412706208291128705172),(1607,9408708772937214533798),(1608,1148520721598857277),(1609,93696104703966975753502742),(1610,604178819028922218022444490904),(1611,1148557007965921461),(1612,77380661420849021798850747),(1613,9076653869361651851427),(1614,619041052521121706996013637800),(1615,1139540462862295221),(1616,125355802558629),(1617,1153060609606910172),(1618,140202028310681),(1619,127008962707640),(1620,819753550150434983),(1621,93696437024588977114882086),(1622,631424986902334930163458261091),(1623,572025876112662581),(1624,73751153519580715926364308),(1625,7859128224800700661913),(1626,1711437685778710620),(1627,9445872513899808202972),(1628,40878710347845952028316089406792695960),(1629,810737553594581141),(1630,1148520721666203814),(1631,89464347867010257324900377),(1632,9335178530961617551553),(1633,75566940623002805772705955),(1634,4694641732715702399489938112606699546541760520),(1635,8449563650047194980504),(1636,77078097667812220531523750),(1637,7859114700806605160595),(1638,188025011429401),(1639,186923755470933),(1640,574474002033287802400930152614),(1641,1076488969238724799),(1642,77380661420849021597524143),(1643,1076482920313839767),(1644,619039539887923000384047759510),(1645,576507485910130713),(1646,8486533698288767803544),(1647,68915892976495715209724052),(1648,9039976580387847266495),(1649,314473646569938915446151954482),(1650,1103504516601798815),(1651,11437553315291882373142),(1652,2007092),(1653,107212988154007),(1654,1071983720075174054),(1655,13691871431),(1656,13208332681418425950249),(1657,1523835),(1658,860289794953273506),(1659,1076460377775333538),(1660,208915733127253),(1661,5071206586684930378109468854886556),(1662,1067481769380061356),(1663,76169411005193443834036280),(1664,1067454278904684692),(1665,9298154414233064259749),(1666,50779607362323175054991413),(1667,105561639608375),(1668,139650862145591),(1669,73753219640493611794448548),(1670,70126147164348934111248553),(1671,9003078578194030895252),(1672,1067477920552427668),(1673,1031427680909017257),(1674,75566276387068474184499348),(1675,5132068673496107790114757729951892),(1676,77380587633836988806045844),(1677,1026924630970245282),(1678,14295916706),(1679,75566018033574449270571154),(1680,125356406186101),(1681,14094366441079330300026),(1682,74356059191786443801772198),(1683,9408879925118163730598),(1684,1139532216055341243),(1685,77380587633871626845257915),(1686,626468994619286449688080244892),(1687,139101912670395),(1688,76473265985269513026232484),(1689,7859263338287885222045),(1690,63477655131479442465219492576416997494),(1691,619027752787394778705708679314),(1692,9445881521098727104687),(1693,631421359792798649856881483948),(1694,77380587633871624093409451),(1695,1711438235534573628),(1696,103366241099939),(1697,75566645443575728972800163),(1698,139103993241793),(1699,76473302896780855383597245),(1700,77380329289373803049451673),(1701,75566645434563579969224871),(1702,8781708641010212880551),(1703,1148548761762881719),(1704,69219341984065531151794349),(1705,140203773452446),(1706,1148544910854889647),(1707,1031425481885638804),(1708,9408884439713913954479),(1709,97318457376933),(1710,15504007314),(1711,70124781916130796891324552),(1712,1040432131384615062),(1713,1040435979809628329),(1714,131407411994782),(1715,9224241334949502181530),(1716,9408668240539762811033),(1717,77078245480485828773339326),(1718,73752592523266994365210775),(1719,140201558532279),(1720,186922681409561),(1721,13020618931),(1722,4949479929624385996708058232070297),(1723,860287595661549730),(1724,9076870067985375895718),(1725,1148547113099706558),(1726,61662338072320388378099860),(1727,8449491592453157134484),(1728,75566940623001156505321653),(1729,75566940564456010616946869),(1730,12655029451594557562933),(1731,8449527626197978390676),(1732,9224214307853038772375),(1733,15436529783),(1734,17047535735),(1735,17046708349),(1736,128658296529000),(1737,139653682085992),(1738,8523251547150365376687),(1740,7859159753297432559780),(1741,73751596286482178951757988),(1742,9002929948409399255204),(1743,108203214782565496453390374),(1744,139653413257335),(1745,140201558532283),(1746,17047715969),(1747,13826056389),(1748,604183655064251078714504528020),(1749,9002839870919159349396),(1750,115457101795695841317281854),(1752,14228742341),(1753,8781650092016168157382),(1754,9002929945110730014868),(1755,1139544860640420023),(1756,73751596286482178951757972),(1757,16912490623),(1758,73752002137368698985717908),(1759,9002835366218879410324),(1760,77380661420849020725092527),(1761,1031424932129874068),(1762,9003006503005659103389),(1763,12885958783),(1764,17047224449),(1765,113262516879511),(1766,8707921672961711890605),(1767,8707723493685574607012),(1768,9224471039422762508466),(1769,9224471039422762541239),(1770,9002880406064584867988),(1771,128658296529007),(1772,9297996782744386895935),(1773,13245334269154263154750),(1774,7822257256847622438975),(1775,8228198220861722239142),(1776,64382236699012567529791657),(1777,139654017630367),(1778,1720477324451774591),(1779,9224435015574619766959),(1780,73751596254954231975674004),(1781,7822284278442500808763),(1782,106663500767381),(1783,8539186628118862809286369499037730),(1784,105565330595899),(1785,188031925125204),(1786,42374213577185358508674587945493315734),(1787,188031924879414),(1788,188031924879512),(1789,1540357528612962406),(1790,636371306339701190894801985672),(1791,73752592536779443454320793),(1792,927842140230459543),(1793,619040748739955637618738479258),(1794,16913170525),(1795,16913006721),(1796,14094348370605660651582),(1797,12080619637),(1798,1135037413527888044),(1799,75566866592809039366037652),(1800,5152351081589192621469306923368650),(1801,1058450378587398298),(1802,8486367065098930667583),(1803,139650863120447),(1804,4746653338362874417809997765181532),(1805,9076838540038802890918),(1806,115461049885321873817813110),(1807,1135023666545197208),(1808,1153061709118423230),(1809,230906032521248),(1810,945862963887945508789442003062),(1811,196819964190821),(1812,115459500142646900101693558),(1813,954863186761711669),(1814,990909030104211609),(1815,77078245471472032650027189),(1816,8597052037542956105888),(1817,495454789863006230),(1818,623990695434549228134175080540),(1819,15301845109),(1820,16913301621),(1821,628944270603742656861618258024),(1822,75566571647587285131042989),(1823,1612349146718330918),(1824,1153056759906377881),(1825,1540370722752495742),(1826,15369789586),(1827,1544768760739962905),(1828,945862966101599863317743001718),(1829,9224290877294182326426),(1830,11585118262331840045098),(1831,2089281327771482136171672953364501),(1832,604186376697078898649082773700),(1833,6936804533563037032601),(1834,873798943896707223),(1835,74356538834153958014337174),(1836,107599010113662765448470569),(1837,9224218816400468500634),(1838,959369537115234473),(1839,71032730672951778725888163),(1840,126456052408487),(1841,1112492474403037332),(1842,9445881521099196784815),(1843,7121289988698977624212),(1844,7969853728537095381128),(1845,131407344877727),(1846,105565196361787),(1847,1035953270701187124),(1848,93700237387201062685180022),(1849,1139536612960870563),(1850,69290958643848675800669308999021953125),(1851,5071211538445124444651609642148008),(1852,4722938507100450250814),(1853,576530579479912510),(1855,6896623435598079235535445875523621),(1856,4949472502588613185226523767226519),(1857,302093037177397447083378114610),(1858,14130777953352280350745),(1859,77380587633871624093409445),(1860,9298226494917047722164),(1861,116558635663509),(1862,1153055660596461694),(1863,864774695164502069),(1864,1153056760107827252),(1865,140753059111093),(1866,105565935378584),(1867,67103537305263849730162838),(1868,9003074085041038983363),(1869,75566571647587285131018405),(1870,626473226745197914863787737274),(1871,604184865318429938478919098531),(1872,810731500172943415),(1873,1148552060968902840),(1874,11275149415),(1875,14966907074),(1876,3137639),(1877,104465887043623),(1878,36876591452319022087331865),(1879,35738087776281),(1880,15348154993968733937705),(1881,574473699912481836888856273032),(1882,945857221305749330170846593142),(1883,609136019573621941037566279830),(1884,842273746974982294),(1885,127243944051482240049668149),(1886,855786745887121574),(1887,619040748813742612264443461786),(1888,73752924524115279302008985),(1889,1031448571629945001),(1890,1031436477404717209),(1891,8671001141774642364579),(1892,138554371817629),(1893,77078097640791172657258659),(1894,77380329352426399272173761),(1896,633901772826585047062881468603),(1897,72241877939066984071413896),(1898,1026924630970269861),(1899,810740296265965623),(1900,15436415081),(1901,8486533698288767803528),(1902,7822284278447064383545),(1903,9076820505846399418518),(1904,1135037413930541228),(1905,619041052373430647621349114023),(1906,138554371768477),(1907,77380661420849020725108923),(1908,1108011416911421593),(1909,76170812957743045759959105),(1910,2596457951153752716572166927589396),(1911,9003056068993060733101),(1912,77380329352425300498776232),(1913,604184865318429929682893177000),(1914,864774695634264087),(1915,1067478468093321378),(1916,75564874330933331311657111),(1917,1540336637892034624),(1918,9076725928604957221022),(1919,549495786166476853),(1920,9076843046387410657446),(1921,9076843046387410657483),(1923,139102986444987),(1924,1139544861647052969),(1925,1139537712271311035),(1926,9224412492627606724789),(1927,1040445327000658083),(1928,70126147164355531113824418),(1929,9076843046387410395307),(1930,9076843046387410788559),(1931,9298023804342151118911),(1934,1153056758832636057),(1935,75566645443575728771211434),(1936,9224444022774008684714),(1938,73752444949314404420427934),(1939,1108011416710095001),(1940,6198790591647723200536),(1941,9408965506706229878959),(1942,74355948493304303359058072),(1943,574474000778877679640929181832),(1944,9224471042171541577891),(1945,9224471042171541610659),(1946,8781695141208124932262),(1947,5132068673496550624587259273904284),(1948,6789158511833712345236),(1949,138550948823101),(1950,631424986976121907558613246107),(1951,631420149132809441467375648930),(1952,9408897951063156179119),(1953,4501528025422673436727),(1954,1491063),(1955,14353107185294207541282),(1956,9076870067985376010409),(1957,571997215297214292179675316372),(1958,819750801170038951),(1959,126035017993147141193113626),(1960,604181540145065545913219711122),(1961,1153056760040693929),(1962,9445881521098123075767),(1963,8707903660214080413865),(1964,73753182904656193364861101),(1965,1071984270166769703),(1966,77682892826165798889537686),(1967,9261310487121687404713),(1968,107214598815895),(1969,130306960687260),(1970,909835989534924979),(1971,14966964375),(1972,186931540598885),(1975,22952468598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1835613 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c42c80731129 0x26f44304d978c6e 0x36be5118858937b 0x28b273ec01309ed) (w 0x117c25b4a2d8d56 0x3c1622f84f69d9f 0x3b9a423c8471365 0x20cc52f4ee78d5a)) (q (w 0x12ec61d855e9e33 0x3c6e24886530802 0x13e40f786a70b71 0x157c22f83dd0032) (w 0x13e661d80e70a5a 0x117c1ee8e3d0031 0x38f661d80e70a5a 0x2afa4b3c64512cd))) (q (q (w 0x2322791c66b058a 0x19ac4d44f6b893a 0x371425984f29353 0x27fa7b6c45f04ea) (w 0x1894311865500c6 0x18841648d0c93ff 0x169c0a34f718c4a 0x36d42c18307042a)) (q (w 0x18bc31386191896 0x33de67b8580828f 0x3dce334851f06ae 0x3d8a755c3531d55) (w 0x325c0258f75872e 0x8fc6864f778d4a 0xc1431582fe9a1b 0xc1647089bc85ff)))) (q (q (q (w 0x1f7c1d3856111ed 0x76461a47c38f86 0x8cc0bf49bd8026 0x324a0bfc63b053e) (w 0x28c44e94f799456 0x183c63a8bf09463 0xe04148460f80e6 0x197454e8bf098eb)) (q (w 0x198454a856c953b 0x25e611a8978952b 0xd640388f4f01ed 0x3de35180b50222) (w 0x2ccc088c7330a0d 0x2cce48086d886b3 0x16027a7c1f70459 0x2d922c9c5930a3e))) (q (q (w 0x2d9632685bd0a42 0x1bfa54bc69f152d 0x26ae5568b9b1356 0x30441e681f70455) (w 0x2c6a1c1c3850706 0xe0c1e38e2101c2 0x25d42a78e528707 0xb3438686671a92)) (q (w 0xe0c19e86a50096 0xb34025833d192e 0x16021c1c70d0d4a 0x380a6a4c74907ca) (w 0x172406d8dc502c6 0x2b8c36a85a112ea 0x371612083330d52 0x8408181e318a1))))) (q (q (q (q (w 0x18c2e18b890186 0x378413889d100b6 0x1aa432282d11a82 0x31426a0c2410666) (w 0x32840318d379a6e 0x1aa413782711032 0x233a40cc2410666 0x2d3424d4de180f2)) (q (w 0x155c2c888d51be6 0x327c29183ff09ae 0x3b040b189750012 0x1f4c3ef87f71bc2) (w 0x17402088451092 0x9bc13880530e06 0xccc61c86450482 0x2ef42d8449b85a6))) (q (q (w 0x30c5298bdd06a6 0x164446a820300fe 0x148c1ff84570aae 0x5ac4ba8009193e) (w 0x1aa47608d1302c6 0x9c4029805d04de 0x1914120833305a6 0xe2406143ff8cd6)) (q (w 0xccc3548c51060e 0xae40614bbd8482 0x182c37242b9981e 0x294c1a9860b8dce) (w 0x10fc2d885d70572 0x78c2968901059e 0x126c1ff8ca10322 0x4e400487030d52)))) (q (q (q (w 0x2ef40f680190cd6 0x9c402e826f00a6 0x1914120833305a6 0x239215cc70d11ca) (w 0x1aa469b42cf8e1a 0x294a1ffc2410666 0x9040618215073a 0x2f4c6538ca08937)) (q (w 0x155c7b488ce8dcb 0x16c430086e50cf6 0x327c22f8023087e 0x2404004852d0032) (w 0xae424d802103c6 0x7b435487130e1a 0x14c1ff826f0272 0xccc169827100ba))) (q (q (w 0x21143e986450482 0x14b42d885d71836 0x840f18901087e 0xae41678ab30936) (w 0x1aa438187130e1a 0x4e400481ed0032 0x14c137805d07fe 0x90419982d304e2)) (q (w 0x118c36a42b98c8a 0x7b400c82b915c6 0x9c402e805307fe 0x1aa432282d304de) (w 0x302202ec2410666 0x647a880e50272 0x90468f81f1154e 0x191436a84631b8a)))))) (q (q (q (q (q (w 0xae619986a915c6 0x126e00980e51811 0x645c480331a31 0x904001849b1296) (w 0x191436a84631b8a 0xae419986a915c6 0x117c33e8e988573 0x19c00c82711812)) (q (w 0x1b6c2ab46e58012 0x148c33e86750db7 0x1b94072849b04e2 0x3d4409c81ed0012) (w 0x276420a89ea8937 0x23ec29488d711ca 0x19f433a84a90ab6 0x9d47b680090576))) (q (q (w 0x7640f681d51b32 0x347c24d8aa71cba 0xccc35486450d92 0x1c34381805d0482) (w 0x7c41ff41d58572 0x7b60ea8c9f0026 0x12d425b84610b05 0x30b460e8b8a8937)) (q (w 0x40c33f849b0922 0x9c224dc241060e 0xc1c081849b185a 0xccc354864518a2) (w 0x7b40ea8c9f0482 0x84c0e1449b8572 0x4e465085c303c6 0x19ec13789d1001a)))) (q (q (q (w 0x90419986450cfe 0xae438981eb00ba 0x302403189008387 0xccc109813f15be) (w 0x18c64641eb8482 0x235a254c9010b86 0x19f44d487490742 0x18b431184911032)) (q (w 0x173c23084b51a82 0x327c02e86450952 0x70c0f582b916d2 0x7b40ea8c9f0936) (w 0x19fc2aa8b8a8387 0x171c03189d117da 0xccc32281c312ea 0x70e0ea8c9f0572))) (q (q (w 0x3dcc0f5ced91b25 0x1524004863307ca 0xaec33e867502c6 0x1aa4322827117da) (w 0x327c2de82b90e1a 0xccc1208d1303aa 0x58c33e893883db 0x380c0038525198e)) (q (w 0x17435486451d16 0x16f419981c30572 0x7b40ea8c9f0b92 0x16ec012844283db) (w 0x40c00a8397073a 0x2c241ff8007027a 0x32840b78c51060e 0x90419986a903f6))))) (q (q (q (q (w 0x21143ef846a827b 0xe8434d8e248743 0x183c44b43a19b42 0x15f41d0887887ff) (w 0x51c2d281df033e 0x4c1cb8307042a 0x9d45728e8b002a 0xaec33e8675027a)) (q (w 0xccc354864505a2 0x1c4c381805d0482 0x70c0ea8c9f0e1a 0x236a09ec2b903da) (w 0x217a0a3c85b07fe 0x18f448643a18c1e 0xe8444a84d917f2 0x336c43143ff918a))) (q (q (w 0xffe1ff889f1192 0x36ca24dc3530e06 0x3bf46e983e509f6 0x2424d866b0712) (w 0x16940ef85a91942 0xe5c1838a530b4e 0x1040338e8b002a 0x2da409e826f04e2)) (q (w 0x75464f81c303da 0x90419986a90c8a 0x19e15c870d00ba 0x4f6283811b10bd) (w 0x21243fb88c509b2 0x297444d41c397f2 0x12dc26b885f03ab 0x16c13882bb0cfe)))) (q (q (q (w 0x70c38182410926 0x383c60441ed8e06 0x1aa432287af0066 0x19c00182410666) (w 0x12dc26b8a5c8937 0x9c415d867f113e 0x12a6381849300b6 0x1fd415d87d3123d)) (q (w 0x18f452e8507113e 0x46c25488c909b2 0xd4c0f6886311a6 0xccc3228b690936) (w 0x19c381805d0482 0x227a0f6c2b90e1a 0x13641388a5d0576 0x12a42f788c9006a))) (q (q (w 0x22f443188db0a3e 0xf43d744a98e06 0x51c0e183531b06 0x1438182bb0cea) (w 0x1c3403381ed0952 0x90402e82b90e26 0x51e32286a90666 0x3a2c52983530385)) (q (w 0x12a4381814704e2 0x1c4c386806703da 0xccc120805d0572 0x12da0a3c6450d52) (w 0x9c40b5867f154e 0x1914249805b147e 0x19c15c82410666 0x2fe44a38efa8387))))))) (q (q (q (q (q (q (w 0x294c13883530576 0x147c2f7803d006a 0x12a40e18147116a 0xccc354864503da) (w 0x1c4c381805d0482 0x51e15c870d00ce 0x345a0f6c2bb04e1 0x302400b801309e6)) (q (w 0x90419986a90c8a 0x327a254c0670006 0x4c00b81f109e6 0xccc35483071c06) (w 0x29cc0f541f18482 0xcc01e82710cea 0x90468980670c8a 0x1c340a385630666))) (q (q (w 0x27842ab44f38572 0xd4138867d0a93 0x19cc2a445cf800a 0x113c2de85210b9e) (w 0x19140e184f303e2 0xae412083330d52 0x70e03380050006 0x256a279c66b07fd)) (q (w 0x327413781b5099a 0x13cc1ff82bb128a 0xc40f882410ac6 0x12a40208e8b006a) (w 0x17419986a90c8a 0x19c001870d0e06 0xd4c15c8b69028e 0xe720a3c1c30936)))) (q (q (q (w 0x101c25c41b5804a 0x9c4604867f002e 0x70c0a3849300b6 0xae40338003000a) (w 0x19e32283330482 0x1bea0a3c2cd12cd 0x70e1ca86f90906 0x2e3a0f8c6ab0df1)) (q (w 0x1a9c65b855708be 0xea215cc5210b7a 0x165c751433386f6 0x81c37143ff8c8e) (w 0x1894343449b8dbe 0x2d0c2dd44a98c3a 0x2fe44a38bf089e7 0x173e09b819e8a93))) (q (q (w 0x3422f7c00500c9 0x1302068caad0936 0x29b233ac8370fbe 0x46c26e869509ce) (w 0x1b96444885f11c6 0x12fa373c71104bd 0xd5442d47af8cba 0x206645388b5112e)) (q (w 0x12ea453c63d16ad 0x124400448d380c6 0x37a40ae800891b7 0x40c1e1490d8922) (w 0x6cc582811f01d2 0xf6c78f85810bda 0x9140048c150976 0x398c73389d10c62))))) (q (q (q (q (w 0x170c55389d504da 0x1a9c2de8901167e 0xb2468085270cae 0x361c2ea41b38b2a) (w 0x243248fc2c91a02 0x243632b86310926 0x36f461d84610975 0x24e632b82c904e2)) (q (w 0x64c0d98d0f123d 0x165448689390c4a 0x7020d9c5270cae 0x9dc1f68579001a) (w 0x64c318801708b2 0x273a0c9c6250a4e 0x11840e0c019001a 0x15e62d1857a84ef))) (q (q (w 0x2413b81930381 0x2404030805b0592 0x6cc132824300c6 0x18941648bf48327) (w 0x257c2e541b38b2a 0x7060d985950326 0x35f4030826504ed 0x70420084610ba6)) (q (w 0x165400481930366 0x64e1648243048a 0xb2458e81a91045 0x22542b288a48367) (w 0x32d20e0c6371b2e 0x1b8c6ec81c109ba 0x12fc3ef8837108a 0x1a3c3578ab311ca)))) (q (q (q (w 0x25b44978aa30e06 0x102c2e5890f0cd2 0x1164294849107da 0x30bc0d9846112be) (w 0x165416481930cae 0x366402d815d0012 0x64c32b82c904e2 0x16541df896c8383)) (q (w 0x9ac00682c90cd2 0x24248893900c2 0x12ea0e0c1c10326 0x9de32b805b0926) (w 0x5242e585a519d9 0x7040c7815d0a56 0x1184231827712be 0x25b20aec1930366))) (q (q (w 0x165433481938e26 0xde4013415d82ba 0x2fa427088008383 0x9de47188c519e6) (w 0x15e21bcc4cd0d11 0xefe293845919de 0x149c2f584f31815 0x9c0cf8e1a88c3)) (q (w 0x155c0b5897e89e7 0x222b2c6570ab2 0x15e632b840711da 0x3b4a2e9c0fb01d1) (w 0x1092400cd5f0042 0x77c72d48238a2e 0x37c09148a58d5e 0x277c685855891db)))))) (q (q (q (q (q (w 0x10042ae490d8a3e 0xc46f68c691c8a 0x36ac4868203013e 0x2dd204fcc49047e) (w 0x80c01081070342 0x2436335823f0576 0x19ac11f80830405 0xaec6248169121a)) (q (w 0x1f4c4788df2923f 0x1a4c70e49398fbe 0x25fe18f88b88d27 0x1924e7cab10a7d) (w 0x3c1c2db40318062 0x196460891309ae 0x6202cc0590011 0xca6181832901b6))) (q (q (w 0x16de19587131da1 0x1ba446785a11bad 0x211451388e50d36 0xdd46d088d71042) (w 0xcb4114835306f6 0x19144b98acf08c6 0x231426b84f10e26 0x8cc33187d68453)) (q (w 0x1f5e44d88d711ba 0x27462418e6b09f9 0x125434182d90999 0x1b4a4eac6690b2a) (w 0x19144ea49eb872e 0x28644444a3f89e2 0x191403386a910be 0x237250cc8c509e2)))) (q (q (q (w 0x8cc32088e50b16 0x199c15c8dc911ae 0xae63228abd0b2e 0x1f6c2c5c81f11ad) (w 0x233c1fc84990f9e 0x222416c86410572 0x19c26b8a3f1432 0xae6462822909e2)) (q (w 0x226c50cc66b1505 0x231426b8a27119e 0x19144ea88d70572 0x2d444e942b989e2) (w 0x1f324eac6650e12 0x45428180b908d2 0x2e420887cc88d3 0x1e5c3ef8bdb097e))) (q (q (w 0xf4c22584690fea 0x8cc21284d1099e 0x2d6c32084990f7a 0x2392225c95d09ca) (w 0x1c34559844b0d36 0x135c15c870309e2 0xfe4459444b85ba 0x10c46e688a51216)) (q (w 0x1344267850b0162 0x22f445b869b084a 0x19c24c83ef0896 0x190455986cd0d92) (w 0x8a415c84f10e1a 0x1ef44ae823309ae 0x22e44e988e48897 0x13c4386844b1086))))) (q (q (q (q (w 0x231444d82290572 0x1f3616c8d748897 0x155c53983df13c1 0x11bc46785970a42) (w 0x191415c86c911ba 0x64446287cd09e2 0x1914225866b048e 0x1a62225c4f10452)) (q (w 0x1f3447288d71d52 0x191433582470322 0xae438687030452 0xe72225c44b09e2) (w 0x11be18383010206 0x226c45c89d511c9 0xae4386822909ae 0x222422588c509e2))) (q (q (w 0x2f22225c4f100ce 0x1fcc3f887bd12ae 0x21ec3e6c507048e 0x21fc307811b0cba) (w 0x1f4442f48b7909e 0x1f3444949e19172 0x2d1442b8a5d0236 0x223445b89e11162)) (q (w 0x19c35484d70896 0x1b3438687030452 0x233a114c4f10572 0x375c4a442b9922e) (w 0x112e6c688e50986 0xe6a3e6c2331111 0x1c52446c023004a 0x18405548938d66)))) (q (q (q (w 0x12da45bc4cb05a6 0x2f924a4c05f01ce 0x12e24f0c6af070e 0x191c5394a3f88be) (w 0x11e623c85ba9507 0x16cc2dd84590885 0x16cc23e85b89547 0xc1a56fc6290c5a)) (q (w 0x8c0da4ae58482 0x226c0398548836b 0x3b344a64b3f90be 0x369c7794b458b22) (w 0x2d5e78085810e92 0x26c04e802b00a1 0x1463858bde8057 0x16ca5b4cc430315))) (q (q (w 0x1d225c4cc1908fa 0x1a125c7c0070a56 0x28cc60d4bbd8e2a 0x28ce30386031366) (w 0x328c493845f16c9 0x221a5edc6a70b86 0x39c00c81f909f2 0x14842de85a11946)) (q (w 0x83c11544f98d4e 0x3aca443c3c7079a 0xce25eec597001a 0xb3474a433985a6) (w 0x2fc1388a5301d2 0x3b0a5f2c33900ae 0x9b25f6c6210c4a 0x1c4c55b4c0f8146)))))))) (q (q (q (q (q (q (q (w 0x38844e886f8985b 0x3146352870d13a3 0x26c04c81131c9d 0x1b454e4099855e) (w 0x23be20588ee8227 0x369a634ca651985 0x3c447b9816d0836 0x17247ac416d8a3e)) (q (w 0x327e02b8008993b 0x16844a080e719f5 0x371435385bd12e2 0x25060e78b928b43) (w 0x2c1e6518b070da5 0x288a661ccc51c45 0x7aa57cc07315f2 0x3316333866917da))) (q (q (w 0x2d405b843702f5 0x202426884cf0ad6 0x1f743f085db0f7a 0x235c558881f0e9e) (w 0x271c43a85870b22 0x237426c8cc5157a 0x181c30186050b42 0x22ac31e88cf0c6a)) (q (w 0xb4c31c88e300ce 0x10de46286411112 0x3a722edc5910b15 0x1b2c6074cdb8d4e) (w 0x3dcc7ab8169038a 0x17fc011839b12fa 0x327410d822d19b6 0x147c65383570b02)))) (q (q (q (w 0x1c4c0338ab10cd2 0x102c1698c490e1a 0x130c25f806d181f 0x1eec42287df0bb6) (w 0x1c4c38688b911ca 0x18d430184370e06 0x19c455863d119e 0x18e447186411112)) (q (w 0x318c3dd4437918a 0x226a2edcdc71172 0xb3415d88b91d5e 0x190444480671156) (w 0x10dc42f863911c6 0x10dc3348379118a 0x176c16743798c6a 0x18d43018bf50d0a))) (q (q (w 0x6bc1d28506859f 0x1e5c3bc87f70f4a 0x2c1d2c7990f36 0x3b6440e811b0302) (w 0x22e444d8df110ea 0xa7416682bb05a2 0x235c26c8cc5059e 0x180c66d88dd06f2)) (q (w 0x18f446786350c12 0x190444480671156 0x10dc42f863911c6 0x6041d242cf918a) (w 0x37c440e88dd0236 0xaec2d088b91136 0x180c14e867d059a 0x19c45586350c12))))) (q (q (q (q (w 0x2c2c888d70b0e 0x2fea1bcc59710ea 0x180c2ed88e50cce 0x13641bc80671156) (w 0x238c42f82cf0c6a 0x233c32088890c72 0xde621b88c50c7a 0x1c4c1c185a11b25)) (q (w 0x161c2c8859706f2 0x18f44678635059e 0x18e447186411112 0x165c20242cf918a) (w 0x3a6c7818c1886f3 0x391436d8008874b 0x149474f443780fa 0x1a9c4c846db800e))) (q (q (w 0x13e65ed84f8903b 0xaa45118a2b0565 0xd144f5499180e6 0x1b547b186d293d7) (w 0x38bc6ef8f2a9457 0x14e0298cb097b7 0xd6c3dd877f1491 0x2fee67b857a9493)) (q (w 0x3152599c6a71665 0x1eec4554c558a4e 0x15aa658c8e518c7 0x4be28c8425025e) (w 0x82c149861f0601 0x82e123822b0d8e 0x8ae2318c3b0651 0x1e9c261874b09a1)))) (q (q (q (w 0x296441b88310fbe 0xca635184dd133e 0xa544c280fb11d9 0x9a3a5c651047e) (w 0x267e37d8985870a 0x3262501cce91405 0x296635686670e22 0x216a64ccf390999)) (q (w 0x204004406580ca 0x1be40858a6a8103 0x33162058f5a94d7 0x28c266dc4d91d05) (w 0x5641134a3189b2 0x5f64f1817c82b3 0x2322113c81f10e1 0x2a9458348719bba))) (q (q (w 0xc0d048c98da6 0x2a9614a829315f6 0x2bee20a8b95103d 0x283a44cc8991b91) (w 0x13f40e18b1708fe 0x300c2f58a8b0216 0x35c44424b178a4e 0x1aa46954b9590b6)) (q (w 0x3a84747887e99db 0x2c947ba88c899ef 0x17c42f980269193 0x340634f88dc99f7) (w 0x342e43f82b110c9 0x342c15782ad10d5 0x2154794884e9a17 0x18b429b4d0b9a16)))))) (q (q (q (q (q (w 0x3b5474345378c62 0x186e314861b02ea 0x24a611982ab1251 0x29020d1c2190345) (w 0x24542b486a50e1a 0x14543ca880511ca 0x8cc54b81810442 0x222443a88dd1dae)) (q (w 0x30a110c6631172 0x1cdc1848337006e 0x39ac2fe8c87042e 0xe2c7aa86f90906) (w 0x172461b4037848e 0x16da2fecced154e 0x2f44567837b08c6 0x17dc46f45b78e1a))) (q (q (w 0x12522fbce21132e 0x197c54048df85b2 0x7e413583469483 0xb44474434781c6) (w 0x2a063348c4091d3 0x239444d8a411111 0xf1407e8c10986f 0x111c5e94c11879a)) (q (w 0x3fc1e34447858a 0x279c0f9817281ff 0xb645e9417396e2 0x2242620c6490996) (w 0x33dc428887b055a 0x1654162817290a3 0x84479a820c82e7 0x358a643c22d004a)))) (q (q (q (w 0x357267bc9e7076e 0x232543c62f150e 0x235a4bfce1712fe 0x23344728dd7108e) (w 0x344e0308bac9a1f 0x13641fc858f13dd 0x42e085892a8b1f 0x29b24f7c65d11c9)) (q (w 0x143c46e4d17906e 0x26964d282569a33 0x1fdc5a684991189 0x3d145ea87d30fbe) (w 0x1afc03c88371076 0x3c65388cf1c72 0x13744448a8105a6 0x245c46246bf91c6))) (q (q (w 0x18ec3fc88751882 0x29b441b878b0fa6 0x1c0c45583110d7e 0x1a5438888b909ba) (w 0x56a48bc70d11c6 0x3d1444d8df1029e 0xa7416388750efa 0x245c4678ca71dd2)) (q (w 0x20f43c587970e52 0x1afc11a8a6d106e 0x1a5438186690ac6 0x22e4455831109ba) (w 0x53e38688e30e22 0x1304161806d1931 0x2d2c020810f1e8a 0x23c415c8507169a))))) (q (q (q (q (w 0x1f4c3ef87f70932 0x23144bd88371076 0x53c33f84cb059e 0x1c4445c87031156) (w 0x53e38688e309ba 0x9c6ae8d6b0af5 0xa5403e807f1aa6 0x32f4123838b033a)) (q (w 0x33c471415b8d5a 0xc843ad40cf859e 0x13445f582c38172 0x1f3c3e987a7106e) (w 0x309c4f180750932 0x1fcc2618b4d1782 0x3d1444d80cf0fba 0x132c16788c502b6))) (q (q (w 0x1c0c334867f0cf6 0x137434a87111172 0x53c16e870d11c6 0x2fac22482c28643) (w 0x1e9c41b84cf09a2 0x2d3c34a87cf0fa6 0x2f04613850300ea 0x33c3ee87f30986)) (q (w 0x3d1447184dd118a 0x3bb444442c39136 0x130605488b70082 0x1afe18f823314a9) (w 0x141c087800f0981 0xb4c61c44c19882 0x29b435c88890616 0x130c03684c0907b)))) (q (q (q (w 0x226c7a284dd0d2a 0x20dc41d87df0fee 0x137434a82c3107a 0x329a260c2dd11c6) (w 0x18ec71c888905a6 0x2e14536483d91c6 0x233c43a80791112 0x56c65381950b0e)) (q (w 0x20f426082c7197a 0x1a5426e814f0642 0x1c4438688b911c6 0xae20a7c6690e06) (w 0x191c637415b933a 0x345c44443218cd2 0x233c15c80790fa6 0xd2c16788c50642))) (q (q (w 0x137434a814f058e 0xae464182c28983 0xb0e26e86b3092e 0x20f632484cb0d0d) (w 0x19a441e82c31189 0x2222161c4c1029e 0xb6416988750d7e 0x1a5446782c3053a)) (q (w 0xb0e260889b09ba 0x5b60b68b0d16ad 0x164428f84cb138e 0x19a44a68e410c8e) (w 0x23c471c82c291e3 0xb0e359814f0982 0x22ac185837b078d 0xa840ab877d134a))))))) (q (q (q (q (q (q (w 0x2372260c2330d2a 0x3a0c2bd850f0bd6 0x165461883f90c32 0x19a411984c110ea) (w 0x130619088cf0d2a 0x47429d8bb30ec1 0x278c48d8aaf180e 0x161c3ea87d30ac2)) (q (w 0x1a1443a8b4b1ed2 0x130467488df0d0e 0x141c03a840b021e 0x1fcc26184bf1782) (w 0x3d1444d80cf0fba 0x1a5435986690116 0xc8446782cf09ba 0x3294462814f05ae))) (q (q (w 0x2982260c2c31172 0xe0460188dd02b6 0xb3c46288cf0982 0x22e416b8ca50642) (w 0x56e0a784dd0586 0xb0e7a28ebb1135 0x130660183811c0d 0x163c43a85950579)) (q (w 0x130446e850f1796 0xc8416788c5119e 0x1acc0a782c70696 0x94c74842bd82b6) (w 0x27e439f853d0b0e 0x4fc33b42538a1e 0x335460585bb0af6 0x19a429386ab0bd6)))) (q (q (q (w 0x237412986bc8983 0x133c20584310982 0x1e9c48d8837097e 0x1f543e983f90fb6) (w 0x1a543348f690f9e 0x233c16782bd1e8a 0x1acc70282d70642 0x94e65288c5029e)) (q (w 0xae443a83f91749 0x1a2c44485870b2a 0x233c70282531392 0x329419082cf118a) (w 0x1acc0a7866905ae 0x23c20adc15b1796 0x2222129c59115da 0xb3c31f834b17aa))) (q (q (w 0x11ec49942bd919e 0x29ac1c684f309fa 0x17ac6018a8b162e 0x13ce35286690a4e) (w 0x14f611981571669 0x22245ea858f1189 0x13cc46e850f0a7a 0x233c43a8f451136)) (q (w 0x3c12982bd13b6 0x56c471864511be 0x2e8c44442bd829e 0x3da403c83f90faa) (w 0xaf41a5821f118a 0x94c4ed88cf10ea 0x56c471864511be 0xe2c27942bd829e))))) (q (q (q (q (w 0xaf46798d011806 0x56c471864511be 0x35a401342bd829e 0xe0437c85750bea) (w 0x3a0c2608d1889e7 0x226c25f82390816 0x133c21884f31e8a 0x3da43e787db0f4e)) (q (w 0x33cc46783f909b2 0x259c16788c51156 0x32941998b4517ea 0x237c15e82d71866) (w 0x56c47186a50c8a 0x336a0a7c669029e 0x16120adc8dd0a1e 0x175c20584311a96))) (q (q (w 0x1e9c37484bf099e 0xae43e789570fb6 0x56c2938b4109ae 0x19a4455823906ce) (w 0xaf646783f90c8a 0x135c4448ba50571 0xfe43228bd100ba 0x1a7415e4333919e)) (q (w 0x23944f783331156 0x275c46282cf0642 0x237c43a8bf50b0e 0x53c16b86690c8a) (w 0x22ac11c815a857b 0xaf434786a90d4e 0xb3c0a789ef07f2 0x233c33489d7118a)))) (q (q (q (w 0x44215ec2d70642 0x1fcc5578aad0936 0x25743e989571312 0x2fdc088c7050f9e) (w 0x238c46282cf1c0a 0x233c15e89f507f2 0xb5c4eb8321118a 0x27bc334808b073e)) (q (w 0x28c215ec14f11ca 0x20f416788c507f2 0x22e40a788e50cd2 0x226c15e88f1119e) (w 0x1ca45ec817c8983 0x212c3bb87df0fee 0x144428988451092 0x1a6c20c8bf9186e))) (q (q (w 0x8cc31f88751b92 0x226c68488b91112 0xb4c4ed89ef11ca 0x233c260829d05b2) (w 0x53c44d82bd11e2 0x1143c88be682fb 0x258c24587d90c22 0xaac26c88bf1ed2)) (q (w 0xb3c0a788b91b92 0x1a1c1a588c507f2 0x22240ab89db0cd2 0x233c32288df10ea) (w 0x1160be82c70642 0x133c268802f13d9 0x1e9c48d84c3097e 0x1f5428885130fb6)))))) (q (q (q (q (q (w 0x135c24c89630f9e 0x8d40ad859b1682 0x11419988ab0d3a 0x23944f7888902ae) (w 0xd2c46283f9059e 0x276c43a814f119e 0xb1c190864511be 0xc84467807902fa)) (q (w 0x3782017c17d058e 0x1160be82c70642 0x97435c8b5d06e1 0x1fcc41b86e30936) (w 0x1f3c4ae87d312ae 0x222438284e317ee 0xbc47189f5008a 0xb3c46288cf07f2))) (q (q (w 0x9e4163834b0642 0x53c47289ef02fa 0xfe431f8bfc805f 0xbc0a78892808b) (w 0x1e1c4ab89d282b7 0x5f60ab863f148a 0x1e2c38b83d504b5 0x2114288851300ea)) (q (w 0x1a6c4e984191482 0x8cc684817d063a 0x18fc38188e50116 0x310443a82ab02ae) (w 0x53c01788c51172 0x39a402f812482fb 0xaf614a80ad0156 0x244cc819b14e9)))) (q (q (q (w 0x1a6c26187df108a 0x1f46ae8dd30922 0x91c00782bd00da 0x1aa40be889b058e) (w 0x3104023815b11c6 0x11446286490996 0x23944f786690c7e 0x9440178703029e)) (q (w 0x191c3348b56808b 0x274a0adc51f0b22 0x5dc5db8797108a 0x8cc653829d02b6) (w 0x310465382c71136 0x9440a788e50996 0x2d44658415b9172 0x62a199c4d913de))) (q (q (w 0x226c6e9853718d2 0x155c360833313aa 0x1c5426c849907de 0x22e412887030cd2) (w 0x233c28f85910c8e 0x56c47288c5059e 0xbc0a78045119e 0x1f743f98b4c808b)) (q (w 0x238c38189ef05ca 0x3814462814f13ea 0xb965fb802f0e26 0x1c4c471863b118a) (w 0x179a199c02f008a 0x23d43908813003a 0x39645bd87e70936 0x20cc3fa8845155e))))) (q (q (q (q (w 0x18ec3ee87df0f62 0x142421184be87ab 0x47407684c28917 0x2f642f340ed8116) (w 0x1fc44ab87e70936 0x204c3b180ed0916 0x2dec56e88f50e3a 0xf543d888331cb2)) (q (w 0x329c4ed88cf07ee 0x1c0c62088750996 0x53c4f788e5005e 0x2b2076c08b0ac6) (w 0x122c08780ad9ede 0xfdc1ea80ed0fe6 0x1c0c4fa85630116 0x53c4f788e5005e))) (q (q (w 0x21d44ed800f11c6 0x132c65388cf1882 0x53c4f780ac81db 0xfde26e88e2815b) (w 0x144c47a8f4706e1 0x2b7435c89990936 0xfcc29d845316f6 0x1ffc3ef883312ae)) (q (w 0x18ec3fa87f30fe2 0x43c056437182ae 0x22c12e850707aa 0x1c0c47289ef0ac6) (w 0x329c467814f005e 0x2b7439687e6815b 0x7472c845316f6 0x1ffc41989570036)))) (q (q (q (w 0x1fd43f987f106e2 0x158c07683f7015a 0x2394471887513ea 0xbc381814f13de) (w 0x233c62089db001e 0xccc00dc4cb194e 0x1141cf82d70e26 0x1e45ea4045805e)) (q (w 0x3104653800f119e 0x222403cc2d30996 0x4c1a28a8e815b 0x38140208713175a) (w 0x3c1fc8499093e 0xbc6538bd3119e 0xb3c674888905a6 0x3b602280ad118a))) (q (q (w 0x1f7c57a43339ed2 0x1eec4dd8845181e 0x22e4455869d06b6 0x23944f7871300ba) (w 0x22240178703029e 0x1c521b8c0ad19d2 0x233c1b888e305ca 0x2314076867b0666)) (q (w 0xbc0a780ad059e 0x318c45c4045808a 0x27bc389805d01db 0x255c017870311ca) (w 0x1760a780450f9e 0x3d628380f50e65 0x2abc4cc849b073e 0x238c4fa87151c0a))))))))) (q (q (q (q (q (q (q (q (w 0x27bc0458bd900ba 0x255c3e9802f0e06 0x2fc4167895d0fe6 0x239402287cf0fb6) (w 0x2ed407a405d829e 0x138c4cc849b1312 0x20dc4ab8691155e 0x2a6207ac7db17e2)) (q (w 0x134424d811516be 0x2f6434d84d913a6 0x3d447187131172 0x23145f8805d1112) (w 0x23944f7808b059e 0x255c3e9802f0e06 0x1fcc3e787a70fb6 0x1760a7804512ba))) (q (q (w 0x91c0078f6f0579 0x22ac0be889b058e 0x22e40ad87bb119e 0x23944f786690e26) (w 0x1f6c4ab802f0e06 0x125c0a780450f9e 0x1740568c410996 0xe7c16b801a808b)) (q (w 0x17405680450e2a 0x2e2a00dc02f029e 0x13bc4a5402f80be 0x1e1443340458daa) (w 0x77c56f85b30c02 0x19ac41a80090ce6 0x1f4101405d848e 0x28d448a40ad8006)))) (q (q (q (w 0x235c44d8e171c4a 0xf4448240f591ca 0x53e26884cf019a 0x19241a58afd00b9) (w 0x91c163866b0036 0xa9435f405d8d5e 0x332c4c080c482b7 0x19ac15f82d700fa)) (q (w 0x1f441a8d0e80fb 0x6c46b88cf0b12 0x326a03ec8e3194a 0x12440048e7b06a6) (w 0xca445540c58926 0x162468786af02fb 0x238c4f788d7119e 0x1924045807d0c66))) (q (q (w 0x19ac00d8ca5073e 0x91c0be407d9136 0x226c33580c500fa 0xb5c1cf88d70116) (w 0x166465288e513de 0x233a03ec8e30036 0x16c2062c8d71dfe 0x1f20bec829183a)) (q (w 0x1f600d8889018a 0x22ac1fd8b391135 0x143471c807d141a 0x23944f788d7119e) (w 0x1f600d8599194a 0x226c51987cd08d9 0x7a410f8dd714ee 0x132c324871312ce))))) (q (q (q (q (w 0x235c467850d0b12 0x329447282d70036 0x5f64e6817c818b 0x12e40308bc71111) (w 0x105468785d702fa 0x187c33588471136 0x192434486210c46 0x233c28685890996)) (q (w 0x239416b801b11ae 0x87e06288e3194a 0x6ec71883531cf1 0x48464680af01ce) (w 0x166403e801500be 0x27bc47280c5043e 0x6c46b82d7194a 0x1abc6e9407d8996))) (q (q (w 0x237406188a4818b 0x2d542fc807f1156 0x6344448353142a 0x105400a8aef1936) (w 0x12ac203800911d2 0x192431884930922 0x235c467850d0b12 0x38e4163866b0036)) (q (w 0x23944f7834b0e06 0x13244e289ce8243 0x211411887df100e 0xd6c2868bf90832) (w 0x235c20a85891156 0x318402a8ece8377 0x3140dd421f906a 0x233c46b8661043e)))) (q (q (q (w 0x48445c88e51c72 0xd2c38189f500fa 0x19ac16386890b32 0x48600d84cb0c92) (w 0x23940908dd71369 0x233c00d83ef11ae 0x361444441219c72 0x22e41fd8695103e)) (q (w 0x238c0908a8909ba 0xb1c344859911ae 0x6c26586490cd6 0x5dc75e88aa8243) (w 0x39ec57d8b5506a6 0x18fc46b86610d36 0x1c341fd88e51112 0x1664090850d0e26))) (q (q (w 0xd2c38188d7119e 0x19ac16386890b0e 0x48600d84cb0c92 0x32c41238d3111f5) (w 0x22e440f87df108a 0xd2c38187130e1a 0x154c2a688d70cc2 0xb1c34481210a86)) (q (w 0x6c26586490cd6 0x87e0308dbe8377 0x91c056805d1b25 0x1c0c4728d051156) (w 0x235c33085870696 0x238c00d854d0b2e 0x154c10f88890376 0x19ac16386890242)))))) (q (q (q (q (q (w 0x207a056c6490996 0xaf654f82a595aa 0x2b454484dd1172 0x238c34a821f1112) (w 0x235c09085530376 0x19ac16386890036 0xaf2056c4cb0c92 0x238c45c869509ba)) (q (w 0x6c46b870d1512 0xd2c16384cb0c92 0x374c75a88da8243 0x1a9c41a88451156) (w 0x39ec6c987df06b6 0x192438a869b103e 0x239446b86610e06 0x1a242c3834b1172))) (q (q (w 0x132c324866b058e 0x48400d80ad0f92 0x2e74115802e8377 0x5dc500805d0d5e) (w 0x11c12383750526 0x27d431d807d0b2e 0x23940dd896711c6 0x6c46b86610242)) (q (w 0x1a242c3834b0e06 0x132c324866b058e 0xbe12880ad0f92 0x240b188e90b31) (w 0x8fc10f84b90922 0x1f24017888900c2 0x19ac1638689015a 0xbe26586490036)))) (q (q (q (w 0x294407d87c90111 0x17645b82d30996 0x100c61789cb04e5 0x1740448bd5048a) (w 0x258452888b701f6 0xb4c2658649001e 0x117c2bc405d80c2 0x1f240298c5302d2)) (q (w 0xc00282450926 0x62029c4cb0c92 0x241ef83fd1292 0x32cc61788e902ca) (w 0x18416984cb0c92 0x6e44b080188113 0x2afc46740ad82ca 0x38f447188dd0fc6))) (q (q (w 0x2b4136830b0d9a 0x256c004870308be 0x18ac12184a918a6 0xfbc04486310c4a) (w 0xb4c265801b11ae 0xbc02e805300c2 0x124447480088113 0x14c04484b90c62)) (q (w 0x132c324806100ba 0x345c45c4053805e 0xbc34a807d0586 0x18fc00d88d70a1a) (w 0x2260298889119e 0x1c344728e170831 0x222056c7030e26 0x18fc05688e309ba))))) (q (q (q (q (w 0x2afc38188cf0a1a 0x132c32486230d0e 0x2224119801b11ae 0xb64017889b00a6) (w 0x1f477688b88113 0x222431d802f1136 0x1a54471412180a6 0x3bbc57b855682cb)) (q (w 0x19242cb8ee90c42 0x59409041b98996 0x2b447141218d66 0x226c11987030242) (w 0x12e402084d7005e 0x18fc00d88d70a1a 0x12d441681b9119e 0x222432484cb0112))) (q (q (w 0x1a6c5e340ad80a6 0x2ec4333841511ca 0x20b40dc88cf015a 0x6c46b8089096a) (w 0x14c44484cb0c92 0x146a044c02f1136 0x19243418623082a 0x13740ad40ad8542)) (q (w 0x2b4381807d1172 0x3a9426588cf0b32 0x226c00d88d710ea 0x14c444863b005e) (w 0x22e2056c6b302ca 0x104344817f05ae 0x192425a8b8b0c46 0x2224017889b0996)))) (q (q (q (w 0x39442ab412180a6 0x1a2431086231c76 0x135c49488b905ae 0x132c32488e50242) (w 0x14c444802f1136 0x21d400d88d71d4a 0x22405686b302ca 0xa9453641218e06)) (q (w 0x48465284dd1172 0x14c444801b11ae 0x48638186b302ca 0x1d3445c80411dd9) (w 0xbc44d8ca509ba 0x222431d8089001e 0x1c0c359816500a6 0x2a520adc1210cfa))) (q (q (w 0x157c3f685b30bae 0x38ec41a86af173a 0x11c43a8181082a 0x235c44d866311ca) (w 0x17c0b2864902ff 0x48433e815b17ae 0x1f2401784cb0e06 0x3c00d88d71d4a)) (q (w 0x14c444863b0d66 0x5fa090c089015a 0x59431d8ea50f92 0x222404480ad0d66) (w 0xbc00d88d700a6 0x2b63598da50c92 0x1be42eb8ab10ad9 0x39c461486ad06a6))))))) (q (q (q (q (q (q (w 0x1e343c388091206 0x329445c831f04b2 0x198c02f80ad0cce 0x235c0c08ea50466) (w 0x22443a82a10036 0x222431d802f1136 0x3bb2056c12100a6 0x135c16b88b91796)) (q (w 0x132c0568b8b17ae 0xbc44d800f0f92 0x59402988890c76 0x2372056c0890d66) (w 0x14542eb8353163e 0x1cfc2b68e711852 0x8cc33188031206 0x226c46b88750302))) (q (q (w 0x20c435e41219172 0x2445c831f0242 0x124426b82d7082a 0x10425c8b8b17ae) (w 0x1acc31d8165015a 0x222401784cb0c92 0x235c75287c900a6 0x2b6044800f0036)) (q (w 0x28a40eb8adf0885 0x18a42768aa70b8a 0xc2c59941218922 0x2e2c020805f04b2) (w 0x124411080090242 0x1f2411986490c46 0xa8400d88d71d4a 0xbc44d808910ea)))) (q (q (q (w 0x2b447180531112 0x19f42ad41218996 0x233c35485fd12ea 0x39b40a581571156) (w 0x12e4020825904b6 0x132c3248121105a 0x22443a82a10466 0x14c444802f1136)) (q (w 0x3bc2090c0ad11c6 0x342462f870d0bfa 0x39c46148bb70d52 0x60411986630c92) (w 0x226c43a82a111ae 0x2ac4678415b9172 0x1e2440481210c0e 0x235c0ad87950f32))) (q (q (w 0xbc44d84cb0036 0x22443a80531112 0x3d2090c0ad11c6 0x1c0c38688e50d36) (w 0x5fe46b889b0cc6 0x17f42af83470da5 0x1664310861f12ea 0x17c0bf868b0d0e)) (q (w 0x192400d812117ae 0xa8400787c90466 0xbc44d808910ea 0x2b447180531112) (w 0x10545d041218996 0x7a447288dd02ff 0x238c0908ca50e26 0x235c0448ea5015a))))) (q (q (q (q (w 0x161c0bf40898036 0x1c4c0f4868b11ba 0xb5c265801b11ae 0x21d2056cca511ca) (w 0x20140be8cf10b2e 0x11b421285d71bae 0x187c31081650cc6 0x4862c388d7082a)) (q (w 0xcac3de88451791 0x11c3ee87df02ff 0x100c6d284dd103e 0x48428688cf0b2e) (w 0x8cc00d88d70cc6 0x2394044802f1136 0x2b4471863b194a 0x187c31280531112))) (q (q (w 0x1f7c0bf88aa8243 0x137440f80c90fba 0x1a2c381807d0806 0x132c312861f0242) (w 0x235c017889b0cc6 0x22402988890036 0x238c65288e505ae 0x26aa064c0ad02ca)) (q (w 0x1f7c2f2879d108a 0x207c54a8afb0fca 0xa840c08663082a 0x161c03e859710ea) (w 0x32434386890e06 0x329447280ad02ca 0x235c265864905ae 0x14c44482330036)))) (q (q (q (w 0x109203ec02f1136 0x165c467850d0c7e 0x2fe407a884310ea 0xa7c11988d70cc6) (w 0x226c1b086dd1112 0x1b746e4869b1172 0x1f4029802f0036 0x145454b8eb0815b)) (q (w 0x2502064c4150cc6 0x33c40c280b5016e 0x37c428a82eb05d2 0x237418587a31012) (w 0x1e543cc88ab19e6 0x56c2fe81330da6 0x16642a68e070d4a 0x19243818f1d10ea))) (q (q (w 0x6c46b86630996 0x226c02988890466 0x1f445c8089005e 0x2b447286670b0e) (w 0x2dc0e788f681eb 0x367c0c2840f08e6 0x2cb449082eb05d2 0x1e8c40487b51be2)) (q (w 0x1e643cb88ab0616 0x56c2fe86d30f2a 0xa7c11986630d4a 0x226c43a81811172) (w 0x192446b85150d3e 0x8cc31d80c8816f 0x1c3405b40c991ae 0x21d444d80c911c6)))))) (q (q (q (q (q (w 0x1bfc23387e8816f 0x2bec54a8b9b0bae 0x30a41af835d082a 0x60414f82330cc6) (w 0x1d9c40f40c991ae 0x237435580c90f36 0x21d42cc854d016e 0x226c265801b11ae)) (q (w 0x2240298889005e 0x23942c3807d1172 0x1ae2044c0f5015a 0x59418f84dd054a) (w 0x233c386863f11c6 0x3d404485971762 0x235c05688e50cce 0x222426586490036))) (q (q (w 0x22603e88b900a6 0x1c34471816511f1 0x274c4728e8d0e06 0x1f743ef8833108a) (w 0x192400d88d7103e 0x226c03e88b90996 0x2240298889005e 0x14e1208a70805f)) (q (w 0x15b41a985d7140d 0x9e40c08e711852 0x1f645c887511ae 0x1a645b6802d08d1) (w 0x371c26884cf184e 0x22626c86610d36 0x2b6381870d019d 0x1bfc2b685dd0871)))) (q (q (q (w 0xb438f817b0f96 0x1ef426884cf025e 0x340417384f8816f 0x45424480b70193) (w 0x19844db80cf0a06 0x1f7c3fa87e11012 0xfc451388cf0c8e 0x1f744ae849907ea)) (q (w 0xb3c26c84151036 0x32207ac875118a 0xdc45540c98c8e 0xaac5b2889b0626) (w 0x1d0c026825100fa 0xb42188717029e 0x1344267812f019a 0x3d470386a50192))) (q (q (w 0x2b47208ea510ea 0x22e404488e50cce 0x1e2433089b70116 0x1e743f088090f7a) (w 0x1f7c42287f50fca 0xfc41f78a27119e 0x1f744ae849907ea 0x136446b84151036)) (q (w 0xbc46282cf0036 0x122408e8504809b 0x175c52c401d803a 0x166c71988ab0896) (w 0x10e407980f1016a 0x1d843e5801d016e 0x33401687170e3e 0x26dc26884cf025e))))) (q (q (q (q (w 0x1f8440487bd0cc2 0xfd41f887df0fea 0x206c3ee895d0932 0x231416784d9082a) (w 0x21d446b8ea5073e 0x740648164803b 0x235c26c8a27119e 0x2cac3eb401d918a)) (q (w 0x3dc450c8da51112 0x742cb8ab707fe 0x206c3b382cf0e06 0x136451388cf082a) (w 0x364a016c8c511ae 0x742cb83ff1656 0x33c28187130856 0x126402682d7005a))) (q (q (w 0x289c4ae87f5119e 0x206c26c87dd0fbe 0xbc16788c5082a 0x6e045801b11ae) (w 0x118200ec20f1ab5 0x9c2016c5270fde 0x29a017cc49193e 0x16f43c9404d81ca)) (q (w 0x19ac169807d859a 0x214c51e8efa8113 0xc2c3ef88330672 0x379404688451086) (w 0xb3c33586590c4a 0x19ac00d8b3e811b 0x239404688e2814f 0x23633588e11142)))) (q (q (q (w 0xb3c7048e051385 0xf3400e83c6815b 0x37946358870803b 0x2de70289f5015a) (w 0x227443b899110c1 0x390a064c8e7115a 0x1ad405b88370fbe 0x7470287030192)) (q (w 0xb3c04681a90596 0x37c5f6866b13ea 0x155446986470c4a 0x16fc2de8089188e) (w 0x188c32385c1173a 0x29c47240898c4a 0x9c416688e11142 0x19ac0448c3b01ca))) (q (q (w 0x16f43238b9d0c4a 0x20dc3cb8e708113 0x1384462408d8d6a 0x3684046c8e3011a) (w 0x27d416682bb11c2 0x3b0c5de80cd859e 0x2dc7b540cf8c8e 0x238c35a88370fa6)) (q (w 0x38140208057123e 0x33c0d482cb04e2 0x2dfc62386850e06 0x16fc2908ec3019a) (w 0x27d432385c1173a 0x33e16780890b7a 0x1a1438180b711c9 0x379205bc2cd0c8e)))))))) (q (q (q (w 0x381435a883112ae 0x3dac16789f51b4a 0x381435a883b0e4e 0x10406e88870e06) (w 0x2dc2cb854f04da 0x16f44fa85c1173a 0x33c11f82cf0112 0x238c2df81a9059a)) (q (w 0x33434240b78b7a 0x336323871506f2 0x238406685970119 0x33c11f8da1016e) (w 0x2242de89f5059e 0x2de5d78792811b 0x8fc15d8b7f1779 0x191c5ce85bd016e))) (q (q (w 0x15aa05bc08d0112 0x37dc11381811562 0x20cc35a86071bf6 0x211442187df100e) (w 0x135c38188e31bca 0x15542a784bb12da 0x9b46d08baf1db2 0x6a46c38631047e)) (w 0x239405b8c4d059a 0x16fc044808d00c6 0x16f44fa8647173a 0x113)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510832658),(8,224855228514332),(13,153),(14,77378373745326615359168672),(15,222656339492894),(21,5679758057313661730065217503830024),(22,631424986680978506527301746874),(23,4949482416687397356306699228954781),(24,4949442797771027277516340513136789),(27,5192928284428645743147011588710583),(31,63475763668198435427893396),(34,77380587633871627247853756),(35,56221692196621906728632436),(37,1139548160517480629),(38,66799940656189649328455816),(40,68723839262745),(41,74357940975877835846017205),(44,959373384130732181),(46,959366788336124057),(50,569516498260999970951791042613),(51,16980074677),(60,127007888679065),(61,873787398823288983),(62,586854611462619166772905287832),(64,873798943896756375),(68,76775534360692262560022709),(72,96718751334932021290401817),(73,37783211800350326924967961),(76,46525069133799827033769418782429855752),(79,40878710352802851337680586245223547044),(83,135798277005374),(86,623991300856455517559235493950),(93,7748447749912277467283),(98,9003069578141601587383),(99,76473782381494341534449819),(100,76776087542311699732430972),(104,520009945283471412291269868507951203278892),(105,1585337441940906005),(111,9002839869819446370461),(118,14094177265705724928118),(119,115457138711704186634117151),(123,292766414929125401),(124,10805797016),(127,77379480572492335946334367),(133,74357498236005669179867327),(136,56660919495873589257466001694032060440),(137,680113921000947822),(139,193522636660761),(140,96718788228421268288241693),(149,49187399129987718734583328971937882120),(151,8458651206667466351385155134341155),(153,1153060608600219861),(154,130869835760325128897200163),(158,1585350640308813889),(160,631424986902352946211235348643),(163,1139545960152047797),(172,59152816287778403499239478119230717982),(174,8744797139563191902377),(176,9003074085041038794915),(178,2064507),(182,40878710352803456243501418456175509672),(185,69823878622300145592844424),(188,9003074085041173471428),(189,31132717844412317951049746),(190,623997346445266223230250295493),(193,3800380596242677555223),(197,604184865318429929681886445730),(200,1107988324952694953),(201,1139545961225789621),(203,1148518522038804630),(209,1035932929870856359),(210,574473698252265855907775398024),(212,112163139592373),(213,5132053815798116866816162259304636),(217,7859231815839272812713),(218,1144028117692047542),(224,927847638929727662),(225,633902378359595169533687972022),(229,65289078637663483025604744),(232,209465555779664),(233,75564874335441879278411949),(234,819725507100155929),(237,8338788611661627687075),(243,53175367130502270934825016333873594413),(245,139653682086056),(246,9002857885317668946068),(248,9445881518900173955262),(256,8523224525002509721750),(257,609136019352261012152649007254),(260,38388006990243397802205209),(261,470474041341877438548880490664),(262,9076843046387410411695),(266,9224218816401005469850),(276,121510263480489),(277,75566608478006895019778226),(283,15532708014095946129443),(295,619040748961330080599998980250),(297,1153055660529459353),(298,11363464596172608667668),(302,193522637447245),(303,1153055660596273335),(310,846777897163456660),(315,9298113878532983062548),(322,463904850170945561),(323,6287839162114781811361481927049238),(328,855785096552431766),(332,940872817863802698275437928507),(339,1261043633482833940),(345,11437553315291949621270),(348,1531349225416917077),(359,1736821),(368,1031441426213814467),(369,7343088967905275719500444815827003),(383,855787295844155546),(386,9372081002115880910972),(400,140752992379064),(405,112163139592379),(413,77380661420849021798850719),(415,139101912703165),(416,633901773896676371515003601089),(420,1135012671898730676),(421,140751784042649),(423,576530579479912527),(426,1396151622572630041),(427,130857387729094),(428,4259921471762197802061232641928439108213112856),(433,963232807702737558058153369665),(436,38690312250159191873568847),(437,14093889002893308551199),(444,1153056759906476201),(446,113262651236535),(449,77078356102399076888649896),(458,932350688801276086),(459,130307833233565),(460,1040435979809480854),(464,83571407069239),(466,41543364925419850834099816847168192677),(467,180326886924296),(468,1139516821349032104),(470,74357498236005667233374371),(471,96718788228420167971184665),(473,9334921801040624099485),(476,869297544702107805),(478,77682560577622833787977894),(479,9076865566584973615307),(511,1148543812014375081),(514,1153056760107802793),(516,130307430449349),(521,1477237859295027208),(523,4501537042519747485746),(524,4722938503800572854322),(530,15385134061507276718130),(539,340323245631301170742163653122603856634007),(541,589327771199949475862355165379),(547,127008090022057),(550,190223699517466),(551,1139539913710731452),(552,193522637053984),(565,22952722584),(567,5152351067382543137367164389277866),(571,1827025),(572,75566645434563580304875690),(586,1153055660529090729),(589,14093889002893577469999),(596,140751985377459),(606,77380587633858981387542709),(626,186922681409565),(627,209465555779616),(628,9335178530961013440693),(629,186925366026317),(632,16913244372),(634,139654017663206),(636,633901773675274905834654957736),(637,2080991),(639,9224480048271284674723),(666,36876591398277478443819058),(667,127007754477737),(668,1058472918307455145),(670,2474746160557461287975460629028905),(671,108203214755541699464314918),(672,70428378623756191166537896),(674,140202229637301),(675,15906660549),(676,70377267511318),(680,75566940573463209871712434),(688,22952198211),(690,71335183677961896317067420),(703,1071984270166769830),(705,112161730027669),(709,2801894),(711,522473088689545257),(713,9076838541686392299686),(718,97020798308884142606401562),(720,9445872510601206210741),(730,1071986469458493610),(731,1148557009576534203),(741,138554371817700),(742,9335124487216333217962),(743,819750800968704165),(745,66497856770734982150938772),(748,7748459894053642675221892753735798),(749,7084121746334504411161),(753,21270183535844287518604845882366173204),(759,604180029024783603213450772632),(763,9445881521098727342267),(764,38690312182605197462782014),(765,1396149973036736537),(766,77380587633871626845200571),(767,628947897529000667961380946118),(773,1720445434923434046),(774,1270046982970499095),(775,69823350890521),(777,15938536383718563266610),(781,77380587534774289812488357),(801,15053101674828929859636),(826,25569050646),(827,589329887152247247434874732706),(838,71939757146614470708412578),(841,945862966101789040890371629174),(848,35667591805197351433756722),(867,97318323159207),(871,75566497806546353012359327),(875,1153060608667254972),(877,9003056068992121086115),(882,1135006072345460801),(883,1148552060968902839),(894,1153061708313116862),(895,217708537167902),(899,38388006990271437563502651),(907,213859441066002),(908,940872817863870270413870637086),(909,216058464321554),(911,218257487577106),(913,3121509),(914,42540427933782341301747244497777344665),(916,3547457),(917,210565067677728),(919,64080152827068148740194396),(920,1031436477001932956),(921,23576414872910430543773720),(922,222656205258780),(923,1148521271623344298),(924,213860246470686),(925,2878034374362090684444),(926,8539196535569588030687157965742130),(928,15532708014096953131058),(930,73752592523266994365243547),(931,3252501),(932,9076843046387410550950),(933,5192923330550765236246837969985688),(934,64382531882948191491096712),(935,60480119693410),(937,3449113),(939,3514649),(940,3547417),(941,155585995964444),(943,15790962431128886853682),(946,229256362278938),(947,3514711),(948,13020602547),(949,9408965504507206656175),(951,3252519),(955,3449129),(956,3481897),(958,38690238328050166048137252),(959,3137857),(960,3514715),(961,316951037805757147943025418266),(962,113262516986039),(965,3449141),(967,2892085),(969,1135012671697371288),(971,3449143),(974,3547447),(975,98966449619093),(976,3383611),(977,3416379),(978,126941159077133091793756210),(979,3383643),(980,13134644787616005505101),(982,23576414949485369715179550),(983,22952271942),(984,3416421),(989,14093889002893308600379),(990,3416411),(993,1042381180227098774633873293320),(994,3481929),(995,3726683691390899494953),(998,12080046131),(1000,4722780860768969990169),(1001,3449173),(1005,3383639),(1007,3449175),(1011,210015244755054),(1014,98967523492005),(1015,9224444022773874507949),(1019,3514721),(1020,11363649248705535975465),(1022,76773431130070602094641211),(1023,3449189),(1024,591805464076872770557117251720),(1027,3449191),(1028,3481959),(1029,3800470662187575484441),(1030,3416427),(1032,3481963),(1034,604183654732200676539210416276),(1036,93700237387201062685048934),(1038,76473634987717077463875762),(1039,2801767),(1040,3448935),(1041,126035018231867611210604594),(1042,93091900251240875556249641),(1043,623997346445266223230250221770),(1044,76171551079744411008540867),(1045,9224480046622218559635),(1047,76171329619724239862595780),(1049,3416445),(1055,9002880405515030405284),(1056,1071985917756334243),(1064,864791196094103609),(1076,316951037953128436900269826073),(1078,8781690634857772146863),(1081,15638241382),(1084,76775275912594054276382846),(1086,102266796671027),(1091,77378373745326615627628704),(1094,1144028117692047546),(1095,40546078785771760627649372597488124055),(1100,9445877019147158691946),(1104,1144019870952112191),(1106,1058449279075770522),(1107,36876591393773878413795378),(1108,626473226265542026104057381047),(1111,628949104905095595074092613695),(1124,42540427933790804557328878184995176628),(1126,128658297356387),(1128,138553767395445),(1130,15436079223),(1133,117112149655698),(1136,139654889734273),(1140,9002826357370692853908),(1141,73752924578172770226561172),(1142,73751264213560904666824856),(1143,1040457420286271559),(1145,215509513912350),(1146,213310356422684),(1147,2877989338365145890834),(1149,9335160511064274591922),(1150,9224241336049013792922),(1151,9335178530961013514428),(1152,139104127639708),(1155,75566645434563579096678556),(1156,1139541013624758459),(1157,71335072983970160288563362),(1158,8486326532155280474271),(1159,9408938485109069856946),(1160,77380661366775036589334682),(1161,414377898653687833),(1164,626473226745193409064532934813),(1166,75566018042581648525205658),(1167,574473699912477332738399207570),(1169,75566940623002805772673187),(1170,76473782570673566584815779),(1171,9445872513900344877259),(1173,74357498236005668038893726),(1174,9224471042171541536931),(1175,9224412492627606675634),(1176,13355992209000575574058),(1177,1071985917487964323),(1178,131404995608734),(1179,1053937981793280162),(1180,1896141901188202516),(1181,76171551066228664860909738),(1182,9224412494276874133685),(1183,40545267420062063489500356477369204821),(1185,1026937275353989272),(1186,100617462005910),(1187,3137879),(1188,73752444949314404219068569),(1190,140752992379096),(1191,1153055659522531511),(1192,633902378470293668717903184065),(1193,1139545961225789623),(1194,1711438235534524476),(1195,3383679),(1196,2924853),(1197,1108013066178961577),(1198,3416405),(1199,1040457421158785193),(1200,959366236969574536),(1202,77078356160943674363625650),(1203,1139545960152047800),(1204,9076667383459068944534),(1205,1148524020402397338),(1206,1153056760107901109),(1207,3137845),(1208,1153060608600146101),(1209,1153055660529164457),(1210,139104127590556),(1211,77380587633871626845200572),(1212,302093036697795597120659955753),(1214,104465887043734),(1215,5152207463313457604682540257280053),(1216,9076667381809868628118),(1217,819747501359243321),(1218,1148531167630713006),(1219,9224218816400669827226),(1221,1148521271623344282),(1222,100617461874727),(1223,140751985369269),(1224,571989591960395801),(1225,113262516822174),(1226,210565067407392),(1227,9445881521098727342287),(1228,1720445434923532350),(1229,8781695141208057634985),(1231,633902378359595177780964761774),(1232,1148524020133961878),(1233,12655015938598263078962),(1235,9445872513898734166197),(1236,127557845835957),(1238,100617461874751),(1239,124523196595298258253021192),(1240,71939794188723605458084010),(1241,1612349146718330978),(1243,4353954069535468863508),(1244,25703661638),(1246,9335124487216131694765),(1247,5213205735924504865740070982402244),(1248,3137917),(1252,1153056759034060953),(1254,15302484165),(1256,77380661420849021530718398),(1259,1153056758832832665),(1260,126459139391593),(1261,15302197353),(1262,77380587633871626241056925),(1263,9003056070092773687460),(1264,8670811988391068295322),(1265,23623368781),(1266,9445872513899808071861),(1267,70126220762173494508462216),(1268,70126220802705891154796680),(1269,633901773896676369865668731037),(1271,2080887),(1272,22952198247),(1273,93696104744503220824875030),(1274,17047715963),(1275,4280126565790041694233),(1276,13134604256868827963460),(1277,1747590178056536092),(1278,1477237859160711176),(1279,611614016711389717366371164317),(1280,628944270603499437192301576230),(1281,846777347407642676),(1282,93696104744501571624558614),(1283,1153061708312854715),(1284,1261043632543309844),(1285,1711436586065756220),(1287,1071983718196240547),(1288,1711438235534573684),(1289,188023401013273),(1290,9076622340864785825942),(1291,1720444885033033783),(1292,140752857784489),(1293,8560329682332281020552),(1294,188024407646233),(1295,5071211541165059784675306130194588),(1296,2474746160557239886507032508252185),(1297,22951682073),(1298,93091014622876103306715156),(1299,56631627579477),(1300,9224435015573008916643),(1301,77380587633871625704145052),(1302,9408911464061330055370),(1303,115457101795695841518247991),(1306,3137847),(1307,21270224100671354684479123084454281254),(1308,1585337443753140249),(1309,619042261631404247767808622746),(1311,73752629430267590873817236),(1313,190225914478684),(1315,1612349146919665767),(1316,316951037805554482660520566809),(1317,38690238463189493366620192),(1318,14056995514746158366830),(1319,316951038064047621812947484732),(1320,65289853400927223680278664),(1321,9224227824150620053658),(1323,188574834753568),(1324,140203706032315),(1325,188574834851872),(1326,576511334200827929),(1327,1711438235534524508),(1329,13134644789265474297892),(1330,14228807843),(1331,945862966101599863317675819118),(1332,115457138711701987074252859),(1333,77380661434362020241457311),(1335,9076870067985376362662),(1337,74357940975879485113458866),(1338,9076626847213796245567),(1339,633901773785950866126254047413),(1340,76471605598141849628164254),(1341,197370256875542),(1342,495453140528414790),(1343,75566940555447162094674101),(1344,127008090005673),(1345,9076856556085707235506),(1346,126951526309466741924593708),(1347,73752998414688659489358005),(1348,1148552059895161016),(1349,9445881521098995851486),(1350,14020102026598940573788),(1352,1884279),(1353,140204713033950),(1355,15385116046008651669554),(1357,4501537042519411966002),(1358,576530579479969814),(1359,14020088513049064382517),(1360,1040435980078080169),(1361,75566645434563580237725866),(1362,40878426376773691262926948187361312920),(1363,139103053717676),(1364,1076488965346123938),(1365,188021186420761),(1366,14093889002893576953887),(1367,15495841551395991748637),(1368,1884231),(1369,17047142519),(1370,945844225316380553152719437942),(1371,1153056759906574505),(1372,71939757254703061325463722),(1373,1720445434923016247),(1374,1153056759906500777),(1375,1108011416911544489),(1376,1058450378654703779),(1377,124825944829288244966809653),(1378,572025876515315737),(1379,208915800236148),(1380,106115422920868),(1381,9224227824150619938979),(1382,125356406562981),(1383,139104060186811),(1384,1026937270186041428),(1385,14130782491041197883452),(1386,3121495),(1387,315282214042779673),(1388,756688303973269527),(1389,9335110951675620638893),(1390,14020102025499227103261),(1391,1062978718837366954),(1392,75566645439072129009705165),(1393,9445872513899807867061),(1394,9224218816401206755482),(1395,75566018042582198885171357),(1396,75566866809008213181898957),(1397,9445602264933326889115),(1399,1135019818925662388),(1400,96718788228421268288217113),(1401,70126220825230486764150952),(1404,4353683833214512447513),(1405,531481937547378726),(1406,75566940623006104508981426),(1407,14094177233819820597303),(1408,75566940623006104307540131),(1409,93696437024585678647124006),(1410,131405465313438),(1411,77380587633871627314954444),(1412,5152351081587569096297995543396522),(1413,945855710333045865099784347770),(1415,122607761555607),(1416,8338932739496235008195),(1417,114856586777356175491891292),(1418,69218973125759544814043284),(1419,633902378359595184929468055738),(1420,9335083942723850772644),(1421,122606352302232),(1422,7859182271295569412253),(1423,1071985916682657955),(1424,115459500160690985492275318),(1425,75566940623006104307589283),(1426,42540427933790804557328882583041687732),(1427,4949482416688578056012707715678375),(1428,75566940623006104307556515),(1429,1153060608600244453),(1431,96718788228421268221108249),(1432,7139725120943543091070048919584792),(1433,9335151508813493272732),(1435,14130755464495027208242),(1437,9445840985402270744728),(1438,106663500800151),(1441,102266125508775),(1442,77380329352425850321666241),(1443,1139539913912131748),(1444,126035202699308347970510901),(1448,14130782486091180711989),(1449,5111786248175313583494465213120661),(1451,4990076947363703154724292097540262),(1452,1071983720075411622),(1453,1531274456545533971),(1456,11806488200064876847129),(1457,9298226471827102138524),(1458,626473226413129483444362313896),(1459,103915728519336),(1460,22838706407108919776096350598803924347148737773730),(1461,12654718653737749102600),(1462,14094177233819820539963),(1463,127243279892103603696345124),(1464,1040432130579267720),(1465,93696104703966975552249878),(1466,104465887043750),(1467,15385134061506269716515),(1468,114852675792889672657969197),(1470,112162871017621),(1471,71637525831346041698820274),(1472,71032841393956864973488297),(1473,11363640238757300838436),(1475,8707908163813707784361),(1476,75566571647587285198217386),(1477,990910679573102740),(1478,9224227823600260194458),(1479,1108013067185471651),(1480,139101912670389),(1481,3800349060048760324114),(1482,12544821897003038195797),(1483,3837386691973973590038),(1484,959370086871089305),(1486,130307900350620),(1487,122608432717980),(1491,16040845470),(1492,77380661420849020792193182),(1493,114852675792889671047454779),(1499,93696436785893249061896230),(1500,1062978720179380399),(1501,103915862737067),(1503,75564985024913520991813802),(1504,188024407646239),(1505,1153061709118554302),(1506,130870573657116822674391062),(1509,12885958781),(1510,1035927981934313624),(1511,466908949583647191719938433702907192705116),(1512,9445872510600199282875),(1516,22952271951),(1517,42374213572230878268366876337423900838),(1518,69521684065389335662633112),(1519,576529476142686233),(1520,9372022455321329320094),(1521,619041354937053067384743846050),(1522,5071206582149945768409931061633171),(1524,186925366026260),(1525,1711438235534270524),(1527,105565935509676),(1528,22952271894),(1529,9445881518900643610814),(1530,1139545961225789624),(1532,210015311880254),(1533,609136625549358428175966994594),(1535,9076653868811560468503),(1536,10403119255),(1537,1153061708111863998),(1538,77078245219249010892988589),(1539,30528181147628708391256082),(1540,68915708509054978382643348),(1542,8781708652005060698278),(1544,77379406785514941327999128),(1545,1130506872912519316),(1546,102266259726501),(1547,105565801291950),(1548,13826089157),(1549,1720445434923499630),(1551,9224367436838580076701),(1552,767592343199653063989620260905),(1553,954879131560116373),(1554,7785354762053322211474),(1557,122609707712663),(1558,1139545961024463017),(1559,7859159753297432559769),(1560,1148552060901793961),(1561,1148557008704118959),(1562,9335124487216131555484),(1565,15906611389),(1566,3137883),(1567,27716804678),(1568,127007888580761),(1569,619044377104023640624370065595),(1570,13020651699),(1571,73753219672018809186042020),(1572,1044961019980849315),(1573,112162871140533),(1574,959372835650158749),(1575,1062978718233223331),(1576,9408979023553231634622),(1577,8117540287063797440665),(1578,75566866795495213799760050),(1579,9076843046387410583591),(1580,9224480056518695379091),(1581,619027450555939877247706792103),(1582,69827377668166),(1584,125359560949957),(1586,8560081976655388672039),(1587,1585337443752861721),(1588,75566940623002805906923683),(1590,188024407449625),(1592,9445881521098123124919),(1593,8670825501939333505178),(1594,9408708773487305867414),(1595,574473093789347045242760929416),(1596,4686036008453496381495),(1597,1026915284316119205),(1598,28253798470),(1599,4624948992938567546805386831249571),(1600,108203214782563847118823462),(1602,12655042965144433754204),(1603,74357498235986974394908838),(1604,1711438235668815957),(1605,878300893853974677),(1607,9408708772937214533798),(1608,1148520721598857277),(1609,93696104703966975753502742),(1610,604178819028922218022444490904),(1611,1148557007965921461),(1612,65592047962335586729246868),(1614,76473561146694288360775853),(1616,125355802558629),(1617,1153060609606910172),(1619,127008962707640),(1620,819753550150434983),(1621,93696437024588977114882086),(1622,631424986902334930163458261091),(1623,572025876112662581),(1626,1711437685778710620),(1627,9445872513899808202972),(1628,40878710347845952028316089406792695960),(1629,810737553594581141),(1630,1148520721666203814),(1631,89464347867010257324900377),(1632,9335178530961617551553),(1633,22472639591637167690149793825401501926145831149576),(1634,1071984270165729319),(1635,8449563650047194980504),(1636,77078097667812220531523750),(1638,188025011429401),(1639,186923755470933),(1640,574474002033287802400930152614),(1641,1076488969238724799),(1642,77380661420849021597524143),(1643,1076482920313839767),(1644,619039539887923000384047759510),(1646,8486533698288767803544),(1647,68915892976495715209724052),(1648,9039976580387847266495),(1649,314473646569938915446151954482),(1650,1103504516601798815),(1651,11437553315291882373142),(1653,107212988154007),(1654,9445872510600803483835),(1655,13691871431),(1657,1523835),(1658,860289794953273506),(1659,5213153742139295070122232398553224),(1660,208915733127253),(1661,140203773485214),(1662,1067481769380061356),(1663,76169411005193443834036280),(1664,1917051),(1665,9298154414233064259749),(1667,105561639608375),(1668,139650862145591),(1669,864790095777169465),(1670,70126147164348934245490857),(1671,9371999958216395956328),(1672,1067477920552427668),(1673,534854479355557243912151310472),(1674,75566276387068474184499348),(1677,1026924630970245282),(1678,14295916706),(1680,125356406186101),(1681,14094366441079330300026),(1682,74356059191786443801772198),(1683,9408879925118163730598),(1684,1139532216055341243),(1686,626468994619286449688080244892),(1687,139101912670395),(1688,76473265985269513026232484),(1689,7859263338287885222045),(1690,63477655131479442465219492576416997494),(1692,9445881521098727104687),(1693,631421359792798649856881483948),(1694,77380587633871624093409451),(1695,1711438235534573628),(1697,75566645443575728972800163),(1698,139103993241793),(1699,76473302896780855383597245),(1700,9076843046387410690214),(1702,8781708641010212880551),(1703,1148548761762881719),(1704,69219341984065531151794349),(1706,1148544910854889647),(1707,1031425481885638804),(1708,9408884439713913954479),(1709,97318457376933),(1711,70124781916130796891324552),(1712,1040432131384615062),(1713,1040435979809628329),(1714,131407411994782),(1715,9224241334949502181530),(1718,73752592523266994365210775),(1719,140201558532279),(1720,186922681409561),(1721,13020618931),(1723,860287595661549730),(1724,9076870067985375895718),(1725,1148547113099706558),(1727,8449491592453157134484),(1728,75566940623001156505321653),(1732,9224214307853038772375),(1733,15436529783),(1734,17047535735),(1735,17046708349),(1736,128658296529000),(1737,139653682085992),(1738,8523251547150365376687),(1740,7859159753297432559780),(1741,73751596286482178951757988),(1742,9002929948409399255204),(1744,139653413257335),(1745,140201558532283),(1746,17047715969),(1747,13826056389),(1748,604183655064251078714504528020),(1749,9002839870919159349396),(1750,115457101795695841317281854),(1751,1540356427087642679),(1752,14228742341),(1753,8781650092016168157382),(1754,9002929945110730014868),(1755,1139544860640420023),(1756,73751596286482178951757972),(1757,16912490623),(1760,77380661420849020725092527),(1761,1031424932129874068),(1764,17047224449),(1765,113262516879511),(1766,8707921672961711890605),(1767,8707723493685574607012),(1768,9224471039422762508466),(1770,9002880406064584867988),(1771,128658296529007),(1773,13245334269154263154750),(1777,139654017630367),(1778,1720477324451774591),(1779,9224435015574619766959),(1781,7822284278442500808763),(1782,106663500767381),(1783,8539186628118862809286369499037730),(1784,105565330595899),(1785,188031925125204),(1786,42374213577185358508674587945493315734),(1788,188031924879512),(1790,636371306339701190894801985672),(1791,73752592536779443454320793),(1792,927842140230459543),(1794,16913170525),(1795,16913006721),(1796,14094348370605660651582),(1797,12080619637),(1798,1135037413527888044),(1799,75566866592809039366037652),(1800,5152351081589192621469306923368650),(1801,1058450378587398298),(1802,8486367065098930667583),(1803,139650863120447),(1804,4746653338362874417809997765181532),(1806,115461049885321873817813110),(1807,1135023666545197208),(1808,1153061709118423230),(1811,196819964190821),(1812,115459500142646900101693558),(1813,954863186761711669),(1814,990909030104211609),(1815,77078245471472032650027189),(1818,623990695434549228134175080540),(1819,15301845109),(1820,16913301621),(1823,1612349146718330918),(1827,1544768760739962905),(1828,945862966101599863317743001718),(1829,9224290877294182326426),(1830,11585118262331840045098),(1834,873798943896707223),(1835,74356538834153958014337174),(1836,107599010113662765448470569),(1839,71032730672951778725888163),(1840,126456052408487),(1842,9445881521099196784815),(1845,131407344877727),(1846,105565196361787),(1847,1035953270701187124),(1849,1139536612960870563),(1850,69290958643848675800669308999021953125),(1851,5071211538445124444651609642148008),(1853,576530579479912510),(1854,138553297830061),(1855,6896623435598079235535445875523621),(1856,4949472502588613185226523767226519),(1858,14130777953352280350745),(1860,9298226494917047722164),(1865,140753059111093),(1867,67103537305263849730162838),(1869,75566571647587285131018405),(1873,1148552060968902840),(1875,14966907074),(1877,100617461162023),(1878,36876591452319022087331865),(1879,35738087776281),(1882,945857221305749330170846593142),(1883,609136019573621941037566279830),(1884,842273746974982294),(1886,855786745887121574),(1887,619040748813742612264443461786),(1889,1031448571629945001),(1890,1031436477404717209),(1891,8671001141774642364579),(1892,138554371817629),(1893,77078097640791172657258659),(1898,1026924630970269861),(1900,15436415081),(1901,8486533698288767803528),(1902,7822284278447064383545),(1903,9076820505846399418518),(1904,1135037413930541228),(1905,619041052373430647621349114023),(1906,138554371768477),(1907,9445881518899099869371),(1909,76170812957743045759959105),(1911,9003056068993060733101),(1914,864774695634264087),(1915,1067478468093321378),(1916,75564874330933331311657111),(1917,1540336637892034624),(1920,9076843046387410657446),(1922,138553297772700),(1923,139102986444987),(1924,1139544861647052969),(1925,1139537712271311035),(1926,9224412492627606724789),(1927,1040445327000658083),(1928,70126147164355531113824418),(1929,9076843046387410395307),(1930,9076843046387410788559),(1931,9298023804342151118911),(1932,1878071421747232860),(1933,69219342060632772667801748),(1934,1153056758832636057),(1936,9224444022774008684714),(1937,125908578394281),(1938,73752444949314404420427934),(1939,1108011416710095001),(1941,9408965506706229878959),(1942,74355948493304303359058072),(1943,574474000778877679640929181832),(1944,9224471042171541577891),(1945,9224471042171541610659),(1947,5132068673496550624587259273904284),(1949,138550948823101),(1950,631424986976121907558613246107),(1951,631420149132809441467375648930),(1952,9408897951063156179119),(1953,4501528025422673436727),(1954,1491063),(1956,9076870067985376010409),(1957,571997215297214292179675316372),(1958,819750801170038951),(1959,130305014243502),(1961,1153056760040693929),(1962,9445881521098123075767),(1966,77682892826165798889537686),(1967,9261310487121687404713),(1968,107214598815895),(1970,909835989534924979),(1971,14966964375),(1977,70126220964843724479987874),(1979,77078356106901578279559349),(1980,103669742715787666444828694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1835613 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e441b86b511c5 0x7402087031c0a 0x2b2416780df04e2 0x191c5ce8c4d059a) (w 0x16fc62585bd13ea 0x148404482411d86 0x2b040ed846e811b 0x1abc29081df02c6)) (q (w 0x2b443c40b78482 0xc1c06d89ff019b 0x90476189f5173a 0x1abc625830511c2) (w 0x22476285bd0a42 0x33e04683530b7e 0x14842aa842107d9 0x36d403180cc81bf))) (q (q (w 0x41c05d800901be 0x33c0ee85a9073a 0x191c5ce8353036a 0xc144708ec313ea) (w 0x16f42908c4b016e 0x2a0c04685bf1d8a 0x31f205dc0890482 0x1ad41f688370816)) (q (w 0x241678e050aaa 0x2fc2d489ff1b6a 0x294c18080db0b06 0x17045ce8a830176) (w 0x238412089f50c8e 0x312c05b83051b42 0x3b142de85210d5e 0x2ee04685bf0112)))) (q (q (q (w 0x121435a848703a1 0x2bf41f282cf1c0a 0x16a42d28009004e 0xc0405f80bd03ba) (w 0x90435789f514a6 0x188c18284fb11c2 0x22f40288862819b 0x23844fa80ad113e)) (q (w 0x20ac46d4051860a 0x188c066835300a2 0x191c5ce85bd0176 0x312c04680b71d8a) (w 0x148404486af0b7e 0x9c402b891e80a3 0x14415d8a0316fe 0x2241208c4b1d8a))) (q (q (w 0x9443238b9d0b7e 0x9c2f885ba80a3 0x2f6a02bc6ab03c2 0xfa402b83911dc6) (w 0xec48f80091d8a 0x311c624890d0406 0x17042df82bb16fe 0x191c33386331d86)) (q (w 0x15e29080510d56 0x2264158afd0011 0x199c3448c49099a 0x6c02886ab0c8e) (w 0x24c458408d8a42 0xb3c46388a310ae 0x21ac14288908127 0x2062056c8b510aa))))) (q (q (q (q (w 0x2de3cb87df13e2 0x33fc34a86b5106e 0x2246c582cf1c0a 0x2de6c580b68177) (w 0x1a5405b88371a7d 0x1b6c699830b11c6 0xb3470380bb02c6 0x2e742de808d053a)) (q (w 0x191c33386331d86 0x15c29080510d56 0x1f45bf408d8036 0x1f600d8057011a) (w 0x1694013838f0601 0x23635585f30be2 0x10449c883714bd 0x16ec77582fb01d2))) (q (q (w 0x2b416784f11c0a 0x49c013808908f6 0x68c1c7838d1d8e 0x2e7450386f706a6) (w 0x1aac32386671d86 0x381c00d80570a42 0x16fc625808d14b2 0x2b6028807d0b7a)) (q (w 0x241f283e90909 0x9c04484f117ca 0xe3c1c686f31d8e 0x3b0c5ce85bd0346) (w 0x1aac32386670c66 0x312c04680570a42 0x16fc028807d091e 0x59435a40ad815a)))) (q (q (q (w 0xb3c40f87dd1066 0xa7467f88d71c0e 0x160c04482711c0a 0x16f40568a531582) (w 0x191c3338ec30b82 0x6c02b85210d56 0x16fc625808d14b2 0x151202bc07d00a2)) (q (w 0x2363c9807d899a 0x215443582a91121 0x23402840ad9306 0x16f402b8241047e) (w 0x1c44443408d8036 0x3843c980b7859a 0x12e425d84cb1876 0x16f404680630802))) (q (q (w 0x14432385c1173a 0x24120823f0c62 0x23602b8243048a 0x17cc2f88f5d004d) (w 0x157406c8db11a76 0x284051826d1e4e 0x2afc1bc8597014a 0xb4476d816917ba)) (q (w 0x17045ce8521011a 0x8fc02886670c8e 0x212028c0570482 0x6c5e6405798b2) (w 0x1df4455408d80a2 0x137470388e31112 0x16ec221847b1a9e 0x1b9445c40a38d56)))))) (q (q (q (q (q (w 0x19f455240a59c0e 0x841c986f90e02 0x1c444a740bb8cce 0x1442de80a4819b) (w 0x33e323808d019a 0x33c02f82c70e99 0x234066800f173a 0xb1c05240cf8c8e)) (q (w 0x144067854d0d12 0x191c04680cd0cce 0x11046b740cf8b7a 0x37e3558d3b0df2) (w 0x17c42d1842105c1 0x1004788867b01be 0x18cc594824b0012 0x191c2e08521018a))) (q (q (w 0x234355866700a2 0x2a9471040df819e 0x3c6333867b0d02 0x35bc07886e70149) (w 0x3c635585f30be2 0x52c09c80a311c5 0x1484373855d1a16 0x14432385bf0b7a)) (q (w 0xe2c6a640a38012 0x30940418df508f6 0x1a0405d86f70df2 0x2407880a30cf6) (w 0x18c424984910946 0x148406784cb01be 0x199c02886470b7a 0x292051c08d0d56)))) (q (q (q (w 0x16f432380cd00a2 0x6c26640bb8036 0x2ec06fc0a3019f 0x1bec2f889848177) (w 0x1c443338cd50dee 0x6c16d40f18d56 0x45600d80a481eb 0x387a08ecad50d79)) (q (w 0x191c08a8a8905ae 0x2ec2de80a300a2 0x3f407440a381be 0x37e78b88e68177) (w 0x2392090cb951181 0x6c42f414f8146 0x56c0248be882b7 0x381435a88370fa6))) (q (q (w 0x16f405182cf13ea 0x5fe0288889118a 0xcac06a820b0785 0x35616083751c96) (w 0x36942de817f11c5 0x11a0bfc0a30b7a 0x1abc06a41859b1a 0x238c705818481ab)) (q (w 0x53c02885c101aa 0x2e74051808d1b4a 0x29206ac5bd0b7e 0x5fc02887150696) (w 0x3542de80a3011a 0x21143ef8df8811b 0x3567058ac68147 0x20dc0a7c7df0b15))))) (q (q (q (q (w 0x3694471805101aa 0x16f404682d507fe 0x6c02885bd014a 0x2366228a7280a3) (w 0x9401084fd1e55 0x14456f40d58d56 0x20e001808282ff 0x212001c0030185)) (q (w 0x140614085800a 0x1600280688187 0x22014c0290011 0xcc004403b8076) (w 0xd601a80088067 0x2201cc0390011 0x154004403d807a 0x1a6060800880ab))) (q (q (w 0x2205fc0bf0011 0x17ac516400980b6 0x30612389e080b7 0x23a20c2c65d1835) (w 0x1a412741a38486 0x6ee3328bc08373 0x2eaa0e8c7090f75 0x17ac01641db8d2e)) (q (w 0x7863b48e80805b 0x3cf20f4c661082d 0x18f42c7420b820a 0x87e32f8a36841f) (w 0x2922110c6dd0d25 0x198457d42278e12 0x9164f78a008487 0x3ab2125c6dd14cd)))) (q (q (q (w 0x1904510424f8cca 0x9de1678276850b 0x14f2150c2cf1271 0x18ec38c42a58c7e) (w 0xaf63828e188557 0x90a15fc6631bdd 0x347431942c38a1a 0xb962b8819b0597)) (q (w 0xb9e38686a51785 0x56c2cb8e39049d 0x5745c3416582ca 0x12dc27786b082bb) (w 0x185c313856500c6 0x2e742b242eb8c52 0x14a42958dec8627 0xe540858a8a8653))) (q (q (w 0xcce601866d0d56 0x347219cc3650dc5 0x9d21a3cb1902c6 0x132c344435d8ed2) (w 0xb3453b435f8c92 0x11425e897086cb 0xe3652d881e86e3 0x148c004439189ba)) (q (w 0x34346e18c490727 0xf562658c8a873b 0x20a1f8cb010011 0xa4c4a283f3820e) (w 0x18cc294800887eb 0x8fc32486691e62 0x25140838cea87ef 0x66c1fa43fb8526))))))) (q (q (q (q (q (q (w 0xfd615d823f0cd2 0xfee15d823f07f5 0x294403f83c10249 0x2e6400780ab12c2) (w 0x3104265834b00c2 0x300a055c2bb047e 0xe0458b41258702 0x40406143ff9806)) (q (w 0x404001440f967a 0x24dc41f4101881e 0xbfc30b8213027e 0x2604149810111fa) (w 0x9041dc82b506ea 0x8fc72b440f864e 0x10ae51a8aba882f 0x19c40ce8edf10d9))) (q (q (w 0x15ac10285668873 0x211455682aa8897 0xe62229c705106e 0x3c3c3c280271b12) (w 0x2ee468e8c4f03be 0x192412380c50d5e 0x27bc02340c58a4e 0x16544cd44618dba)) (q (w 0x11b65938b5688d3 0x13e20c5c3db0315 0x8746e544878b42 0x124e07182fe8917) (w 0x127e0ad8d711111 0xe4a25ec6ad0611 0x195c259855f1ce6 0x2a9c0b584ef12ea)))) (q (q (q (w 0x1da4200855e8967 0x5ac25982750c5e 0x195c2778aa712ea 0x304c33f86d68967) (w 0x12ec20184e91722 0x13061a38657096e 0x5ac64e867d04dd 0x643b486270dae)) (q (w 0x100c20084e91722 0x13c626080630cae 0x6aa1c9c5250725 0x12d41c9855f04d6) (w 0xd1c32b84c109e2 0x1554200835c8357 0x25d403183450976 0x6ae1a386570356))) (q (q (w 0xd0e55383430965 0x3c6c3b441ab8356 0x8fc0f644b38c5e 0x102c62b8ce683db) (w 0x12cc13644c180e6 0x1da2259c65304e6 0x2c5425c82710802 0x13c6259816b0ca6)) (q (w 0x944279c6b30229 0x14163cf8b5289f3 0x194419e801d04dd 0x10418581ec803b) (w 0x144e41b86b48a23 0x36da0bcc59102f1 0x11ec2dd451b8c8a 0xfde1fb8d148a7b))))) (q (q (q (q (w 0x238c53187231519 0x153646e88e51c72 0x56a2a7c40f0d61 0x235c46e85151016) (w 0x239452c88ab0472 0x21d22a9c5d71bae 0x2964455855302ca 0x239446e85150bae)) (q (w 0x12e20b2c8d71bae 0x154e1c985438a86 0x22e42adc11b0719 0x226c0b285679c0e) (w 0x56c47184dd11ae 0x13742b388d682cb 0x2a922b5c15b11c6 0xa5408484fd004a))) (q (q (w 0x1c4437e86f90c56 0x165c2b582c10702 0x2394333801b0bae 0x90a2b5cdd702ca) (w 0x1be43158c8f02ee 0x161c2eb83810e22 0x16642b385150cce 0x235c26e81650ad6)) (q (w 0x375c0ad88dd11ca 0x2584689416591c6 0x139a28ac2d30996 0x22e408d8ac709ba) (w 0x381c0ad88e31c72 0x159e26e88ba89cf 0x139e0b2859109cd 0x1ea463381170e75)))) (q (q (q (w 0x20ec3ff81550fee 0x137456385130a9a 0x21d446786371b4a 0x23942f085df02b6) (w 0x161c68088cf0a1e 0x144e0b285910b2a 0x153626e87a709a1 0x175c52c88ab016a)) (q (w 0x55418c87348ad7 0x20c453187a90d7a 0x205c00f856b0ff6 0x296445586dd0bd2) (w 0x1af20aac4dd0bae 0x20cc3de880d05c6 0x10d4239842f0f82 0x782171c4dd0912))) (q (q (w 0xfd437e810919d6 0x93c44d83811342 0x29644558711059a 0x1fea127c6490116) (w 0x222472c8e4d0f42 0x5540e68207049e 0x38e410788c505c6 0x29644558563119e)) (q (w 0x16542c3800b0bae 0x594680815b0b22 0x233a0aac4e70a26 0x5942c881550a1e) (w 0x238c0b2859510ea 0x52c564415591ba 0x59672c8a631112 0x1d2c00e837f11d9)))))) (q (q (q (q (q (w 0x263c4644207847e 0x1c343528645099a 0x22e43e38888841f 0xfdc46e88750a1e) (w 0x1664507820f1a3a 0xb9c1c588ab0702 0x29ac732802708fe 0x2a4c333870d0d4a)) (q (w 0x83e0aa85d70a66 0x93e2a0834714fd 0x16641fb8a0f1a39 0xaec4c784cd049e) (w 0x29ac732802708fe 0x2a4c333870d0d4a 0xb8e2c888ce849f 0x1e942178501165d))) (q (q (w 0x1f943ef87c50e52 0xc66005881f0fc2 0x21d445c8e6d1562 0x8d40ad88dd11ae) (w 0x83c12782e31112 0x22ac1c083530b0e 0x5542eb82e70716 0x2ac433086a0841f)) (q (w 0x8d431f88dd11ae 0xb9c1c588ab1112 0x38ba127c8cf0bae 0xfec61580830a62) (w 0xb8e11f8667142a 0x5dc1bfc24311ad 0x1654466824f05c6 0x19142c3820f1432)))) (q (q (q (w 0x1c343528a6b1526 0x6c2eb866702aa 0x7dc608420f91ca 0x1b4c05b82cd049f) (w 0x29e40e18b1b0daa 0x1a94322806713d6 0x2de01286670e1a 0x93e5538c3b049d)) (q (w 0x132c79280550151 0x1747bb81c28153 0x1c343528067016e 0x391c51140b78cce) (w 0x56c44482e39136 0x2a4c27e80b7085f 0x199c38686a514d6 0x175c47282e706a6))) (q (q (w 0x16442ca820f02aa 0xae626c82b8816f 0x10ba171c2e302b5 0xd4c1cf839500ce) (w 0x2a4c27e820f05ce 0x55438686a514d6 0xe5647285d70cce 0x325c0258f1d049d)) (q (w 0xe0c16883791eee 0x12e333870d0d4a 0xd4c1ca88b9085e 0x5542eb88e505ce) (w 0x250a05bc0b7041e 0x375c2c885950036 0x28aa107c251016e 0x143c29a4383872e))))) (q (q (q (q (w 0x164446785871a02 0x237405b88c51bae 0x2dc36e89ee872b 0x257473f853a886b) (w 0x1ecc04844738f62 0xcf445c82b108e6 0x226c15d893f0616 0x161c680815b10ea)) (q (w 0xfe416785950c8a 0x18446eb8591119e 0x222403388ab0472 0x10d41ca8155041e) (w 0x27ea048c0b7118a 0x1c241128363022e 0xe565b58bf0841f 0x83e3fa8845041d))) (q (q (w 0x8dc0d6898d1111 0x4ac10787c302a2 0x233c2b185871a02 0x9e436e89ef0b22) (w 0x7c3b8806f00da 0xac408d839500e2 0x375c2ca88750016 0x23742f085df02b6)) (q (w 0xc6c47a43f9816e 0x45c4f183af0056 0x1d5c3fb87b7041e 0xfe43bd87790eee) (w 0xe5403887390e86 0x178404884971a02 0xac400589ef0bbe 0xe7c6e4859510ea)))) (q (q (q (w 0x56c36e811b1bae 0x226a015c0b711ba 0x2dc0ad802b0c1e 0x45e1a982e28057) (w 0x19c785820f9112 0x21d444d89911156 0x55401588b90b2a 0x3c2a1cac0b71bae)) (q (w 0x31b40ac43f986ea 0x1dd43ee87fb0362 0xfe44558b491586 0x222431f8157055e) (w 0x161c1ca82c1040e 0x27bc38989d70c8a 0x237428785df0bc2 0x165443a800b119e))) (q (q (w 0x1644048802b1172 0x375c36e81550cd2 0x1eba015c15b016e 0x251c66640918816) (w 0x13e205bc65d0672 0x3a4c44d4155873e 0x56c0158715158a 0x554444839f0d66)) (q (w 0x331426341558dba 0x1cc3cb87df1926 0x5662eb84530546 0x233c4ed8e5910e9) (w 0x175c2bf8357032a 0x24446e8dd70056 0x56444d87ff0fbe 0x237436e89ef1112)))))))) (q (q (q (q (q (q (q (w 0x34040158dd702b6 0xaac26e8c6682b3 0x22240ac87f5106e 0x1b743598da511ba) (w 0x153c49e415982b6 0x6c66eb86690dba 0xa6467580eb0f59 0x34740d888cf03c2)) (q (w 0x9e44b48cf707ea 0x192446e85df0bc2 0x20dc00d800d12da 0x56416687f504ba) (w 0x340442286e306a6 0x19a40aa88b91b4a 0x27bc359802b1bae 0x1b1c1e141b18dba))) (q (q (w 0x38e4087815d02d6 0x15f426e8ac70a0e 0x37945648327150e 0x211437183530362) (w 0x175c68087f5106e 0x1b743598da513de 0x55445c8159059a 0x19240158dd70cd2)) (q (w 0x1b744f78a1c82bb 0x59435841b182b6 0x1b7446789db07ee 0x21d43ff86b311ba) (w 0x3474006896d19ee 0x1f7c0d8889b07ea 0x55445c82cd02ba 0x5646eb802b0cd2)))) (q (q (q (w 0x106c20b41658036 0x131c25d806d0012 0x5ac20585551dc2 0xd5c28f809f0aca) (w 0xfd46268d1d02ca 0x6c444d823f19ee 0x1a24006815d0fbe 0x22e40ac82cd12da)) (q (w 0xac2eb864902aa 0x27bc00d8dd70cd2 0x33c0aac6b30dba 0x32220acc02b1352) (w 0x5544628bf115aa 0x56c0ac889b00e6 0x1f4c24e41598e0a 0xc7c2708beb106e))) (q (q (w 0x222402482cf1172 0x554462815b02b2 0x1f3c3ed8bf082bb 0x26040368be902cb) (w 0x22240248dd70cd2 0x554462815b02b2 0x9da0aec15d0582 0x124359815d1e76)) (q (w 0x23140ad81591112 0x1384489415d82aa 0x564444815d1136 0x363c0aa88c502b6) (w 0x97c6e441558dba 0x191436e802b0e06 0x4d20acc15511c6 0x14740e4823d029a))))) (q (q (q (q (w 0x1c6c47a887502ee 0x1ce44798d61128a 0x2dc036806f0ac2 0x137c26d85490fbe) (w 0x7442ed88451096 0x340403388ab06b6 0x177c2f089ef02b6 0x254c45c815911ba)) (q (w 0x1b746eb86690056 0x74209ac15511c6 0x8dc467414d9d0a 0x109c21483570f86) (w 0x1ebc666806f0816 0x175c68085090986 0x56446e85e113de 0x56c4a988b90236))) (q (q (w 0x238c6eb86690056 0x1b7409a888902aa 0x21243fb88450fbe 0x23c213812a82bb) (w 0x9543d78bf10a12 0x1ddc3c587df0fee 0x54c1d787b50f72 0x1dc45508875044a)) (q (w 0x23d400f83530636 0x5741b183390dc6 0x158c68084df09b6 0x9e446e85df0bc2) (w 0x22ac156811b02b2 0x22e409a8889029a 0xac6eb866912a6 0x1b744f7815511c6)))) (q (q (q (w 0x10e475f401f82b6 0x134420583990162 0x27bc26187af00da 0x1f7c3de82470dba) (w 0x340428387f50fe6 0x1aa408d81590bae 0x4d4444814d1156 0x375c33489531172)) (q (w 0x56c36e89ef0056 0x23e00f815511c6 0x23c1a989950dc5 0x254c45c811b003e) (w 0x19a40158d0102b2 0x1b744f7815b1bae 0x3c2a00fc15511c6 0xacc2fd88ab06a6))) (q (q (w 0x2fd40c9829d1112 0x1f943ce860f1172 0x7c44d80730986 0x56c4f7815511c6) (w 0xac36e8dd70cd2 0x231426c872e803f 0x2ac476c8318811f 0x21d4186823511ae)) (q (w 0xb1445c88ab0afe 0x11fc1c0838b0516 0x56c44484fd05c6 0x2a4c34286a514d6) (w 0x199c38682e706a6 0x70c27e412b8c8a 0x4ac0c980671d26 0x1a943868a9314d6)))))) (q (q (q (q (q (w 0xb34751412b8cce 0x7540ad41358c96 0x4ac4718bcb09ba 0x4d445c85d711ba) (w 0x54e015801f11ca 0x76c35d8c911155 0x20cc3de84d10162 0x46c0a985070fe6)) (q (w 0x56c09a8bcb1172 0x237409588e309ba 0x239468085d70056 0x185c37c4153803e) (w 0x1c4433383810dce 0x226c08e8a2282ab 0x29452c8f3b02aa 0x18ec26e815b0036))) (q (q (w 0x175c09588e31112 0x340446e88e502a6 0x1a0a00fc01f0056 0x3d2a015c6450e1a) (w 0x18bc29585290012 0x4ae16b835e823b 0x3c420a9c47f1525 0x1bda0aac55d026e)) (q (w 0x56630b86f919c2 0x18bc14981f317dd 0x11a40ca82c513ce 0xd7a0aec66916e2) (w 0x28450a41b1858e 0x6540ae84cd0c5e 0x726334844708d2 0x19a4549810b05cd)))) (q (q (q (w 0x8427e876a83a3 0x30c20eac6ad004a 0x566334871102b2 0x1d220edc0251b4d) (w 0x18b42488d1d0336 0x279c1088f2e83c3 0xecc09141f382ba 0xcf41e283cd01fa)) (q (w 0x23da091c713059a 0xc02108c07100de 0x8642be42378f0a 0x8661808b0908de) (w 0x16cc2dc847d0885 0x77c48388a4847b 0xa12ec2410112 0x15425b42778206))) (q (q (w 0x46c158809a8533 0xa8e03084f08137 0x12d402f89011a59 0x232155c491096e) (w 0x311431943198802 0xcc25c431b8d5e 0x287c1838adf0a5e 0x91c0ec8afd046e)) (q (w 0x1a9c2778aa7066a 0x217c4c8889a863f 0x2e242dc433990ea 0x2d1c2de87ed0aae) (w 0x38442d8435f8a42 0x22e41aa889a86c7 0x846ad435590be 0xcf400e826f11da))))) (q (q (q (q (w 0x1ad44e08ab4803b 0xebe6b98dd0872b 0x238a1d9c1f916f9 0x8f21e2c8890c76) (w 0xa521e6c0070a5e 0xfe63388d951c02 0x1b52213c64d19d9 0x10a635786d11212)) (q (w 0x10a43548d290089 0x19443538370808b 0x8fc15a8d9886e3 0x9b432a816e886b) (w 0xb5455f426d84e2 0x114e31685428873 0x18ec41986971415 0x29d41744315862a))) (q (q (w 0x22d2237c1c7027e 0x128c1d744738cc2 0x42a24ec6470802 0x16425d410b9e2a) (w 0x137e30a8bf2898f 0x3d4a270cb930a7d 0xe72273c6690e2a 0x2524782439d8b2e)) (q (w 0x1846178c530972 0x36e216cc2d90c92 0x62c57944f1847e 0x35942c2418b8c3a) (w 0x19c1d244f98a4e 0x16f42ab8b470d4e 0xd7c334864d0a4e 0x4021d2c64d0d4e)))) (q (q (q (w 0x19a44b6450195d6 0xaec04f89a88a27 0x8fc664451d8cd6 0xcf46cd45298cde) (w 0x349229ac23f0ca2 0x8ac369453b848e 0x187c312861517a2 0x2e441ae422b865a)) (q (w 0xd0c25d84030802 0x150e3168d4886bb 0xb2a2a7c2470a71 0x5c5a142cb8c92) (w 0x1a341df8cef0b66 0x1aac19986790c66 0x19a42f5857d0af6 0x54c0e843338a4e))) (q (q (w 0x56a0a9c6690af6 0x17ac0ac88b917be 0x180c56341d18b2a 0x1fcc3ef8833097e) (w 0x137408d85070fea 0x15ec20581d11122 0x56429384690cd2 0x7460ad85950bd6)) (q (w 0x38144558d1d1e19 0x2b5c52e8eaf1116 0x56c0e888bb113a 0x5dc2bd840b0d56) (w 0x564234857d031e 0x149c2f581530cd2 0x56470341d18b2a 0x165429385eb02a6))))))) (q (q (q (q (q (q (w 0x3bdc2d9415983a2 0x1d40b241d1959a 0xcf4571416596b6 0x33441948270867b) (w 0x6546b182b71ac2 0xb7c37142b7847e 0x19ac0d842df89a2 0x126c55783588653)) (q (w 0xc9c120826c86b3 0x11a61938c72877f 0x15ae2dd847b1545 0x56a2b6c105174d) (w 0x264443a45719d5e 0xfcc149457982b6 0x115c1e643f3852e 0x26da2bfc6af189e))) (q (q (w 0x19ac44d4583882a 0x235c509815a8b0b 0x21622c5c8450fbe 0x201c3ef8a131c4e) (w 0x183c427458f908a 0xe861d088b88b37 0x2a722d0cddb1901 0x2f122dfc85b00e6)) (q (w 0x2aac5cb87e50c22 0x10540c080730552 0x20dc54641818b1a 0x16861a985a08553) (w 0x187c30a8341196d 0xcfc2e486d28683 0x18542e0c4ed154e 0x23021a0c3410c3e)))) (q (q (q (w 0x288c0ad45c995a2 0x177e42287df0bbb 0x239432c85e18dd2 0x22aa2f2c6670b0a) (w 0x23941a983670456 0x8ae38985850cce 0x179e5958597090d 0x17a646b850d119d)) (q (w 0x7c6a285e70cd2 0x1854389822b0bca 0x1d9c00d846a8457 0x19ac32c822b0ebe) (w 0x233c31f88888457 0xd046a2836488d7 0xb3c1a0846b0e26 0x462115c22b0e26))) (q (q (w 0x43ae4119863a 0x113426780b907b2 0x13c12c830d09b6 0x1d0c0f3811911ea) (w 0x2e640f88b48003 0x4c403b80750002 0x125c3de827f0502 0xa7c05c40018bf6)) (q (w 0x207c44240018002 0xa1c26440778cd2 0x146428b871700ea 0x1eba05cc7df0f2e) (w 0x4c403a871707ae 0x2e445a8cab13e6 0x161447286690002 0x1e5c3c586671b92))))) (q (q (q (q (w 0x1dc32c87410fbe 0x212c39488430fbe 0x23946e48e29108a 0x632c866b0cce) (w 0x403bc81f1c29 0x372471488450fbe 0x19ac33388e50cd2 0x19ac21740018cb2)) (q (w 0x38a442287df00ee 0x199c47286691b92 0x1de33586590456 0x38b45cc86cd0e49) (w 0x189431184cb05a6 0x22ac33583550c3e 0x1dc422879700ce 0x199c4728dc91c52))) (q (q (w 0x1de33586590456 0x19ac03388a1014d 0x29e33388e51b92 0x213c1b08519057d) (w 0x6c0398efb0242 0xb3c3a080a70986 0x21143e987df00ee 0x19641158dc91c52)) (q (w 0x1614472866b0cd2 0x199c472869b0cce 0x29e033888880ef 0x1dc11982391156) (w 0xc9c69a40778b0a 0x1f7c3de88451bca 0x196430f86250fba 0x199c6d288e50cd6)))) (q (q (q (w 0x222447185dd00ee 0xd6205cc0770b0a 0x1f743f988431446 0x1064212874106de) (w 0x244c46241198e0a 0x2ab424d86fe83cf 0x46428c8b510e3e 0xd3c119863b03d2)) (q (w 0xdb439941e982ca 0x39ec4228aaf01de 0x7a46f987df0722 0x79c382863b069e) (w 0xd62077c39f11ca 0x95a0f3c7050fea 0x9ec38f8323025a 0x2f6426186ff0e76))) (q (q (w 0x126c0f3878b0fbe 0x2d441e98999155a 0x444272849909d6 0x1c1408c891302ca) (w 0x196470280ef1182 0x1dc4fa88e50cd2 0x1614119839f0cce 0x13a077c0b90c76)) (q (w 0x4b45c1825b064a 0x1bfc3c587470e3e 0x266424d81e704f6 0x1d4382863b0466) (w 0x2de44f18b30809f 0x212441987f715ba 0x130c0dd804f1086 0x464382856117b2)))))) (q (q (q (q (q (w 0x13e119863b09ba 0x211435c8b7901a1 0x1f743ef88330fea 0x1c1426e863b009e) (w 0x27d42c28659009f 0x125c05c839f00ee 0x1d633388e501de 0x22ac03a8bcf1445)) (q (w 0x189426e8caf0e0a 0x161447286590c3e 0x18ec333807713ea 0x125c02740758172) (w 0x1dc03a88e2809f 0x2e630788b280eb 0x130c3ef884515fd 0x1614472865900e6))) (q (q (w 0x199c03b807511c2 0x216c1b08e7a81a3 0x1614472866910aa 0x1d403b88e113ea) (w 0x1dc18280d10cce 0x346335866700ea 0x1dc1678e0518f1 0x3be2c2866711ca)) (q (w 0x188c088c2d900b9 0x132c03b866b0c4a 0x2a7c44440d181a2 0x20cc07780d109ba) (w 0x16144728a171086 0x3be333807713ea 0x21fc119863b0001 0x199c4fa858501a2)))) (q (q (q (w 0x603a807701de 0x416788210551 0x19a407788b50ace 0x1dc03a88e111ca) (w 0x37c73d40018cce 0x1d4470800111b2 0x199c472807713ea 0x952000c6690cd6)) (q (w 0x5dc2d0407592de 0x1de32d8297052a 0x1192068c3891d7d 0x9a06fc48d0b96) (w 0x3d22068c24701a2 0x18c1ae40ef8ce2 0x12ea096c6551a66 0x1232096c12d0aaa))) (q (q (w 0x2423282e108ea 0x157c0b581630032 0x18d425d80630726 0x59616783470686) (w 0x6ee16784e90806 0x8420f3c52f0b71 0x4b20e6c1cd039e 0xb3c31a834700c6)) (q (w 0xd0c36b812d92ea 0x1aa462141cf859e 0x2e2c65d8d1c83d3 0x25d41a2812c8457) (w 0x594096c2cf0686 0x34740b1855c82cb 0x95616786350c5a 0x367212bcc3b0975))))) (q (q (q (q (w 0x12c425942598e62 0x5a454082d112be 0x63e0c78b8e82d3 0x22e412dcbdf1135) (w 0xb34381827b90be 0x18ec44489a905a6 0x4344868311c6 0x1e4a13fc6350b0e)) (q (w 0x98425d8cfd1506 0x277c12a8eef04d2 0x1a14749851f0996 0x416786dd0e2a) (w 0x36d43c942618c6a 0x18d420184b10aaa 0x222436e87151d26 0xb3c26585870c76))) (q (q (w 0x18ec4448ed904c2 0x76c2e742618b0e 0x10040b1874917f6 0xb3c31a85570ab2) (w 0x1c5474982610a3e 0x3b6431d88890dba 0x9fc47185870002 0x96e12d885e83b7)) (q (w 0x46c00582b116d5 0x25f4036885f0986 0x8fc1fa82cb0dda 0x161c301825b1d26) (w 0x147c16784cb0002 0x3b6444488751172 0x238c31d81db11ca 0x76e4718bcb04fe)))) (q (q (q (w 0x2c745a1862b0b75 0x15f418980530026 0x431a85d7003e 0xb346248d1d0a3e) (w 0xec42784261859e 0xb847b9800912d2 0x12fc261840b00da 0x180c3f388450fbe)) (q (w 0x144c00082cf0c6a 0x4d447282cd1892 0x3b64444826184c2 0x18ec2c3843103b6) (w 0x37f476d41db91c6 0x3c9c0068ab702d2 0x161c44482698002 0x221213fc2cf0c76))) (q (q (w 0x1f7c40f84bf11de 0x2974283887b0fea 0x3c9c427811b0c06 0x21fc26e82cf0002) (w 0x238c13f8bcb0c76 0xe7466e427f83b6 0x3c9c13f816905a2 0x76e167800103b6)) (q (w 0x188c13fc18f1a39 0x78633881e0850f 0x76e47181db1c6d 0x26a447282d30671) (w 0x18d4015868912b6 0x19c45585870002 0x183c0f9889a853f 0x23940ad88b911ae))))))))) (q (q (q (q (q (q (q (q (w 0x3416884050e1a 0xa7c265858913b6 0x40c982cf119e 0x7ce23581db0b0e) (w 0x104534830d00e9 0x22ac2ac84b70296 0x22a447d86c10d86 0x23946e484011ae6)) (q (w 0x180c0158683137e 0x147c16780010c6a 0x3724058878280eb 0x259401f88ab11ca) (w 0xa3420084b111f6 0x2d5c0aa819b0512 0x180c16d81e100ea 0xb3c0008d0b0c6a))) (q (q (w 0x1d61d2801f0a3e 0xa264558b6110bd 0x128c425872903d2 0x2d5c47281550dbe) (w 0xc8434487030e1a 0xe9400f88b900ea 0x6c76c88890a3e 0x7cc31a86030c0a)) (q (w 0xb3c0ed85870002 0x1a9419c88e480eb 0xcfc21386d51156 0x2d5c0aa8403095a) (w 0x275c3418ed90a3e 0x18d403a89530e26 0x76c2c3800103e6 0x30b445c4075859e)))) (q (q (q (w 0x37c417141e98002 0x3704710428d9112 0xa7e00084fd004e 0x17f4146c28d1155) (w 0x18d4352870d1432 0x1d40008c2d059e 0x17f215fc1db03e6 0x18d450c828d0d52)) (q (w 0x40f98075185a 0xb8a16cc2cf03b6 0x166c43d42e39c2e 0x76c61682e2860b) (w 0x7a418281f30002 0x239416780011e4e 0x76c0f98075057e 0x100468e831a8627))) (q (q (w 0x14842de8557189e 0x74a18ec2cf0c6a 0x3cbc0a741d39b9e 0x1b7c0c882c5108a) (w 0x181418e801f0626 0x3c9c00684310c06 0x30b415f8dc911ca 0x161c00081f300ea)) (q (w 0x5e2189c2cf03b6 0x207c46b851f093a 0xa3416786351e46 0x180c3dd88450fbe) (w 0xafc6e488e503d2 0x40f98075185a 0xc8e18988ab03b6 0xa3440f8f5f11ad))))) (q (q (q (q (w 0x1643ef84b70cfe 0x100436f8019108a 0x7c0b3815f0806 0x1a9c36185590aae) (w 0x181419186270c52 0x372447286350c06 0x7cc03a8c2d057e 0xb3c0ed85870002)) (q (w 0x3cba16cc31305b2 0x83628f8a1b041a 0xa3440f82c511ae 0x29a442287df001a) (w 0x7a416c85bd003e 0x30b47938dc90c06 0xc4c45581f300ea 0x161c00082bf11ca))) (q (q (w 0xba03ac2cf03b6 0x159417581cf0cfe 0x18ac35386a51722 0x6ec20184010c4e) (w 0xd0c096816500ce 0x10c4167863500ea 0xbe0f981db0b0e 0xb3c1a1812d0375)) (q (w 0x157413584ba80eb 0xb3c31a81a90806 0x100468e8d80825b 0x18d42ac855702c6) (w 0xeb468e4165859e 0x4ec26341bb8922 0x3bbc2ae8975154e 0x4ee16786350aae)))) (q (q (q (w 0x6ea0e7c1e11151 0x26e436f41bb8a3e 0x102c381870d11ca 0x4ec1d982e10daa) (w 0x7c0dd86330976 0x15742e385bd154e 0x180c30285571dde 0x147c16780010c6a)) (q (w 0x310c146413b8862 0x4ec20081cf0002 0x10c403a82cf0a3e 0x6ec38989dc8377) (w 0x100c28f86351e6e 0xb6a0ddc2cf0276 0x1a242ac871302ce 0x2a9c25689750d06))) (q (q (w 0x431a81bb09de 0x10040e7843100ea 0x59e167851f0276 0x2fec05480231b4d) (w 0x2a9c36481610072 0x1a0c09584010a3e 0x3c9c00786350996 0x37fc79b4039859e)) (q (w 0x18cc0b384cb0072 0x73c20180010c6a 0xb3c28f813b0802 0x2a610f889a8073) (w 0x156400f86cb115e 0x23943818713053a 0x1a240bb813706be 0xa1c09f802b0d06)))))) (q (q (q (q (q (w 0x18c468e84a30a86 0x4ec20081cf0072 0x1824302851f00ea 0x421882cf0c6a) (w 0x4ee182887e8073 0x3d20b0c27f059d 0x18d434486830e26 0x36bc44a40f582c2)) (q (w 0x21143cb835482c3 0xb4c4558b2102cf 0x1c0c38980f500ce 0xac341868911ca) (w 0x3d600086350c06 0x6ee44d85711171 0x7a603381db9156 0x3de20f9c03908d6))) (q (q (w 0x220c42c816100e6 0x18fc57c884e843f 0x87e3048603043e 0x9fe44a863f10f5) (w 0x2fd40c9829d043e 0x132c2a1817703e6 0xb3c01c800101ea 0x5ca07ac2cf03c2)) (q (w 0xe423541f3801a 0x2234245815c857f 0x358c6b0800d0e1a 0xafc03383f7080a) (w 0x416781b112a6 0x7a207ac0f50072 0x3d600080f50326 0xafe714840b1371)))) (q (q (q (w 0x4ec31f80b910b1 0x9fc386871311ca 0x7d463282da8173 0x2a9c19f821f03f2) (w 0x18d465186d309da 0x7d614e827f059e 0x2a9c10f81f718c9 0x6fa0fcc27f059e)) (q (w 0x5dc10f41bf990e 0x7e436a81fd037e 0x9fc16d818f1dee 0x1a1400681f5053a) (w 0x11aa0dfc0b90c6a 0xf1401cc03901ea 0x21dc31d886481eb 0x1da413188ea83eb))) (q (q (w 0x7e616786350c66 0x17ac47288a10151 0x7f42e88d4d0bae 0x100c2558db504ea) (w 0x150c12a813702ee 0xb340fc86311a3a 0x1a244d48703053a 0x18d430486050d06)) (q (w 0x147c0b280390862 0x2a616780f50002 0x7e616784a304a9 0x87e16781690671) (w 0x17ac1998f130b75 0x33f410f88e5026a 0x3bbc2ae82650976 0x24f43b488ab0802))))) (q (q (q (q (w 0x7e43198f0d09fe 0x147c0b280a90996 0x421882cf0c6a 0xe471c40a981ea) (w 0x164471c40398152 0x40a381e88153 0xfdc1fa8d1c81eb 0x51c28a80f502cb)) (q (w 0x16541678591001e 0x225207ac0010072 0x7a642c886f1322 0x22ac0f486370191) (w 0x3d471c40c991ca 0x347207ac0390b22 0x7a603082a31aae 0x262a0fcc009096d))) (q (q (w 0xb3a10fc38b1e5a 0x38e212ac0f50996 0x9540b281db00ce 0xb3c01c85910b2a) (w 0x37c23b899683b7 0x241a06fc1e708ca 0x32406f85cb0bd6 0x9cc0d483271942)) (q (w 0x128425289a704e2 0x24bc1658c4d0946 0x59408e80010c6a 0x17ac34640df859e) (w 0x6a407f86fa83cf 0x3d9414f83fd070a 0x1da400085730bea 0x1bdc20d84fc81ff)))) (q (q (q (w 0x32a407f8b590676 0x47433d80011a72 0x1da434085910b2a 0x269c0fb8aa681ff) (w 0x3244f2811d8246 0x76c06f824101fe 0x1a0433d859502ca 0xb3c07a82550b22)) (q (w 0x164423580390862 0x181c3a740398072 0x3d600b8e7c81bf 0xeaa07fcd1d0975) (w 0x181418780b30b3a 0x18d44bb40b38c12 0x334c53541a9859e 0x4628870d053e))) (q (q (w 0x9563a788d683b7 0x7c01c802f0c0e 0x1c34167813304c7 0x351c365868284cb) (w 0x9fe00082cf0c6a 0x3052051c0390145 0x379c2dc8b47063a 0x6c051429f8a42)) (q (w 0x99447286031c52 0x1a0c38986050e06 0x155a051c6350002 0x34bc20184b50c5a) (w 0x6c439488b90512 0x348c44480a31096 0x1c0c38986cd053e 0xe431a86050d06))))))) (q (q (q (q (q (q (w 0xb3c47280750002 0x28e13f82650862 0xcdc201822b0969 0xb3c31a82891a5e) (w 0x212c39488b90036 0x18146608dc91a46 0x8ae444827f11ca 0x1ca445c801b0511)) (q (w 0x34bc6e480ed1096 0x222411584ed067e 0x239403a80390c06 0x8ae1328431059e) (w 0x1e8c23788a105d1 0x34bc16588431156 0x175c0e38bbb0dbe 0x16e4381867d0806))) (q (q (w 0x35146f38b650b62 0x165c11585210266 0x180c302827f0146 0x239403a80010c12) (w 0xc2c1328431059e 0x19ec0998d928147 0xbc6c9422b859e 0xa7a151c03904ff)) (q (w 0x28c11582a30b7a 0x10c40008039005e 0xb8c44440a384ca 0x75c1708d1d075e) (w 0x16c42dc8aa70902 0x14842de844f06c6 0x1c4c16780750c6a 0x9940518d930352)))) (q (q (q (w 0x1d601c802f0862 0x438989d70239 0x4766f1839a8147 0x23941ad86051cf5) (w 0xdc445587030e1a 0x11ac45c88d700ce 0x98c6a280750072 0xb4c0f44075859e)) (q (w 0x1bcc24241a98996 0x27420ebcd6f0de2 0x18dc46c41e98002 0x18dc42c422b9196) (w 0x56c40588d684c7 0x99601c86090c0e 0xe40068edb10e9 0x38e413282790036))) (q (q (w 0x99603a83c500ea 0xa7e004890d19d5 0x148c2008a7f0bdd 0x114a151c2cf0c6a) (w 0x154410185530062 0x1a241518d73075e 0xb3c68e80010c6a 0xe9c1e880988063)) (q (w 0x1f943e28759085a 0x2c2628b970fc2 0x218446c84151116 0xe401786070c06) (w 0x7d4705801b00ea 0x84c75f409980ea 0x75c68182930612 0x11746c980010e22))))) (q (q (q (q (w 0x35fc74980e70032 0x2642a0809f03da 0x1d401784310976 0xebc290841f0062) (w 0x37b40368d1d0c6a 0x46b982031802 0xc600d82cf0072 0xc42a58dab0131)) (q (w 0xebc101806d1bda 0x347400086351ae6 0xf12018c2cf0072 0x4018852314fe) (w 0xc61678d1d00ea 0xf1204cc0df11b1 0xb3c03a8031073a 0xc415d83c48063))) (q (q (w 0x7c04c403180ea 0x4fc77c897c8133 0xd3438a8cbd0716 0x91204fc2bb0492) (w 0x27c06683bd02ee 0x12ac3438d510e06 0x355c1378063094a 0x26470582bb02c6)) (q (w 0x1d401c802f0c0a 0x248c12485250036 0xb3c31a80010062 0x26615d8d5680c7) (w 0x35ba04fc24907e5 0x20a08ec11d0be2 0x47414d8c010ba6 0x26404f82c10692)))) (q (q (q (w 0x100c25584a70032 0x16e474d813f0abe 0x313c51485b11bce 0x248c124806300a2) (w 0xb3c31a80310a4a 0x1d400080390862 0xc6132889b0036 0xe644a86371139)) (q (w 0x18e73d8eab0485 0x26630386050e0a 0xc603a80311c71 0x190a03ac6af1155) (w 0x53411280b30022 0x10cc08d82b106b6 0x21d445c88dd044e 0xb3c24b860302b6))) (q (q (w 0x1aa445586a70d66 0xc43528dc911ca 0x2ce13188608023 0x2aec03ac075003d) (w 0x1644130411d8fce 0x47442287df1bf2 0x189c3158ec30862 0xf146dd8e390062)) (q (w 0x56c56288b8823b 0xd9c2f0411d823a 0x1a9c354801f1156 0x53601886030c0a) (w 0x211455d80750dbd 0x4744308a230fbe 0x180c302814d1b76 0x2fc203ac89b0062)))))) (q (q (q (q (q (w 0x536039811d8fbe 0x132c31586290221 0x1d600d80748223 0x14cc2c889530021) (w 0x187c03a83c508d6 0x16547af40118062 0x1d400881d7858a 0x1b7413f40118062)) (q (w 0xc41e281ed8d4e 0x7b401840118022 0x48c0db820683db 0x6de15d85350e26) (w 0x38e4471809910e5 0x7b40088075005e 0x1814031822a83db 0x118c09640638c0e))) (q (q (w 0x2c7412c826d0aca 0x1c540b58ceb1bda 0x3b0c28e890d0406 0xbc31a80631892) (w 0x187c31586290c4e 0xca415d86dd0062 0x7b47498703059e 0x364a031c0750022)) (q (w 0xc401780630d4e 0x1f7c04840638dba 0x2442283ed02d7 0x7c1388c1b0962) (w 0x18d430186a70d8a 0x18ac31486270862 0xca41fa82bb0062 0x1c0c16789a900c6)))) (q (q (q (w 0x7b603a80111d26 0x9c6ad80fb0785 0x106c0ce841706fa 0x12c400483ed07f6) (w 0xb3c31a8dd5086a 0x18ac31486270862 0xc40eb82bb0c3e 0x4b471c41f587ea)) (q (w 0x18a431382cf095e 0x30ec09642078062 0x7d41038cdf0aca 0xfd40f68715163a) (w 0xb3c19489a91d26 0x1b7431586290c4e 0x18c0eb80110576 0x2a4096c03100ea))) (q (q (w 0x1d4c50440a980c6 0x21140ad88751172 0x1a1c28d87031836 0xfec2bb83ed0962) (w 0xfd440a80410012 0x2a4353801f0156 0x18c0eb812d0b22 0x180c03a80110576)) (q (w 0x189c21882cf0c6a 0xc430f862b0c52 0xbc303837e8023 0x26a43528e390b22) (w 0x263c3768b7502ee 0x18e018801111ca 0x151403181110f25 0x239435686a5059e))))) (q (q (q (q (w 0x1e4a031c0310022 0xb3c03184cb0d4a 0x4447280310d5a 0x180c53d89b280eb) (w 0x1cc42f40a98c0e 0x164400f88d70152 0x132c01886ab005e 0x239409a82cf00c6)) (q (w 0x23943528e390022 0x18e03a80310022 0x164400f80df112d 0x1a9401780630072) (w 0x1d409a80310d56 0x330a01cc01111ca 0x22e40a582b10236 0x1374373851d0e06))) (q (q (w 0x18d446785910642 0xc430f862b005e 0xe415d801111ca 0x37c46b86370016) (w 0x4447286ab003e 0x1a94471802f0062 0x56c018801111ca 0x1c2c2ad402f90ea)) (q (w 0xe631b84dd1166 0x189c0178ec31c71 0x4447286a50c56 0x239435283c50062) (w 0x6ca008c0310022 0x1562017cb810806 0x61a018c51f075a 0xb2031c6ff0ede)))) (q (q (q (w 0x13f2016c47b08fe 0x2efa03ac0250042 0x3d9462240a98482 0x37e09985e68157) (w 0x2d5a088ca57103d 0x4b6000851f0b22 0x4ce352838103d1 0x24b2085c10b1805)) (q (w 0x67c65481550946 0x2adc69c812d08da 0x4d44a6851f0002 0x4b632385910dce) (w 0x29bc75383db02a9 0x191c09686f506ae 0x4d428f8001156e 0x42c545412d8b22))) (q (q (w 0x61e08d8a4a8217 0x57c2008c450595 0x56402885590aae 0x148432380010b2e) (w 0x3d7c79881f282bf 0x165432482c50a6e 0x175c0f8801e8367 0x144435c41ed8002)) (q (w 0x66c0ef8c7e83e3 0x149c06282cb0b8a 0x91c03386a90002 0xdd42808d66818b) (w 0x7ce00082c11302 0x7d641289591cb1 0x25ac773856d14b1 0x13f2103c7110002)))))))) (q (q (q (q (q (w 0x16646018385005a 0x1c443558135040e 0xe0c369402d81e2 0x186431684b6844b) (w 0x34bc0638986844f 0x31e2768aa70d52 0x3d52124c6ad0bed 0x1bc414842618d5a)) (q (w 0x3426580a10392 0x35640ca84471e5e 0x4020e4c595058a 0x353c0cf426381b2) (w 0x1fbc2dd8d4319ea 0x29bc5748cef0b62 0x17ac6bd8f4106ae 0x191c35580010b22))) (q (q (w 0x16445b4419f8a42 0x192479980010a3e 0x841c78ebe84cb 0x4380426d8d5a) (w 0xc543ee407580ea 0x226c4448a2304df 0x2d9c1e3427f90be 0x26e005809a8547)) (q (w 0x682169c38b163d 0x84c7a642d9826e 0xba622185b485c7 0xbae2eb81130521) (w 0xc16220843b1b65 0x5ca187c42b0565 0x5ce16a859519ee 0x34c0bd8c070359)))) (q (q (q (w 0x2744fe806f00e2 0x1d443df84510136 0x2c61f87f10ee6 0x1be08d85890562) (w 0x1c6354832d03e5 0x2c9204dc0dd0251 0x229a069c59907fe 0x5ee42b885909b2)) (q (w 0x7ce03385711155 0x335a189c663114d 0x98429d89810906 0x296438880010582) (w 0x18e429082bc863b 0x20dc65a42bd89c6 0x293435a43238fa6 0x1f4c15c4325803e))) (q (q (w 0x2392199c8450653 0x1f4c154433999f2 0x1c1427186390572 0x20cc65a42a991ca) (w 0x18e419142b99086 0x2392191c8e509c6 0x175c1ab840b18ba 0x1acc4fa8ab30dbe)) (q (w 0xcee15488e50e0a 0x7643f682cd077d 0x155c2af85b30b2e 0x14840288eb50d5e) (w 0x191c72482211bca 0x23946d086df0bae 0x2fa424c804107de 0x138c31c83230676))))) (q (q (q (q (w 0xaa438286b313ea 0x239431c82b911ca 0x289c467422189c6 0x3432154c4e311ae) (w 0x27d41548597057a 0x235411082bb0d66 0x20cc0f842a991ca 0x18e442288430542)) (q (w 0x1c1435989f509c6 0x7c624b822111ca 0x5dc04a814b135d 0x160c65c800b187e) (w 0x21d45588b75071a 0xd4c46b801b02b6 0xaa476c81f11c12 0x138c31c800111aa))) (q (q (w 0x1c14359849713ea 0x25611082bb11ca 0xd4c653888f12f9 0x6c37183f5099a) (w 0xaec11f88e513de 0x884472870513ea 0xae424b86b3012a 0x52e47284e30c72)) (q (w 0x358c2ca83b1056d 0x2540a58f5309ce 0x25611080010d66 0x127a0a5c0cf0d11) (w 0x2b1c41b81f18fa6 0x239438280950c72 0x52e145814a812b 0x38240f8c1f11089)))) (q (w 0x192c24f422186a6 0x25419c88370fa6 0x3cc23887ac812b 0x1b7c24d84cf09a2) (w 0x3ce4ab87a70dc6 0x137c30b8ce51751 0xe041608711019a 0xcd8002))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,247),(1,89620802142363),(2,954870335467094165),(4,959373385405841557),(8,958539),(13,153),(14,42540427918920108436818133118082154648),(15,1917039),(20,13020446739),(21,1148557009711071448),(22,9408897948861582450856),(23,71032841470518058638786729),(24,609140252511311752543447040163),(25,106663500800149),(26,116011497177237),(27,5192928284428645743147011588710583),(28,8412580057467339989017),(29,116011497177239),(30,116011497177243),(31,63475763668198435427893396),(34,9445872510601206079675),(35,56221692196621906728632436),(37,77078356106904328266588341),(38,66799940656189649328455816),(39,4320467720131217686861679834865688),(40,130307900358885),(41,74357940975877835846017205),(42,959373384130699413),(43,75566940623001154625929367),(44,959373384130732181),(45,1148547663124029642),(46,959366788336124057),(49,23576045938032805247467550),(50,569516498260999970951791042613),(51,16980074677),(52,873801142920011931),(55,316943783623506049222958194713),(56,1153060605781303479),(58,1148555359906414767),(59,334868425006228210574682942278408378048613),(60,127007888679065),(61,873787398823288983),(62,1148534466165514392),(64,873798943896756375),(65,89620802109591),(66,107214598766743),(68,5071211541165391997219712259211426),(70,74357940975879485113516219),(71,7822284280647967375512),(72,22952861823),(73,623985859952658711299098132536),(74,17046675541),(76,55315034540749847605870695),(77,105563922038933),(79,9076626847212990914712),(81,9335178531510299402421),(82,138551351476376),(83,16980074548),(84,9224241336049013792938),(85,909835989534859443),(86,864791195288797241),(89,1135032460624437272),(91,4722938507096892891161),(92,77682818989662004187431029),(93,66497967581804913314971796),(95,873801142919995547),(96,1058448729051619482),(97,107212988186779),(98,626468692793727478442363379880),(99,76472712510875411835805852),(100,628949710696161968495841706101),(102,140202229637303),(103,1777876),(104,619040749404038425371928182938),(105,191585238111965659419807370766971095323355681821982888),(106,140203504623791),(111,1153060609204248805),(118,14094177265705724928118),(119,1071983720276615337),(120,140203504943297),(121,8376952117346093252234388244480054),(122,16913244333),(123,292766414929125401),(124,10805797016),(127,9003002016999425720468),(128,10470252695),(133,633902378359595184929535484130),(136,70375657046048),(137,680113921000947822),(138,16913006772),(139,12819284021),(140,21104030036379033118548377570329944114),(142,28253872150),(144,12544821914597103698022),(145,1139516820744962200),(146,9445881512852389896375),(149,1108013065977733273),(150,9445881510653232668865),(151,8458651206667466351385155134341155),(153,77380661434353223074324663),(154,140203303379125),(157,7084369478402897338420),(158,1585350640308813889),(160,631424986902352946211235348643),(163,1139545960152047797),(165,74357940962359339107410087),(166,231455720923161),(167,3449062),(169,9408979019155050914018),(170,604184865318429929681886445735),(172,140203505017001),(173,24),(174,71939646596757716448125064),(175,77078245430941285472493737),(176,1540356429101334628),(178,619039843521447547234048868504),(179,1724984222614224955),(180,1040457422299635881),(181,28254462079),(182,40878710352803456243501418456175509672),(185,636371004071352799089283842184),(188,1099008066954502340),(189,564564736590932683140601626648),(190,623997346445266223230250295493),(191,8671005668466027520170),(192,531481384569872409),(193,3800380596242677555223),(194,210015311880302),(195,316950433490448329659688386585),(197,38552297681425853346640671862313779362),(199,1108013067185496227),(200,1107988324952694953),(201,1139545961225789621),(203,1148518522038804630),(207,9408897950513266147496),(209,1098977826223448212),(210,574473698252265855907775398024),(212,125908377051289),(213,139103590588597),(216,1108013065977651353),(217,69823878757409784419655832),(218,1144028117692047542),(219,626472017819369271591794286744),(220,75566497675943613354492063),(221,12886392891),(223,344407298688905240146381350263802689683573),(224,927847638929727662),(225,633902378359595169533687972022),(228,77682892790171088945864873),(229,65289078637663483025604744),(230,32341643664036842998800407),(231,626473226302458039396640243895),(232,619041959399953867500881748130),(233,619041353202865443284259807396),(234,140203236221103),(235,138004212932777),(237,9408979025752254890190),(240,1044962121438879927),(243,631420452950751891107704324258),(244,9445881521098928734398),(245,139653682086056),(246,140754602672239),(248,25704169557),(249,139100368150583),(250,309517352424397423388507152425),(252,604181238061297200780279193762),(256,8523224525002509721750),(257,609136019352261012152649007254),(259,140200686084277),(260,38388006990243397802205209),(261,77078245480483631293259931),(262,4990047236500454897061466631118984),(263,12819284148),(264,2877989338365145849879),(266,9224218816401005469850),(268,2832534963458777038849319417614613948122153130),(271,631423775910268285355168153752),(272,69520282094795644789014613),(274,633901773896676369865668985020),(275,1022438076189417620),(276,121510263480489),(277,1135033565236338790),(283,75565464631252238319632554),(286,75566571647587285265301674),(289,57181517660198),(290,76775423657653739891523622),(292,1153061707843354811),(293,115461713797001428335509614),(295,633901773416957429610569990296),(297,1153055660529459353),(298,126451220021346),(299,73753219712565500490260628),(300,73752924524118577769783452),(301,819738703656099905),(302,340323245631306123408904614003170975383706),(303,1153055660596273335),(304,1153061707239088311),(305,12684845207),(306,619039843558341050225277698216),(308,8560320691626841645225),(310,77077654918930103683768474),(311,188574633254965),(315,105014300475547),(317,864791194214858877),(319,819754098429501499),(322,302093036513287634981631705113),(323,1044962121438879913),(324,11806753960276211015733),(326,105565600006324),(328,855785096552431766),(332,604181238061297200780279038105),(335,4665481626611654494922750465073301),(337,633883637795502614265554337952),(338,302093036734689103409752481833),(339,1261043633482833940),(341,5132053815495553325479332152828057),(345,11437553315291949621270),(351,60151143895277615358886006),(353,57181517684774),(357,9224480046622218535074),(359,1736821),(361,9408911463508352622755),(364,1035923583082487973),(367,7748737161792435835264967901683771),(368,1031441426213814467),(369,100067035119783),(370,5071211541165318232761415692075175),(371,140204713033918),(372,71939794188732402624905386),(373,591792769544069535412559798394),(383,855787295844155546),(386,589330491430671606212604772547),(391,4722938472461672833046),(393,36876037982439519600173106),(394,229256563482677),(396,609140252474404743700266131643),(397,74357940975877835846074555),(398,140200686084279),(399,344406634034352433210123513855609042067639),(400,140752992379064),(402,579394628697821648540157247580),(404,231462499418197),(405,112163139592379),(409,210571778490453),(414,9445872513899807908021),(419,1139536614102032565),(421,140751784042649),(423,576530579479912527),(426,1396221449816178747),(427,130857387729094),(431,626473226745197914863787475112),(433,628949106528620769134520156362),(436,38690312250159191873568847),(437,14093889002893308551199),(440,1153060608600088757),(444,1153056759906476201),(446,113262651236535),(447,126450817318950),(456,70377133629472),(457,1031449123533267093),(458,31905244877673124772532323586115797084),(459,130307833233565),(460,1040435979809480854),(464,105563317854263),(466,9335110974768318029992),(467,180326886924296),(468,1139516821349032104),(476,869297544702107805),(482,16912908405),(486,9224435015573143109795),(490,8006846301925039898773),(504,5071211541165391938671268708393109),(506,1040432131384565912),(507,619039843521447562077590167720),(508,69823066997088299727077529),(509,9076676386809898647704),(511,633902378359595184929468006583),(514,1153056760107802793),(516,130307430449349),(519,9076852032693327028405),(521,1477237859295027208),(523,74356538834153958014361750),(530,15385134061507276718130),(531,1153060608197492923),(532,9445872510601206137019),(535,12215287870),(539,340323245631301170742163653122603856634007),(540,1108011416911618217),(547,127008090022057),(549,108203214755541699262988335),(560,6862999535720447598708),(564,8670839013837727244442),(565,15302295669),(569,126456723071040),(572,75566645434563580304875690),(579,77380587606845081278644392),(585,7010605014608973611157),(586,1153055660529090729),(589,14093889002893577469999),(590,75566313352632909486923959),(591,22818488405),(596,140751985377459),(606,9408695264337355686042),(608,51512574883901990418946324503728676889),(624,59485346393230877947219054968655036434),(633,12886376573),(634,139654017663206),(636,9076856557184413384862),(637,2080991),(642,5111786248175313583494465213104277),(653,139102718009527),(654,73753035317167513018892452),(660,1148524020133961894),(668,1058472918307455145),(669,9076667381809868628134),(670,75566645434563581378683050),(671,108203214755541699464314918),(672,70428378623756191166537896),(673,1108013067185840294),(675,15906660549),(676,70377267511318),(678,227057540743194),(679,1058472918575931561),(685,576517383326801945),(690,71335183677961896317067420),(693,75566645434563581378576554),(696,4362559543),(700,92367500042295),(703,8707921670211926048931),(709,25704579127),(711,14131232864746823540791),(713,9076838541686392299686),(730,1071986469458493610),(731,1148557009576534203),(735,569498361975358789462149349431),(736,633901773896676367116420161729),(740,1035953272848670804),(742,9335124487216333217962),(748,7748459894053642675221892753735798),(749,7084121746334504411161),(750,2801719),(751,3137591),(753,21270183535844287518604845882366173204),(756,15436906595),(764,38690312182605197462782014),(765,1396149973036736537),(766,77380587633871626845200571),(767,628947897529000667961380946118),(773,1720445434923434046),(774,1270046982970499095),(775,69823350890521),(777,15938536383718563266610),(781,77380587534774289812488357),(826,25569050646),(827,589329887152247247434874732706),(848,35667591805197351433756722),(871,75566497806546353012359327),(899,38388006990271437563502651),(909,216058464321554),(916,3547457),(917,210565067677728),(923,1148521271623344298),(924,213860246470686),(926,8539196535569588030687157965742130),(928,15532708014096953131058),(930,73752592523266994365243547),(932,9076843046387410550950),(935,60480119693410),(940,3547417),(941,155585995964444),(946,229256362278938),(951,3252519),(956,3481897),(959,3137857),(960,3514715),(962,113262516986039),(965,3449141),(967,2892085),(969,1135012671697371288),(971,3449143),(974,3547447),(975,98966449619093),(978,126941159077133091793756210),(979,3383643),(983,22952271942),(989,14093889002893308600379),(990,3416411),(994,3481929),(998,12080046131),(1000,4722780860768969990169),(1001,3449173),(1005,3383639),(1007,3449175),(1019,3514721),(1020,11363649248705535975465),(1022,76773431130070602094641211),(1023,3449189),(1024,591805464076872770557117251720),(1027,3449191),(1028,3481959),(1030,3416427),(1032,3481963),(1034,604183654732200676539210416276),(1038,76473634987717077463875762),(1039,2801767),(1041,126035018231867611210604594),(1043,623997346445266223230250221770),(1044,76171551079744411008540867),(1047,76171329619724239862595780),(1049,3416445),(1056,1071985917756334243),(1064,864791196094103609),(1076,316951037953128436900269826073),(1086,102266796671027),(1091,77378373745326615627628704),(1094,1144028117692047546),(1100,9445877019147158691946),(1104,1144019870952112191),(1106,1058449279075770522),(1126,128658297356387),(1128,138553767395445),(1130,15436079223),(1141,73752924578172770226561172),(1142,73751264213560904666824856),(1149,9335160511064274591922),(1151,9335178530961013514428),(1152,139104127639708),(1156,1139541013624758459),(1157,71335072983970160288563362),(1158,8486326532155280474271),(1159,9408938485109069856946),(1160,77380661366775036589334682),(1164,626473226745193409064532934813),(1166,75566018042581648525205658),(1170,76473782570673566584815779),(1171,9445872513900344877259),(1173,74357498236005668038893726),(1176,13355992209000575574058),(1177,1071985917487964323),(1178,131404995608734),(1181,76171551066228664860909738),(1182,9224412494276874133685),(1185,1026937275353989272),(1186,100617462005910),(1187,3137879),(1192,633902378470293668717903184065),(1193,1139545961225789623),(1194,1711438235534524476),(1195,3383679),(1198,3416405),(1202,77078356160943674363625650),(1203,1139545960152047800),(1204,9076667383459068944534),(1206,1153056760107901109),(1209,1153055660529164457),(1212,302093036697795597120659955753),(1214,104465887043734),(1215,5152207463313457604682540257280053),(1216,9076667381809868628118),(1221,1148521271623344282),(1223,140751985369269),(1225,113262516822174),(1226,210565067407392),(1227,9445881521098727342287),(1231,633902378359595177780964761774),(1232,1148524020133961878),(1233,12655015938598263078962),(1238,100617461874751),(1240,71939794188723605458084010),(1246,9335124487216131694765),(1247,5213205735924504865740070982402244),(1252,1153056759034060953),(1254,15302484165),(1259,1153056758832832665),(1260,126459139391593),(1261,15302197353),(1268,70126220802705891154796680),(1271,2080887),(1274,17047715963),(1275,4280126565790041694233),(1276,13134604256868827963460),(1282,93696104744501571624558614),(1288,1711438235534573684),(1292,140752857784489),(1297,22951682073),(1298,93091014622876103306715156),(1301,77380587633871625704145052),(1303,115457101795695841518247991),(1306,3137847),(1308,1585337443753140249),(1309,619042261631404247767808622746),(1311,73752629430267590873817236),(1313,190225914478684),(1315,1612349146919665767),(1319,316951038064047621812947484732),(1324,140203706032315),(1330,14228807843),(1337,74357940975879485113458866),(1342,495453140528414790),(1345,9076856556085707235506),(1346,126951526309466741924593708),(1348,1148552059895161016),(1352,1884279),(1353,140204713033950),(1355,15385116046008651669554),(1357,4501537042519411966002),(1358,576530579479969814),(1359,14020088513049064382517),(1360,1040435980078080169),(1361,75566645434563580237725866),(1363,139103053717676),(1364,1076488965346123938),(1365,188021186420761),(1368,1884231),(1369,17047142519),(1371,1153056759906574505),(1372,71939757254703061325463722),(1373,1720445434923016247),(1374,1153056759906500777),(1375,1108011416911544489),(1376,1058450378654703779),(1379,208915800236148),(1381,9224227824150619938979),(1382,125356406562981),(1383,139104060186811),(1385,14130782491041197883452),(1388,756688303973269527),(1389,9335110951675620638893),(1391,1062978718837366954),(1392,75566645439072129009705165),(1394,9224218816401206755482),(1395,75566018042582198885171357),(1399,1135019818925662388),(1400,96718788228421268288217113),(1401,70126220825230486764150952),(1404,4353683833214512447513),(1406,75566940623006104508981426),(1409,93696437024585678647124006),(1410,131405465313438),(1411,77380587633871627314954444),(1412,5152351081587569096297995543396522),(1413,945855710333045865099784347770),(1415,122607761555607),(1416,8338932739496235008195),(1417,114856586777356175491891292),(1419,633902378359595184929468055738),(1422,7859182271295569412253),(1423,1071985916682657955),(1425,75566940623006104307589283),(1426,42540427933790804557328882583041687732),(1428,75566940623006104307556515),(1433,9335151508813493272732),(1435,14130755464495027208242),(1437,9445840985402270744728),(1438,106663500800151),(1442,77380329352425850321666241),(1449,5111786248175313583494465213120661),(1451,4990076947363703154724292097540262),(1452,1071983720075411622),(1457,9298226471827102138524),(1458,626473226413129483444362313896),(1462,14094177233819820539963),(1463,127243279892103603696345124),(1465,93696104703966975552249878),(1466,104465887043750),(1467,15385134061506269716515),(1477,990910679573102740),(1478,9224227823600260194458),(1486,130307900350620),(1487,122608432717980),(1491,16040845470),(1492,77380661420849020792193182),(1499,93696436785893249061896230),(1500,1062978720179380399),(1509,12885958781),(1510,1035927981934313624),(1520,9372022455321329320094),(1521,619041354937053067384743846050),(1528,22952271894),(1532,210015311880254),(1535,9076653868811560468503),(1536,10403119255),(1537,1153061708111863998),(1538,77078245219249010892988589),(1540,68915708509054978382643348),(1542,8781708652005060698278),(1545,1130506872912519316),(1547,105565801291950),(1548,13826089157),(1551,9224367436838580076701),(1552,767592343199653063989620260905),(1553,954879131560116373),(1560,1148552060901793961),(1561,1148557008704118959),(1562,9335124487216131555484),(1565,15906611389),(1566,3137883),(1567,27716804678),(1568,127007888580761),(1570,13020651699),(1572,1044961019980849315),(1573,112162871140533),(1575,1062978718233223331),(1576,9408979023553231634622),(1578,75566866795495213799760050),(1581,619027450555939877247706792103),(1584,125359560949957),(1588,75566940623002805906923683),(1592,9445881521098123124919),(1594,9408708773487305867414),(1595,574473093789347045242760929416),(1597,1026915284316119205),(1602,12655042965144433754204),(1605,878300893853974677),(1609,93696104703966975753502742),(1610,604178819028922218022444490904),(1612,65592047962335586729246868),(1622,631424986902334930163458261091),(1630,1148520721666203814),(1631,89464347867010257324900377),(1635,8449563650047194980504),(1639,186923755470933),(1644,619039539887923000384047759510),(1649,314473646569938915446151954482),(1653,107212988154007),(1657,1523835),(1661,140203773485214),(1664,1917051),(1667,105561639608375),(1668,139650862145591),(1669,864790095777169465),(1671,9371999958216395956328),(1672,1067477920552427668),(1677,1026924630970245282),(1678,14295916706),(1680,125356406186101),(1681,14094366441079330300026),(1683,9408879925118163730598),(1687,139101912670395),(1688,76473265985269513026232484),(1694,77380587633871624093409451),(1695,1711438235534573628),(1698,139103993241793),(1703,1148548761762881719),(1706,1148544910854889647),(1707,1031425481885638804),(1709,97318457376933),(1711,70124781916130796891324552),(1712,1040432131384615062),(1714,131407411994782),(1715,9224241334949502181530),(1718,73752592523266994365210775),(1723,860287595661549730),(1724,9076870067985375895718),(1732,9224214307853038772375),(1733,15436529783),(1734,17047535735),(1735,17046708349),(1736,128658296529000),(1737,139653682085992),(1744,139653413257335),(1745,140201558532283),(1746,17047715969),(1747,13826056389),(1748,604183655064251078714504528020),(1750,115457101795695841317281854),(1753,8781650092016168157382),(1757,16912490623),(1764,17047224449),(1766,8707921672961711890605),(1770,9002880406064584867988),(1777,139654017630367),(1778,1720477324451774591),(1779,9224435015574619766959),(1781,7822284278442500808763),(1782,106663500767381),(1785,188031925125204),(1788,188031924879512),(1795,16913006721),(1796,14094348370605660651582),(1798,1135037413527888044),(1799,75566866592809039366037652),(1801,1058450378587398298),(1802,8486367065098930667583),(1806,115461049885321873817813110),(1807,1135023666545197208),(1808,1153061709118423230),(1812,115459500142646900101693558),(1813,954863186761711669),(1818,623990695434549228134175080540),(1820,16913301621),(1823,1612349146718330918),(1834,873798943896707223),(1839,71032730672951778725888163),(1840,126456052408487),(1845,131407344877727),(1846,105565196361787),(1847,1035953270701187124),(1850,69290958643848675800669308999021953125),(1851,5071211538445124444651609642148008),(1853,576530579479912510),(1860,9298226494917047722164),(1865,140753059111093),(1867,67103537305263849730162838),(1882,945857221305749330170846593142),(1883,609136019573621941037566279830),(1884,842273746974982294),(1886,855786745887121574),(1887,619040748813742612264443461786),(1889,1031448571629945001),(1892,138554371817629),(1893,77078097640791172657258659),(1898,1026924630970269861),(1900,15436415081),(1901,8486533698288767803528),(1902,7822284278447064383545),(1906,138554371768477),(1914,864774695634264087),(1915,1067478468093321378),(1920,9076843046387410657446),(1923,139102986444987),(1924,1139544861647052969),(1925,1139537712271311035),(1928,70126147164355531113824418),(1932,1878071421747232860),(1936,9224444022774008684714),(1937,125908578394281),(1939,1108011416710095001),(1944,9224471042171541577891),(1945,9224471042171541610659),(1951,631420149132809441467375648930),(1953,4501528025422673436727),(1954,1491063),(1959,130305014243502),(1961,1153056760040693929),(1962,9445881521098123075767),(1966,77682892826165798889537686),(1968,107214598815895),(1970,909835989534924979),(1971,14966964375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1835613 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa860ad8a391171 0xa82154cbcb1e31 0x138c31c82a90fe6 0x25406682a99796) (w 0xade330885a819b 0x33624b80cf0199 0x125c06686b31c3d 0x1f415440cd8036)) (q (w 0x33400d8095092e 0x25613b830680fb 0x7442d88f4f0389 0x1644000816c819b) (w 0x251c3d7416d8a3e 0xaa6475808c83a3 0x77c5608aef0799 0x36c48e42b98d5e))) (q (q (w 0x12dc25c845f09ee 0x8cc5b942bd8a0a 0x19bc5d48c708647 0x51e26681468673) (w 0x42a0e1c1c303b5 0x42e293866d0d56 0x143429f844b00c5 0x347432b81f883b7)) (q (w 0xcee3278b3283f3 0x16cc6f1847d1609 0x95c609433f8b72 0x194c624800904af) (w 0xd0e03e88e28683 0x29ca126c24d1cbd 0x98c14d43458caa 0x85c10d80c10602)))) (q (q (q (w 0xcdc0804217848e 0x86e35483010612 0x105c148867105b1 0xf0c47680fb0042) (w 0x8615a823f06fa 0xee4207810108d1 0x702148c37512d2 0x98c18441c186ee)) (q (w 0x3fa15ac247046e 0x100c2af816304d6 0xce207fc6571896 0xe043878c750212) (w 0x41413642d98d4a 0x51423c884084db 0x1aac297890f0282 0x36400141418bd6))) (q (q (w 0x5165608e13020a 0x5ba063c4ef018d 0x90413a82710592 0x9041a2416f864e) (w 0x1a94387895084e3 0x1a9438785c10c9a 0x265c4cf42c98c9a 0x1a943878c330cda)) (q (w 0x26c40ec8aa68673 0xd121a4c6d9068b 0xd1632780450d92 0x8fc14b8c950405) (w 0x3d541078e20869b 0xd6603386a90e1a 0xd766848279085d 0x276a1b2cd09085d))))) (q (q (q (q (w 0x42c38685058a 0x6cc0ab887486df 0xab46c9884516de 0x222445c815b030a) (w 0x7c4728dc9119e 0xd7444d834b06de 0x1aa421486d50616 0x135c78380670c8a)) (q (w 0x142421187ae855b 0x1ffc3ef87f713f2 0x1b7c08d88451092 0x27bc0ad846b11ba) (w 0x19c00f88cf1172 0x239434d8f071b92 0x3162a780c486bb 0x8145bb80b700c5))) (q (q (w 0xdfc3a7806f0fba 0x235c1b48ab10f5e 0x22e44f7815b0bd2 0x1a6c6e488cf1112) (w 0xd74062806f91ca 0xd6426b8f0700ce 0x1c3401b40b784f2 0x1ba01bc6a90002)) (q (w 0x19141b7806704f2 0x342037c03700e2 0xfac52182151b66 0x31c165853107ce) (w 0x426b86cd09da 0x13ec27a82470d52 0x1c0c70e88430f7a 0x363468088e500de)))) (q (q (q (w 0xf5425d40d1806e 0xb2c1f08205896a 0x85600080070922 0x237204ac0950601) (w 0x1aa404a81c70b3e 0xd6600f8d01048e 0xda6467893111b9 0x210c406801f038e)) (q (w 0x363468088e51c3a 0x1be0378703006e 0xdde38180711b91 0x37ca038c71300e1) (w 0x348c42287df03e2 0x239434d806706ee 0xdf603e88c483e3 0x1524472438391c6))) (q (q (w 0x32f41a9806d0e06 0x6545508201092a 0xe0c32282c5048e 0x1c3421480368403) (w 0x88414a43858c8a 0x88634d82c50002 0xa4c0bb85e906fd 0x1b4000854906a6)) (q (w 0x2afc34485870442 0x191416282470002 0x23141bb88e500ce 0xe0c1148201070a) (w 0x31dc0288436871b 0x6341478adb045a 0x1aa412380a11abe 0xb1412384cd0442)))))) (q (q (q (q (q (w 0x1c403380010322 0x19ec462837711ca 0x19140f88429071a 0xe0c1148201070a) (w 0xcd460b8c768143 0x169c05f830683e3 0xf7c5b242018a5a 0x2f8c14b803b07d2)) (q (w 0x14842de867d0b22 0x31a406f835f103a 0x19c05082470002 0x242418342218d52) (w 0x2312116c6a915be 0x2842cc435f893e 0x24242d8438d8442 0x2a7408385d70606))) (q (q (w 0x1a6c3548c0119d6 0x170c6d9439b80da 0x359414785b107f2 0xfa41cd807f09f2) (w 0x1aa4123803b07ca 0x135c074407f8a4e 0x10c41f484cf007a 0x5419b848f090a)) (q (w 0x24045708018807b 0x2fe442187bd007a 0x26f40e58c23024e 0x15dc1a983891326) (w 0x1fc14b82950aea 0x19ec47284fb0d36 0x4381870d0cfa 0x1c43548067048e)))) (q (q (q (w 0x2840078a650a4e 0x72e3ef87ae807b 0x2fe4606816b1089 0x9c47283770bda) (w 0xe241c3838b0516 0x249c2d8416b86a6 0xa5e3548d2f1212 0xe6e3548ae71455)) (q (w 0x175c2ba8bff1539 0xddc34d839b052e 0x1a1c0b58c0311ca 0x10a42938001099a) (w 0x91c3548c55007a 0x15d414b416b871a 0x149c12382930736 0x384026439d8852))) (q (q (w 0x17b403f82971456 0x9c472837709f6 0xe741c483870716 0xf4214816b058e) (w 0x31542938a65001e 0x2841238001071a 0x7445fc403d8d52 0x24ac0a58f00809b)) (q (w 0x149c01e80010712 0x91c03f82948297 0x5ae163894280ff 0x1b741bb84fb00fe) (w 0x299403380a10002 0x149c2f5815280ff 0x74403f88e483a3 0x1aa41238c550296))))) (q (q (q (q (w 0x2ca203fc03d0442 0xe1c10b414b94ca 0xddc558804c83a3 0x85e1a9838b11ca) (w 0xac01d8de319d5 0xb1c2d584cd0c66 0x85c14d8ebd0436 0x28412381d10342)) (q (w 0x1aa40a5807f007a 0x142c1bf403d8002 0x5dc0d081dd1572 0x3af210dc0a1048e) (w 0x276c033821b02d6 0x52c01e82170142 0x1aa4000822100fe 0x1b41cc8ebe807b))) (q (q (w 0xe2c01b81d50162 0x1d646e484d1012e 0x1f3c3ec87d10f4e 0x136468580490236) (w 0x6c0ad888906be 0x28412388c51172 0x340403886a900ce 0x1fe38682608093)) (q (w 0xf61c1803d0091 0xf4024c6450705 0x25e0e88600807b 0x233a050c69b1539) (w 0x182c42188dd1cea 0x284036897d06a6 0x3d4c0b286af003e 0xa4438a834b06de)))) (q (q (q (w 0x91c00082bb1b1e 0x1acc472803d0c92 0x31520b5c4f30297 0xc920e8c2470d5e) (w 0x239434d84dd13de 0x34740e88d8f1a42 0x5ac160853b0336 0xf432480010296)) (q (w 0x7c6c781128297 0x239434d82c11302 0xf42c881e11506 0x452089c001048e) (w 0x5ae35987151d26 0x5aa08ec11d106d 0x44e0a585910226 0x133a0a5c0011d6d))) (q (q (w 0x1ef426e8ac70022 0x26b4444416b9066 0x2fc454f8e0900da 0x1fc43ef883312ae) (w 0x46c28387f50fe6 0x1c5426e834b10be 0x1a6c01e8dbb1172 0x74608986b311ca)) (q (w 0xc2c5608b3d1acd 0x2bf407988310d72 0xb746c683250d5e 0xf4324824704f2) (w 0xdd41cf88e50d36 0x137400082c11302 0xa4469081131b1e 0xcfa079c00103a2))))))) (q (q (q (q (q (q (w 0x14429082cb03be 0xf412380010d5e 0x239403680a083ab 0x14ec0ea801f1b1e) (w 0x3cc08980011302 0x1212079c1d10582 0x171c11b848f088a 0x34c427a841f0d96)) (q (w 0x1c354842703aa 0x4fc09b819b018e 0x238c0a188fb09f6 0x3cc01e82470002) (w 0x239434d82448227 0x1dc467413793b2 0x10c42dd85d711ae 0xa3c14580b109aa))) (q (q (w 0x24243de8ac1114a 0x4dc75a833f1086 0x6346c6811313b2 0x5dc0cd8143027e) (w 0x239434d82470002 0x3cc47183770d52 0x1b641cb835880ef 0x91c06386a90c92)) (q (w 0x56a089c8cd007a 0xc241a9888915e2 0x1ca4089830b00de 0x3874421884b101a) (w 0x19c472869b048e 0x3cc47183770d52 0x229476a824c80df 0x238c033806f0a5e)))) (q (q (q (w 0x3872037c07701e6 0x40414d41379d6a 0x50e123833705de 0x171429781750499) (w 0x19c32486d90226 0xf412380c70d52 0x1ba089c843101a 0x4dc08980010286)) (q (w 0xddc472869b0cb6 0x22e403b80f311c6 0x235c07988e300e2 0x44e1ae88e280df) (w 0x77c05b8a430459 0x161c3de81131652 0x4dc3c281b11086 0x363427d8293013e))) (q (q (w 0x1924000806f058a 0xddc35488e50d36 0x91c07988e3018e 0x141a037c077007a) (w 0x212433e87f7055a 0x56c36f809f0236 0x73c45c89ef0036 0x1bc062852b003e)) (q (w 0x1aa4472869b0002 0x238c003837700e2 0x1be03b803d01e6 0x27a05bc591039d) (w 0x44e00082c51e4e 0x77c0bf80970b99 0x249405b811303d6 0x1c03b806f0a4a))))) (q (q (q (q (w 0x1aa401e82470002 0x7aa003c0f311c6 0xb2c28f8d1d1506 0xf40008247000e) (w 0x1be07988e30d52 0x5dc46b8ab10add 0x211400688071abe 0xb140c88f270b2e)) (q (w 0x1a6c6c6806f1a46 0x142c1bb807111ca 0x7c35482cb0a3e 0xf40038d1d1506) (w 0x3cc4718001048e 0x7fc0e9822e80df 0xcd435485c503b2 0xf8406884b480ef))) (q (q (w 0x347432480978a62 0xf400082470596 0x21a442640b78d52 0x22244678a2510d6) (w 0xd4c70488450f16 0x30419d814b0616 0x1043cf80591bda 0x2bf403b8aa7096e)) (q (w 0x16640d88d0b016e 0x1924123800102e2 0x1aa403388e50d36 0xf468e837700e2) (w 0x3cc471800700de 0x22d4434885a80ef 0x175c40385691112 0x5dc7048f21108a)))) (q (q (q (w 0x3ae4185835305da 0x1646f6833b0296 0x1c403384b7096a 0x644165850b1a3a) (w 0x2bf416286890b0e 0x19243548001048e 0x318418f40b7807a 0x2da089c4ed0d92)) (q (w 0x2bf408984b700aa 0x34741bb88e50d36 0x1bc35482470596 0x3cc4718d8d000e) (w 0x403b82c50d0e 0x192404b803d0c92 0x91c00382cb1a3a 0x238c354803d0002))) (q (q (w 0x246203bc06f01e6 0x14c40688215066e 0x91c16580670c92 0x25e354803d0002) (w 0x19c000819103e1 0x116c242407180e2 0x9c25d85d7087a 0x2046f680a10182)) (q (w 0x1c4101806d1802 0x34741bb88e51a5e 0x19fc265800d09f6 0x2bf420f80450cf6) (w 0x1aa40008247012e 0x238c003806f0c92 0x1c601e807701e6 0x1b6402c85470975)))))) (q (q (q (q (q (w 0xb2c68e80710676 0x1c037809715fa 0x238c3548001048e 0x1c601e864901e6) (w 0x382442187bd09a1 0x2b6c18383530162 0x135c3668aa703b2 0x91c04b804500e2)) (q (w 0x239434d803d0c92 0x3cc47183770d52 0x1d6a003c06f000e 0x140c065860d0892) (w 0x13443fb8a9d0a0e 0x6144248781099e 0x135c47282dd0d36 0x31400f8aa703ca))) (q (q (w 0xddc037803d000e 0x6ca038c0f311c6 0x132c14c40779882 0xd72040cd1d0c92) (w 0xf403b89db018a 0x1c037807100ce 0x1b3a003c0f311c6 0x17d45d38f670732)) (q (w 0xb9c03f8385008a 0x1ab401e86490e1a 0x20441b4406f8716 0x156469086b71072) (w 0x4e433e830b1d12 0xad4130821f038e 0x2dd46938f67058e 0x14ac0cd8f33197a)))) (q (q (q (w 0x192412380010732 0xc74703838b007a 0x1ab400f88e30d2a 0x98c25e4071800e) (w 0x25e356813f1596 0x20c73581091a9d 0x91c04b8cbd058e 0xa050c0070716)) (q (w 0x2b2c66c80d90416 0x1c4050829b032e 0x1ab41c582470002 0x2e9a050c00700de) (w 0xf847aa86f90372 0x141415e84bb0cfe 0x19244be8295058e 0x3474037838b063a))) (q (q (w 0xf400082470596 0x1d205bc0070d5a 0x12f45c68ebf1552 0xf846b640758d5a) (w 0x347403a8b3d1802 0x405082cb016e 0xe2c01e8649048e 0x87a03ac0070d5a)) (q (w 0x35463081a115de 0x29cc73b85050976 0x34741658081121e 0x2bf4037838b063a) (w 0x1ab4000824700ea 0x28601e8649000e 0x25f405bcb630571 0x77c67d80d91b12))))) (q (q (q (q (w 0x2841698ac11c26 0x1ab4123806f00ea 0x1be003838b063a 0x2b0429781df1275) (w 0x2dd404b897c80eb 0x25e003838b048e 0xa050c0e706a1 0x2844c5820b01b6)) (q (w 0x3d403a8071012e 0xf41238001018e 0x1c356838b063a 0x31540f1407180de) (w 0x40414d82130342 0x91c39b898b01b6 0x3afa03ac38b0d5a 0x12f410981a118aa))) (q (q (w 0x2845ba897d0202 0x407a807501ce 0xc743568649048e 0x347403780070716) (w 0x9a03ac03d00e2 0x120c1368335180a 0xb9c03f8aa7008a 0x1bc03880750e1a)) (q (w 0x1ab401e8649048e 0xda037c0070716 0xf4324870d008a 0x1c1c5806f1542) (w 0x1f7c54884c2806f 0xe41154071906e 0x1c435c40398166 0xc2c01c84dd0d2a)))) (q (q (q (w 0x57c59e8e551316 0x3b2c550864915fa 0xb1414a806d007a 0x41c5824700de) (w 0x1c356831d1c0e 0x3cfa01bc03711c6 0x3afc080801301b2 0x6447658295006e)) (q (w 0x1ab41c5806f058a 0x1e1238001000e 0x312c22b84550975 0xde35785af15ca) (w 0x312a01eccfb17c1 0x1abc57285b51a22 0x7641768c0880df 0x41c01b803d00de))) (q (q (w 0x14c13883f1007e 0x90457e80071646 0xde32486af0002 0x238c34a8e071a7d) (w 0x1ba4029c8431066 0xf41c788e51566 0xc2c198825d0bae 0xdc3168d1d114a)) (q (w 0x1abc0008353000e 0x19c47186950c92 0x229401a83f0806f 0x2bf401b83271baa) (w 0x192435780010482 0x132c51f8080806f 0x1be68e8649010e 0x1c6324870d0089)))))))) (q (q (q (q (q (q (q (w 0xdc1a98007085d 0x77c61d857e806f 0x1fe0b5884280eb 0x3b94028815f033d) (w 0x2a8c2b581b500e2 0x8f40818007007a 0x2bf42978277002a 0x1924357800105f2)) (q (w 0x3ad204bc03705f6 0x13543de88430e0a 0xdc05889330862 0x35144fa88e511c6) (w 0x1c04b837b1566 0x17b40288ee48143 0x25c6a281c10142 0x14bc13b8015047a))) (q (q (w 0xdc17c8afd05f6 0x25e32486af0002 0x184c3ce85fb02b5 0x28646888890466) (w 0xdec6ea89f51b42 0xd4c003889b1a8a 0x3474539803305de 0x149c285864915fa)) (q (w 0xdc17c80970596 0x12ea059c6af0002 0x3062218c1908ae 0x316468897f1111) (w 0x344400c81fb04ea 0x23946d080c10b6a 0x149c53982ef1b46 0xf470388e30596)))) (q (q (q (w 0x347401980bf0206 0x417c8afd012e 0x1abc01b82fb0c92 0x12ea060c0b3000e) (w 0x16d2063c6491e42 0x30427b843d1a22 0x2cc01e80c7017e 0xb2c53980070206)) (q (w 0x417c8afd0066 0xbec04b8d1d0c92 0xba2060c6af006e 0x1c448084ed036a) (w 0x2cc01e80c70182 0x347401980bf14e6 0xbec0818afd012e 0x1c000803705f2))) (q (q (w 0x31a01bc6490d5e 0x18bc2908adb09ee 0x1abc00c8b1f1a3a 0x13dc25d403d806e) (w 0xf418d8c351052 0x347432486af0002 0x3c8201ec037163e 0x1abc00084bb0632)) (q (w 0xdc58f8d1d0c92 0x25c60f803c812f 0x16d201ec0370d5e 0xf4059c46308ae) (w 0xcc5a9403d812e 0x34bc195862f0a5a 0x1abc4d885b31896 0x240427b4097963e))))) (q (q (q (q (w 0x1abc60f80b3012e 0x124a04bc03d006e 0x12d42658c8b0f3e 0x90462285bb07ba) (w 0x347432486af0c5e 0x25c01e8037163e 0x2bf40198308812f 0x1abc000803d012e)) (q (w 0xf601b8b1f0c92 0x121427d8a590229 0x12ec22d8097883e 0x9c2d785a711fe) (w 0xbd460481dd00d2 0x76405f801914e6 0x192457e8033007a 0x2c7c16585271a3a))) (q (q (w 0x2ce3578001006e 0x2cc553845d012d 0x1a400c8c09004e 0x76405f803305ea) (w 0x34745398afd03ba 0xb2c29385af0c92 0x1abc0008037163e 0x1bc01f4097807a)) (q (w 0x8cc2f1406f9a3a 0x29646c7888910be 0x1041f8805516a6 0x1c44d802300de) (w 0x135c1858d1d15fa 0x25c18180e70032 0x2a9c47186950d5e 0xdc58f803d03b2)))) (q (q (q (w 0x1a1a02ac0010c92 0x1be00083bb0782 0x1bc059c4fb0219 0x37b42578b5314b2) (w 0xc0c68e8afd07e2 0x76455386af012e 0x43248037163e 0xf40ee8055004e)) (q (w 0x222411981188183 0x130a063c8d10d2a 0x11a406340cb9346 0x362c01b889b073e) (w 0x31e47288e3000e 0x372401c811d0d71 0x3d9c38088e5018e 0x30401f806d00f6))) (q (q (w 0x238c34a8055004e 0x7740ec84d7154e 0x34745398afd007a 0xb2c293850b0c92) (w 0xc0c1858001163e 0x15601b86af012e 0x2024459858909c1 0x9f41b0836d1c2a)) (q (w 0x32c2a487e10476 0x362c44d8dc90986 0x23944718695000e 0x30626e80c680f7) (w 0x424075870100f6 0x3474539806d010e 0x20404b850b0052 0x149c0038afd00aa)))))) (q (q (q (q (q (w 0xdc58f86af0596 0xa647180010c92 0x213a03dc0c111c5 0x13e34a8073009e) (w 0xfc45a98a5900f5 0x34745398029007e 0x149c57e80970a16 0xdc58f86af0596)) (q (w 0xe2014c0010c92 0x238c0148d2108d2 0xb2c2938d1d14e6 0x2bf402a8081012e) (w 0x2c7c32486af0002 0x6f45e64029806e 0x351460b8acd0cfe 0x340148067008a))) (q (q (w 0x398468e8a7303ba 0xf400382cb0a4e 0x15404080970606 0x1924357800115fa) (w 0x9a014c037163e 0x4a401cc485021a 0x7741738d4509f6 0x318422d80970b5e)) (q (w 0x37b402c8a73096a 0xa420f8d1d096e 0x192457e8081007a 0x2c7c165852700aa) (w 0xfe3578001006e 0x296403784fb0071 0x37b420f803f15de 0x12d425b8c6108b6)))) (q (q (q (w 0xc0c02a802903f2 0x29cc29385af012e 0x34743578afd0596 0xdc58f803d03ba) (w 0x16c2014c0010c92 0x12d4417846308ae 0x351432488290073 0x31146a28828807f)) (q (w 0x383202ac6af0052 0x434013841b00a2 0x118c055801901c2 0x351417e81dd0b52) (w 0x132c02b8a5909f6 0xf40ec8c45007e 0x1c014862f0d5e 0x192402a84bb0002))) (q (q (w 0x16601b8b1f1a3a 0x110400c8e97004d 0x12ec02c85b1087e 0x13ec17e81dd00aa) (w 0xfc265805714b2 0x347401e81d9188a 0x1abc3248037163e 0x400380290c5e)) (q (w 0x106c028882680ab 0x9c22085b10156 0x322c00a80dd021a 0x132c02b80550962) (w 0x351452c84fb007e 0x77468e86af000e 0x43248037163e 0xbf462282410c5e))))) (q (q (q (q (w 0x31201fc03d0052 0x106c4728ab300a2 0x381c58880ab0e02 0x1abc00388e31052) (w 0x401b8b1f1a3a 0xa462282410c5e 0x15601e85a9007e 0x2acc6d9869b057d)) (q (w 0x170c27d8dc911ca 0xdc003805505ce 0x15601e85a9007e 0x16632484cb0555) (w 0x334037caf31799 0x37425b867f0cf6 0x16402b800d021a 0xb9c022834509f6))) (q (q (w 0x2c7c68e86af000e 0x18bc0008649006e 0xfc17e82f10482 0x640ee8055004e) (w 0xb840ec8f6507fa 0xa4622803d0b52 0x1abc1708f6502fa 0x16a40148c450c5e)) (q (w 0x19ec0c5407b807a 0x24440ac8e0d010f 0x108402b810d09f6 0xe400c84cb01c2) (w 0x3474357800708c6 0x192401b8b1f03b2 0xbc4120862f0002 0x77402a802705fa)))) (q (q (q (w 0x311403d83db007a 0x21c2ea40978052 0x5427d891102b2 0x15c645809b021a) (w 0x12ec25a84cb0842 0x34743578007012e 0x192401b8b1f03b2 0xbc4120862f0002)) (q (w 0x154013803f05fa 0x1ec1ed803d03ba 0x43200ac029188a 0x12ec02c80dd00ae) (w 0xb9c1a2890109f6 0x9c03d83db002a 0x3474357800700aa 0x192401b8b1f03ba))) (q (q (w 0xbc4622862f0002 0x5601e802905fa 0x5408a86af0691 0x9043248037007e) (w 0x5601e802905e2 0x18bc62283dd1b99 0x311451d831a8053 0x372454e403d8d5e)) (q (w 0x2394471869505ae 0x3c2ca8362807f 0x401f8689015e 0x3c408a400f8bae) (w 0x2140118109001e 0x54003806d1ec2 0x457e82410a5a 0x452007c6490d5e))))))) (q (q (q (q (q (q (w 0x12a4341859905aa 0x402d8cfb1eba 0x17b42c586de807f 0x13ec08680271b1e) (w 0x3c01f88e51566 0x2a9c07088e30d2a 0x1c44d84b70552 0x4c57e82410bae)) (q (w 0x5401e852d1bce 0x432486af006e 0x2ac0868934801f 0x2a7202ac4ad01c2) (w 0x363c1cf804f809e 0x1a6c26585d7024e 0x1caa02cc8e311ca 0x16408f824b1b92))) (q (q (w 0x23fc07488e3021e 0x239455984fb00aa 0x379c12085d71136 0x15c2dc8afd05e2) (w 0x14b4357800f0996 0x192401b8015007a 0x29202ac001000e 0x3d9425680e9023e)) (q (w 0x16c67d85f10842 0x3c265805500e2 0x90429685b905e2 0xdc00a803d15fa) (w 0x3e32486af0002 0xf742d68c1f0975 0x5401e86af001e 0x3e0008649006e)))) (q (q (q (w 0x108401385eb0165 0xf457e80ab0902 0x1abc0008037002a 0x163c2df40558c92) (w 0x9c6c785ed0dbe 0x239455984fb021a 0x238c34a85d71136 0xa0a01fc03f00b3)) (q (w 0xfa03dcbb71dea 0x16b402a84010962 0xbfc47f805703ba 0x38c072805f01ba) (w 0x9042968007001e 0xdc00a803d15fa 0x3e32486af0002 0x1b3455381d905fd))) (q (q (w 0x90400d8c8a807f 0x5401e800f15fa 0x432486af006e 0x43c4ca86de80ab) (w 0x239455980591b1e 0x2ac24084210bd6 0x3d4485843f1bce 0xdc26b84ad09ee)) (q (w 0x2bf412080150bae 0x1c29686af00ae 0x432488e30d2a 0xff4014801880af) (w 0xfe01f80448053 0x12ec01f84cb00ad 0x3c02a80290972 0x5401e8afd1646))))) (q (q (q (q (w 0x19243578001006e 0x12d407183d4801f 0x1752014c6490976 0x242401483fd0802) (w 0x169417f81fd1876 0xf457e8241001e 0x1abc0008015006e 0x35141b2400f8c92)) (q (w 0x4c05e8cfb0baa 0x3c12080071136 0x7140374013802a 0xa6006867f0cf6) (w 0x239455989570495 0x41456386fb1062 0x381c47180010186 0x3e401483c9007b))) (q (q (w 0x175c01b80070996 0x234400782f3002a 0x1abc0008afd0482 0x275c01e40298c92) (w 0x542eb8037000e 0x2bf41208c8b11a2 0xf632486af0002 0x2b1c01fc54d1061)) (q (w 0x1c0c46888e30d2a 0xf4120800f0162 0x640fb8029096e 0xf6c77b80131202) (w 0x90459183fd0802 0x1924357800115fa 0x35c1ea4013801e 0x3c00984bb096a)))) (q (q (q (w 0x1abc0008afd0482 0x118c27b40138c92 0xbf40098c1f1202 0x1924357800115fa) (w 0x1b7a009c037001e 0x2acc34d84d3187a 0x114038870311ca 0x192400384d709ee)) (q (w 0x2c410280150bae 0xf7421f84310482 0xbf429680130b72 0x1924357800115fa) (w 0x307c3a24019801e 0x4c2dc83dd0032 0x457e852d05fa 0x3c01b86490d5e))) (q (q (w 0x36941b0804e8027 0x239434d88e30142 0x19ec0d28bcc8033 0x346c00c80450cfe) (w 0x142c04685d71136 0xc0400385271b16 0x33ec01b8c450b56 0x89c006801500d2)) (q (w 0x20400780330636 0x1abc0008b230026 0x5bc1d040198c92 0x12ec20380170032) (w 0x234003889b0102 0x1a467d88e50066 0x4591800f0026 0x5e00a86490d5e)))))) (q (q (q (q (q (w 0xe8438a84cb1391 0x40338e0f02de 0x239432480071136 0xa669784f68033) (w 0x238c4688da5149d 0x362c00c802909da 0x135c18588e5000e 0x16ac67d8301002e)) (q (w 0x2fc01980690a4e 0x4c622808d0636 0x1abc0008b23001e 0x542eb80370c92) (w 0x2b0406c80b6801f 0x15d46fc40139c26 0x1841358689049a 0x1c0008b8b04ce))) (q (q (w 0x18b403a80150c92 0x36400180231832 0x13543f587df1582 0x2c434a8c4f0862) (w 0xdc0078d1d1c26 0x31ec2c08df8802f 0x19ec20e81a304e6 0x5c26584a50cfe)) (q (w 0x10c426a87eb0fbe 0x1c0008c4f01fe 0x1244318862d0c92 0xc01180b100ea) (w 0x238c34a8e1301b2 0x3c68e8ac1065e 0xfc35b4003806e 0x1c0c0018b9d1c72)))) (q (q (q (w 0x384c05880d90616 0x347456088e30d2a 0x92a001c037001e 0x1bec4728ab300a6) (w 0x1c00080a90006 0x77c00a85d70d5e 0x3474560830b028a 0x1b7a001c00f006e)) (q (w 0x13543de88431b1e 0x239434a85d70862 0x34845698eb4802f 0x313a00ccb9d1b4a) (w 0x23945598019002e 0x1a54001801301e2 0x51400a800711c6 0x2b0406c80b10616))) (q (q (w 0xdc0078d1d1c26 0x10c43b288428007 0x2acc627869b0dbe 0x1c4480870311ca) (w 0x3640588003008a 0x3c68e8ac11c26 0x192401b80150bae 0x29945914003800e)) (q (w 0xc32286af0002 0x49c00280e8801f 0x19dc2bd40138036 0x3a400d8004802b) (w 0x1617c801301fa 0x1fac009c7d306bd 0x1417f80b109aa 0x16ec21883e911f6))))) (q (q (q (q (w 0x19c35780011546 0x1b2438989011212 0xc38688e50d36 0x560008014800b) (w 0x1ec261834f0305 0x1f4c3cb87df0242 0x6c7148851108a 0x239434d889b0cbe)) (q (w 0x102c683804c802f 0x5a00cc89b002a 0x239444d80190f9a 0x19c0038019879e) (w 0x8e389870d0e06 0xc6c18180350175 0x9c05e8023188a 0x1abc000800503ba))) (q (q (w 0x242400786450006 0x802002c6c91202 0xc0a011c6af0c5e 0x940da8019017e) (w 0x19c0018007000a 0x1abc389870d0e06 0x3c48489010046 0x9c2d28b08804f)) (q (w 0x1c3448486af000e 0x10247b240278e26 0x21143ef80910053 0x226c32f85bd0dbe) (w 0x168c2eb88e50d36 0x1c0c3868027188a 0x62019c0070006 0x31140198005004a)))) (q (q (q (w 0x1c0c3868713004e 0x8c0338003000e 0x1600789091202 0x961718d7705fd) (w 0x3c2c1738dc90031 0xf8c2dd81dd05ee 0x8c03386af16b2 0x8a448080db004a)) (q (w 0xc32280050852 0x3114003800f1212 0x966e480168033 0xbdc0e084410b75) (w 0x9e62286af0752 0x2a4c17b853d1b45 0x6401380251222 0x8c03386af000e))) (q (q (w 0xc114800f1212 0x1914002842901b6 0x31141e782311202 0x8e2f88da28033) (w 0x39bc422873d00c9 0x119c67186e9053a 0x94300888705ae 0xb3c003889b1b16)) (q (w 0x239434d85d700ce 0xa4205804c804b 0x942f681c11b92 0x38411485c50b7a) (w 0x168c62283cf0462 0x8c472821d06a6 0x36c48485a505fe 0x240432280050852))))))))) (q (q (q (q (q (q (q (w 0xe6a00cc0030032 0x142148019041e 0x191400180071212 0x6c715400580ce) (w 0x8e369830b0033 0x1abc00387031112 0xc00280670c8a 0x208c4218e28804b)) (q (w 0xb3c47280170d36 0x5e44d86630ac6 0x8cc00b870d0045 0x1c44486451136) (w 0x1456780670d5e 0x22ca00bc0250006 0x12641f78179199e 0x175c00a402392ba))) (q (q (w 0x210c3d786df0816 0x149c5dc80230fba 0x191416788b1116a 0x940028acf001e) (w 0x1a6c0038ab3002e 0x10ba007c00311ca 0x2394007801586c2 0x3e03380071136)) (q (w 0x235c02d8927160d 0x1abc00b800f0e1a 0x3e00286450006 0x22c2009c0131089) (w 0x239400a801789b2 0x3c26b84290e1a 0x191400180071136 0xe0c0028acf00ce)))) (q (q (q (w 0xb6c19040038006 0x4c370400584a6 0x7c0338d0106c2 0x226c472865f0006) (w 0x1f44718dc9000e 0x892007c8b9118a 0x3c389832d168a 0x1aa432280030002)) (q (w 0x3e462807d11c6 0x2c3c0358c990d0d 0x6c5cf800105b6 0x1c0028225066e) (w 0x1aa42db800300ce 0x238c38682490c8a 0x1600788c500fa 0x19c00380191111))) (q (q (w 0x1b54185807d11c6 0x3c38680050452 0x1f447186450d52 0x5340ad4005918a) (w 0x372455986df108a 0x3404003889b11ca 0xdca007c003003e 0x1c6c3d58043054e)) (q (w 0x3ac0c4876d0ede 0x324c5d383cf0262 0x54c62282810646 0x142c65687590f3a) (w 0x1cc51180cb0fca 0x340416e866502b6 0x1aa40d386490ac6 0x1b742ca82870006))))) (q (q (q (q (w 0x14003889b0466 0x6fc00782491112 0x21442ca86490bfa 0x43548c41000e) (w 0x143c42e400f800a 0x2e40b08a230e82 0x211409d82330fbe 0x7c5598d010dbe)) (q (w 0x1c3447287030006 0x26fa009c0071136 0xa1c6d388010cfe 0x35e42c98f01001a) (w 0x1ec0bb80130a3e 0x21143cb813b0466 0x1c344728ab30dbe 0x400f800f0e06))) (q (q (w 0x16540018d011136 0x14620800710a2 0x3e0028c41014a 0x3404003804f1135) (w 0xc471801f0006 0x1c0c4728ab30027 0xe7c78489731862 0x31043248007001e)) (q (w 0x1fc36f400f800a 0x1c44d865f002b 0x420287031a02 0x19c471801f0b2a) (w 0x9ea00cc003001e 0x1c0c00c88e5040e 0x3c033840511c6 0x1c0008c410b2a)))) (q (q (q (w 0x1c13d400f800a 0x17403388e31c0e 0x660078007000a 0x197c00f8d8f0029) (w 0x6410388e50047 0x1c0018d011136 0xa9200cc06711c6 0x3d1446788750a1e)) (q (w 0x9644d888911ba 0xc00c8d01000e 0x1c52013c00f13b6 0x252014c2191a5e) (w 0xa43868ec91d12 0x347401886310006 0x100c00382e30922 0x150c0aa84a30d06))) (q (q (w 0x6400782650a3e 0x164400286490002 0xed462d4029804e 0x1a0c34480290656) (w 0x6640aa84030946 0x41328d1d0a86 0x640078649000e 0x9c2c880050a3e)) (q (w 0x1aa401188e2800b 0x340400286ad11ca 0x16003889b0006 0x1c4728da10029) (w 0x7c47180051a02 0x83c628400f8006 0x183c47188e500ce 0x40ad801b04b6)))))) (q (q (q (q (q (w 0x1400180071136 0x1c08b81e88033 0x1ab438180050006 0x8e00c839f1b92) (w 0x8c013c0a71c0d 0x7a200cc39f0032 0x3694356802386f6 0xc3818027014e)) (q (w 0x1c440114027800a 0x8e00280030d5a 0x29c0118027001d 0x343a007c0191172) (w 0x10e454486890b0e 0xc00088b905aa 0x9e3248019000a 0x22e400082d512cd))) (q (q (w 0x9e00c802711c6 0x1c4c783824f159d 0x132c00c88b905aa 0x4c4724029804e) (w 0xa445c80231b4a 0x1c6c580270996 0x3c1288019000a 0x231478383428027)) (q (w 0x6445c80130452 0x6600c88b88027 0x1c00781170751 0x2842003c0190026) (w 0x210c419800f0c76 0x8c4728d8f1a46 0xc68080050032 0x70a001c00711c6)))) (q (q (q (w 0xc00086a50e1a 0x56c1588874800b 0x27bc1e28046800f 0x308456c82b2801f) (w 0xc455889b0472 0x21bc10488588027 0x1c2c1c840199166 0x237400f8a468047)) (q (w 0x22244bc88cf01be 0x238c3868ed910ea 0x22ac351811b0046 0x1f8440486610006) (w 0x8e46b815b103e 0x340e486ef02b9 0x9e2ca82c5092a 0x440a829f0405))) (q (q (w 0x2d5a014c23f0c92 0x164428f874907f6 0x281445c40318002 0xc455889b015a) (w 0xce26187e50f3a 0x5941fa851f0595 0xce0008033047e 0x2394013870d0f25)) (q (w 0x3d4c381801f030a 0x130c3ef88450066 0xce001864b0002 0x226c039857110a9) (w 0xd601980031156 0x358468e893d02c9 0xcc036803507ea 0x13420585fe8067))))) (q (q (q (q (w 0xd4c37688e5111a 0x1c0c31380030002 0x238c26e82a0806b 0x1f7c47287f50d4a) (w 0x25f403684c3153a 0x1a8c7498703006a 0x7c2c880031156 0x1f943ce8354806b)) (q (w 0x226c2ee80031156 0xd60198035006f 0x130c0a882230421 0x1f6c0d681af074e) (w 0x1d543a887790f8a 0x1c43a800b013a 0x233c4ed88b90236 0xf3c1fd817702b6))) (q (q (w 0xfd440a80410012 0xd401b81d70576 0x192c00080330c56 0x217c1888186800f) (w 0x238c70384dd1172 0x22ac35183f70d4a 0xfd468e864b004e 0x19d2013c00300f2)) (q (w 0x1374589840b00da 0x1bb4471835712fa 0xc8435287030dd6 0xfd468e8027127a) (w 0x1994472889b0576 0x1e400386030cba 0x1c1c45c40078006 0x137419080190c6e)))) (q (q (q (w 0x239447187150cba 0x3474044890f0d4e 0xaec11f83f50a72 0x1e432588ab0002) (w 0x6600385270006 0x13747a980c90729 0x23946e488e30e2a 0x1e400086ab0d4e)) (q (w 0x1c00188ab0d46 0x9e00c889b0cca 0x6400180790f25 0x23940b38aba8067) (w 0x22ac01983710e1a 0x226c003800300f2 0x2c5c6e440338032 0x401380330e06))) (q (q (w 0x1e4a013c0070006 0x9c0b48591074a 0xc03c80070032 0xc3c039815a800f) (w 0x22ac14e82bb1136 0xac4728dc90006 0x6632580010d12 0x136415083290fe9)) (q (w 0x9e00382cf118a 0x9c2c884cd0031 0x6ea00cc0070036 0x6438184cd131e) (w 0x1c00188ab0036 0x24a003c0070706 0x1f400188ab1bd6 0x176c42f401991c6))))))) (q (q (q (q (q (q (w 0xc45588c509b2 0xae08d815a804f 0x2b40098a351615 0x4e47280031142) (w 0x22e2019c0991909 0x1c46b83910056 0x1eba015ce0711c6 0xdc438688e51562)) (q (w 0x363407688450fbe 0x1c0c386800311ca 0xae003802b06e2 0x235c32d833301d9) (w 0x372400182cf118a 0x33ac01d403591ca 0x24341c18001103a 0x14846638ec3069a))) (q (q (w 0xac00d864b0002 0xde11f82bb000e 0xe0a01dc0011675 0xdc01a803b0e1a) (w 0x1c015801b0c96 0x1f476e40358576 0x231200cc8e30032 0x7cc00c40378056)) (q (w 0x6c01580351136 0x22d418988b2807b 0x226c11c86a3007a 0x136401a80031156) (w 0x4a01bc007006e 0x3b6c24387030e1a 0xc45586a30c96 0xac00380350032)))) (q (q (q (w 0x6601b801b001a 0x2dd408380830051 0x201c2b48177128a 0x239432d80ed108a) (w 0xaec00388cd0006 0x9a014c019003e 0x9e38688e511aa 0x1c01384cd131d)) (q (w 0x235c55885f8804f 0x23946e488dd06b6 0x16642a0834712ca 0x22ac0008e931172) (w 0x640038ed90006 0xae013823f0576 0x1c76c81ab0051 0xac3868703004e))) (q (q (w 0x4a013c00711ae 0x640038d011b92 0x1c0138005004e 0x156c0ad40058032) (w 0x238c26e8e071172 0x1600388d7000a 0x233400f858704a9 0x43818abd080a)) (q (w 0x141688019000e 0x23345588a7c8027 0x2af4202858711ae 0x1c16880010e1a) (w 0x1600c8005003e 0x13740b587f30279 0x340445c800511c6 0x2112002c0130032))))) (q (q (q (q (w 0x340447285d9029e 0x1c0028d8d0006 0x1600d80130032 0x12747884007822a) (w 0x1e3c28340138a3e 0x56c43a811b0ff2 0x6600188ab119e 0x1de43d283a3197d)) (q (w 0x1fe40ab878d0f16 0x56c46e8875119e 0x22ac186823513b6 0x1444480190006) (w 0x2c9400cc4d71172 0x1c3528f310026 0x1924001810b0d06 0x4e002800103c2))) (q (q (w 0x14009870d0229 0x1a9400c80d28027 0xc00080070e1a 0xe200cc649000a) (w 0x79c386867b139a 0x17ac487814107fe 0x6429386ab01aa 0x164432480030002)) (q (w 0x7bc69e40198026 0x34c30d8aa70292 0xb9404f867d000e 0x18b431486311a3a) (w 0x1400180010032 0x6c00985910c92 0x197423587fc800f 0x22ac4728dc9000a)))) (q (q (q (w 0x2222009c0070006 0x1eec42587290512 0x197400280031156 0x6c44728dc91172) (w 0x400380130b22 0x2db43bf8288800f 0x22ac4728dc91b1a 0x1c32480230006)) (q (w 0x22e40028889000a 0x83403b40078036 0xb1400280010b2a 0x235c009cc41001a) (w 0xd6c4344019800e 0x4bc0ed40238d3a 0x20242c388cf08d6 0x1f843428a190912))) (q (q (w 0x207c38681110fba 0x23940528cf301ee 0x2ac408d86610046 0x6c45c815b1cda) (w 0x1400188ab0002 0xb140d3864904f2 0x8e00c80070026 0x17a423586611535)) (q (w 0x22ac35180051562 0x8c3818a190006 0x4c00188ab046a 0x144448019000e) (w 0x4e0028888800f 0x660028003011d 0x6c00384cd088e 0x216c15b817a8047)))))) (q (q (q (q (q (w 0x1a8c11a84d90fa2 0x4c01180031156 0x9e00388c5000e 0x11cc459850d0509) (w 0x22d442a88b1002e 0x1a8c0098235004e 0xc45580070046 0x4c2668f228027)) (q (w 0xea009c0070032 0x1c0c0038019058a 0x6c0098e070c8a 0x14001828c800f) (w 0xc6794005800e 0x4e6a2804a800f 0x9ac170841b0041 0x356c12b84590682))) (q (q (w 0x14742b2819d0806 0x147c0188259127a 0xb0458e86490b22 0xfd468e8005047e) (w 0xedc17580ee802f 0x63c00689e902e6 0x31042ca8495032a 0x1416080070002)) (q (w 0x207a00cc8e50c92 0x235c1af87cf0fb6 0x9bc4444021892e 0x235c00188ab103e) (w 0x161c6c8402391c6 0x8c6a2800112a6 0xd9c2174027800a 0x22ac01380299136)))) (q (q (q (w 0x4cc10740278006 0x1c440118d4518a2 0x14000802711ca 0x191c38980de8047) (w 0xc5446185c911c6 0x19843ee8a97084a 0xb3c0028007103e 0xc45582351182)) (q (w 0x8601080231102 0x8e427866515f1 0xb2400f8a2f11c9 0xc5442288e31a8a) (w 0xc45587950f2e 0x238a013c005000e 0x2394164802b84fe 0x2d5c0bb88ab1606))) (q (q (w 0x226c0018ab70a3e 0x4ac190829d04be 0x8400280010b22 0x5dc01180270c92) (w 0x21f455b851f16ae 0xa7412f889b0006 0x42c8812b0642 0x19943248021000a)) (q (w 0x1644324825f1136 0x2aaa011c0050042 0x1f7c18a884f0982 0x2aec42288430f2e) (w 0x8400188ab0002 0xc00c800e804f 0x1c4447280271136 0x8c381871311c6))))) (q (q (q (q (w 0x164428f80010256 0x2372007c021000a 0xb6200cc88903ea 0xe0419c82e70aea) (w 0x8e000800512a6 0x38d2018c2a30795 0xc00d88e309ba 0x276c0038024806b)) (q (w 0xb040114025801e 0x239401a8d45004a 0x2224467863f08c2 0x3c01080050006) (w 0x1b8c2858b36806b 0x238c4688367004e 0x2394559889b10fa 0x165461880771e12))) (q (q (w 0xc45580351882 0x19240108005000e 0xac4554027801e 0x9c38189d70006) (w 0x92015c001000a 0x1924013870312e6 0x140158d450042 0x35140928da4804b)) (q (w 0x167a015c703000a 0x1034208880f039a 0x27bc35087410196 0x6428788e30046) (w 0x233c46e82af046a 0x7c0ad888910ea 0x22ac01282c10056 0x25cc4ed80070006)))) (q (q (w 0x1432480270e06 0x3c235800f0042 0xdf200cc049001f 0x8c4714025801e) (w 0x1401082c1004a 0x3c0678a888047 0x250a012c0050032 0x3c0b6802505ae)) (q (w 0x8400c80051862 0x3c1c140198046 0x3c067851a8043 0x22ac01480050042) (w 0x3e00c88e50006 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,247),(1,187),(2,192),(3,123),(4,959373385405841557),(7,180),(8,958539),(9,77078356102399078230925493),(10,4722938508749986250862),(11,69823915650897931905859736),(13,153),(14,42540427918920108436818133118082154648),(15,1917039),(21,1058472920320761985),(22,9408897948861582450856),(23,71032841470518058638786729),(24,77378373754333815016587424),(25,6957319634815517680665239204192348),(40,130307900358885),(49,23576045938032805247467550),(60,127007888679065),(62,1024085),(76,55315034540749847605870695),(81,9335178531510299402421),(120,140203504943297),(145,1139516820744962200),(149,1108013065977733273),(150,9445881510653232668865),(151,8458651206667466351385155134341155),(154,140203303379125),(163,9335160503366552297624),(173,24),(178,619039843521447547234048868504),(185,636371004071352799089283842184),(192,531481384569872409),(201,1139545961225789621),(212,125908377051289),(213,139103590588597),(219,626472017819369271591794286744),(229,28253872198),(246,140754602672239),(289,57181517660198),(308,8560320691626841645225),(335,4665481626611654494922750465073301),(353,57181517684774),(357,9224480046622218535074),(367,7748737161792435835264967901683771),(386,589330491430671606212604772547),(400,140752992379064),(414,9445872513899807908021),(437,14093889002893308551199),(444,1153056759906476201),(457,1031449123533267093),(506,1040432131384565912),(521,1477237859295027208),(523,74356538834153958014361750),(549,108203214755541699262988335),(589,14093889002893577469999),(637,2080991),(660,1148524020133961894),(668,1058472918307455145),(700,92367500042295),(751,3137591),(924,213860246470686),(935,60480119693410),(983,22952271942),(990,3416411),(1007,3449175),(1028,3481959),(1034,604183654732200676539210416276),(1039,2801767),(1049,3416445),(1100,9445877019147158691946),(1194,1711438235534524476),(1206,1153056760107901109),(1209,1153055660529164457),(1232,1148524020133961878),(1271,2080887),(1275,4280126565790041694233),(1346,126951526309466741924593708),(1369,17047142519),(1466,104465887043750),(1528,22952271894),(1560,1148552060901793961),(1567,27716804678),(1653,107212988154007),(1678,14295916706),(1698,139103993241793),(1706,1148544910854889647),(1707,1031425481885638804),(1734,17047535735),(1746,17047715969),(1748,604183655064251078714504528020),(1750,115457101795695841317281854),(1778,1720477324451774591),(1796,14094348370605660651582),(1806,115461049885321873817813110),(1820,16913301621),(1823,1612349146718330918),(1853,576530579479912510),(1953,4501528025422673436727),(1961,1153056760040693929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1835613 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x231403e814711c5 0x6c0028001001e 0x22644228dac8033 0x39ec3ef87031b4a) (w 0x198400c8007103e 0x4c00c401b8dba 0x4e0078005026a 0x90c225847100c5)) (q (w 0x134405a874f1e86 0x4409780031156 0x161c3de84dd099e 0x1c33087dd026a) (w 0x238c40f87e11012 0x1400785630026 0xde443a4013882a 0x1c44009850d119e))) (q (q (w 0x4e0008005001e 0x233c70e802f10e9 0x3c00c80071b4a 0x23943308563000a) (w 0x192c0db81928043 0x8e0008005001e 0x8c01085890585 0x1b426287df108a)) (q (w 0x8fc5ba829502ee 0x6c1a983671136 0x1054330801311ca 0x3c16680031156) (w 0x4e0458001000a 0x56a00dc59704d1 0x6a42cc40138026 0x3c00280010256)))) (q (q (q (w 0x4c0d385630032 0x4d40e588e48043 0x9620a8005001e 0x264542831712a9) (w 0xdac6f2849b0e72 0x1efc2098025108a 0xc4558c3f1062 0x56c005858d000e)) (q (w 0x25b438188e50026 0x238c09a85631b1a 0x4002800f0326 0x6ac0074025882a) (w 0xcc44d40278032 0x12ec26b85790f5e 0xc4558d571a3a 0x1b746d282cd0c96))) (q (q (w 0x30fc3df842d07de 0x942cc802711c6 0x3c00c81a70ac6 0x2c20a858d000a) (w 0x72a014c15b0026 0x58c14f402f882a 0x14411f82950abe 0x382470e8de506a6)) (q (w 0xa41c9802f108a 0x30fc3df842d07de 0x1c00186dd1b4a 0x842c682cd0c96) (w 0x198420a815b0016 0x158c0128599004e 0x3c00c8013034e 0x38fa005c001000a))))) (q (q (q (q (w 0xe04404817703da 0x207c44d87e10a52 0x2c47287110302 0x1634002800f0cc2) (w 0x2e46b801302b6 0x355467580fb0061 0x2438889a10702 0x8c0b28da90d62)) (q (w 0x14166864b07ea 0x64001800b00f2 0x5cc4b94013801e 0x52009c3f50026) (w 0x1c0c010c8e51566 0xc8400b88e3026a 0x1c00d80270b22 0x2c03c8005059a))) (q (q (w 0x6e00f800f0032 0x1c4c388802111c5 0x7c00280070e06 0x18ac051833c803f) (w 0xb343258123003a 0x640058079000a 0x38e44fb401d801e 0x740ad88dd119e)) (q (w 0x226c00d80031156 0x400f8f53003e 0x6c009800b001e 0x1e4006864b000a) (w 0x3600780190016 0xac00389ef0029 0x8fc16586ab11ca 0x1e4293800107ea)))) (q (q (q (w 0x3514471800f0016 0x4e0028019001a 0x102c0368305082d 0x239468e87af17e2) (w 0x149c16586ab09f6 0x400b88150012 0xb34006823f0a72 0x175c1fa864b000a)) (q (w 0x6400580790026 0x444aa4009801e 0x1ef442282df099e 0x243ee87df1066) (w 0xac00388ab0cba 0x8fc16586ab11ca 0x3c001807907ea 0x137400585270002))) (q (q (w 0x640068d4511c6 0x177c3714001800a 0x369400188ab06ce 0x640068d450dba) (w 0x444d865f000a 0x4b40164001800e 0x239438880f11862 0x192c005800d0002)) (w 0x5001e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h45 h48 h54 h56 h60 h100 h107 h112 h120
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u36 := (R (R (R Z4109 u56 56) u100 100) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have u44 := (R u48 (R u43 (R u36 Z2228 36) 43) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3780,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1116 7),Z1727,(R Z2857 u120 120)⟩,⟨⟨Z512,Z4052,Z512,Z512⟩,Z1345,(R u71 Z2003 71),(R u124 Z3098 124)⟩,⟨(R u71 Z723 71),Z1476,(R u48 Z2449 48),Z3263⟩,⟨Z907,Z1567,Z2644,Z3531⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3839,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1164,(R (R (R Z1797 u67 67) u100 100) u107 107),(R u121 Z2936 121)⟩,⟨⟨Z562,Z4077,Z562,Z562⟩,Z1377,Z2144,(R u57 Z3123 57)⟩,⟨Z777,Z1496,(R u121 Z2519 121),Z3323⟩,⟨(R Z947 u67 67),Z1595,(R Z2725 u54 54),Z3589⟩⟩,⟨⟨⟨Z421,Z3881,Z421,Z421⟩,(R u121 Z1249 121),Z1890,(R u57 Z2956 57)⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,(R u124 Z1408 124),(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3186⟩,⟨(R u65 Z832 65),Z1523,Z2568,Z3388⟩,⟨Z1001,Z1629,Z2786,Z3653⟩⟩,⟨⟨⟨Z463,Z4030,Z463,Z463⟩,Z1297,(R u70 Z1950 70),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R u70 Z674 70),Z4161,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1434,(R u45 Z2335 45),Z3233⟩,⟨Z878,Z1541,Z2593,Z3469⟩,⟨(R Z1051 u69 69),(R u65 Z1676 65),Z2821,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3789,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1132,(R (R Z1745 u66 66) u100 100),(R u57 Z2918 57)⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R (R Z4059 u56 56) u120 120),(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1350,(R u48 (R u36 Z2016 36) 48),(R u124 Z3102 124)⟩,⟨(R u71 Z730 71),Z1480,(R u48 (R (R Z2460 u44 44) u47 47) 48),(R u48 Z3274 48)⟩,⟨(R Z921 u3 3),Z1572,(R u36 Z2650 36),Z3564⟩⟩,⟨⟨⟨Z368,Z3854,Z368,Z368⟩,Z1200,(R u36 Z1806 36),(R u121 Z2940 121)⟩,⟨⟨Z575,Z4085,Z575,Z575⟩,Z1383,Z2150,(R u121 Z3138 121)⟩,⟨(R (R Z791 u72 72) u112 112),Z1509,(R u121 Z2528 121),Z3339⟩,⟨Z952,Z1609,Z2736,Z3606⟩⟩,⟨⟨⟨Z437,Z3885,Z437,Z437⟩,(R u121 Z1257 121),(R u6 Z1909 6),(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z633,Z4122,Z633,Z633⟩,Z1412,(R (R u43 (R Z2196 u41 41) 43) u47 47),Z3198⟩,⟨Z840,Z1529,Z2574,Z3417⟩,⟨Z1011,Z1637,Z2797,Z3663⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4034,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1309,(R u7 Z1962 7),(R u124 (R u121 Z3027 121) 124)⟩,⟨Z682,Z1450,(R u48 Z2345 48),(R Z3237 u47 47)⟩,⟨Z886,Z1549,Z2616,Z3488⟩,⟨(R Z1079 u54 54),(R u65 Z1684 65),(R Z2831 u56 56),Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3806,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1146 71),(R u43 (R u36 Z1751 36) 43),(R u57 Z2927 57)⟩,⟨⟨Z532,Z4064,Z532,Z532⟩,Z1369,(R u121 Z2098 121),(R u57 Z3106 57)⟩,⟨Z745,Z1485,(R u57 Z2496 57),(R u124 Z3297 124)⟩,⟨Z929,Z1578,(R u124 Z2675 124),Z3570⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3873,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1216,Z1852,(R u121 Z2944 121)⟩,⟨⟨Z580,Z4091,Z580,Z580⟩,Z1392,Z2158,(R Z3155 u109 109)⟩,⟨(R u1 Z808 1),Z1513,Z2537,Z3375⟩,⟨Z977,Z1617,Z2747,Z3614⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4017,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1269,(R u6 Z1920 6),(R u121 Z2979 121)⟩,⟨⟨(R u6 Z647 6),Z4151,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u124 Z1416 124),(R (R u45 (R Z2299 u41 41) 45) u47 47),Z3205⟩,⟨Z849,Z1533,Z2581,Z3432⟩,⟨(R Z1027 u5 5),(R u1 Z1647 1),(R Z2803 u120 120),Z3708⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4042,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1318,(R u7 Z1974 7),(R u121 Z3040 121)⟩,⟨(R u7 Z697 7),Z1459,(R (R Z2376 u109 109) u112 112),Z3246⟩,⟨(R Z895 u66 66),Z1555,Z2624,Z3505⟩,⟨(R u70 Z1093 70),(R u36 Z1695 36),Z2846,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3830,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1153 71),(R u43 Z1763 43),(R u121 Z2932 121)⟩,⟨⟨(R Z551 u44 44),Z4072,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1373,(R (R Z2138 u41 41) u44 44),(R u57 Z3116 57)⟩,⟨(R u48 Z755 48),Z1491,(R u57 Z2503 57),Z3318⟩,⟨Z937,Z1583,(R (R Z2696 u100 100) u120 120),Z3577⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3877,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1229 57),(R Z1875 u5 5),(R u57 Z2952 57)⟩,⟨⟨(R Z601 u5 5),(R (R Z4098 u56 56) u120 120),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1404,Z2167,Z3181⟩,⟨(R u65 Z824 65),Z1518,(R Z2564 u54 54),Z3382⟩,⟨Z993,Z1623,Z2751,Z3618⟩⟩,⟨⟨⟨Z454,Z4025,Z454,Z454⟩,Z1292,(R u70 Z1941 70),Z2999⟩,⟨⟨(R u70 Z667 70),Z4156,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1421 124),(R u48 (R u45 Z2330 45) 48),Z3209⟩,⟨Z863,Z1537,Z2589,Z3439⟩,⟨Z1039,(R u1 Z1659 1),Z2817,Z3715⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4047,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1322,(R u71 Z1997 71),(R u124 Z3090 124)⟩,⟨(R u71 Z714 71),Z1466,(R Z2380 u109 109),Z3259⟩,⟨Z899,Z1563,Z2639,Z3512⟩,⟨(R u70 Z1100 70),(R u36 Z1707 36),(R Z2853 u120 120),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1127 7),Z1736,(R u57 Z2914 57)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4056,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1346,(R u71 Z2004 71),(R u124 Z3099 124)⟩,⟨(R u71 Z726 71),Z1477,(R u48 (R (R Z2456 u44 44) u47 47) 48),Z3264⟩,⟨Z913,Z1569,Z2645,Z3539⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3840,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1168,(R u36 Z1800 36),(R u121 Z2937 121)⟩,⟨⟨Z568,Z4079,Z568,Z568⟩,Z1378,Z2145,(R u57 (R u45 Z3124 45) 57)⟩,⟨(R (R Z787 u72 72) u112 112),Z1499,(R u121 Z2522 121),Z3333⟩,⟨(R Z949 u67 67),Z1596,Z2729,Z3591⟩⟩,⟨⟨⟨Z424,Z3882,Z424,Z424⟩,(R u121 Z1251 121),(R (R Z1900 u69 69) u109 109),(R Z2972 u60 60)⟩,⟨⟨(R (R Z628 u69 69) u109 109),Z4118,(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,Z1409,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47),Z3187⟩,⟨(R u65 Z834 65),Z1525,Z2570,Z3412⟩,⟨Z1002,Z1634,Z2787,Z3654⟩⟩,⟨⟨⟨Z466,Z4031,Z466,Z466⟩,Z1298,(R u70 Z1951 70),(R u57 Z3014 57)⟩,⟨⟨(R u70 Z676 70),(R (R Z4163 u56 56) u120 120),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1436,(R u48 Z2341 48),(R Z3234 u47 47)⟩,⟨Z880,Z1543,Z2594,Z3470⟩,⟨(R Z1053 u69 69),(R u65 Z1679 65),Z2823,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3792,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u71 Z1139 71),Z1746,(R u57 Z2919 57)⟩,⟨⟨Z527,Z4061,Z527,Z527⟩,Z1353,(R u48 (R u36 Z2022 36) 48),(R u124 Z3103 124)⟩,⟨(R u71 Z732 71),Z1481,Z2488,(R u48 Z3280 48)⟩,⟨(R Z924 u3 3),Z1573,Z2651,Z3566⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3861,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1212 u72 72) u120 120),(R u36 Z1811 36),(R u121 Z2941 121)⟩,⟨⟨Z577,(R (R Z4086 u56 56) u120 120),Z577,Z577⟩,Z1386,Z2152,(R u121 Z3142 121)⟩,⟨(R u1 Z795 1),Z1510,(R u121 Z2529 121),Z3341⟩,⟨Z973,Z1610,Z2739,Z3609⟩⟩,⟨⟨⟨Z440,Z3886,Z440,Z440⟩,(R u121 Z1258 121),(R u6 Z1912 6),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u6 Z635 6),Z4147,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1413,(R u124 Z2265 124),Z3199⟩,⟨Z845,Z1530,Z2577,Z3422⟩,⟨Z1013,Z1638,(R Z2800 u120 120),Z3665⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4035,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1312,(R u7 Z1965 7),(R u124 (R u121 Z3029 121) 124)⟩,⟨Z686,Z1451,Z2346,Z3239⟩,⟨Z889,Z1550,Z2618,Z3498⟩,⟨(R u70 Z1086 70),(R u65 Z1685 65),Z2843,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3818,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u36 Z1752 36),(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨Z533,Z4066,Z533,Z533⟩,Z1370,(R u121 Z2100 121),(R u57 Z3110 57)⟩,⟨(R u48 Z746 48),Z1486,(R u57 Z2497 57),(R u124 Z3303 124)⟩,⟨Z931,Z1579,Z2677,Z3572⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3874,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1220 57),(R u45 Z1860 45),(R u121 Z2945 121)⟩,⟨⟨(R u45 Z590 45),Z4095,(R u45 Z590 45),(R u45 Z590 45)⟩,(R Z1400 u60 60),Z2161,Z3158⟩,⟨(R u1 Z811 1),Z1514,Z2541,Z3376⟩,⟨Z978,Z1619,Z2748,Z3615⟩⟩,⟨⟨⟨Z450,Z4018,Z450,Z450⟩,Z1274,(R u6 Z1923 6),(R u121 Z2980 121)⟩,⟨⟨(R u6 Z651 6),Z4152,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u124 Z1417 124),(R (R u45 Z2300 45) u47 47),Z3206⟩,⟨Z856,Z1534,Z2583,Z3434⟩,⟨Z1032,(R u1 Z1650 1),Z2804,Z3710⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4043,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1319,(R u7 Z1977 7),(R u124 Z3083 124)⟩,⟨(R u7 Z700 7),Z1460,(R (R Z2377 u109 109) u112 112),Z3247⟩,⟨(R Z896 u66 66),Z1558,Z2626,Z3508⟩,⟨(R u70 Z1095 70),(R u36 Z1696 36),Z2847,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3833,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1155 71),Z1784,(R u121 Z2933 121)⟩,⟨⟨(R Z552 u44 44),(R (R Z4073 u56 56) u120 120),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1374,(R (R Z2139 u41 41) u44 44),(R u57 (R u45 Z3117 45) 57)⟩,⟨(R u48 Z758 48),Z1492,(R u57 Z2505 57),Z3319⟩,⟨Z939,Z1584,Z2700,Z3578⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3878,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1231 57),Z1879,(R u57 Z2953 57)⟩,⟨⟨Z607,Z4100,Z607,Z607⟩,(R u124 Z1405 124),Z2168,(R Z3182 u54 54)⟩,⟨(R u65 Z826 65),Z1519,Z2565,Z3384⟩,⟨Z996,Z1625,Z2752,Z3619⟩⟩,⟨⟨⟨Z457,Z4026,Z457,Z457⟩,Z1293,(R u70 Z1944 70),(R u57 Z3010 57)⟩,⟨⟨(R u70 Z668 70),Z4157,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1422,(R u48 (R u45 Z2331 45) 48),Z3210⟩,⟨(R Z868 u2 2),Z1538,Z2590,Z3441⟩,⟨Z1041,(R u65 Z1670 65),Z2818,Z3716⟩⟩,⟨⟨⟨Z501,Z4048,Z501,Z501⟩,Z1328,(R u71 Z1999 71),(R u124 Z3095 124)⟩,⟨(R u71 Z717 71),Z1468,(R (R (R Z2429 u107 107) u109 109) u112 112),Z3260⟩,⟨Z902,Z1564,Z2641,Z3514⟩,⟨(R u70 Z1102 70),Z1710,(R Z2854 u120 120),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1129 7),(R (R Z1741 u66 66) u100 100),(R u57 Z2915 57)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4057,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1347,Z2005,(R u124 Z3100 124)⟩,⟨(R u71 Z727 71),Z1478,(R u48 (R (R Z2457 u44 44) u47 47) 48),(R u48 Z3267 48)⟩,⟨Z916,Z1570,Z2646,Z3545⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3841,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1174,(R u36 Z1803 36),(R u121 Z2938 121)⟩,⟨⟨Z571,Z4083,Z571,Z571⟩,Z1380,Z2147,(R u121 Z3132 121)⟩,⟨(R (R Z789 u72 72) u112 112),Z1500,(R u121 Z2523 121),Z3335⟩,⟨(R Z950 u67 67),Z1602,Z2730,Z3593⟩⟩,⟨⟨⟨Z431,Z3883,Z431,Z431⟩,(R u121 Z1252 121),(R (R Z1903 u69 69) u109 109),(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R (R Z630 u69 69) u109 109),(R (R Z4119 u56 56) u120 120),(R (R Z630 u69 69) u109 109),(R (R Z630 u69 69) u109 109)⟩,(R u124 Z1410 124),(R (R u43 (R Z2194 u41 41) 43) u44 44),Z3188⟩,⟨(R u65 Z835 65),Z1526,Z2571,Z3413⟩,⟨Z1003,Z1635,Z2788,Z3656⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4032,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1303,Z1952,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R u70 Z677 70),(R (R Z4164 u56 56) u120 120),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1440,(R u48 Z2342 48),(R Z3235 u47 47)⟩,⟨Z882,Z1544,Z2610,Z3472⟩,⟨Z1057,(R u65 Z1681 65),Z2824,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3803,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1142 71),(R u43 (R u36 Z1748 36) 43),(R u57 Z2922 57)⟩,⟨⟨Z528,Z4062,Z528,Z528⟩,Z1356,(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),(R u124 Z3104 124)⟩,⟨Z735,Z1482,(R u57 Z2490 57),(R u124 Z3291 124)⟩,⟨Z926,Z1575,(R u36 Z2657 36),Z3568⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3866,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1213 u72 72) u120 120),(R (R u36 Z1823 36) u44 44),(R u121 Z2942 121)⟩,⟨⟨Z578,Z4088,Z578,Z578⟩,Z1387,Z2154,(R u121 Z3144 121)⟩,⟨(R u1 Z802 1),Z1511,(R u121 Z2531 121),Z3372⟩,⟨Z975,Z1612,Z2742,Z3610⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4015,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u121 Z1260 121),(R u6 Z1914 6),(R u121 Z2977 121)⟩,⟨⟨(R u6 Z638 6),Z4148,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u124 Z1414 124),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3200⟩,⟨Z846,Z1531,Z2579,Z3424⟩,⟨Z1019,Z1639,(R Z2801 u120 120),Z3666⟩⟩,⟨⟨⟨Z474,Z4037,Z474,Z474⟩,Z1316,(R u7 Z1968 7),(R u121 Z3036 121)⟩,⟨(R u7 Z691 7),Z1456,Z2372,Z3241⟩,⟨(R Z892 u66 66),Z1552,Z2619,Z3500⟩,⟨(R u70 Z1089 70),Z1687,Z2844,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3823,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R u43 (R u36 Z1754 36) 43),(R u121 Z2930 121)⟩,⟨⟨Z539,Z4070,Z539,Z539⟩,Z1371,(R (R Z2112 u107 107) u109 109),(R u57 (R u45 Z3111 45) 57)⟩,⟨(R u48 Z749 48),Z1488,(R u57 Z2499 57),(R (R Z3314 u112 112) u120 120)⟩,⟨Z933,Z1581,(R u124 Z2682 124),Z3574⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3875,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1223 57),(R u45 Z1866 45),Z2946⟩,⟨⟨(R u45 Z596 45),Z4096,(R u45 Z596 45),(R u45 Z596 45)⟩,Z1402,Z2164,(R Z3179 u54 54)⟩,⟨Z814,Z1516,(R Z2562 u54 54),Z3378⟩,⟨Z981,Z1620,Z2749,Z3616⟩⟩,⟨⟨⟨Z451,Z4019,Z451,Z451⟩,Z1290,(R u70 Z1938 70),(R u121 Z2981 121)⟩,⟨⟨(R u70 Z661 70),Z4153,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1419 124),(R (R u45 (R Z2302 u41 41) 45) u47 47),Z3207⟩,⟨Z858,Z1535,Z2586,Z3436⟩,⟨Z1035,(R u1 Z1653 1),(R Z2805 u120 120),Z3712⟩⟩,⟨⟨⟨(R u43 Z490 43),(R (R Z4044 u56 56) u120 120),(R u43 Z490 43),(R u43 Z490 43)⟩,Z1320,(R u71 Z1991 71),(R u124 Z3085 124)⟩,⟨(R u7 Z703 7),Z1462,(R (R Z2378 u109 109) u112 112),Z3251⟩,⟨(R Z897 u66 66),Z1561,Z2627,Z3509⟩,⟨(R u70 Z1097 70),(R u36 Z1704 36),Z2849,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u7 Z296 7),Z3835,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1156 71),(R (R (R Z1794 u67 67) u100 100) u107 107),(R u121 Z2934 121)⟩,⟨⟨(R Z553 u44 44),Z4075,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1375,(R (R Z2140 u41 41) u44 44),(R u57 Z3118 57)⟩,⟨(R Z760 u8 8),Z1493,(R u57 Z2506 57),Z3320⟩,⟨Z942,Z1585,Z2712,Z3579⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3879,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1234 57),Z1881,(R u57 Z2954 57)⟩,⟨⟨Z609,Z4101,Z609,Z609⟩,Z1406,Z2169,(R Z3183 u54 54)⟩,⟨(R u65 Z828 65),Z1520,(R Z2566 u54 54),Z3385⟩,⟨Z998,Z1626,Z2784,Z3620⟩⟩,⟨⟨⟨Z459,Z4027,Z459,Z459⟩,Z1294,(R u70 Z1946 70),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R u70 Z670 70),(R (R Z4158 u56 56) u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R u48 (R u45 Z2332 45) 48),Z3211⟩,⟨Z873,Z1539,Z2591,Z3446⟩,⟨Z1045,(R u65 Z1673 65),Z2819,Z3718⟩⟩,⟨⟨⟨Z503,Z4049,Z503,Z503⟩,Z1333,(R u71 Z2000 71),(R u124 Z3096 124)⟩,⟨(R u71 Z720 71),Z1471,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3261⟩,⟨Z903,Z1565,Z2642,Z3517⟩,⟨(R u70 Z1103 70),Z1724,(R Z2855 u120 120),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1130 7),(R (R Z1742 u66 66) u100 100),(R u57 Z2916 57)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4058,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1348,Z2011,(R u124 Z3101 124)⟩,⟨(R u71 Z729 71),Z1479,(R u48 (R (R Z2458 u44 44) u47 47) 48),Z3268⟩,⟨(R Z919 u3 3),Z1571,Z2647,Z3563⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3849,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1187 u8 8) u56 56),(R u36 Z1805 36),(R u121 Z2939 121)⟩,⟨⟨Z574,Z4084,Z574,Z574⟩,Z1381,Z2148,(R u121 Z3136 121)⟩,⟨(R (R Z790 u72 72) u112 112),Z1508,(R u121 Z2525 121),Z3337⟩,⟨Z951,Z1607,Z2733,Z3596⟩⟩,⟨⟨⟨Z433,Z3884,Z433,Z433⟩,(R u121 Z1255 121),Z1905,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R (R Z631 u69 69) u109 109),Z4121,(R (R Z631 u69 69) u109 109),(R (R Z631 u69 69) u109 109)⟩,(R u124 Z1411 124),(R (R (R u43 Z2195 43) u44 44) u47 47),Z3192⟩,⟨(R u65 Z837 65),Z1528,Z2573,Z3415⟩,⟨Z1004,Z1636,Z2796,Z3661⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4033,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1307,Z1958,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u70 Z679 70),Z4167,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1445,(R u48 Z2343 48),(R Z3236 u47 47)⟩,⟨Z884,Z1547,Z2615,Z3486⟩,⟨(R u6 Z1069 6),(R u65 Z1682 65),(R Z2829 u56 56),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3805,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1144 71),(R u36 Z1749 36),(R u57 Z2925 57)⟩,⟨⟨Z529,Z4063,Z529,Z529⟩,Z1365,(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),Z3105⟩,⟨Z739,Z1484,(R u57 Z2493 57),Z3294⟩,⟨Z928,Z1576,(R u36 Z2663 36),Z3569⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3868,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1214 u72 72) u120 120),(R (R u36 Z1824 36) u44 44),(R u121 Z2943 121)⟩,⟨⟨Z579,Z4089,Z579,Z579⟩,Z1389,Z2156,(R u121 Z3149 121)⟩,⟨(R u1 Z806 1),Z1512,(R u121 Z2532 121),Z3373⟩,⟨Z976,Z1613,Z2745,Z3613⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4016,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1261 121),(R u6 Z1918 6),(R u121 Z2978 121)⟩,⟨⟨(R u6 Z644 6),(R (R Z4149 u56 56) u120 120),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,(R (R u45 (R Z2297 u41 41) 45) u47 47),Z3204⟩,⟨Z847,Z1532,Z2580,Z3427⟩,⟨Z1022,Z1640,(R Z2802 u120 120),Z3707⟩⟩,⟨⟨⟨(R u43 Z478 43),Z4041,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1317,(R u7 Z1971 7),(R u121 Z3038 121)⟩,⟨(R u7 Z694 7),Z1457,Z2374,Z3245⟩,⟨(R Z894 u66 66),Z1553,Z2620,Z3501⟩,⟨(R u70 Z1091 70),Z1693,Z2845,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3824,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),(R u43 Z1760 43),(R u121 Z2931 121)⟩,⟨⟨(R Z550 u44 44),Z4071,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1372,Z2117,(R u57 Z3112 57)⟩,⟨(R u48 Z752 48),Z1490,(R u57 Z2502 57),Z3317⟩,⟨Z935,Z1582,(R u124 Z2688 124),Z3575⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3876,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1225 57),(R u45 Z1869 45),(R u57 Z2951 57)⟩,⟨⟨(R u45 Z599 45),Z4097,(R u45 Z599 45),(R u45 Z599 45)⟩,Z1403,Z2166,(R Z3180 u54 54)⟩,⟨(R u65 Z821 65),Z1517,(R Z2563 u54 54),Z3380⟩,⟨Z990,Z1622,Z2750,Z3617⟩⟩,⟨⟨⟨Z453,Z4021,Z453,Z453⟩,Z1291,(R u70 Z1940 70),(R u121 Z2982 121)⟩,⟨⟨(R u70 Z664 70),(R (R Z4154 u56 56) u120 120),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1420 124),Z2329,Z3208⟩,⟨Z860,Z1536,Z2588,Z3437⟩,⟨Z1037,(R u1 Z1656 1),Z2806,Z3713⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4046,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1321,(R u71 Z1993 71),(R u124 Z3089 124)⟩,⟨(R Z709 u47 47),Z1465,(R (R Z2379 u109 109) u112 112),Z3258⟩,⟨Z898,Z1562,Z2630,Z3510⟩,⟨(R u70 Z1099 70),(R u36 Z1705 36),Z2850,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3837,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1163,(R (R (R Z1796 u67 67) u100 100) u107 107),(R u121 Z2935 121)⟩,⟨⟨Z557,Z4076,Z557,Z557⟩,Z1376,(R (R Z2141 u41 41) u44 44),(R u57 (R u45 Z3122 45) 57)⟩,⟨Z768,Z1494,(R u121 Z2516 121),Z3321⟩,⟨(R Z945 u67 67),Z1587,(R Z2722 u54 54),Z3581⟩⟩,⟨⟨⟨Z417,Z3880,Z417,Z417⟩,(R u121 Z1246 121),Z1884,(R u57 Z2955 57)⟩,⟨⟨Z612,Z4116,Z612,Z612⟩,Z1407,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47),(R Z3184 u54 54)⟩,⟨(R u65 Z830 65),Z1522,(R Z2567 u54 54),Z3386⟩,⟨Z1000,Z1628,Z2785,Z3652⟩⟩,⟨⟨⟨Z460,(R (R Z4028 u56 56) u120 120),Z460,Z460⟩,Z1295,(R u70 Z1949 70),(R u57 Z3012 57)⟩,⟨⟨(R u70 Z673 70),Z4160,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,(R u48 (R u45 Z2333 45) 48),(R Z3232 u47 47)⟩,⟨Z875,Z1540,Z2592,Z3462⟩,⟨Z1048,(R u65 Z1675 65),Z2820,Z3719⟩⟩,⟨⟨⟨Z506,Z4050,Z506,Z506⟩,Z1344,(R u71 Z2002 71),(R u124 Z3097 124)⟩,⟨(R u71 Z721 71),Z1475,(R (R (R Z2431 u107 107) u109 109) u112 112),Z3262⟩,⟨Z905,Z1566,Z2643,Z3521⟩,⟨Z1105,Z1725,(R Z2856 u120 120),Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
