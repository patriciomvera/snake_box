import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s1496294 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 128653061865496) (lf 17314136068) (lf 17314136068)) (lf 106115288703145) (lf 139103053717709) (lf 141304224686273)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 9445602264933595545776) (lf 13208364209366475784230) (lf 3211569)) (node (lf 11476983971) (lf 113263389532354) (lf 139104127639781) (lf 3424613)) (node (lf 11611234469) (lf 118761551593620) (lf 2089191) (lf 15301910628))) (node (node (node (lf 1613957) (lf 139649252048936) (lf 1613957) (lf 1613957)) (lf 8389140541) (lf 1144036915261587614) (lf 3416479)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 112713432342723) (lf 128108608659625) (lf 3522875)) (node (lf 125906229469349) (lf 15906513101) (lf 9298226494919463764140) (lf 3441009)) (node (lf 16040452263) (lf 53332287348821) (lf 70926889492573) (lf 12080021511))) (node (node (node (lf 7379454313395251101828) (lf 123158187999296) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1135012671898615964) (lf 9445746397716005126304) (lf 3260687)) (node (lf 7969822186296669536392) (lf 113812943986883) (lf 1925227) (lf 3490121)) (node (lf 89464347790445215167578120) (lf 1712209) (lf 62129856946225) (lf 3441021)) (node (lf 8855301943827497320592) (lf 123709622493385) (lf 70927023726687) (lf 11275477032))) (node (node (node (lf 270353) (lf 139651399532616) (lf 270353) (lf 270353)) (lf 96718788228421268288241712) (lf 129757943210180) (lf 3178789)) (node (lf 53330676293657) (lf 128107132035271) (lf 62129722712109) (lf 3473751)) (node (lf 163834346438699) (lf 8855446076609906966672) (lf 9445818464107209818288) (lf 10200743941)) (node (lf 170428463513638) (lf 1558297154291384394) (lf 70926889525345) (lf 16107044881)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 136901614280873) (lf 1135030266232471708) (lf 141303956119745)) (node (node (lf 117110136316053) (lf 128657893703776) (lf 117110136316053) (lf 117110136316053)) (lf 9445602263833815416992) (lf 1908841) (lf 3473717)) (node (lf 55528357437477) (lf 7315497035) (lf 139104127639725) (lf 3359079)) (node (lf 12685025453) (lf 48934106587159) (lf 17249018089) (lf 16107044869))) (node (node (node (lf 319495) (lf 117659824472116) (lf 319495) (lf 319495)) (lf 35738221977645) (lf 106390194929471084095537232) (lf 3547567)) (node (node (lf 84628054252196339615170568) (lf 131957099724906) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 125908377182403) (lf 128108608430249) (lf 3440961)) (node (lf 8412526040113556504708) (lf 8707854109071898132676) (lf 69826572574827) (lf 3391859)) (node (lf 62125695672361) (lf 53332287348761) (lf 14020102025498287898684) (lf 14362001415))) (node (node (node (lf 1417373) (lf 131954281152576) (lf 1417373) (lf 1417373)) (lf 8523358271) (lf 7181475939) (lf 3227925)) (node (lf 12684894365) (lf 127007486189767) (lf 13355938164705535475786) (lf 3342667)) (node (lf 97318121824421) (lf 62128917192777) (lf 111225898279995991730552880) (lf 3359103)) (node (lf 11363716799950966136852) (lf 119311307448473) (lf 1720445434923302974) (lf 12886089792))) (node (node (node (lf 1319057) (lf 126458065109076) (lf 1319057) (lf 1319057)) (lf 96718788228420168508112928) (lf 1892455) (lf 3227943)) (node (lf 123705863954585) (lf 128107668906181) (lf 68726792478765) (lf 3391835)) (node (lf 3288703019) (lf 1744981) (lf 958547) (lf 12080021509)) (node (lf 170428463366166) (lf 8389402717) (lf 141304359002361) (lf 16912449553)))) (node (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (lf 136902151184537) (lf 6510338135) (lf 3187075)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 111063963566275) (lf 62129454243913) (lf 3408183)) (node (lf 10773348923201055662084) (lf 7315497029) (lf 139104396091597) (lf 3506535)) (node (lf 15906349229) (lf 12617996333166656897046) (lf 16712016057) (lf 16912449541))) (node (node (node (lf 1368199) (lf 128654940913716) (lf 1368199) (lf 1368199)) (lf 106115557138605) (lf 106390194929469984315408416) (lf 3195149)) (node (node (lf 119307817394327) (lf 16644964464) (lf 119307817394327) (lf 119307817394327)) (lf 125908377247941) (lf 136904835899593) (lf 3178821)) (node (lf 96218610196643) (lf 16040730831) (lf 132507192090831) (lf 3539315)) (node (lf 11216124835161333661712) (lf 48933972287513) (lf 141304224653501) (lf 15704342535))) (node (node (node (lf 18119524358) (lf 116561655005256) (lf 18119524358) (lf 18119524358)) (lf 139650863194286) (lf 107598678076773038304280644) (lf 3375385)) (node (lf 14832607389) (lf 48933166964805) (lf 130857723322538) (lf 3391829)) (node (lf 128104984289417) (lf 132505178595529) (lf 132507192074449) (lf 3473791)) (node (lf 103366442524836) (lf 136904298930329) (lf 1153061708313116862) (lf 14362001425))) (node (node (node (lf 10067542163) (lf 138552693194836) (lf 10067542163) (lf 10067542163)) (lf 106115557171361) (lf 57731273252903) (lf 3457321)) (node (lf 123708011454621) (lf 8560226109437932765320) (lf 68727060930605) (lf 3375457)) (node (lf 3288703013) (lf 102762974726248130400632852) (lf 8389566549) (lf 13422862408)) (node (lf 3825639449) (lf 53332555767885) (lf 141304358969585) (lf 98966247473176)))) (node (node (node (node (lf 565253) (lf 128654135607336) (lf 565253) (lf 565253)) (lf 172627486801962) (lf 1144037465621446862) (lf 3260675)) (node (node (lf 118207768879251) (lf 16644866148) (lf 118207768879251) (lf 118207768879251)) (lf 55531042054213) (lf 62129454227497) (lf 3522871)) (node (lf 125905692565667) (lf 14832738507) (lf 9298240007368016167116) (lf 3342701)) (node (lf 16040468655) (lf 14564384919) (lf 141303956054201) (lf 1187847))) (node (node (node (lf 79791760533807327459983364) (lf 139650057355316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 139101174472861) (lf 123709622460577) (lf 3326221)) (node (node (lf 101715631349897) (lf 17047683198) (lf 101715631349897) (lf 101715631349897)) (lf 8412670172896167501956) (lf 136905372803241) (lf 3375433)) (node (lf 1384489) (lf 14966972615) (lf 9372026984762366017710) (lf 3219847)) (node (lf 132504104607917) (lf 136904298930391) (lf 140754468831420) (lf 17046683655))) (node (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 35738356260897) (lf 107598678076771388835266596) (lf 3178785)) (node (lf 12819095703) (lf 99135754527523827993837576) (lf 1941613) (lf 3539285)) (node (lf 8560118009301034123400) (lf 132506252353741) (lf 132506789224625) (lf 1105925)) (node (lf 846777897163456660) (lf 778333) (lf 70927023841345) (lf 15301640209))) (node (node (node (lf 1243039678253408260) (lf 126458199326806) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 141300197728417) (lf 13208364209916567371846) (lf 3260715)) (node (lf 8265006124671624741008) (lf 1663051) (lf 132507057873125) (lf 3514795)) (node (lf 7315234853) (lf 121510599237829) (lf 7852433461) (lf 14362386518)) (node (lf 35737953542185) (lf 139103322218709) (lf 141304224751857) (lf 117657945423896))))) (node (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 106115288703129) (lf 139103053717661) (lf 141304224555201)) (node (node (lf 117110136283283) (lf 139652339056726) (lf 117110136283283) (lf 117110136283283)) (lf 9445602264933595545760) (lf 16040911015) (lf 3375413)) (node (lf 93469629776035) (lf 128656686547147) (lf 130307900350669) (lf 3457381)) (node (lf 12684992683) (lf 120960574849172) (lf 2089175) (lf 15435874309))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 4094074925) (lf 1843297) (lf 3449251)) (node (node (lf 18143619768341) (lf 16644882534) (lf 18143619768341) (lf 18143619768341)) (lf 117111478853827) (lf 136905372803303) (lf 3350935)) (node (lf 125906229502117) (lf 14832738501) (lf 9298240007367613317292) (lf 3457393)) (node (lf 16040583343) (lf 48934106603593) (lf 14020102025498824900700) (lf 12885426183))) (node (node (node (lf 368657) (lf 125357211287616) (lf 368657) (lf 368657)) (lf 1135011022027194524) (lf 9445746397715736690848) (lf 3293455)) (node (lf 7969822190145161576584) (lf 118210990497987) (lf 59930565173291) (lf 3539273)) (node (lf 89464347826474012186542088) (lf 53331750395977) (lf 111225898279995991999184976) (lf 3473789)) (node (lf 1482805) (lf 136904298930389) (lf 70927023595583) (lf 12080021521))) (node (node (node (lf 401425) (lf 117661971955796) (lf 401425) (lf 401425)) (lf 96718788228421268288241696) (lf 129757943210148) (lf 3227941)) (node (lf 1297071879269580816) (lf 119311039013061) (lf 68726792478821) (lf 3490135)) (node (lf 129204227498147) (lf 5839167571) (lf 9445818464106941382832) (lf 10201636888)) (node (lf 170428463513622) (lf 1810525) (lf 70926889525313) (lf 16107315312)))) (node (node (node (node (lf 1597587) (lf 105564391079976) (lf 1597587) (lf 1597587)) (lf 136901614280857) (lf 1135030266232406172) (lf 141303419248833)) (node (node (lf 117110136348821) (lf 131956428636256) (lf 117110136348821) (lf 117110136348821)) (lf 13356277955) (lf 62129454243941) (lf 3506485)) (node (lf 55528894308389) (lf 5436448837) (lf 139104396091621) (lf 3408231)) (node (lf 15906250925) (lf 52232775720983) (lf 17249018073) (lf 16107217008))) (node (node (node (lf 581639) (lf 123157382692916) (lf 581639) (lf 581639)) (lf 68723839311925) (lf 106390194929471084095537184) (lf 3383707)) (node (node (lf 84628054252200188107210760) (lf 16644915306) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 117111747322053) (lf 136905372803301) (lf 3473729)) (node (lf 1368103) (lf 14027448523) (lf 69826572574823) (lf 3424627)) (node (lf 62126769446957) (lf 48934106505241) (lf 14020088509751603462204) (lf 15033171975))) (node (node (node (lf 1679517) (lf 16644571200) (lf 1679517) (lf 1679517)) (lf 8523358271) (lf 7181492323) (lf 3277077)) (node (lf 14832378013) (lf 8486466157489704943750) (lf 13355938164705535475754) (lf 3211601)) (node (lf 97318121808009) (lf 12396716465226405969936) (lf 111225898279994892218925104) (lf 3383707)) (node (lf 11363716797751741415444) (lf 136903762026649) (lf 14093889002892771967038) (lf 13422362641))) (node (node (node (lf 1450129) (lf 128657088397396) (lf 1450129) (lf 1450129)) (lf 106115691421873) (lf 61029942616163) (lf 3375401)) (node (lf 123708011454623) (lf 128107132035209) (lf 68727060930661) (lf 3440987)) (node (lf 3020251173) (lf 46734814781461) (lf 811091) (lf 12080685108)) (node (lf 1515577) (lf 6241820749) (lf 141304359002353) (lf 17046683665)))) (node (node (node (node (lf 73733) (lf 123156577386536) (lf 73733) (lf 73733)) (lf 136901614182553) (lf 8523620447) (lf 3195139)) (node (node (lf 5838675991) (lf 126459138850916) (lf 5838675991) (lf 5838675991)) (lf 1613893) (lf 62129454243881) (lf 3424567)) (node (lf 99517145063587) (lf 7315628109) (lf 139104396091565) (lf 3539303)) (node (lf 11879702699) (lf 12617969311018801217558) (lf 16711884985) (lf 17046683653))) (node (node (node (lf 1630343) (lf 131953475846196) (lf 1630343) (lf 1630343)) (lf 106115557138589) (lf 123710025212113) (lf 3244301)) (node (node (lf 101715631349909) (lf 138554572243056) (lf 101715631349909) (lf 101715631349909)) (lf 7822338331541218279556) (lf 136904835899561) (lf 3342661)) (node (lf 127004935774371) (lf 13893198023) (lf 132507192090799) (lf 3252619)) (node (lf 106114751783081) (lf 53332287234073) (lf 141304224522429) (lf 16107044871))) (node (node (node (lf 1302663) (lf 117661166649416) (lf 1302663) (lf 1302663)) (lf 139650863194270) (lf 107598678076773038304280612) (lf 3424537)) (node (lf 10805829783) (lf 40136939708425) (lf 1071986469458493610) (lf 3424597)) (node (lf 6789194545579406164104) (lf 132506252353743) (lf 132507057856689) (lf 3506559)) (node (lf 103366442524820) (lf 136903761928345) (lf 2105473) (lf 14362484822))) (node (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 141300197728441) (lf 61029808365639) (lf 3522857)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 68726792429645) (lf 3408225)) (node (lf 4094042157) (lf 102762974708232082422267924) (lf 8389566517) (lf 14227767301)) (node (lf 4362543145) (lf 68725987057749) (lf 141304358969569) (lf 105563317338136)))) (node (node (node (node (lf 1122437) (lf 131952670539816) (lf 1122437) (lf 1122437)) (lf 1548349) (lf 1008928926440472734) (lf 3293443)) (node (node (lf 118208171548823) (lf 138553766936676) (lf 118208171548823) (lf 118208171548823)) (lf 55531042086981) (lf 57731139051561) (lf 3359035)) (node (lf 125906229436579) (lf 15906480331) (lf 9298240007368016167084) (lf 3285391)) (node (lf 11745452199) (lf 14430036119) (lf 136904835801273) (lf 1105937))) (node (node (node (lf 110512261243017) (lf 109964048269376) (lf 110512261243017) (lf 110512261243017)) (lf 139100905971885) (lf 9445746397716005191888) (lf 3162383)) (node (node (lf 6789122479188201341064) (lf 139654889193596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1630279) (lf 132506789159081) (lf 3408201)) (node (lf 26940786663461) (lf 16040714439) (lf 9372026984762097385646) (lf 3375485)) (node (lf 132504104607913) (lf 136903762043081) (lf 140754468700348) (lf 10200743953))) (node (node (node (lf 927837191354318982) (lf 128656283091016) (lf 927837191354318982) (lf 927837191354318982)) (lf 35738356162593) (lf 107598678076773038304034852) (lf 3211553)) (node (lf 14966579351) (lf 99135754527527676485877768) (lf 62129722712165) (lf 3359063)) (node (lf 8560118009301034107016) (lf 132506252353737) (lf 141303419117745) (lf 1089543)) (node (lf 4228325399) (lf 761939) (lf 70927023743073) (lf 15435874321))) (node (node (node (lf 99516071190675) (lf 128657222615126) (lf 99516071190675) (lf 99516071190675)) (lf 106115288670369) (lf 13208364209916567371814) (lf 3309867)) (node (lf 8265006124671490523280) (lf 7181279307) (lf 139104396091627) (lf 3539297)) (node (lf 7315365933) (lf 121510330671253) (lf 2089209) (lf 15033171973)) (node (lf 35737953542169) (lf 123709890928797) (lf 141304224751841) (lf 123155503644696))))) (node (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 136902151184565) (lf 1135030266232471756) (lf 141303956250849)) (node (node (lf 99516339658901) (lf 125359358771296) (lf 99516339658901) (lf 99516339658901)) (lf 9445602264933595480224) (lf 15503777959) (lf 3391797)) (node (lf 1351717) (lf 5436448843) (lf 130307900350637) (lf 3506533)) (node (lf 15906218155) (lf 990910679573102740) (lf 1892567) (lf 15436128358))) (node (node (node (lf 73735) (lf 109963242962996) (lf 73735) (lf 73735)) (lf 8389107765) (lf 53332690051153) (lf 3482023)) (node (node (lf 13745439023113) (lf 138553901154406) (lf 13745439023113) (lf 13745439023113)) (lf 125907571876035) (lf 136904835915977) (lf 3375425)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 1957999) (lf 3482023)) (node (lf 1450033) (lf 48934106603545) (lf 14020102025498824900668) (lf 13422362631))) (node (node (node (lf 630801) (lf 126456722931776) (lf 630801) (lf 630801)) (lf 1564735) (lf 9445746396616225063072) (lf 3326223)) (node (lf 7969822190145161560200) (lf 127007083520195) (lf 61030076801099) (lf 3244363)) (node (lf 89464347826477860678582280) (lf 62127843418185) (lf 111225898279995991999184944) (lf 3506557)) (node (lf 11363464596172608667668) (lf 123709622493337) (lf 1720445434923434078) (lf 12080783412))) (node (node (node (lf 663569) (lf 123159530176596) (lf 663569) (lf 663569)) (lf 96718788228421268288176160) (lf 127558718357668) (lf 3309861)) (node (lf 1297089471455625232) (lf 128107132035269) (lf 59930565189677) (lf 3539287)) (node (lf 95669055742114) (lf 696403) (lf 9445818463007429755056) (lf 11274616837)) (node (lf 170428060712982) (lf 6510321749) (lf 70926889394241) (lf 2031633)))) (node (node (node (node (lf 1597603) (lf 109962437656616) (lf 1597603) (lf 1597603)) (lf 106115288604825) (lf 1135028616360984732) (lf 9482770506746634698944)) (node (node (lf 7822122132367603810436) (lf 16644833376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 13624713411) (lf 57731273498697) (lf 3522869)) (node (lf 55528894341157) (lf 6241787981) (lf 132507057823949) (lf 3424615)) (node (lf 12684992677) (lf 48934106488855) (lf 17249018041) (lf 2031621))) (node (node (node (lf 1122439) (lf 125356405981236) (lf 1122439) (lf 1122439)) (lf 68723839311917) (lf 106390194929471084095471648) (lf 3178761)) (node (node (lf 84628054252200188107194376) (lf 138554169589866) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 125907840344261) (lf 132506789388489) (lf 3522881)) (node (lf 6912548903) (lf 14027448519) (lf 69826438324327) (lf 3473779)) (node (lf 62126769446953) (lf 53332287332425) (lf 114852675792886373586534460) (lf 15301640199))) (node (node (node (lf 1679533) (lf 138551351017536) (lf 1679533) (lf 1679533)) (lf 1040447) (lf 1876069) (lf 3326229)) (node (lf 12684861589) (lf 1646665) (lf 13355938164705535279146) (lf 3342673)) (node (lf 128104984289445) (lf 114912858317001) (lf 132507192107217) (lf 3408255)) (node (lf 11363716799950764670996) (lf 136904298930377) (lf 14093889002892771967038) (lf 13422960712))) (node (node (node (lf 1712273) (lf 131955623329876) (lf 1712273) (lf 1712273)) (lf 106115691421857) (lf 57731273482279) (lf 3408169)) (node (lf 106113677893785) (lf 8560262142083443769540) (lf 62129722662989) (lf 3490139)) (node (lf 4094009387) (lf 102762974726248130400632900) (lf 203417436569682) (lf 12885426181)) (node (lf 4362543157) (lf 8389369941) (lf 141304359002337) (lf 17046839422)))) (node (node (node (node (lf 172037) (lf 125355600674856) (lf 172037) (lf 172037)) (lf 864792845361676440) (lf 69825498701911) (lf 3219847)) (node (node (lf 1252047977019793414) (lf 128658162139236) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 46734412161093) (lf 57731273269289) (lf 3473719)) (node (lf 125905424130211) (lf 14027432139) (lf 139104127590605) (lf 3391851)) (node (lf 11879702695) (lf 12617996333166656798742) (lf 141303956185305) (lf 17046741118))) (node (node (node (lf 1122313) (lf 16644472884) (lf 1122313) (lf 1122313)) (lf 139101174472885) (lf 123709890961617) (lf 3260685)) (node (node (lf 119307817394325) (lf 139654083887216) (lf 119307817394325) (lf 119307817394325)) (lf 8412634141899923931268) (lf 128108474212521) (lf 3162439)) (node (lf 127005338443943) (lf 14966972619) (lf 131407411994831) (lf 3449251)) (node (lf 106114751766697) (lf 136903762043093) (lf 139104127525053) (lf 2031623))) (node (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 139650795946142) (lf 107598382910851810972958756) (lf 3490073)) (node (lf 12819112095) (lf 99135754527527676485877828) (lf 129758144315562) (lf 3473749)) (node (lf 8560081976655523119240) (lf 123709085556937) (lf 141303419347153) (lf 3539327)) (node (lf 101167217803412) (lf 8265118743802991411352) (lf 70927023841393) (lf 15033171985))) (node (node (node (lf 46732801155093) (lf 123159664394326) (lf 46732801155093) (lf 46732801155093)) (lf 106115557105825) (lf 61029808365607) (lf 3195179)) (node (lf 7084274890716363292816) (lf 8560262142083443769480) (lf 68726792429613) (lf 3440993)) (node (lf 7315267629) (lf 102762974726246480931749908) (lf 7852564565) (lf 14228168788)) (node (lf 4362543129) (lf 68725718556749) (lf 141304358969537) (lf 109961363914776)))) (node (node (node (node (lf 1220741) (lf 16644374568) (lf 1220741) (lf 1220741)) (lf 4362575925) (lf 1144037465621446814) (lf 3326211)) (node (node (lf 963857191877664902) (lf 139653278580836) (lf 963857191877664902) (lf 963857191877664902)) (lf 11953868503918762827780) (lf 62129453998121) (lf 3391803)) (node (lf 99517413531813) (lf 14027432133) (lf 8855504637150434525356) (lf 3375473)) (node (lf 16040452267) (lf 999917878962077846) (lf 1153058409375531192) (lf 10200743943))) (node (node (node (lf 6198790635083801870468) (lf 116561118134336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 139100905971869) (lf 8302034753247350751392) (lf 3211535)) (node (lf 7969714099905612644488) (lf 56630687899719) (lf 136904835670185) (lf 3424585)) (node (lf 89462576903014139050622984) (lf 16040845519) (lf 9372022478413690945710) (lf 3391869)) (node (lf 7084346957107568115856) (lf 119311441666201) (lf 139104060407996) (lf 10201735192))) (node (node (node (lf 1187857) (lf 131954818023496) (lf 1187857) (lf 1187857)) (lf 35738222010417) (lf 130307766132901) (lf 3277089)) (node (lf 999903581619609750) (lf 99135754527527676485861384) (lf 68727060930667) (lf 3408215)) (node (lf 1400875) (lf 8265082710607389065360) (lf 9445818464107210014928) (lf 1187845)) (node (lf 3825524759) (lf 761931) (lf 70927023743041) (lf 15436226662))) (node (node (node (lf 117108257235091) (lf 131955757547606) (lf 117108257235091) (lf 117108257235091)) (lf 141300197630113) (lf 13208337187768711561254) (lf 3522861)) (node (lf 11208532131) (lf 181426532745291) (lf 132507057873101) (lf 3375461)) (node (lf 90673421238059478307651620) (lf 120960776315076) (lf 2040039) (lf 15033475168)) (node (lf 31339638497305) (lf 139103322218701) (lf 141304224751809) (lf 125354526933016))))) (node (node (node (node (node (lf 1597575) (lf 139648178307096) (lf 1597575) (lf 1597575)) (lf 101716973658265) (lf 1008927826794610844) (lf 141303956250817)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 9445602264933327044768) (lf 1071984270166769830) (lf 3424565)) (node (lf 29140078370853) (lf 5167996997) (lf 139104127639757) (lf 3539301)) (node (lf 11879686309) (lf 1761367) (lf 139654621610198) (lf 15704342533))) (node (node (node (lf 188423) (lf 116560312827956) (lf 188423) (lf 188423)) (lf 8389107757) (lf 53332555735073) (lf 3514795)) (node (node (lf 48929945346069) (lf 139653412798566) (lf 48929945346069) (lf 48929945346069)) (lf 117111747289283) (lf 136904835915945) (lf 3408193)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 62129856929895) (lf 3359091)) (node (lf 35737416605737) (lf 53332287348809) (lf 14020102025498824769596) (lf 14227767303))) (node (node (node (lf 1207006484530069508) (lf 128655746220096) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 532543) (lf 6913040483) (lf 3178773)) (node (lf 10805813397) (lf 118211393167559) (lf 61030076801067) (lf 3260747)) (node (lf 89464347826477860678565896) (lf 62128917192781) (lf 111225898279995991998988336) (lf 3539325)) (node (lf 11363716799950966136868) (lf 136903762026697) (lf 1720445434923434046) (lf 12885426193))) (node (node (node (lf 1187977) (lf 125358553464916) (lf 1187977) (lf 1187977)) (lf 96718788228421268019740704) (lf 129757741613220) (lf 3162407)) (node (lf 106113677910169) (lf 114912455598217) (lf 68726792478797) (lf 3359067)) (node (lf 1417261) (lf 712787) (lf 958563) (lf 11275378728)) (node (lf 1396149973103722518) (lf 6510321741) (lf 70926084087873) (lf 2031761)))) (node (node (node (node (lf 873787397950718084) (lf 116559507521576) (lf 873787397950718084) (lf 873787397950718084)) (lf 136902151184553) (lf 1826911) (lf 3162371)) (node (node (lf 7822230220957683957892) (lf 138553498501216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 13624729795) (lf 57731273498665) (lf 3359031)) (node (lf 10773132750418941878276) (lf 6241755205) (lf 132507057823917) (lf 3457383)) (node (lf 15906218149) (lf 12617996333166656897094) (lf 16712016089) (lf 2031749))) (node (node (node (lf 1237127) (lf 126455917625396) (lf 1237127) (lf 1237127)) (lf 68723570810925) (lf 106390194929471083827036192) (lf 3178765)) (node (node (lf 88520954929301) (lf 139653681234026) (lf 88520954929301) (lf 88520954929301)) (lf 125908377215173) (lf 132506789388457) (lf 3547567)) (node (lf 1324114368224616454) (lf 14966989007) (lf 140203907735787) (lf 3506547)) (node (lf 11215908654132547092496) (lf 53332287332377) (lf 141304224653533) (lf 15435874311))) (node (node (node (lf 918828892453732484) (lf 139650862661696) (lf 918828892453732484) (lf 918828892453732484)) (lf 140200686117039) (lf 59930162520133) (lf 3277079)) (node (lf 14832345237) (lf 44535120453701) (lf 130857723322570) (lf 3375445)) (node (lf 101716705222793) (lf 123709085573321) (lf 132507192107185) (lf 3441023)) (node (lf 103915996881045) (lf 123709622395033) (lf 1720444884026638398) (lf 14227767313))) (node (node (node (lf 10134659219) (lf 16644735060) (lf 10134659219) (lf 10134659219)) (lf 106115557171377) (lf 61029942616103) (lf 3424553)) (node (lf 123705863938201) (lf 7969930299079227113608) (lf 68727060930637) (lf 3318163)) (node (lf 7315234859) (lf 102762089264516544363790356) (lf 8389566565) (lf 13422362629)) (node (lf 3825639465) (lf 8389369933) (lf 141304359002305) (lf 92369177608216)))) (node (node (node (node (lf 303109) (lf 126455112319016) (lf 303109) (lf 303109)) (lf 516157) (lf 8523604055) (lf 3227907)) (node (node (lf 87421443301523) (lf 131956697071716) (lf 87421443301523) (lf 87421443301523)) (lf 55530505183301) (lf 62129454227529) (lf 3506487)) (node (lf 99517413499043) (lf 13758980293) (lf 139104127590573) (lf 3309933)) (node (lf 12819243183) (lf 12617996332616565440534) (lf 141303956185273) (lf 139271))) (node (node (node (lf 40134926082057) (lf 138550545711156) (lf 40134926082057) (lf 40134926082057)) (lf 139101174472877) (lf 123709890896033) (lf 3293453)) (node (node (lf 101715094446217) (lf 16913465468) (lf 101715094446217) (lf 101715094446217)) (lf 8412670172895966150788) (lf 136905372803273) (lf 3342663)) (node (lf 1035923583015338118) (lf 16040714443) (lf 9372026984762366017742) (lf 3187075)) (node (lf 132503030833321) (lf 119311441764505) (lf 140754468831452) (lf 16912449543))) (node (node (node (lf 1695903) (lf 125357748158536) (lf 1695903) (lf 1695903)) (lf 1581121) (lf 107598678058756990325784612) (lf 3522841)) (node (lf 14966595743) (lf 99135754491495030974873608) (lf 130857655943338) (lf 3490133)) (node (lf 8560118005452542083208) (lf 132505178579145) (lf 132507057660081) (lf 57349)) (node (lf 103366241058964) (lf 9150593986187843240088) (lf 70927023841377) (lf 15033573472))) (node (node (node (lf 1243022086067363844) (lf 125358687682646) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 141300197728433) (lf 56631493189671) (lf 3244331)) (node (lf 8265006124671624773776) (lf 8560262142083443753096) (lf 110016382146554406048989228) (lf 3490145)) (node (lf 4094009381) (lf 102762974726248130400518164) (lf 7852564533) (lf 14362001413)) (node (lf 3825541145) (lf 123709890928845) (lf 141304358772929) (lf 116558433779736)))) (node (node (node (node (lf 1351813) (lf 138549740404776) (lf 1351813) (lf 1351813)) (lf 4362575917) (lf 1144037465621381278) (lf 3350935)) (node (node (lf 963857191810515078) (lf 128658296356966) (lf 963857191810515078) (lf 963857191810515078)) (lf 11953940561512800755716) (lf 136904835916005) (lf 3440955)) (node (lf 125905692598437) (lf 14832771277) (lf 9298240007368015970476) (lf 3408241)) (node (lf 12819226791) (lf 1777753) (lf 2072701) (lf 11274616839))) (node (node (node (lf 7379382255801213173892) (lf 117660629778496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 864795044384964764) (lf 9445746397716005191840) (lf 3244303)) (node (lf 7969822190145161576596) (lf 1468229558448218118) (lf 8855486620552901755048) (lf 3457353)) (node (lf 89464347826477860678582308) (lf 8781650092566125297862) (lf 1974385) (lf 3416479)) (node (lf 8855234388183685070992) (lf 136903762043033) (lf 2089087) (lf 11274616849))) (node (node (node (lf 139273) (lf 138551887888456) (lf 139273) (lf 139273)) (lf 96716463925156082222497824) (lf 130307497435301) (lf 3326241)) (node (lf 1318945) (lf 128106595147973) (lf 62129722712141) (lf 3424599)) (node (lf 7181017131) (lf 8855378520966094717072) (lf 9445818464107210014896) (lf 1089553)) (node (lf 1396149973103722518) (lf 778315) (lf 70927023611969) (lf 15704342545))) (node (node (node (lf 99516339626131) (lf 16644751446) (lf 99516339626131) (lf 99516339626131)) (lf 7121298999747529801888) (lf 13208364209916567142438) (lf 3178801)) (node (lf 11476967587) (lf 129206375243971) (lf 132507057873069) (lf 3391845)) (node (lf 11879686315) (lf 120960776315028) (lf 2040023) (lf 15301640197)) (node (lf 35737953443865) (lf 139103322218653) (lf 141304224686305) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc43f83a11119 0x228c24588b0917b 0xec0ab48bf9132 0xa3426748c18242) (w 0x231631187409187 0x18f2463c63d00a1 0x18f602886130e72 0x1692464c29910a9)) (q (w 0x233627588cb8456 0x13a467c24d0b8d 0x1a3a468c5090a0e 0x1cdc30748d38e96) (w 0x183c39b862e91ab 0x246bc001008e 0x11ea308c6110c1e 0x185431848d98a4e))) (q (q (w 0xc6c0274631808e 0x236e26884d70322 0x246ec62b0d9d 0x1b6a309c6150c26) (w 0x4b40f0461591ba 0x238604981e291bf 0x2471c6250e05 0x1c94387463d8c7a)) (q (w 0x16da472c6950e1f 0x1d2c335431b8636 0x1692474c70911cf 0x23ae2b9822b0bb2) (w 0x23b622484db0995 0x119423183250565 0xc94287804e91df 0x78a478c46508c6)))) (q (q (q (w 0x1a4c0e482630146 0x18ac31186830d4a 0xc6a479c7490e9e 0xd942b6431b8632) (w 0x23de118804e91eb 0x115a47cc44708a5 0x13a47dc5750532 0x74c06888fd8646)) (q (w 0x1c2247fc37f0702 0x11f434189018e96 0x240e0f7812d0396 0x19e2482c225038d) (w 0xd941b946798e36 0x18fe31f8050920f 0x1b7c484c7350e9d 0x16e2486c5cf1217))) (q (q (w 0x189c360490f8a02 0xbda489c2d91223 0x18ac34d4915855e 0x1ddc2bf878c8d37) (w 0x19a63998668922f 0x169a48cc44708ad 0x4840e8491b87d2 0x247e3a58748923b)) (q (w 0x1ae2490c8e30d11 0x1cfc3684923923e 0x249e37c868a924b 0x1c9436a49298dae) (w 0x24b61b9892b8e06 0x13a497c6270dad 0x6ec0ac4931846e 0x18a43464933841e))))) (q (q (q (q (w 0x24d620985c88d1b 0x1a0a49bc6210e15 0x72c0f0893991a6 0x1e2249dc017002a) (w 0x174c30285c70a56 0x6400a8906927b 0x250648f8682927f 0x16da39ec73f0e79)) (q (w 0x145c02749438802 0x1a0c3a58726928b 0x189433849478ada 0x252634481430ce3) (w 0xdca4a5c2210b4d 0x105c2e4494d86c6 0x25460498916929f 0x16924a9c2b1009d))) (q (q (w 0x1d042e382610a82 0x188431187490d4e 0x544a645418c56 0x150434349558032) (w 0x8ac0e286830d0a 0x1d922a0c017002a 0x12e43c449578286 0xdbc2b4837692b3)) (q (w 0x98a1bbc3e506df 0xfb41ba495b843a 0x257e096876492bb 0x258625184b90f06) (w 0x258e347874b0d49 0xfdc4b2c2ab06f9 0x25a6296848092cf 0x7824b5c2af08c9)))) (q (q (q (w 0x25b63a786230d26 0x19524b7c52b0b8d 0x144c02746558df2 0x1bfe39f86fe92e3) (w 0x1e224b9c91f0b8d 0x258416e89758692 0x258600c80130912 0x255a4bbc73f0d09)) (q (w 0x5c0098489097a 0x25e64bb86a692af 0x1bd246ec8dd0e91 0x67c02d497b8c46) (w 0x25fe48f86f092fb 0x1bfc33649818b8a 0x261620a85c89307 0x172449e84150ef5))) (q (q (w 0x248e49185c6927b 0x115622a856708b5 0x11f222dc9550ee5 0x262615e8987888e) (w 0x1b4a4c5c44708f1 0x10441c7498d918a 0x244e4898710931f 0x25c24c8c8c50d0d)) (q (w 0x142c2dc49938a22 0x265e1578460932b 0x246600c80171231 0x1e424ccc92d11f5) (w 0x247c37e499b8bf6 0x19be39a866e933b 0x16ea339c6290ce5 0x1434027499f846a)))))) (q (q (q (q (q (w 0x268e4c189189343 0xdba4d2c3e90851 0xd244ac49a787e6 0x25840a182dd0eca) (w 0x6400b80130912 0xdda4acc6bb0cda 0xb721bbc019002a 0xd24248852b1246)) (q (w 0x1bca491c0190026 0x1ae24b0c6d10e7e 0x116a4d4c7090e96 0x187c32249ab8d9e) (w 0x6ec13f461f80a2 0x544d346458402 0xdec0eb49a78032 0x26be15e8478935b))) (q (q (w 0x12be09084af08c5 0x1dfa4d8c9190efd 0x1dfa4d1c7831346 0x26ce2ba876f0962) (w 0x12ac4d8c9b10f05 0x255a4dac4890946 0x122425884a51346 0x268e48086fc92af)) (q (w 0x26de31587491269 0x248a4dcc1ad028d 0x26ee3b787830496 0x7524dec57f0eed) (w 0x22447f81d3031a 0x26e247fc75d0022 0x26e600b80130926 0x1dec2fd83ed0f21)))) (q (q (q (w 0x23fc3b983a106ea 0x1d841058019002a 0x1b3c1c4839f12a2 0x92c2e487490c56) (w 0xe262e989bd0716 0x1dbc25e895f12ad 0x23fc3c187730746 0xe7c105859d0afa)) (q (w 0x257e2bd879292af 0x25443b089570712 0x23744c24389937a 0xf443b9877b12aa) (w 0x1d2449e49bf8796 0x1dcc4aa86cf0c56 0x26fc2be88ff0f06 0x25443b0820b0496))) (q (q (w 0x26f449ec95f0ba6 0x177c4df49c18712 0xf443c9877b0496 0x26aa4e1c59d0af6) (w 0x26fc3a4862b11fe 0x26ae10585df130a 0x26d43c485dd12dd 0x18ac31287490e06)) (q (w 0x1dcc4aa86cf0daa 0xf442be88ff0f06 0x270c12589ab0ef6 0x25be4a887610416) (w 0x2566368862112b1 0xe244e0896f12bd 0x23fc3b94389937a 0x82c1cf83a11357))))) (q (q (q (q (w 0x18243bd89510ec2 0x26fe4de83890eda 0xd24369897b0851 0x1dcc3b7895507e6) (w 0x17124bdc3cb07a6 0x1dcc295895511ba 0x82c2be88ff0f06 0x10544df897b1383)) (q (w 0x1dec3c887930f12 0x18242fe85f50c0e 0x26f44a887610ba6 0x1b6a1c4c3890eda) (w 0x18541c7497b8e96 0xd8c1bb8415137f 0x1dcc3b7877b057a 0xf4c1e887830f26))) (q (q (w 0x16742be857b0796 0x1dec4ac83769387 0xf4c1e887730ede 0x1d8410589c30796) (w 0x4b40a1437792a2 0x24643bf84b30eca 0x1884312866d0e06 0x1dcc4aa86d10daa)) (q (w 0xddc2be88ff0f06 0xe244ab89c30912 0x1d8410580170026 0x1dea1c4c9bd12a2) (w 0x255e1d085711336 0x1dcc4acc20b11fd 0x25443b0839f12ae 0x1d9409588c092af)))) (q (q (q (w 0x19ac34989b903c2 0x1d3c3b7862b0c46 0x92c2e289230e92 0x17f43c4876d0a56) (w 0x15d43c8877f0bf2 0x1e4c3b984150ae2 0x15f42bd88ff0f06 0x1d82311c5d30416)) (q (w 0x1db2460c95112b2 0x127c3c487931376 0x17e42f485fd0962 0x15c42ba87910efe) (w 0x1d8431188c10ee6 0xe244ab85d312a2 0x15c44d54623937a 0x188c3bd85fb0f22))) (q (q (w 0xe244a887610416 0xe8c4d946238b16 0xe7c2ce88ff0ee6 0x23a40a149578416) (w 0x1dbc09682bd08fa 0x1dfc25984b10eca 0x12243c187730aea 0x4c2ce857d11fe)) (q (w 0x25662b3820b002e 0xe3a4cdc7350dbd 0x10544c289ab9216 0x92c15e85df1367) (w 0x15f42bd87830f26 0x255c1bb89589377 0x1d844de83890c46 0x12540a1437792a2))))))) (q (q (q (q (q (q (w 0xe2600b8013025a 0x1bf2311c24b0b91 0x26d44ba49598e96 0x26f620a862292eb) (w 0x1a0c315874912be 0x1da400b80150396 0x1dfa4afc5d306ee 0x25042e249c38966)) (q (w 0x15f43c1852b0396 0x1e2420a8017002a 0x1db42fa86070f26 0x174c1bb876912be) (w 0x1e4c12485408beb 0x17cc3b687910f12 0x1dec30485fb0c0a 0xddc3b489170bea))) (q (q (w 0x151a2a0c5d30f1a 0x25ec33545f589b2 0xe9c15e89b9071e 0x127c3b787650f06) (w 0xdf248bc4b10966 0x26ea2d7c4610b5e 0x16bc157876f074e 0x15fc3bb8415122e)) (q (w 0x1e243c9877b0eda 0x17e42f485fb0bfa 0x1dcc3bf87910796 0x15a42bc85770ae6) (w 0x1da44a887610a82 0x116a2a0c78d06ee 0x24ea22dc39f0796 0x1e0c3c9812d0496)))) (q (q (q (w 0x1db43b2857d0af6 0xb722d7c2110426 0x189435d870312ea 0x1b4636886d50c42) (w 0x12cc3b783890ec9 0x122448c877f0962 0x1c0c36b845b0b3a 0x188431286270cda)) (q (w 0x72c34286890d16 0x1ddc2d7857d0f06 0x1d8400b80150afe 0x16be1bb876912a2) (w 0x1886315870908f9 0x7143c4821b1329 0x18ac33586831372 0x4b412581e10d1e))) (q (q (w 0x15f42bd87830f26 0x844109876d0eca 0x25443b08017002a 0xe24474847a8c4f) (w 0x1dbc3b2812d0a56 0x12cc3c187930f12 0x15ec24484ab0962 0xf2c313859d0afa)) (q (w 0x15cc3b9877f0f22 0x16bc2b385790aee 0x1d841bb87690a82 0x26c21bbc78d12a2) (w 0xe2624484b1094a 0xaf448c89a308f9 0x25722a0c76f088e 0x17ec31587910d9e))))) (q (q (q (q (w 0xe84311877b0e92 0x6400a893d0716 0x16be3bb83630ba6 0x1e2420a83a11381) (w 0x1db430486070ef6 0x1ddc3c987730b5e 0x15fc2bd858b11fe 0x1e344a887610ed2)) (q (w 0x16be2e9837703d6 0x168c313c91f0e75 0x1a0c11281cc8d0b 0x1e444c287490c56) (w 0x1db430485fd0ef6 0x1ddc3c981db03da 0x542d7857f0af6 0x174c1bb878d002e))) (q (q (w 0x92c1d689228b5f 0x1dec3b6876f0f06 0x12c424f87890f26 0x17e42f485fb0bfa) (w 0x15c42ba87910efe 0x16542e988c10ee6 0x1d940fc876c9183 0x1dfc3c884b30bfa)) (q (w 0x23043b485770ae6 0x4842d884629183 0x1db40f98765123a 0x15d43c8877f0bfa) (w 0x1d8447f87730ae2 0x23042c581eb12a2 0x1e442fe876c8b63 0x16c43b4857303da)))) (q (q (q (w 0x16be1bb878d0b5e 0x105431586db071d 0x1dec3678363057a 0xf4422d87730ede) (w 0x1e4c1cf83cb07a6 0x15ec2ce87770f06 0x25443b0857f0afa 0x1b444aa445b83d6)) (q (w 0x1dcc3b7877b0eee 0xf2c1e983d1077e 0x122400c8013073e 0x15b423985ce877f) (w 0x1b6c3938749071e 0x10541b986cf0c56 0xd8c00c80150742 0x18ac3a485ce88e7))) (q (q (w 0xe243c486fd0a56 0xe8c1c5876f096e 0x24644e180408717 0x3cc38180c30712) (w 0x25bc36a876d0c4a 0x11cc3bd838b06e6 0x4447f877306c6 0x1d743ac8019002a)) (q (w 0x1d841df84890122 0x1e0c2bf877712a2 0xe2e2bd87930afa 0x12cc25e85410efd) (w 0xe2c3b481ef0eca 0x1ddc3c181dd03b6 0x116c244857f0afa 0x24941b741db83d6)))))) (q (q (q (q (q (w 0x10541c783e50dba 0x1dcc3b7877b057a 0xe7c1e583d307a2 0x1ddc2b48019002a) (w 0x1e4c2be87830afe 0x244c23c438b8af6 0x1e243b7852b057a 0x15d43bf84ab0962)) (q (w 0x4c47f89570ee6 0x15fc3bb85670032 0x15ec3c9857d0f06 0x1d921dfc59d0912) (w 0x15dc0f7877f0966 0xe2c2ce83bf0ed2 0xddc0f585af03b6 0x76e3c689510ec2))) (q (q (w 0x13a1bbc24b0b8d 0x9344c2438b831a 0x116e208842a877f 0x1afa239c4d908c1) (w 0x4c40ab45418e4a 0x16c60c7804e8b5f 0x18962b281990ab9 0x1afe065832712e1)) (q (w 0x30a368c23503a5 0x2032381c20d01e6 0x205a460c48d091e 0x230646088590936) (w 0x23a642e849b1035 0x225a47fc2390b75 0x122c43c48e991d2 0xee4221491390ee)))) (q (q (q (w 0x1a403687d30fae 0x127424b8814922f 0x203424c8856923b 0xada474c8e9123a) (w 0xf3443a491d8646 0xee442949238776 0x21da491c92310aa 0xaca49dc8850772)) (q (w 0xffc290493d8646 0xc024aac327009e 0xffc49849578636 0x10fa4aec5b70b72) (w 0x25724afc0f107fe 0x14542db495d928a 0x25764ae896f87fa 0x264a498c2391261))) (q (q (w 0x25c62dd85b90806 0x25c449885111285 0xc5c15b49438c02 0xbec46b4975851a) (w 0xdb24cac15f07c2 0xa6422889b19256 0x26ee03a81c89373 0x11424e0c2bd071d)) (q (w 0x1d41b849c38532 0x23ea4e3c363138b 0x18bc02349c98216 0x1d7402e863c8c5f) (w 0x1d44a6405d8f32 0x1e6604981e48ebb 0x25360bb817104d1 0x235a4e5c4110721))))) (q (q (q (q (w 0x1cc0ea49cd8536 0x1a3c3a58650939f 0x4b423e49d18156 0x275627185a493a7) (w 0x11424ebc24703c5 0x14b423d49d9852e 0x277615e847c93b7 0x1c024efc3490a85)) (q (w 0x91c0f048c5918a 0x278e20a85c493c3 0x1ab24f2c52d08f1 0x17ac2db46298c52) (w 0x1ab612489348bd7 0x1102476c99511d9 0xfa42d149e78842 0x27ae1b1837093d3))) (q (q (w 0x17124dec5df1379 0x25ec34149ed8a52 0x27c649c81e293df 0x27a24f9c36306d9) (w 0xa641b649f58bc2 0x27e60d6854493ef 0xe424f7c9ef0391 0x1b3c049862b0db6)) (q (w 0x27ee04983908db7 0x27aa4fec579138d 0x18541b649bf937e 0xd8c15e8299071e) (w 0x1b7439f872893ff 0x280e37c86969403 0x9342e74a058dc6 0x1d4c497836c940f)))) (q (q (q (w 0x71c49088fa9413 0x1c32505c5750216 0x283e3a78a0d8e6a 0x1d3c349c7350d25) (w 0x92c4b686229423 0x24dc3944a138bba 0x24de096856d08f6 0xeb450ac3490851)) (q (w 0x2866096847a942f 0x10aa50dc0750395 0x4ec2a24a1d81c2 0x1a3e4ac868e943f) (w 0x25662bb810b11f1 0x288603982930701 0x288e293844b08f1 0x188a512c73d0de5))) (q (q (w 0x18ae39d862b0e92 0x169a513c6270b89 0x2240624a298c4e 0x28b63a5871c9457) (w 0x28be2a187498e92 0x28c63a3868d038d 0x1712519c9010e75 0x239c3934a358a56)) (q (w 0x1962473c56d0286 0x79246ac00111aa 0x25ec3784a37825a 0x28ee11285a69473) (w 0x10aa51ec4d908c5 0x3844fd8a3f9472 0x290e1b389fa9483 0x1bda522c4dd0b45)))))))) (q (q (q (q (q (q (q (w 0x25fc21546f78df2 0x29262248452948f 0x78a525c8d30d9d 0x27ec1258a4d940a) (w 0x1712527c09303ea 0x26ae29582bd1356 0x722528c4db1491 0x135236bc6d7124e)) (q (w 0x1c9439149278602 0x2452392c5490e47 0x169a48ac06d00ce 0x2452529c22b0ae6) (w 0x283c2e249158962 0x28561d38a1494ab 0x15b42e289090e55 0x295e38786e09213))) (q (q (w 0x134252cc38f08f2 0x13ac4e14a5b8a4a 0x1c3c23c4a5d888e 0x1a66357869894bf) (w 0x29863a0869303c5 0x298235ec7350d79 0x298e1258a5303da 0x1d42360ca030d81)) (q (w 0x1cd43294a0394be 0x1c0639a87008ca7 0xdb2369c7350da5 0x245252fc5a3131a) (w 0x6b42a54915878e 0x299627185a28a97 0x115a533ca57071d 0xe3a495c36d1256)))) (q (q (q (w 0x264a534c56d1402 0x1142535c01d019a 0x71a4d1c4791346 0x1cdc31d49219242) (w 0x260e4c181428c77 0x28062b68a0113f5 0x29b62238449113d 0x1f3c3d387730c79)) (q (w 0x42c49089588f4f 0x1ea43e8863c94df 0x238c3964a718eee 0x23d614c88f508a2) (w 0x219a539c3b506fd 0x27da53ac5790aee 0xe024fbc3ad06ca 0xdb253bc01d0042))) (q (q (w 0xc44be4a7986ca 0x1ca6394856c92fb 0x26e253dc1f313c1 0x179452949b9888e) (w 0x29fe190835c94fb 0x23bc540c02108c9 0x2a0e110884691df 0x150a542c3a113e5)) (q (w 0xd24293849109ba 0x12c026823e950f 0xff41ff804e9513 0x100c200804e9517) (w 0x6b41248260951b 0x2a3e409888b1122 0x1c3439a874f0b8d 0x280e50185c68e1b))))) (q (q (q (q (w 0x2a4604983ab0725 0x946129805504a1 0x15a40498a4d1521 0x12c024851c84a7) (w 0x2a4e24c89f8949b 0x2a56223852b08f5 0x146a35ac7370d69 0x268228cc519009a)) (q (w 0x1364268451b8a1e 0x2a5e15684609343 0x169454cc73d0e3d 0xd6c2b14a9b8a8a) (w 0x28b43844a9d8c16 0xbba516c5430e13 0x171254fc2bb0682 0x189c2d24aa18a5a))) (q (q (w 0x2a9648589fa9547 0x30a553c0930fed 0xbd2554c03b07a6 0x2ea555c3410576) (w 0x1b7c1c84aad8076 0x1cc0e446df8e6a 0x2ac62238866955f 0xe52559c73d0db9)) (q (w 0x24c0f881e5140a 0x157c1908562956b 0x10e621c8564956f 0xe3a55cc4dd0b49) (w 0x18da55dc41706ce 0x14231bc0470dde 0x13fc027463b8c76 0x1afc2dd44fd89fa)))) (q (q (q (w 0xc5c23046bf8b72 0x1c5255ec503099e 0x1cd434347158e7e 0x31255fc1c70d0f) (w 0xcc42b24ac18076 0x13ec2dc4ac38abe 0x2b1e3a485c6958b 0x98a564c03b0185)) (q (w 0x702565c0e103f6 0x1cdc3304acd82fe 0x111c00081110c1e 0x25d601089748c1f) (w 0x49a092c01f0249 0x7c0944127803e 0xae601082b88253 0xada15ac0210569))) (q (q (w 0xc409b42b78042 0x3de03480f6826f 0xaca0e0c06b0381 0xbc04f42b38042) (w 0x276017809c813f 0x3ea01fc02d007d 0xb401e40fb80d2 0x3e603480f8807b)) (q (w 0x6f207ac06901e9 0x1ac0df41bd80d6 0x23e00e808e837f 0xd7a046c01d0119) (w 0x1b41b0435f80da 0xd76036835c86c3 0xb2a016c02d0081 0x8448e40418066)))))) (q (q (q (q (q (w 0x2476010893c8597 0x2b32036c06d14fd 0x5403b406b80d6 0xd2e032834a80ef) (w 0xa7201cc0130071 0x6414f429d8032 0xafe01582be853f 0x442097c029025d)) (q (w 0x5c0874111802e 0x6be03181ae821f 0x39203cc01500f1 0x18407140e580c2) (w 0x6c603181b081c7 0x241204ac0270129 0x180c4af49058ae6 0x25662478958927b))) (q (q (w 0x2aa24afc5731475 0x122c54a4a3b8426 0x25a6225896894ff 0x2a1a4eac56f13a9) (w 0x5c3074a878bc2 0x23362b788cc8c1f 0x29724ffc57513fd 0x1a435f4a5d8922)) (q (w 0x1afe014863c80d3 0x26e254ac0270c79 0x111c4d149b9891a 0x24ae2ba892a9347) (w 0x282a537c57714dd 0x7c44794a0b8936 0x185e30b800091e7 0x230cc6190001)))) (q (q (q (w 0x1874000461b8c36 0x187631a80468003 0x11a319c633008d 0x190402840478c72) (w 0x14632180508c6b 0x15b20bec67d02f9 0x1c9c2b646398e5a 0x190e395856c8c83)) (q (w 0x15b233ec72f0ad9 0x1be4371456d8e62 0x1bb637c86ec8dc7 0x1a8232bc6af0cad) (w 0x1abc0be46a18d5e 0x1abe3a586e682fb 0x1a72320c74b0c81 0x1cfc374469d8e7e))) (q (q (w 0x1ba639f87288dcf 0x199a321c7350c85 0x1ce433a46678e6e 0x192639986488ceb) (w 0x185a331c7330cc5 0x1c6c36346178e66 0x186638d86188d8f 0x18d230ec71b0c39)) (q (w 0x1bbc30d46358e36 0x14637780508c37 0x197a326c6a30c99 0x1a8c000465f8d46) (w 0x11e35180468003 0x3a017c02f001d 0x8c00746a38eb2 0xc6018800e8047))))) (q (q (q (q (w 0x3a019c033001d 0x1e6c007405380a6 0xe001805a801f 0x16a002c00500b5) (w 0x9401c4007800e 0x6c01f403980be 0xf600d803c807f 0x1aa00dc01b0059)) (q (w 0x44351402d8326 0x8e3ad802280b7 0x278a007c75f001d 0x178c466406b8bae) (w 0x1bbe1d189fe8d47 0x257237cc57114b9 0x15d44dc471b8c06 0x1ca62478a6e8e4f))) (q (q (w 0x982395c10911f1 0x4b40f0872d92c6 0x492397c24703e6 0x61426b47318302) (w 0x7cc1304185899e 0x42c0e34733848e 0x634093473583f2 0x1cde04181d503a6)) (q (w 0x1cc239cc10b1209 0x614291473181fe 0x13ac416473f899e 0x1cda3a5c95f0b46) (w 0xa9c39f40098012 0xfa441542a7851a 0xdf239bc5a5044a 0x168a3acc381019e)))) (q (q (q (w 0x13ac44a47378e6e 0x7d43f7479b89ba 0x19c00d48cd83e6 0x19e15182ee8037) (w 0x10624aeca0503c9 0x274a20cc41d00ae 0x227441088a7088e 0xd2401b82da883b)) (q (w 0x274e12685c89373 0x225a4ffc01f1501 0x1e6e3cd88a909c6 0x22d445385270991) (w 0xfa44444a5d915e 0x276e22589da94df 0x10b2540c3390081 0x6140b24aa981c2))) (q (q (w 0x2b3602c833509ae 0x22e2567c4fd099d 0xfa44484ad193a6 0x2b56049839495a7) (w 0x2b5e045823303a5 0xbd256cc34711ad 0x220a56dc32f0672 0x21d256ec8910822)) (q (w 0x2b7656e8413082e 0x172239ac21d0e69 0x250612487351282 0x2b7e31a865d01c5) (w 0x2b8e1f28ae18856 0x2b96308865901c5 0x18f2573c22311ad 0x1f943c6c7b50f1a))))))) (q (q (q (q (q (q (w 0x2bae22386e895d3 0xdb2576c6170d89 0x21e2577c3f10536 0x1ba42238af18afa) (w 0x2bd63a689d295e7 0xd94579c88315e6 0xafc00086b695ef 0x197257dc02b15f3)) (q (w 0x10ac07182fd0d8e 0x2bec1c7897b0de2 0x112414c829b00ea 0x27ac39a83e1088e) (w 0x1b9c374893f06da 0xf941b2892512ee 0x38c30e865c8d8f 0xc1403a82230c3b))) (q (q (w 0xf844f58735038e 0x15b4375892f0d1a 0x42c1b286430cfa 0xa6457c493f80ca) (w 0x2be6223802b06da 0xf840e3830515cd 0x1b3c36c86af0d1a 0x42c1b2893f15f2)) (q (w 0x76c0f780650056 0xe3c1c884290856 0xf9436386dd0de6 0x15f444346c786ca) (w 0x24fe37484470db3 0xa4419283230b6d 0x24fc57a4afd8636 0x2bdc363893f9122)))) (q (q (q (w 0x1d32363c36515ba 0x2bfe4e98af78dd2 0x2c0e4438b01888e 0x1b1c57983a1127d) (w 0x205a363c36515ba 0x2bce223893f8afa 0x2c164108af50dd2 0x1b1e56e83650d8e)) (q (w 0x10a4378891f13a5 0x2b8a583c38f059e 0x1d4c37885c90492 0x1ac2584c6e312f6) (w 0x2c1c585c29f0c22 0xf8403a83071612 0x2494373836d13d6 0xf941b383a115ea))) (q (q (w 0x1f64442889d10ee 0x2b74363877f0f5a 0x16ec11c88d08d8f 0xc2422a4b098b6e) (w 0x2bec17e849b052e 0x1b1e36387a6852f 0x18f257dc44715f5 0x2c363b487a10f86)) (q (w 0x1b1e574857b0d8e 0x10a418382cf1615 0x1bdc1b6838f07c2 0x1d4c369899b0dce) (w 0x18f2587c74f0e9a 0x2c463cf87650f7e 0x782589c6110c8d 0xc2c5854b158d32))))) (q (q (q (q (w 0x1cba58bc36d059e 0x2c5c214472f835a 0x22142088876962f 0x234449885b89633) (w 0x2c6e58484030802 0x2c6c444844915fd 0x20ac58ec9411082 0x223c3be87d71026)) (q (w 0x1842174b1f9122 0x91c4274b2180ca 0x76c590863c9647 0x1bcc1c783910056) (w 0x29b2592c3670dba 0x7f40e34b279636 0x213a10bc21701c6 0x1e543f688af1636))) (q (q (w 0x25dc39a824d1653 0x2292592c449164a 0x111c5928b2b8afa 0x71c0fe8078964b) (w 0xf9c3178223039a 0x2cb410b842a965b 0x18d431d864b0cba 0x18ca10bcb210056)) (q (w 0x72c03c82230c92 0xf9c0f789fb038e 0x18d60ed810b06ce 0x1cd41c881db042d) (w 0x29a437886830dc6 0xda459286410cfa 0x2c6a32ec10b06ce 0x1ef640087bd0ec6)))) (q (q (q (w 0x86c592c1ef038d 0x26143a786870b76 0x6b445a4b2f8216 0x16dc35384fb04c2) (w 0x1cd40fc821d12ee 0x11245978b29115e 0xf8c2238b2b165f 0x2c8431a83909663)) (q (w 0x19f437886830dc6 0xd9c1b48b310c82 0x76c57682968c6b 0xe3c1c883e10056) (w 0x1d34380899b0dce 0x112422383670e9e 0xf8417c84d4852f 0x1a0c2dc86af0306))) (q (q (w 0x22bc546873511a2 0xa5c2e487951652 0x1124597840300ba 0x862576c10b06ce) (w 0x76c594899515ce 0xe441f085c9060a 0xac59084290e6a 0x1b8c376874d0d3e)) (q (w 0x190c53486f10d06 0x2bb4320867d0dd2 0xa5c32146ed86ce 0x1bb445d89850e9e) (w 0xd9c085865d0c6a 0x2c7c5868367160a 0x2c74409463586ce 0x1976448877d0fae)))))) (q (q (q (q (q (w 0x1742be8a77164d 0x29de2be88448ddb 0x1d3c32184470dda 0x22d2573c94113a6) (w 0x12dc453812d11b2 0x16742be870f0912 0x1bb41088b290c72 0x229a376c80704ae)) (q (w 0x19042238aed8afa 0x1bb442787350d06 0xea45828ae710c2 0xe7c1b3865d074e) (w 0x111c57f88388cbb 0xd9c32e857d105e 0x15f458088a48cbb 0xd9c31a865d1176))) (q (q (w 0x197658980788c6b 0x29e05180a70855 0x18cc32383e700f2 0x72c11186170c22) (w 0x9340f781e3038e 0x1d4c34386930dee 0x21d408589d30e9e 0x1ddc3e887a91052)) (q (w 0x2b7431a88831022 0x2c6c455463586d2 0x1124376c78f0fce 0x22e440e89411096) (w 0x85c534481d95ba 0x92432086830de2 0xd9c374874d0b92 0x27b44a188b095cf)))) (q (q (q (w 0x212c3f3878f0dda 0x1ba43a685c90492 0x2b7440e88b906ce 0x18d445b887f106a) (w 0x1dfc31e46358d8e 0x18d4363c7d90f5a 0x231c27086308c6b 0x1e3e32e81c88ddb)) (q (w 0xf9c59681070c5d 0x1adc32382bf142a 0x118a35bc0010c22 0x207628587e78956) (w 0x212e4f6852d1142 0x1f744228b1b113d 0x1e2c58d4b018f0a 0x14ac45488490fc6))) (q (q (w 0x15f4425881d1602 0x17140ed8217020a 0x1d3434183910b92 0x1ba432086dd0de6) (w 0x85e1b3836914d2 0x216c3b887cd1635 0xbcc108803c8ee3 0x245415784b10b3a)) (q (w 0x11823e6c771078e 0x211c15784b10a02 0x2c023e6c7cd1076 0xaec3e682bd0afa) (w 0x274c3a7899b071e 0x1f6c35b47cd86ce 0xe3c22587830f5e 0x1d4c343899b0dee))))) (q (q (q (q (w 0xd9c1b489ed0e9e 0x1adc4a188a08d6f 0x112c3c287dd108a 0x85e3e6857d042e) (w 0x2b2c00b802b0cb9 0x18a40e381c9071e 0x1d3c3aa86871336 0x9240fc821d130a)) (q (w 0x85e1b38369042e 0x1ade225852d1211 0x24fa3e6caa513a5 0x1f0458d88190d6e) (w 0x7b40e447dd8ece 0x184432380791097 0x1a1c3148acb1213 0x8744c2874f0eaa))) (q (q (w 0x1e7c3ee880b0492 0xda41b382170eca 0x1f7612681e2842f 0x29c248ac1ef11bd) (w 0x167210bcadd042e 0x1ef4258893f8422 0x12c442c47718ee2 0x15f43ff47bd893e)) (q (w 0x1adc3de859d0422 0x4b442247718ee2 0x9342be81ef03c2 0x274c3a786931016) (w 0x2c0609d81e0954b 0x15f413081c7102e 0x8743de859d03d6 0x6b40fc8260960b)))) (q (q (q (w 0x12c442e880d1627 0x112c0b04b1d8956 0x5a403c864b0cf2 0x16740f582610392) (w 0x18a410c8b05163a 0x1a1c34986430d3a 0x26143a7874d0eaa 0x1dc45528249043a)) (q (w 0x16c20b4c36906ce 0x119423087590a2a 0xe9c1d481688b63 0x4b44ed4169873e) (w 0x122424f88790c97 0x21e412688de8cf3 0x19e42ce81eb0afa 0x1de41cf8b1b10f6))) (q (q (w 0x2c040e346798fa6 0x8740fc877184c2 0x18a433c883f0492 0x1d543438693141a) (w 0x5a440889d30e9e 0x1b620b4cadd042e 0x2c6c10bc8890d6e 0x207233cc7d70efa)) (q (w 0x18a40e38a8f020a 0x17243a787550d0e 0x2104124821d03f2 0x204c43a83670cf2) (w 0x29620b4cadd02d2 0x15f44174679857a 0x1dac58d88310d6e 0xaf441246d98f8a))))))))) (q (q (q (q (q (q (q (q (w 0x1dae24f84b1105e 0x1df609681f303c1 0x1d3c349857d105e 0x1b644118249130a) (w 0x2024415882906ce 0x16da0b4cadd02d2 0x22bc50a850107c6 0x29a44bd844b0de2)) (q (w 0x229c43082bd071e 0x12ac24f84b1116a 0x1ee43c9863c8db3 0x63454647c58fd6) (w 0x140423185b70b72 0x5a60b487c48fa7 0x25b23ebc9ab10bd 0x9340f7881d825a))) (q (q (w 0x18a43aa4a8f93a6 0x2c065478b2a954b 0x5a441b881f1176 0x5a631a8add15d2) (w 0x1b4c4cd8b0706d9 0x22841f28a170dea 0x127c25588690f7a 0x1ecc57147bd86ce)) (q (w 0x1714590852b10da 0x1b8c4bd87530de2 0x1b4c37b8b1695c7 0x1714582c74f0ea6) (w 0x214442e83e50a56 0x2c1e1b3802b057a 0x1d458ec3e506e1 0x9242958ae310da)))) (q (q (q (w 0x24943a985c90b8a 0x2c1a571c6dd0dc6 0x2b8c1c7839103b6 0x12c4255844d0f7a) (w 0x26ac42a47bd86ce 0xd9c3de888b110e 0x1ef6258849f0956 0x2142571c90b0b89)) (q (w 0x2152583c3a1074e 0x2c1e58388650746 0xf941c78a391429 0x1dac419882506c6) (w 0x2c1c3de88271056 0x274a3b5c4ab0962 0xac43483e5160a 0xe3c1c881db0afa))) (q (q (w 0x274a3dec367089a 0x1ef4582c6e30ea6 0x34420347bd95ba 0x16e42308323163f) (w 0x2062593c5010b6e 0xd9c3de86b7151e 0xd9c10b8b2715ba 0x1ada10bcb2715ba)) (q (w 0x21a443587bd86ce 0x222435b88869653 0x15f459483630742 0x85e5938add042e) (w 0xa7c03b864d0d65 0x10ac17d82cf0146 0xe3c1c883e10852 0x1b9c37b837106da))))) (q (q (q (q (w 0x1d343a986d31336 0xe841f289d30e9e 0x20c4413882b06c6 0x2b743b58b27042e) (w 0x260450b4077889a 0x21e442982178a56 0x12ac24f84b110fa 0x21ec35b8af08c9b)) (q (w 0xd941f2864d164e 0x2b7403b886310ea 0x1bac4ca821880ef 0xf4c403464d8d3e) (w 0xd04051829305da 0x10a4215837106da 0x1bcc36788610722 0x190415d82bd0dba))) (q (q (w 0x2bb42258a690dd2 0xd8c36c8b27115e 0x220c43983a107ca 0x1de56e80771122) (w 0x76c43783e5162d 0x1bdc1c783910056 0x1d3c3a986d31336 0x22342268ad106ce)) (q (w 0x21fc56e8077117a 0xd8c587407780ee 0xf944e986d98742 0x1edc3c888811176) (w 0x5a403b8871111e 0x1de56e8635089a 0x5a600a80170395 0x1354154833712ad)))) (q (q (q (w 0x6340c1846709a2 0x16da31ac5170b72 0x18d62808635151a 0x1ac203bc57f00ed) (w 0x6b413046b58d6a 0x11840c781248dd7 0xd0c214476b88ca 0x1dc574434387ce)) (q (w 0x255e10e81c880ef 0x25dc22b8a210395 0xb3c2144a218dfe 0x1ebc46b42cf85a2) (w 0xebc4e242d18fb6 0xd241d98428938b 0x10b418282fc95e3 0x432d86c901c6))) (q (q (w 0x184e4a084490c26 0x115a32dc10711ad 0xdae0e5856b06d6 0x2c3e443852b1115) (w 0x209258bc529119d 0x4b45094b298532 0x2cb646885b89657 0x10b2597c10b08a9)) (q (w 0xd1c2a14b3181c6 0xdc16e4b3389da 0x2cd633a88c685bb 0x2cde00380030061) (w 0x72259cc3630721 0x1c8c36a4b3b92f2 0x88c08381c68dab 0x2cfe1f888d6967b)))))) (q (q (q (q (q (w 0x1de25a0c57f10ed 0x112443d4b438afe 0x2d1e2958844968b 0x23ea5a4c57f10f5) (w 0xa6424d836d0ad6 0x17c03181469697 0x190437e8452828f 0x2d3e36b89ea969b)) (q (w 0x171a5a8c3631105 0x2d4e096896d92da 0x2d5644585291111 0x2ce25abc52d1111) (w 0x14ac4174b59882a 0x11244184b5b9066 0x1dec3d5863c96bb 0x111c5054b5f8faa))) (q (q (w 0x2d8e387863896c3 0x12c4317829510c1 0x2a1414984650c22 0x41444e857f1106) (w 0x71c59e87391172 0x1fac3dc8793044a 0x257c3a086870da6 0x2abc1bf4b6587e6)) (q (w 0x2da6154837c96cf 0xdf25b5cb3d11ad 0x19540544b6d855e 0x254405446558d16) (w 0x1fe24a8c0150026 0x5a21dac3b50796 0x115a4f8c1db13e2 0x28da5b7c447091e)))) (q (q (q (w 0x15f406088a70122 0x6c123884f0422 0x20841e58381055e 0x2dce2bf87a896e3) (w 0x1b2402387970001 0x26dc39d400185fa 0x189c2e446c992be 0x9341f486c88f2f)) (q (w 0x2b865908ae08d93 0x1da5bac3e912bd 0xc4c46b4b778d92 0x2dee1ec895e96f3) (w 0x10aa5bbcb7716bd 0x7bc5b24ae595ca 0x15fc56e4b659122 0x15fc521888296fb))) (q (q (w 0x2dfe2bf88829487 0x2dc44038a430752 0x1cc44e88b916fa 0x224411281c90e72) (w 0x1d044cd86930d0e 0x2d944398ad312be 0x290e41081ef1042 0x19763dc87930cb9)) (q (w 0x2df432e80a703c5 0x1a1c44881c91172 0x1d1437b87410d26 0x2b4c4af8a4316ca) (w 0x20840f78821044a 0x235a03bc07716ee 0x38413140a789e6 0x1caa521c2210cbb))))) (q (q (q (q (w 0x5bc10c472b89ea 0x2c320b7c2270b4a 0x19d40b0407780ee 0x2d9628085bc8ceb) (w 0x2cc25b8c69d0d4d 0x57410c4b3195b2 0xd1426f854296ef 0x2b2e10e8aca868b)) (q (w 0x23545984b7d8492 0x1d4c37b88d707ce 0xdbc1f8865a91ab 0x2cc6398846286df) (w 0x2e06233873109a9 0x210a5c1c4f908c1 0x93449a4b85965e 0xc841968360926b))) (q (q (w 0xabc17b846105e6 0x2e1e42484991086 0xecc5c4c34311ad 0xa5c5734b8b9076) (w 0x16141f1883f0752 0x42c0e3821b0b7a 0x5a41b489971086 0x104c0fe874f0d0e)) (q (w 0xa5e3aa862916fa 0xbdc14982af1709 0x2882573c5430682 0x2e16421810b088e) (w 0x136414b8845132e 0x1d340fe8b8715ce 0x1d44391874f0e02 0x1d543148b7d1092)))) (q (q (q (w 0x12c45c28844852f 0xf1c14b8489094a 0x18a45be874d03fa 0x1d4c37b8b8b0eaa) (w 0x1d3c3438b3d02d2 0x104c3d187c703fa 0xa5e3aa862916fa 0xf414b852b14ed)) (q (w 0x18a45be87c91092 0x17f405089350eaa 0xa5e03b8ae90bf2 0x1e3a3e4c6ad1091) (w 0x1e24424821d03f2 0x111c321478f8f66 0x1f1c3b688d494ef 0x7bc59e84130f46))) (q (q (w 0x17e43a786870f1e 0x2c4a46ac3690bfa 0x1e3c46a8249043a 0x1d3c3aa86870c52) (w 0x17f42fc8297126a 0xa5e1b48ae900ee 0x1e3e0fe8b3d0c61 0x2ba414b84131601)) (q (w 0x23562bf8880852f 0x22a417c850109a9 0x8644ca83e102ba 0x250434e86e7112e) (w 0xf94124821d0e9a 0x21243e4841306ca 0x21b43d987890fc2 0x1f1c3d1863c8f93))))))) (q (q (q (q (q (q (w 0x1a92589c76d15cf 0x7e40d68261136e 0x1f245898249043a 0x150a3e4c5fd0bf2) (w 0x217c45283490a56 0x136424484b1093e 0x226c149846708ca 0x72c082810b06de)) (q (w 0x1edc0fe8075075e 0x1a1c36987910fd2 0xdbe3a887230e9e 0x2ce24dbc363071d) (w 0x1b6446a4b858122 0x1bdc1f08613170f 0x1d4c1b786430dce 0xf9449a874f0e9a))) (q (q (w 0x181c459841306ca 0x2e1a1b7c7910f6e 0x1d3c3438b3d167e 0x1fa43db89410b92) (w 0x104c0fc82490f22 0x1f24438836f109a 0xa5e5748077052e 0x18a45be821d1211)) (q (w 0x17243a787550d0e 0x202c124879f0eca 0x1dc574881f0bfa 0xdbe2098369052e) (w 0x13542808af31029 0xf844ca82f91032 0x5741b283e50c86 0x1d3434e86e70432)))) (q (q (q (w 0x1d943df85c90e9e 0x202c10e82490f3e 0xdbc40784130bfa 0x2ba403b8297103e) (w 0xa5e0328ad880ef 0x1ecc3c487e10c79 0x1cc1f1837e86df 0x1d3439e8b748c27)) (q (w 0xe5a03bc07713a6 0x5c0e647659336 0x13c42a247c9802a 0x104c03b49098352) (w 0x24d64c881c880ef 0x257a4a0c1fd1375 0x12c415949919322 0x1a4256cc46308ce))) (q (q (w 0x14a433a4af38e7a 0x2cf410c85c7118e 0x1a1c34e8675923e 0x2cfe35486a70d4a) (w 0x2d7a5bac3ed12bd 0x19ec0b0407780ee 0x1a1c0e44b7d8c6e 0x2dd639e8b74970f)) (q (w 0x1bea5c5c8c30565 0x1dc3e246fb8c52 0x25ae258896a971b 0xad232ec2490cb9) (w 0x13425c7c28d062e 0x3841334b319662 0x5e42d241ff83fe 0x2e4e51285a29723))))) (q (q (q (q (w 0x29fc2758a1f11f1 0x2ce405189ea943f 0x169259cc99b0da6 0x89e1138b9589e2) (w 0xe3a5c6cb8d1619 0xe9c15e84790ad6 0x2e6603a8372972f 0x1722375c21d0dd5)) (q (w 0x2e6e12486eb154a 0x18c414a83eb06d9 0x1c6a5cec8c706ca 0x2cba5cfc90f0472) (w 0x5f2276c29b09da 0x41c0d4815f09c2 0xfac46b41078446 0x1ba2111c3e102fb))) (q (q (w 0x18b401c4ba18896 0x8dc54540398c76 0xdfa316cb09165a 0xfe41c24ba387f2) (w 0x7600e80210eea 0x140400f802108cd 0xa5416a401f973e 0x2e7e1a288d68043)) (q (w 0x51e0a3810b0fb1 0x15224a2c5151289 0xd125d2c06500c6 0x2cf43c78b9d0daa) (w 0xd161d888c7093a 0x1baa36ac8e30c71 0xffc316478f967e 0x15f4450462d9612)))) (q (q (q (w 0x18b445483670d6e 0x2cfe304878b0fc6 0x22cc59f857f10f9 0x1c6c1ff88fe967f) (w 0x182402e84b113fe 0x27b4295889e91ff 0x2a3c44949ff8b8a 0x2e9e5478784973b)) (q (w 0x136c5d4ca8f113d 0x29b43a7870108a6 0x12645d3862d13fe 0x17447f8b9d0216) (w 0x7a4ffc6090afa 0x78a00fc60900ba 0x1ebc31e4a95952a 0x12745cf4ba78fb6))) (q (q (w 0x21643ed87830f5e 0x2ea40838a8f0a52 0x7c4ff857d0e46 0x1082083c7550ea2) (w 0x41c4e94b9f8772 0x2eae4948372820f 0x13b45b5c1ef16d5 0x443438701003a)) (q (w 0x286a00ec75f0eb6 0xf0c3b1877503fa 0x1e04085801d07a2 0x174316401d8d0e) (w 0x18244e9874f003a 0x1d8e2be8ba8803b 0x2e723bac10b14a1 0x743b187750afa)))))) (q (q (q (q (q (w 0x23a44e9874f0e02 0x2cfc58089ff020e 0x1dc200ecae9171a 0x1d5434386930c52) (w 0x8740fc85c90e9e 0x2e6a083c8490492 0xcbc1af476383f2 0x16ea3b8c43f088a)) (q (w 0x1d8c589478187fe 0x1c6a00ec01d020e 0x103c49e878b0fc6 0x1d8e57b85c6820f) (w 0x228443e852d06ce 0x225c224857d0afe 0x18b4454824d020e 0x41e304878b0fc6))) (q (q (w 0x41c1dc841710f9 0x105c58b8b48820f 0x1e1438d478b803e 0x1a4c12681e1025a) (w 0x24f402e878b0e9e 0x1e160f7857d081e 0x1745a48b430c59 0x233c294878b8c12)) (q (w 0x12643ba47e3882e 0x1c043c58b41127b 0x1e1420b87e30e9e 0x1e2e20b87f88f0b) (w 0x233c3a786870689 0x1f443d4887b0a52 0x27c420b892310c6 0x7c3c581fd049a)))) (q (q (q (w 0xee41e183d10846 0x238c3ba401f8f0a 0x18b40e5887b0d12 0x1de408581fd00ea) (w 0x245c49d87f910c6 0xf3400f88e9082e 0x1e141e883c30772 0x18242078423020e)) (q (w 0x1fa43db863c803f 0x8fa00fc01f0f22 0x1c9435541078322 0x6b437584930a56) (w 0x15fc41f88790492 0x15f41fc843b0682 0x25cc35243458bf6 0x21a412486eb0a56))) (q (q (w 0x15fc41f46ab907a 0x1ebc3ed8b348e4b 0x171c263852b02c2 0x190c34e891f0432) (w 0x1bac35486a70d4a 0xd943928249043a 0x103c2be83450d56 0x1cc5d14345967a)) (q (w 0xd1620b8344898f 0x2c4c355c2490dd5 0x7bc1a289770d4e 0x25e44a0434586de) (w 0x1fe410e81f90d56 0xee420b883f10c6 0xdbc1a283d10786 0x8740fc878e868b))))) (q (q (q (q (w 0x1fa4459884d0492 0x7400f83450f6e 0x205a00ecae9171a 0x18b440c857d0f7a) (w 0x7e2fd87670f82 0x7c1a2c57f1021 0x199c0978a12803f 0x190c072860f0cb2)) (q (w 0x2e8c407836300ea 0x71c131807302d6 0x1a1c3cf84230392 0x8643aa86290e9e) (w 0x9242e4874d0d3a 0x206c00f880b043a 0x7c40581ed068a 0x19660fd89ba81cb))) (q (q (w 0xf441e187ef101e 0x17243a7868701ca 0x7c4058249043a 0x39620b8344803f) (w 0x7a1a2c92f0cf9 0x2ba400e881f01ca 0x1f6446b401d971a 0x1abc1f0401f8f5a)) (q (w 0x1f945be40e58e76 0x13bc26e82250f92 0x1a742d282270432 0x1d3c3a686870e7a) (w 0x894458824d0b92 0x13ac2a146ab803a 0x1a1c34d86748dd7 0x8945bd87410e76)))) (q (q (q (w 0x93445887e50f6a 0x19d600e86ab03de 0x257c2d2816f16f1 0x17243a6873d0d3a) (w 0x1ecc3c487e1049a 0x15f416846ab844a 0x169411384ef151e 0x1d34343873d0f92)) (q (w 0x1aac12685c90e9e 0x195c37246ab844a 0x5a432a87608e4b 0x4e00a801303b6) (w 0x18f232ac41710c5 0x9c0f147678f3a 0x14a40b0867b00a2 0x247c59e82190b8e))) (q (q (w 0x1cec34386930d36 0x1461128b7b0e82 0x124c2958ac71749 0x1de42be87da8ef3) (w 0xdbc12681ef00a2 0x7600e86750d56 0x2c42028c16b02c1 0xd642224161803a)) (q (w 0x190434181ca8ceb 0x1de620b88768d57 0xba3c2c0f30189 0x23623c4c005000e) (w 0x22bc453878b8896 0x1ef656b88f68f1f 0xdfc1c080d112a5 0x72449483708f83)))))))) (q (q (q (q (q (q (q (w 0x1f262bc822507da 0x19940d788eb021d 0xc3c31886370d02 0x16945d2854502ee) (w 0x114448c8a1f0b46 0x283439e872311f2 0x1d3c3a687510e02 0x111c2ea84eb0ade)) (q (w 0x235a0bbc52b0916 0x5dc46741af8056 0x11420bbc5d50a56 0x15d447a45458daa) (w 0xa76183829c8d03 0x3d23f1c0cd1745 0x111413880d781ae 0x1f8c02783210876))) (q (q (w 0xfe42db85bb0322 0x236611085a48fc7 0x1b543ba48e98ade 0x23aa36ac5770892) (w 0x118a3bac24b14c2 0x88439748f58242 0x1d41c0887291ef 0xbcc430491780e6)) (q (w 0xaec15e80351247 0x83c0858820806b 0x8ac232884f113a 0x7ac0e581c9020a) (w 0x2c8a4a0c5730b22 0x78c0968821041e 0x250434188d303ca 0x15f445381eb1176)))) (q (q (q (w 0x245c2bf88830126 0x22724a0c593100e 0x15dc082895388ca 0x1a444bb81c9038a) (w 0x25ce123821d03c6 0x15e444e85b110e5 0x16c63f687950aee 0x201c049891712e5)) (q (w 0x4140858952922f 0x84c48b884e92a7 0x16442c981eb041e 0x248a48bc57f1106) (w 0x1072491c2bb057a 0x19c43878143006a 0x22740e3848f0d12 0x4b42dc84610436))) (q (q (w 0xd64108953114e 0x25140f082391645 0x1ca4341889d11a6 0x1fb43ca821b038e) (w 0x11ea344c4d9025a 0x1ba424985270e16 0x22d4439844b06ca 0x243c2858a8d115e)) (q (w 0x25ce3f687950a2e 0x8440f28093100d 0x87437e884f11a6 0x25cc44e872912b2) (w 0xd426c86890b76 0x245c410812d12a6 0x16342c981eb0b62 0x229c2bf88830b22))))) (q (q (q (q (w 0x234c4f040358afa 0x8ac2d8c1c70d06 0x213c09689530d13 0x15cc10982111042) (w 0x7ac01a88bb1282 0xd62be88a70b22 0x50c15e80930071 0x234c339841d03ca)) (q (w 0x2dbc37e87071202 0x2084096810b091e 0x229c22687eb0f72 0x1a0c46989d68073) (w 0x15cc0f581c7083b 0x24c45d884f0456 0x1ba434847299106 0x25061f185aa922f))) (q (q (w 0x7924a9c3670c85 0x25043a086930d7e 0x1fac3dc8793014e 0x1d4439837f0126) (w 0x434115857300e6 0x25ce1ad8444814f 0x7224ddc28b0081 0x164c39480a7083a)) (q (w 0x84c40380930456 0x15cc01c820f109e 0x15fc44180350526 0x29e45d81eb0afa) (w 0xdca20ec35b05e9 0xd8c1d280750dae 0xd6c07784448e53 0x16ac2f283e31122)))) (q (q (q (w 0x112c32187410b4a 0x118c47884f9115e 0x16c24ebc7ed0f2a 0x208409689d7020a) (w 0x8ac39488070426 0x16442c6859303d6 0x15cc149857d114e 0xabc43983631176)) (q (w 0x220c01a80a7113a 0x292c1b945b18afe 0xe9403a812d03ca 0x83c40388210126) (w 0xd8c2d8884f0422 0x220c0f582af10e6 0xa4c2be88a70afe 0x227445d8573006a))) (q (q (w 0x1b0416c45b1814e 0x4b424a803703ca 0x201c41080930756 0xa4c0f58211041e) (w 0x15f445382bd006a 0x2d9a16cc57f1106 0x15cc39e89771282 0xd9c1c946c18456)) (q (w 0x1ca443986c10dba 0x15cc40380930756 0x2cc24a0c22b057a 0x149422588af09f2) (w 0x22424ebc47f08fa 0xd044f8c40f0876 0xb541c783e307e6 0x21cc1b183a313e6)))))) (q (q (q (q (q (w 0x249436089110dc6 0x12544eb870b0e22 0x25041098821025a 0x218415e82d9109e) (w 0x16342c981eb0b62 0x229c2bf88830b22 0xd414981c30afa 0x29c44e88bb0ae6)) (q (w 0x8ac2f1872e8b63 0x84c1088821109e 0x22ec2be88a713af 0x21ca4ffc5b1116a) (w 0x15cc11586c10e52 0xd8c1d28b988d83 0xb6443082af10e6 0x27fc40386c1109e))) (q (q (w 0x220c2c981eb124a 0x15cc01a82930afe 0x1b06053889d1176 0x21844ffc2af10e5) (w 0x213c11589410e52 0x7940968821041e 0x164c0f588070126 0x15f4453857f1106)) (q (w 0x22ec2b980350526 0x1b0434880a7113a 0x229c2d888b513ae 0x1a222d8c8bb0afa) (w 0x844410884f025a 0x15f445381eb0426 0x118c08288bb0ae6 0x22742c885b109b2)))) (q (q (q (w 0xd9c5484689814e 0xabc4bd8861057a 0x1ca40e388730d06 0xa4c0f5884f0456) (w 0x1b0640381050ae6 0xe9403a892506e5 0x794439869106c6 0x2084430812d055e)) (q (w 0x24c360820f05b2 0x13642318689100e 0x15cc053889d0b62 0x220c2c881eb1176) (w 0xa4c2be88a70afe 0x27fc44e40a7806a 0x27122d8c5770af2 0x2244439836507ca))) (q (q (w 0xe444e88ff055e 0x79434889250b62 0xb644108861025a 0x15f445381eb041e) (w 0x24c05380350526 0x1ca216cc57f1106 0x1ba436e4689843a 0xeac1b386c18726)) (q (w 0x22bc430844b057a 0x1a2443987d3055e 0x24c14987ed0f2a 0x91c48b81e28d13) (w 0x1a2444e844706ce 0x91c12946898126 0x1a242d88861057a 0x16340f582d9109e))))) (q (q (q (q (w 0x229c2bf88830b22 0x94e05380350afa 0x11f4389869913c1 0x16c443082bd092a) (w 0x11f216cc12d0ace 0xaf424a86e90e16 0xabc45788610896 0xb6401c889d0fa6)) (q (w 0xa4c3f6879506ce 0xb664538821025a 0xf8c1a0842513e1 0x1b8c4f982d5071e) (w 0x1c2c38889251222 0x2e2a212c3a306c6 0x14944578abd0a02 0x109423e847f0896))) (q (q (w 0xa4c16682bd092a 0x634545442590e6 0x243c59385b708c6 0x3441c545b18a02) (w 0xe2e2dc85b708c6 0x22d42498b630f1d 0x22bc225838b0a16 0x109443082ad0b62)) (q (w 0xd8c2bc8039113a 0x213c09682d910e6 0x201c10982111042 0xd414980a704a6) (w 0x164c0f587ed0f2a 0x15fc44185910b1a 0x23f201ac57d114e 0x16e42db823b047a)))) (q (q (q (w 0x8ec11e804e8073 0x94e25b82f6814f 0x514055825b03cd 0x1b9433886570d32) (w 0x125401b8a910dc2 0x2ae0968093057a 0x11f212dc9a905b5 0x10961c982d994ae)) (q (w 0x14822d8c5731195 0x74a32bc04b0092 0x1ca610586898112 0x1e3e2828503009d) (w 0x28523cac10d1491 0x1bec13147d38bce 0x1fb62258a588df7 0x2732465c6410e75))) (q (q (w 0x2e4c50a48fd821a 0x42c49549418bc2 0x258421549a98532 0x270451c8a1693af) (w 0x4431e49e186c6 0x293a008c75f0eb6 0xe94527475b882e 0x1d44f789fa8ebf)) (q (w 0x27be2bc8363074a 0x1cca4f8c2bd1445 0x165421e49ff835a 0x1c9405445958882) (w 0x1c962958a9a8153 0x23ec0e5856b1755 0x252a509c2990af2 0x113c1b64a1f8e7a))))))) (q (q (q (q (q (q (w 0x782227c9250dd2 0x180c2dd4a498496 0x1f4e20887d29497 0xc36185830d13e5) (w 0x24da528c4111429 0x1f2249bc5270896 0x126436a47c980ea 0x1f261b287c88dab)) (q (w 0x1e12530c69903c9 0x24e40e4478587a2 0x2a6e1fa85a2951f 0xaf455ec44714d1) (w 0x2c061178b94958f 0x24d62b989350b49 0x126e085849b1425 0x284e30384b70b39))) (q (q (w 0x2cc609682bd1569 0xe944e384170db5 0x271a36dc3650af2 0x1b5e03a83a50dae) (w 0x171a4e3c0d3013d 0x91c4ad4b358a52 0x1764130495b83da 0x1e5c5294b3d8456)) (q (w 0x1e5e2ec83ed082e 0x71c0f0813b1679 0x2cfe34386930c52 0x92c0f6874f0eaa) (w 0x4b458a4b438456 0x5c41304b158ada 0x15225a4c229038e 0x26f25b3c1ad0692)))) (q (q (q (w 0xfb41b84b7b8e9e 0xfb42d34b7d86ca 0xe944fd4b8b8ae2 0x1a9a5cac3651727) (w 0x247c1bb46a78e7a 0xe4e1b183929733 0x27ca5cdc3cd05e5 0xcec2e84b9d87e6)) (q (w 0x250620889409753 0x294a4e5c3671395 0xe42512c42b144a 0x263a5d5c367082e) (w 0x24b424d498f86ce 0x27b224dc5770532 0x2644482492d882e 0x2eb625c859c9323))) (q (q (w 0x126a5d7c3cd1425 0x42446b449b80ea 0x18b6301862c9763 0x16da2d6c22b0b59) (w 0x10542144bb38bda 0x18b6008862c976b 0x8c007805b0c79 0x75c1048126801f)) (q (w 0x6040b2402383a6 0x23e627588f880b7 0x2f25dbc3170601 0x105c2e24bb98792) (w 0xad619282b49777 0x236a468c01111a1 0x4402748db8022 0x23c600888f0809f))))) (q (q (q (q (w 0x1c6a498c0111261 0x444a1471b8022 0x264e00889929287 0x25c24aac01112a9) (w 0x4427e49718022 0x2a2e0088a8a89fb 0x2a3228dc0110a35 0x440344a8d8022)) (q (w 0xce008803280d3 0xba018c0110061 0x44029402f8022 0x2b3e0088ace80a7) (w 0x2c2231ac0110c69 0x4459b4b098022 0x1f8e00887e2966f 0xe2a3e0c0110f81))) (q (q (w 0x4458d438b8022 0x2cb60088b2c9637 0x25123c7c0110f1d 0x443c449458022) (w 0x29e00880a68f13 0xe23dec0110f79 0x6ac46b40118022 0x2ef646f88788073)) (q (w 0x78c09680930ffd 0x2a325dfcbbd03c2 0x159c0e34bc180ba 0xd1c1f88bb49787) (w 0x2ed60f681e087e3 0x13da55ec5771579 0x18da023c0470e32 0x115238cc7610f76)))) (q (q (q (w 0x111222ac019002e 0x236a5e2c35b0c16 0x2f1e0688bc10306 0x2762395c56f0e55) (w 0x13224ecc56f09e6 0x137e2b384df05f6 0x2f26468823d0b75 0x2f2e19380d1009d)) (q (w 0x19e24e1c4db1385 0xe944fe4bcd8756 0x824105803c93fb 0x168c277862e979f) (w 0x2f4e0c8804e97a3 0x118c23280cd064a 0x2f4a5eac1d503a2 0x2f4e0ea81d1019a))) (q (q (w 0x91c3998b710431 0x2dc6005808c8e67 0x157a264c4db0991 0xa3c2674bd78376) (w 0x26ec17b4bd98082 0x2241bf4bdb85ea 0x30c037809e97bb 0x2bdc4a74bdf818a)) (q (w 0x1a444704be186ce 0x12445e64be38dd2 0x238c3a185a297cb 0x15bc5f4c45117cf) (w 0xfb42d14beb8532 0x15d424b89c297db 0x2fbe1f98a449387 0x98a5f8c0e1148d)))))) (q (q (q (q (w 0xd8c33c46a78d4e 0x1c3c3a8806a97e7 0x2fde506847897eb 0x297e26e857114bd) (w 0x114a5f4c4eb17d1 0x112c5e64bf989c6 0x92c4704bfb8922 0x168c149847297fb)) (q (w 0x1b4c39e836d08e7 0x2ffe2b8874f0e9a 0xdb2600c29308c1 0xa562b883f5052a) (w 0x2702153c2a9054d 0x722601c367082e 0x2dea602c5730456 0x13ec2db4b7b9336))) (q (q (w 0x30262ef86ac980f 0x123c096870d08f5 0x742605c24b088e 0x2754229821b020a) (w 0x27562b784e30892 0x11ea5acc3a116b1 0x2acc2d14c0d888e 0x10541b183f3071e)) (q (w 0x303e1f985a29567 0x272a608ca290b8d 0x272a609c6fd12f6 0x8b42d24c158752) (w 0xf240448ac0982f 0x3fc0934c19840e 0x42c4908b2e9837 0x181c49f492183de)))) (q (q (q (w 0x29865308712965f 0x169260ec24b1769 0x1b2260fc573044a 0x8ac51846c98bae) (w 0x22410381d49463 0x27fe11089fe9843 0x308e03a81f10391 0x168a612c2251269)) (q (w 0x252450d4c278bae 0x235a4a4c579006e 0x104c4d243118622 0x30a62fe85b6934b) (w 0x71a5a1c5731685 0x30b61158c2b83da 0x30be1f9836317fd 0x2202618c00d0249))) (q (w 0x30ce43888bb16b2 0x25f259bc005166d 0xe943e4497d80ba 0x3fc02d4c3583f6) (w 0xd62bd803480b7 0x294a07fc5770e69 0x15c45be47358bb2 0x30de29685c696fb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,477423346976653316),(1,927837191354343568),(2,927837191689978000),(3,927848737300267152),(4,8412674665499403288723),(7,13020446866),(8,9445872506200609169552),(9,5608332664346748821509),(13,13423149193),(14,5152326304954241835412211754246185),(15,1026875695722496004),(16,812120101089529247619208519750),(17,75264044833084524973015188),(22,131954281685163),(23,106663500767378),(24,106663836401810),(25,109414427410578),(26,136901613830197),(28,34154958601973392925048836),(30,92369178460297),(31,109961364504713),(32,1035945575865442498),(35,277331515939669825595971338244),(39,112161730035856),(40,163834346430501),(41,106663500832914),(45,11678343333),(46,145),(51,65289853509024612403929224),(52,1153060609002537121),(53,14093884498193632993367),(54,1067476271016558792),(59,628941246444456140532643430453),(60,151738241974293),(70,954848893111279762),(71,954862087519248530),(74,152837887819799),(78,117658348617879),(79,117658348609682),(83,1139522868595826832),(84,103668635911126749116792840),(85,2089306092920198452039732729028633),(107,1004408280825692312),(113,158333969637400),(114,1715923141249351754),(122,864779649745649816),(123,1008911880453079196),(124,1008911880453079192),(125,1008911880453062808),(127,1387164214929825833),(131,1067458677488124060),(135,1315079681447624741),(136,1315106069726691365),(146,810742502202319010),(147,1026915284316102818),(148,1026919682631049378),(151,161635054714919),(155,126455515504802),(163,89468922835185321613008913),(176,628946082147734599049342255157),(180,1387172460663054341),(183,114859537995197540760797229),(187,572025879736934501),(190,3431477227868632694788),(194,130857655943341),(215,342312607295864836),(216,1369155863667154988),(222,864788446912544936),(223,1080961229026328744),(224,1080969475564880044),(237,188421),(255,792320314347832162432544219161),(267,2596462900193347171148377971400777),(273,7017946481283562884306951064305668),(275,14020102025498824941613),(296,17047224511),(297,75264524574546076341141640),(301,108504929629541052589850632),(330,102763306749625409194270793),(331,4169401054355387367428),(334,1459212463790161989),(335,1459221259950293061),(339,76171182144862936817508547),(345,954875284611965122),(346,1067478469435760834),(347,1026937276964839618),(348,1026937276964864197),(351,179227241021511),(357,1026942225304035522),(359,871548476862227120909634297925),(360,1035883994488864772),(364,12654934865557425012774),(366,812120101089506725772176728089),(390,102762974708233182135328845),(392,4021700980633300418564),(397,140754468577483),(417,106390194929471083827011657),(418,187474517966930),(421,1513271052884082760),(430,1008921229322191048),(431,1080978823360118984),(432,1080987069898670284),(437,59156893081820205970853348562157608996),(439,1966192),(443,1720445434923434049),(452,13135203304895010471941),(453,77380587570814634992173200),(457,12617969311019002544150),(474,1121515618521759768),(479,1720445434923327575),(504,7139725131523009220402489489793101),(524,139653010940118),(526,72846340934460285912662152),(530,2109625644049796111800783270625302),(540,633898146602654643770208157857),(551,1032477055634621095726423908434),(554,1603340847951945733),(557,106390194929469984315465760),(569,940904556003611972654007550021),(589,2048741273108432201379575635451929),(599,1085497267937779881),(611,1139534415280119829),(612,109411956134739388331212874),(623,13355969692651907539021),(630,881447463962972546630725050409),(638,1085497818096042128),(652,1135039063399416036),(653,1085497817693388944),(672,3481929),(674,35062833733974060490702916),(677,911162558709718157057434591273),(694,237502297030738),(714,75264229467180991491211424),(726,940873120095325172420890337333),(727,70124486727690471777525896),(728,14020102025498287677493),(757,1148557009375559900),(762,111229919737759704493457456),(775,3800475159739217780742),(776,26105397252),(777,118761550749717),(778,2810197),(779,26642268164),(780,26910703620),(781,27179139076),(782,22971951954095916298928132),(783,27447656454),(784,15237479035876762239014),(785,1720445434923302977),(786,9445818463007429755055),(787,3137917),(788,3547457),(789,1715941835295932481),(790,1139539913442074768),(791,1747438439814529028),(792,1769956437951381508),(793,1783467236833492996),(794,9445872505653001101456),(795,1823999633479827460),(796,233104250519634),(797,26105479174),(798,1073790980),(799,26575241222),(800,227056936566866),(801,231454983077970),(802,72844901930781155104465056),(804,3252501),(805,13208440772759567261737),(806,69786640229296209761233145424345350148),(809,3449113),(810,963886877013434452),(811,1135037413930598557),(812,93091568137793253549711385),(813,22971546112217694292983812),(814,792320315454780923693266042905),(815,3350817),(817,3252517),(819,3186983),(820,3252519),(823,3449129),(824,3481897),(825,3547433),(826,77380144799410672119685280),(828,2231322579063310946033274303692873),(830,235303273775186),(832,3984965149814424248393),(834,14130782489941082210396),(835,3449141),(836,959370087072440473),(838,3547445),(839,2924855),(841,3449143),(844,3547447),(845,3383611),(846,3416379),(848,3547451),(849,14020088508101866037301),(851,115154906977544363202510880),(853,35062464699988652465618964),(854,1720445434923327553),(855,3383643),(858,2679109),(859,38690312223139243376754770),(862,3449161),(863,2617376772),(864,35062464727027294606508054),(867,1867876),(868,69827377766453),(872,1139516820946329748),(873,3449173),(874,4169446101349327872041),(875,287229897618175668030510899225),(876,521333856123817416031226732650909420011524),(877,4685887373722404691993),(879,15532581896812766052374),(881,3514711),(883,3416411),(884,229255959822418),(885,911162559152462536124746473552),(886,34156176276248285511991300),(887,31133566520768538924982345),(891,3514721),(892,107599010140683813457141833),(893,106692426240241958979567648),(895,3416421),(896,3449189),(897,68010047216050380687458440),(900,3023207),(902,1616862643493912638),(903,3481959),(906,3416427),(908,1824041417069395992),(909,9335083949319712374928),(913,3481969),(914,21270224108098390568169253835878400048),(915,267426182052153898518723575881),(916,1121513417821560985),(917,107599010100151416810479657),(918,93998705134288352645152816),(919,4722875446256749477929),(920,98967523492005),(921,4722659249833994698793),(922,14020097521897586565173),(923,114856217815453103536636012),(924,11363757354887600840745),(926,3416445),(927,76171182144862937824198858),(932,3137905),(933,940903345270011438801296957532),(940,118761551593629),(941,4685869359323693981721),(942,841834288809846228051741286425),(943,38386863152510236021497881),(945,38690312223140892308553790),(946,15532581896262674595862),(947,83564494454788),(949,8560320682280120287394),(952,633897843965317322347101356192),(954,38388006945207401327271958),(956,1026938371308290143),(958,1396172513696268329),(960,1153060607928795293),(962,75263934175139728844816520),(964,7600842271575050961040),(965,13208377722364784074790),(966,2031632),(967,1067482319672279184),(970,881448370804938242237017792557),(971,38388006850642804872822837),(972,1396163716999069721),(973,1080992568731213933),(979,1736788),(990,64382827035359721331007632),(992,69218973125747998800904336),(994,2080894),(996,4612082381927599218713),(998,38690312124049605140299801),(1001,106389641527147772961693761),(1003,343037859152663497586166336459409254441042),(1006,170432825589782),(1009,633901772974213053842866765968),(1011,1121528814205968548),(1014,2231330007005962580659318087630918),(1038,1724935286292938793),(1061,11363716802700013641748),(1118,1117015867253227609),(1119,1117024664420122729),(1120,1035937876733141093),(1121,1071986469458452675),(1122,3121509),(1123,26306805766),(1124,8265042120479133573189),(1125,209464750522450),(1126,92369177813049),(1127,210015311880302),(1128,1139541013624488080),(1129,3383607),(1130,138555176222806),(1131,342297762009759748),(1132,14020102025498824900673),(1133,8781708628913437245584),(1134,3137877),(1135,1396172513494892585),(1136,1396163717401870361),(1137,3481957),(1138,2941239),(1139,2353017035173473227085684985331720),(1140,14020102025498287972417),(1141,14020097521898660306997),(1142,4036905850507438137919433958737858243126673412),(1143,8560320691077555699876),(1144,8892375604546642346128),(1145,948300759998766351871602237465),(1146,1062977070777671849),(1147,4722929494952386240553),(1148,881451091183207301929912541220),(1149,107598235323386772274618404),(1150,250089580155203019693793263620),(1151,9335174023513430892737),(1152,3383655),(1153,2353017036685220860471322213646356),(1154,1387177408465379364),(1155,12544308436063486509076),(1156,911162559152462536124746014761),(1157,3137879),(1158,1544804498559189054),(1159,1153060608600219836),(1160,3514697),(1161,8486529212276762550358),(1162,1396172513494868009),(1163,170981843550290),(1164,13134604255219493412869),(1165,14020102025498824810556),(1166,995412079304810690),(1167,3383679),(1168,287234733948715487045687353385),(1169,5152306508794978699555850066518087),(1170,3416405),(1171,8707921661966729887914),(1172,2793781),(1173,2109620692289786548737523050905636),(1174,14093889002892973400151),(1175,3514709),(1176,1139522868864327824),(1177,75264524646595421894131848),(1178,38690238400108309841879060),(1179,35063018214927246071316521),(1180,2548021),(1181,9187505488726120464470),(1182,107598678099292685708206121),(1183,9445854489604351598745),(1184,309520072839564495721450889289),(1185,1139543211171651728),(1186,1139541013221834896),(1187,169882331922514),(1188,2109581070651414720753807682469913),(1189,14020102025498824769601),(1190,96718788228417968746569760),(1191,1720445434923245630),(1192,1261056277933662213),(1193,231454983077975),(1194,71637488915337699602563216),(1195,11363716802699745206292),(1196,13134568225872584024105),(1197,1441222253865246752),(1198,188570002571286),(1199,1711438235534327861),(1200,2892117),(1201,2629943),(1202,990910679573176521),(1203,1013428677710029001),(1204,13208440772759499882534),(1205,1121522215592468644),(1206,4722938500499622002726),(1207,1153060608197533901),(1208,9445872508950462038160),(1209,77380144799410672119652512),(1210,125358554308805),(1211,3416373),(1212,2629941),(1213,3383639),(1214,113262516822174),(1215,3137889),(1216,1589841045729689694),(1217,107900466575597107100811272),(1218,14093889002891899494462),(1219,13208337187768912887846),(1220,108202698242202935518371878),(1221,13208364209916567396422),(1222,3121493),(1223,1540284404780949574),(1224,4722929483404359933988),(1225,1139543212781961360),(1226,7017978670445036369236735538806788),(1227,1062977070777934025),(1228,157908300264026683769376562042355352633364),(1229,3449175),(1230,3137893),(1231,1153060607593291957),(1232,130857655681133),(1233,287235338559212776993038319684),(1234,106390195064596115682426960),(1235,12544348973408136634373),(1236,17282012711237931407257788833354653737),(1237,2596462900193347157634280218837065),(1238,8154420255614765015204),(1239,108202919607636519910301769),(1240,107900909459610304393134148),(1241,316951037030894829751593648190),(1242,13135203309295204466693),(1243,12617996333166656921670),(1244,6652910155882276769684387900235801),(1245,1035945575865442501),(1246,1720444883154165825),(1247,2352992274559520290622908412772372),(1248,103366958029716727928602697),(1249,107598567391803346950725705),(1250,841834289141910139377589592089),(1251,117658549936274),(1252,881444743769184438473674104873),(1253,1540284404780949526),(1254,30528513202534481903271940),(1255,101167217803285),(1256,93997229354213564211183624),(1257,210015311880286),(1258,7708197118312871952012787520962661),(1259,103065648925530853865095200),(1260,107599010100150317097787465),(1261,13208440772759567261734),(1262,108202698242201286250930214),(1263,911162558709727166457323462729),(1264,21269940099888834617535075798051627081),(1265,14093889002892771991639),(1266,108203546810446375008616518),(1267,5192925800084979486310151656571038),(1268,14020102025498824900705),(1269,102762974726248130534875156),(1270,14093889002892973400158),(1271,28412966877251568501432345),(1272,108203030301612311141081161),(1273,102762974726248130534875204),(1274,14020088509751939137633),(1275,102762974766785475319078985),(1276,911162558709727166457323200553),(1277,12617996333166656897049),(1278,12544200349122673680409),(1279,11806492736653477027881),(1280,35062464754049442462187545),(1281,316951037510582242059246682174),(1282,2810167),(1283,210015244632158),(1284,115758927287105394028724292),(1285,250093509754502662236932579369),(1286,3449191),(1287,3137895),(1288,3137847),(1289,9187564034978299257016),(1290,871548477452536443168008888393),(1291,871548477452536443168008872009),(1292,13208364209916567371817),(1293,93091568137788305277485081),(1294,871548476862227120910640881689),(1295,15385161086953331589185),(1296,69290390808160648057641021750263586852),(1297,13208377722364784074822),(1298,2596457943597154687254136420212768),(1299,1715941835296063582),(1300,14130782489941082079292),(1301,65289853400927223680278664),(1302,108505815185863076356096080),(1303,115759370103550851404333136),(1304,115154796526765150940078116),(1305,3121511),(1306,14093889002892973367390),(1307,1396172513092116502),(1308,2892119),(1309,9187383865151929393302),(1310,127558718095469),(1311,103670111835338168452448288),(1312,2596388618048186536256528225673241),(1313,792320315380993947398562054169),(1314,114852675792886373922201692),(1315,115759370031484460199510048),(1316,1396185707835752486),(1317,1139534415548391612),(1318,1080994218402152605),(1319,38386863157014935160496153),(1320,106390195001530327400898633),(1321,14020102025497213935669),(1322,1616862643493912670),(1323,2941271),(1324,2231322579063310946033274303692870),(1325,129758144053359),(1326,7342861222606044955649991049494602),(1327,2596457948433337581058570909794372),(1328,197366095593494),(1329,38690312263663391135408150),(1330,114852675792886373519499356),(1331,13245185631672781652038),(1332,35062464754049442462187590),(1333,9335137999112042094736),(1334,128658296316003),(1335,1053965466496483421),(1336,1753174),(1337,1121517267924459668),(1338,125358553604149),(1339,1896079221710430290),(1340,12544308438262711230532),(1341,170428664717350),(1342,14020088499305169035317),(1343,13208440776058035019814),(1344,1035950524204638402),(1345,1053947874310438973),(1346,102762974748768327694983236),(1347,111225787599529900138831945),(1348,112712828297396),(1349,1139534415615328400),(1350,1139532216055201936),(1351,11474397264393223446548),(1352,12617964804669790797849),(1353,911162558709727166457121873961),(1354,1396149973103542276),(1355,1062977070777868489),(1356,3121521),(1357,114852675792886373586477133),(1358,72846562326919315621159088),(1359,7969898771128894758983),(1360,14093889002892570714206),(1361,14130782489941082210364),(1362,3137857),(1363,954846689725415447),(1364,871548476862227120910104010777),(1365,8560262138230790037575),(1366,60755311598650549368701076),(1367,11363865449525263401013),(1368,1026937270186041428),(1369,21270224108098390383652264705715249222),(1370,28413003779752412531965977),(1371,9445818464106941358256),(1372,114852675792886373922201660),(1373,1540300897455366214),(1374,255046176938117856474744537141),(1375,15532680960609324802084),(1376,65289410679062857581273236),(1377,9445818463007429746864),(1378,1153060609002922172),(1379,287233222680728990116498522185),(1380,65289410679062857581273238),(1381,96718788372538105765732377),(1382,1071985918897414306),(1383,8892402629445491589264),(1384,1720514712276303966),(1385,1144037459111157853),(1386,12617996333166656798745),(1387,959372835851509917),(1388,75264340165654333626007716),(1389,8560293671679284551816),(1390,139653010866271),(1391,288248519704313862),(1392,7139725122455364574499970035679238),(1393,1544805049455984734),(1394,58488628203154346594303754532284317700),(1395,12885426180),(1396,248),(1397,1878064823200948306),(1398,139654687866982),(1399,841834289289506611614871863373),(1400,871548477452536443168008773657),(1401,3121463),(1402,228707009552478),(1403,210564262150226),(1404,56494542830466760436460528609274683396),(1405,454917993022414852),(1406,1153060606586699971),(1407,4722938503800573116498),(1408,114852675792886373921759277),(1409,4665508844667796271006966975545426),(1410,188574835138654),(1411,1008922878186037335),(1412,9445872505652396957840),(1413,3689691127900639641604),(1414,1474612),(1415,8855473106448706035808),(1416,1376296),(1417,1572928),(1418,35062649239501277854367785),(1419,1720445434923458667),(1420,1026943874704900191),(1421,9445872505651927195792),(1422,102762974748766128537485332),(1423,1008927826794610877),(1424,12987084341976450662417),(1425,139650862661695),(1426,11363716799950764711972),(1427,77380587566311035364966612),(1428,7379508332947789357108),(1429,38387564200847577683787817),(1430,9445872505650249171088),(1431,9187564043775398912153),(1432,255044061096568090691019022361),(1433,911162558709727164258098880589),(1434,14093889002892973400126),(1435,927837191958413456),(1436,8539181673639618814923519220260889),(1437,11843332145867414478868),(1438,792320013149394926903522402352),(1439,589439012706519139651206996638389802278953),(1440,136904499298390),(1441,14130777986338031837225),(1442,1053959967327674454),(1443,8486367034861421453376),(1444,6491133682922640494973756876693549),(1445,59157542118926615797914322475080294436),(1446,35062833733974060490702884),(1447,2352987321590400426978087327408148),(1448,1144031961552691283),(1449,38690312196115443837501481),(1450,8855491120847215517792),(1451,8634085102639039438944),(1452,12618144956902162472982),(1453,8855473082259450224692),(1454,1053941275630002228),(1455,1835104),(1456,255046176606008894308410105897),(1457,197370122616914),(1458,1139539913710731452),(1459,7464243680950084929600145395818537),(1460,1031445275444158659),(1461,762606125852706886109091643396),(1462,1031445275444158665),(1463,107598678054253388684927012),(1464,954870333856481429),(1465,16710811655),(1466,1878071421746978869),(1467,172634801684540),(1468,4021809067024357310468),(1469,1544804497686716481),(1470,1531292598688981012),(1471,139654687866966),(1472,71335294358413143293984936),(1473,1085496718383685828),(1474,12618253041644019048533),(1475,15532680960609324802068),(1476,58488628203154346446662236952544198660),(1477,1711438235534270524),(1478,9371954894728305049716),(1479,125357950304453),(1480,114852675792886370364923941),(1481,12617996332616766865433),(1482,1540282755446382617),(1483,7261949422343466637974875094573129),(1484,1860057023371919425),(1485,75264192573681297723523208),(1486,841837009926003066741935743044),(1487,76775977037510186219716766),(1488,1878064823469400146),(1489,1139534415280119956),(1490,13577380161132323209233),(1491,15435874308),(1492,9445881505703953752254),(1493,1540300897455366166),(1494,9445854494552153850025),(1495,9187564039926101582008),(1496,30528181035036517274271748),(1497,1148557009039925468),(1498,1396151622773940262),(1499,113263322374338),(1500,64382716206256697879199880),(1501,1720445434923434071),(1502,93700237486225270851960873),(1503,93700237486261554735677481),(1504,139103053717676),(1505,11363640238757300838436),(1506,72846082657525255842046112),(1507,76473339799271803809407120),(1508,77380587575319883282817168),(1509,1067474620406661264),(1510,2231322579063310946032724212260889),(1511,1121498024188706953),(1512,64475265428168240739669632353967407108),(1513,8744675526429528850576),(1514,8560320675683117596816),(1515,77380144857966264442167465),(1516,71939794188745597435625671),(1517,574473699433001613256558190728),(1518,990910679572979865),(1519,65289890294403826093072520),(1520,4722938503800573059134),(1521,35062464722520944857776153),(1522,2292184663154737381867864755609625),(1523,13171551798108185526364),(1524,2596457949340253360748770531967044),(1525,2596457946922069666613736858361929),(1526,14020102025498824900693),(1527,940873120095325175170676301909),(1528,948300759297920697954386583577),(1529,2231322579063310946033274303717449),(1530,13245334270802993619031),(1531,15532653963203970875462),(1532,881451091183180280332014075940),(1533,2292184664363847668923231025831961),(1534,11437553330685716398105),(1535,7768737351592544291240277195792466),(1536,129757943210053),(1537,12618144960200764481609),(1538,11363757335096391540756),(1539,1153060609002922204),(1540,210015244525633),(1541,38690312196115446454820905),(1542,13208364209916567396390),(1543,114852675792886373586575445),(1544,316951038064038611313949655100),(1545,1607838399191506966),(1546,1540284404713332758),(1547,114852675792886373586313261),(1548,7859218298442515480729),(1549,1026915284517453989),(1550,1396185707835727910),(1551,1711438235534458933),(1552,959366237774971033),(1553,11363716813695129919513),(1554,4722929492200452956180),(1555,114852638899398226167472220),(1556,1139547610761887937),(1557,11363716802700013641764),(1558,11363757363134542028836),(1559,7768737351592544291243025974878293),(1560,878300894927847589),(1561,846827762958868537010020950038),(1562,4612077878328575827993),(1563,14093889002892570714174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1496294,get4 s1496294 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1496294 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c24e1c4491385 0x15bc5324c398922 0x1cae247872a94cb 0x2b324f2c44b13c9) (w 0x15e44e24acd867a 0x1e562bb8794938b 0x23e2276c49909d9 0x15cc2d648f98ade)) (q (w 0x2c062b98b008b5b 0x132250dc5791435 0x178c4ff44c98892 0xb463c182d093ff) (w 0x290a56fc06115bd 0x177c32e4a438bca 0x27be0f889ee8cbb 0x2afa3bac1ed0ee9))) (q (q (w 0x15e436b4c3b8aee 0x2fee2938bfa8daf 0x1da5a5c5751695 0x70c0b040778b7e) (w 0x2ce61d28b3882c3 0x18f2392c5d50e49 0x7cc0554c3d8056 0x23f600b88fc8157)) (q (w 0x2fa25d8c0171761 0x15dc4904be98ade 0x762df801c9243 0x2faa227c575089d) (w 0x15dc5104beb888e 0x2be62b38af89443 0x1022111c3650445 0x14e2202c4050096)))) (q (q (q (w 0x24f2204c53700b2 0x13943ca45378aee 0x14e624588f889cb 0x2ff23cac1f111c1) (w 0x70c03b48f983ea 0x5862df816080ef 0x72055c3ab0155 0x124c49b401d8272)) (q (w 0x24f62468bea926f 0x2cda57cc36315f1 0x2fae0d08b3780ba 0x56a5fec03b02b1) (w 0xa4c1794c3f8076 0xbd418e82b69883 0x31160208c4385e6 0x302547ca8f11c1))) (q (q (w 0x3dc07c80c70076 0xcac18a836081f3 0xfa41f68864988f 0x123c245881a9893) (w 0x1e22625c44708f2 0x21723c4c05d0006 0x290a626c48d0916 0x168a521c1f5048e)) (q (w 0x10a2465c3631196 0xbb2627c3a10822 0x1c9a628c4b7079a 0x268a629c3630746) (w 0x268e14c82bd091a 0x249422885a106d9 0x170423c45a18dfe 0x168436e870b1382))))) (q (q (q (q (w 0xd8c22382bd091a 0x23622d0c2990746 0x23622e0c74d0e7a 0x1d342e74c558c56) (w 0x1cea62cc6e918af 0x4cc0ab4b999732 0x1d043698a788267 0x17062e0837694f3)) (q (w 0xd2a62dc00107c1 0x5dc4194305860a 0x317e31585a298bb 0x10ea630ca270b45) (w 0x9340f44c6386be 0x31961098ac083d3 0x53e02e814f0079 0x319e26c83410ab9))) (q (q (w 0xa22634c28f0601 0xec1eb4c6b8372 0x31b6079844287af 0x8b611681ab04c1) (w 0x1982637c12d021d 0x12ec5fe46678cce 0x31ce296883098e3 0x10f263ac4dd1061)) (q (w 0x31a22aac43f0aaa 0x295c1ca4c698666 0xe5615e83ab1872 0x2eb610786071759) (w 0x31de096849508f9 0x20ac1d384151355 0x12cc2ce85d30c12 0x20cc2b58447105a)))) (q (q (q (w 0x83c2bd8839175a 0x20ac035883698f3 0x278a63dc6090bfa 0x1c3c3a8852b0bb6) (w 0x16ec192893093c7 0x209c1fc837d0b6e 0x20ac31688311386 0x20b40bb883713c6)) (q (w 0x1d4463d859d0966 0x14ac385870f0dfe 0x15ec41c8bad1066 0x31e423c805d041e) (w 0x20cc15e852b0922 0x31e62bd8839175a 0x1d64193818f009d 0xabc5b6846108ca))) (q (q (w 0xe846174c7d80ba 0x5dc4168c7d104e 0x17f463d882b106e 0x12f42ce85d30c12) (w 0x15fc4148c79104a 0x20e42be882f0a56 0x83c5d6857b1066 0x142c54b838a985f)) (q (w 0x2f242db4c7980ba 0x6740b24bc980ba 0x3a63dc4d5099e 0x31fe02e8003000e) (w 0x32062ee824b0b99 0x13a641c3a71381 0x321602e83f707f6 0x22c24c1c98316dd)))))) (q (q (q (q (q (w 0x150a643c88d0bc2 0x175c6074a999532 0x3441204c0f8ae2 0x1a240ea87bd031a) (w 0xc7c1af424180ba 0x5823dec43f0886 0x12445014c898ae6 0x221a501c5670a56)) (q (w 0x92c4244c8b825a 0xc945e94c8d916a 0x17409088f508ca 0x174546851e991f) (w 0x16e40c781d6951b 0x4a2648c05d014e 0x11245fc4c93831a 0x906044824097f3))) (q (q (w 0xe0264ac0c90d11 0x10444e043b7876e 0x1744684c9786ce 0x236e02e88da91a3) (w 0xfa027c05d009d 0x17401e403f80ba 0x23c602e88f0807b 0x1c6a498c05d1261)) (q (w 0x1744a1471b80ba 0x264e02e89929287 0x25c24aac05d12a9 0x174535497180ba) (w 0x13f602e84fc94d7 0x146a545c05d1515 0x174003451b80ba 0xe02e8002800f)))) (q (q (q (w 0x2b3a002c05d0009 0x17431a4acf80ba 0x2c2602e8b088c6b 0x1f023f1c05d0fc5) (w 0x1741c547c180ba 0x2c6e02e8b1a8717 0x1e3a596c05d1659 0x1744a2478f80ba)) (q (w 0x29e02e80a6928b 0x18b2008c05d0021 0x1745ea462d80ba 0x2f4e02e8bd297ab) (w 0x2f2a5e7c05d179d 0x1745e34bcb80ba 0x2f1e1f2888c80bb 0x32662b785731059))) (q (q (w 0x3fc2bb8447128d 0x326e28880a6928f 0x74264ec5bb0b6e 0x5742684c9f8226) (w 0x2c6e2fe8b1a9943 0x328e2968a5513b5 0x267c0c783270a39 0x147611a81d10b72)) (q (w 0x294c2d88b4916f1 0x1d54343873d0c52 0x7b42e3874f0e9a 0x10040534ca58ae6) (w 0x326c653c5b90b6e 0x35c21d4c9b92e2 0x25e40e340d7888a 0x5d45bc4ca984c2))))) (q (q (q (q (w 0x1d0459e88eb14a6 0x32920bac5d90d52 0x2cf62ec824b08ea 0x4ec09786670221) (w 0x9842b981c71692 0x8c4027413b8456 0x2144c946678466 0x2140e94b7983a6)) (q (w 0x16d62da8b78994b 0x29a2010c30d0041 0x11bc097430d86c6 0x11be163839c825f) (w 0x2de60918bd308cd 0xdfa655c01b0185 0x6fa656c3c5190a 0x31242d34caf830e))) (q (q (w 0x13c158837c9963 0x55c0c381c09967 0x198c3194cb582b2 0x15740c581bc8cc7) (w 0xbe41f04cb78ac6 0x32ee1af84449973 0x271265ec1b302a5 0x8e44a24cbf87ca)) (q (w 0x25d41784cc18b76 0xede04483b69987 0x23ba0ecc11d03b1 0xc8c3334cc5822a) (w 0x4ce0898132998f 0x332602786671949 0xa8417883150521 0x8ec28985b89997)))) (q (q (q (w 0xc741918444999b 0x19d63058674999f 0x1c6e30187810e35 0x1e0608581f90285) (w 0x3346025804d0485 0xd8c16a89110cf9 0xfb445242d5857a 0xb8c18e82b29223)) (q (w 0x321e64388b699a7 0x1fe252fc3f314bd 0x335643a8863075e 0x335e1d083a50ff5) (w 0x335c3fb83a910c9 0x15c44334cd599aa 0x17844204cd78ade 0x81c0464cd98bc6))) (q (q (w 0x1142046c1d103ae 0x297c446499d933a 0x22ae45888ab10de 0x297e45a85d91091) (w 0x220a66dc5e11121 0x337644888730742 0x222a66dc5d519b5 0x336e66d88b50bae)) (q (w 0x29b444a844b1125 0x229c5fd880694db 0x2fee43088b5115e 0x337e45082bd10b9) (w 0x22d44508ca31151 0x337c29687ec99c3 0x21f445a88a11152 0x2fee5fd88828fdb))))))) (q (q (q (q (q (q (w 0x22d443e84151115 0x221c20a887899bf 0x220420a888e99c7 0x8240e84ce59176) (w 0x327e1048c9e99cf 0x33a644a852d1125 0x2792675c2030d11 0x224c42b8ced857a)) (q (w 0x204a677c89510ee 0x112c4344c8b9916 0xd8c43e4cf190d6 0x112c23d4cf390da) (w 0x30c063808e99eb 0x30e4412408f8182 0x33de41788291062 0x22ec4568ca31149))) (q (q (w 0x20ac2eb883899f3 0x229c4ee886099f7 0x278c67b49dd9106 0x20a441588391066) (w 0x15d44384cfd905e 0x21ba66bccd71136 0x14ac6714cff8ae2 0x338e2e485c719be)) (q (w 0x30dc680ca0f0c95 0x340e40a8893112a 0x341645684db1165 0x2fe2683c5d514bd) (w 0x341444d4bf98ade 0x24c1ca4d058f36 0x200c598887c872b 0x2cc6450881b10ba)))) (q (q (q (w 0x220445983951009 0x342642f88ad114a 0x22ec45985dd1099 0xb9418e82b89a17) (w 0x343e0bb88b09a1b 0x223a3cdc79b0b49 0x336c45d88b30bb6 0x21fc1b188aa9a23)) (q (w 0x22f4643886f116e 0x21342f3888e9157 0x15d444c4d139166 0x345e30085609a2b) (w 0x1e2a68cc2bd0619 0xeb443a478b825a 0x21242f2888a9a37 0x14b44524cd999b2))) (q (q (w 0x14b44224d1d915a 0x15dc41b4d1f908e 0x28442e74d219136 0x201429687951a47) (w 0x22b441b8881114a 0x31ce639882e9a4b 0x173a690cc991a41 0x30dc4224d278a5a)) (q (w 0x30e44244d29908e 0x34ae41f883b108a 0x21a43fb839510d9 0xe56435886310a2) (w 0x34b645784dd1169 0x29624a8c9510ec1 0xaf41b1844b0a4e 0x218445a8883114e))))) (q (q (q (q (w 0xe8c4414d2f915e 0x32244144d3190c2 0x341c2f1884e9a67 0xd144f94a5f94be) (w 0x2ef65de88109a0f 0xc5e18b828d0565 0x34d645d8161106d 0x209a698cd3110e5)) (q (w 0x20da69bc5730ae2 0x34de69b88710af2 0x228a69cca0f186d 0x226445c88b71a1e) (w 0x22642b788b69173 0x34ee02c82549a1f 0x34f62ec85d71081 0x34f444785df1099))) (q (q (w 0x34fe33381d29a7b 0x2fa26a0c94b1085 0x8844114be9888e 0x17dc6364d43844a) (w 0x229461c88b28bef 0x31b6456885f1102 0x34ea67bccf71065 0x3440eb4d3b80ae)) (q (w 0xaf45014d45819e 0x21cc0b088269a8f 0x297e52f8d0a9a93 0x224445a85e7109d) (w 0x176c2ef88489a17 0x222c2ee88409a97 0x220a685cd0b1a96 0x351c4144d339a66)))) (q (q (q (w 0x20e4419882f104a 0x20dc3ca88049a8f 0x2d1443b4d4d9102 0x353e10281d2968b) (w 0x3546450852d1151 0x35442958529113d 0x354e12388429aa3 0x10ea6aac249108d)) (q (w 0x302174c2e905ca 0x260628009138e 0x26124e3ca0f0b9d 0x355e43d88891aaa) (w 0x7426acc1771091 0x13ac60f4d5b823a 0x357e02a853a9abb 0x2ee4060820d01ed))) (q (q (w 0x20dc3ae88049ac3 0x13523aec88110e2 0x221a0cec4cf033a 0x1bc0174d6387e6) (w 0x43e331810e80df 0x1f52331ccff116d 0x320c4284cff9642 0x3596434886310ca)) (q (w 0x359e41f82471779 0x31da6b4c2bd18ed 0x5a43b44d6b8e1e 0x35be49b87ee9adb) (w 0x35c643d89fb1001 0x35ce43c89fb0ffd 0x32b25a3cb471091 0x2d444394d75810e)))))) (q (q (q (q (q (w 0x213c69688d896a3 0x1c3c4ee4d779176 0x31d663a883293bb 0x2f726bcc1611065) (w 0x15641434d7b878a 0x112c4ee86388ab3 0x229c4108b51025a 0x2d1c2e249dd915e)) (q (w 0x252c4244d7d8c46 0x169c2d18a8309ba 0x35fe6a185a69507 0xdda53dc12d14f5) (w 0x2e644a54d818a56 0x18ae315894a9b07 0x358e4348d631149 0x2c1c4298d1b10c5))) (q (q (w 0x336666c8d129a37 0x20ba689c2471089 0x224c40b884501fe 0x208447b884e9b0b) (w 0x2e326c3c8a7116a 0x1cbc4114d898ae6 0x20e26c5c82f1012 0x28644044d899b12)) (q (w 0x200c1d58b309b1b 0x2cc642e887d1066 0x7526c4cd891175 0x9344b64d8f8b22) (w 0x4b46c8c52b03ee 0x20cc41788090fe2 0x28cc5224d939912 0x34be69788729467)))) (q (q (q (w 0x22d4410872f109d 0x34445c6472f914e 0x361e6c388ba9b2b 0x16446c7818d03a5) (w 0x21342958c0a9b1f 0x229444d88b3103e 0x14ee0ce853a9817 0x365e45d857110e5)) (q (w 0x340e421824b1a05 0x21126ccc22b1571 0x17544534d9b8496 0x24dc4104d9d9142) (w 0x2ac4034d9f916a 0x20844308883109e 0x35445134da1914e 0x368e6a885c4944f))) (q (q (w 0x211a697cd311a5d 0xcf42b04da58c46 0xd8c4e04561865e 0x36944f68c8c9b4f) (w 0x42c4074da58b92 0x1e643fb4da9904e 0x21dc68c88928f33 0x1fd26d5c85710ce)) (q (w 0x1fe26d6c3a3074a 0x36be6d688530762 0x22ec44885e5109d 0x114467745e59a7a) (w 0x211a69ec701141a 0x8140e84d2b9a56 0x34f65368d3c9b63 0x21ba6d9c3cb17b9))))) (q (q (q (q (w 0x29ec41d4d159a2a 0x9fa6dac80d10b2 0x20b26dbc2850b2e 0x36e653a88270aea) (w 0x36ee459856f112d 0x206c450812d19c1 0x1e2c4728a7a99c3 0x229c41088af109e)) (q (w 0x20cc2bc8d789b7b 0xbc1ce4dbf90da 0x111c4d74dc18066 0x3716096880e9b87) (w 0x21ec67ac12d19e9 0x2c8a6e3c81110f2 0x16243de4b23849a 0x192c4444dc98b1e))) (q (q (w 0x14b452c4dcb9026 0x18ec33f81b09b9b 0x19e61d186788363 0x171a101c2031991) (w 0xaf4440467f8d0a 0x16c467b4cc990be 0x283439e8c6d1a56 0x366a636c74f0e9a)) (q (w 0x17242e28c8d0a56 0x373e11282189a57 0x374622e850317a5 0x211a1fac3f50c5d) (w 0x1345bc4dd38a5a 0x37560858bf896f3 0x375e14d84f308a1 0x11f20c0c1811835)))) (q (q (q (w 0x114260dc02b0052 0x13d460b4dd98626 0x1840318266982f 0x1cac4628c169bb7) (w 0x231605385ba8e57 0x377610680f30511 0x80430586670501 0xaf416d4ddf8376)) (q (w 0xb6e032805f0fa2 0x54a6f0c6231045 0x1ba26f1c201023a 0xdae37f897706d6) (w 0x1c2a6f2c69903cd 0x42c0f7864b06d6 0x2d44683436b888e 0x2f72683c8731106))) (q (q (w 0x29ac2db4de78792 0x21f40bb88809bd3 0x21b40bb88709bd7 0x31c06481d29bdb) (w 0x22cc6c0884c9bdf 0x4c60988cbc9b03 0xedc6f38cc719d5 0x33ae0bb888a997b)) (q (w 0x4060cd8101026d 0x21da6f8c94b1081 0x37ce44988671b4e 0xb6c3e54df590ae) (w 0x2fdc3a04df78fb6 0x21a46e2879897ef 0x37e66e281e08f33 0x37ee53d88e518ed)))))))) (q (q (q (q (q (q (q (w 0x27f441b4dfd857a 0x9fa6ffc8711102 0x80469f4e01836a 0x13ac11088489a7f) (w 0x35066a085a30b4e 0x35606a80d90185 0x20ba701c4470c81 0x3762702c82d088e)) (q (w 0x91c4704dd9861e 0x21e4293887c9c0f 0x382643b887d0992 0x382e43d88e11001) (w 0x38364248a7b1035 0xfcc4654e0f9142 0x38460fb81e49197 0x2132709cb6318ed))) (q (q (w 0x385642f881f1bfa 0x385e435852d10e5 0x2182674cce91139 0x21ea70cc85b0a5a) (w 0x170270dc8830a5a 0x1cf44ea45c18bb2 0xaf44d949d58dfe 0x1cc08289989367)) (q (w 0x266614c81d303a2 0x38761d183ab0fed 0x110c5ef80d90ab1 0x84407983d10186) (w 0x181425b84b90036 0x20a40fc8a0a8ab3 0x1b9270fc811107e 0x2a4404981f71bca)))) (q (q (q (w 0x82c1e580089bcb 0x175c5c640098112 0x273a710c8a7110e 0x2a642d149cf820a) (w 0x388e14c88609533 0x11e204ec09d00e1 0x3404467425b84b6 0xdf223cc8a91036)) (q (w 0x149c45748a98786 0xc9c2914d019aa2 0x37fe6ff88048a47 0x22726afc0571abd) (w 0x22ea712c8970a56 0x4da713c8b30a56 0x314c42e4e29833e 0x38ae43e886d112e))) (q (q (w 0x3fa6dfcdbf1169 0x2d8c4d74e2d9272 0x1cb63968bb49c5f 0x21ac43d8b591111) (w 0x21942ef883c976b 0x2d444d44e3190e6 0x26a641c88611042 0x38325a8c34506d9)) (q (w 0x225c41988491c5a 0x2282716c81b1142 0x314c4124e2b9c56 0x20bc413882d1052) (w 0x38d624a88149c67 0x38de11980cf03a5 0x1592710ce211149 0x2d4271cc327063e))))) (q (q (q (q (w 0x201a71dc4470532 0x30f41c74e3d83fa 0x390671d88609c7f 0xb54228852518cd) (w 0x238c14c848d1b86 0xb561b184470c72 0x5d2633c18d009d 0x190c0ba4b87970e)) (q (w 0x37b66f688669c87 0x22144438ceb1121 0xf4c3ff4ceb911e 0x7c43f94e4590b2) (w 0x2d8c16a4e4783da 0xa240c7843885ab 0x56c07e8c930252 0x126a21cc1bb02b2))) (q (q (w 0x4b4212449b83fa 0x13fc29e44258126 0xbb227fc5650ac6 0x361a5b1c2bb0682) (w 0x7d47034c9394be 0x18241e8893e9c0f 0xd8c22382d49c93 0x258c70342d58746)) (q (w 0x67402d84d49c97 0x1592726c317033b 0x393e478851b030e 0x394672381f50fe1) (w 0x1672729c2130b39 0x394a72ac3d10416 0xf4c6324e5787a2 0x1d40f88a8e98cb)))) (q (q (q (w 0x39665df87ee951f 0x35aa5eac11b17a9 0x7a46f286950ad6 0x203c6e28093057a) (w 0x21cc3fb824d10a2 0x4da72dc86910c6 0x4840ad81570366 0x124c4064e5d97aa)) (q (w 0x124440d4e5f90ba 0x21ca72fce5f092a 0x11fa730c8650bae 0x2a9c4314e6391ca) (w 0x2b2c4b18794954f 0x208c2ef883892c7 0x177c43a4e659056 0x2b0c1ae4e67907e))) (q (q (w 0x354423c4e698aca 0x1fda23cc8b51142 0x39ae431883d1c0e 0x21f44018cdf13f5) (w 0x208266fccd519e6 0x33ce4538dbd0926 0x14042308e4d08c5 0x393628084629b7b)) (q (w 0x39b6030806304d1 0x2f2a61fc20d187d 0xa345db4bcb8322 0x394612b8e50976f) (w 0x325a628c35b18a1 0xc9c5464c97874e 0x39be1b28cbe951b 0x378a680c4691a01)))))) (q (q (q (q (q (w 0xe8c6d34de3836a 0x2c9e31a8b269b4f 0x2692627c3e5189d 0x1463f49a58bae) (w 0x2fb62b88bec98ff 0x126a116c5e30459 0x15c45ce449b8762 0x2bbe2ba8aee973b)) (q (w 0x305a6ebc56f1bad 0x15d44d14c178ade 0x19662bc86589347 0x723a5cc990e95) (w 0xe841f8401d8386 0x317e2ec8c5e87e3 0x32422d0c5710b41 0x176462a4c91809a))) (q (q (w 0x1d7e1b1875e98ab 0x360a315c5d90c55 0x17643954c998bb2 0x6c603181b08e57) (w 0x2a3a2acc5591c91 0xeb44f04a8f8af2 0x1f8e1e187e293c3 0x260a559c5d71565)) (q (w 0x7f44a44983891e 0x861d180209293 0x35da3aecd370eb9 0xe9c4d94d7794be) (w 0x2d3e2bc8b4e9367 0x2cf2396c1ed0e59 0xf246b04b3d8052 0x35862df8da48793)))) (q (q (q (w 0x10e2465c5711195 0x15d416a44398c16 0x182e2bc86d885ab 0x1b6625e83d31ca5) (w 0x180c38d896f1261 0x33345458c9c8c07 0x14fc68045ff8bfe 0x25be1d08b9c8e37)) (q (w 0x370a3c5c4930f15 0x176460b4b9d891a 0xfc62ed83f0982f 0x366263cc4ad18f1) (w 0x15bc3954ccd8bc6 0x1f8e2fd87e28e57 0x338a559c5711565 0xec1e44ce38b7e))) (q (q (w 0xdae2bc836a8793 0xdda5e8c22717a1 0x15e46114d018e9a 0xa5e14b842e9847) (w 0x387a6c1c32106c1 0x201a6ccc853043a 0x220a6d2c7fb0bbe 0x24e453d4dc39cce)) (q (w 0x27ec40340ff81fe 0x387e31389d29273 0x284a733c9fd100d 0x157a738c21107a6) (w 0x22ca036c56300da 0x1f5e2b588bb0fae 0x39ce42186590ff9 0x181425b835b0c49))))) (q (q (q (q (w 0x39d601a859c8c4b 0x10e610784391759 0x21f273bc03d17b5 0x25ca73cc8830baa) (w 0x12444d74973879a 0x39f610a859c9cf7 0x2922729c4b91ca5 0x242c6d34b3d967a)) (q (w 0x227428088ae9cff 0xf342588e749d03 0x83c25e859c9d07 0x2a4c3848a189d0b) (w 0x38544404e878916 0x27ec5028e069c2b 0x202a745c7fd1d13 0xf4c2ce4e8d8f16))) (q (q (w 0x3a461e987fc9d1f 0x4da749c70b18ed 0x55e0ad8157032a 0x25ba74ac12117aa) (w 0xfcc492873d08e6 0x11ce6ac884287e7 0x2f7a47ac4b311e9 0x37b44394d5987a2)) (q (w 0x3a662238c589d2f 0x21da74dc3a310b9 0x12c42ce4deb9bd6 0x189c39a4e9d879a) (w 0x20f44388873137a 0x71a313c86310ca 0x7b47214e9f91fa 0x266c71f4e438496)))) (q (q (q (w 0x30e42488a2c9c7f 0x2a52293c5270692 0x390a516c24b03da 0x2e0a59ec1ed167a) (w 0xaf44dc4ea18956 0x3a8e02a8cb49373 0x1b644304ea58256 0x109c2fa85bc9d4f)) (q (w 0xf8c13082670436 0x17d61058e8e884f 0x323a747c4b11d1d 0x3aae2598ea98412) (w 0x124c3c5870913f1 0x22bc4108d2d0e36 0x1c2642788bb116a 0x23c2696c5710dd1))) (q (q (w 0x147a756c0490246 0x2a5a757c04b0092 0x3a5c4344eb18a1a 0x26fe1b189be9d2f) (w 0x340a2e6cd510b99 0x225c44e88150926 0x1c244534d039126 0x27ac4c68c0e8e13)) (q (w 0x229c4528d6309d6 0xe8466b88931142 0x26626b1ce9719d6 0x27124ccc447091a) (w 0xc9415c4345868a 0x3ad65148d2a9d67 0x366c2e68aa11aa9 0x7b40f145cd8b9a))))))) (q (q (q (q (q (q (w 0x7b40f988089543 0x205c26d8a929d6f 0x34e44f24a939142 0x2114549889e93cb) (w 0x1d4450687231896 0x17366a885cd0e9e 0x228440b849d10b1 0x2a844134a939cbe)) (q (w 0x82474a4c4b907a 0x29ec40a4d398966 0xc741b04e959086 0x55a75cc2f505e6) (w 0x125432541298252 0x204c24a8dca9d77 0x6640de4dcb910e 0x207a75ec5650aba))) (q (q (w 0x204a75fc84d14f6 0x202a760c84114f6 0x4dc0ac4ec3825a 0x286e0f88a1a9d8b) (w 0x147a763c837100a 0x1dfc00f451f864e 0x1ec43ef88d6803f 0x385c43447878f0e)) (q (w 0xdae247836a9c2f 0x229440f812d19f1 0x289e5138c2699f3 0x20e441b8c5d1059) (w 0x2ac40f4c5d905e 0x2204452885f100a 0x11940c784609d93 0x3b366a885c69d97)))) (q (q (q (w 0x1ff2239c4731089 0x3b3e3ff880302ee 0x19fa6f5cdeb10f1 0x367c4574ed18baa) (w 0x3b4e01f815a9b3f 0x182407983d1087d 0x22d42488d2e9dab 0x21742ee883a9daf)) (q (w 0x21f42ee883e9db3 0x3b7606382889db7 0x356610880f31ab1 0x220c41c89ef100d) (w 0x17645314edf90e6 0x3b8601a883894c7 0x20f23bacaa70ee9 0x2a8c2e44ee38b42))) (q (q (w 0x38d671a88929547 0x12e421c8e57007d 0x35a440a44398c0a 0x3b9643b88571126) (w 0x38d64608e3510ad 0x1fca773c52b12d9 0x2d4a774c83f172a 0x213440f8e271d6e)) (q (w 0x3bae52f88a51176 0x8ac0d6812d0e59 0x22d442788391042 0x112c265472d914e) (w 0x1c2652f87089ddb 0x39da777cecf1009 0x18241e68e851c92 0x181425c8e569cef))))) (q (q (q (q (w 0x386670c88589de3 0x2ff2779c2bd1579 0x25b25fec4bd0426 0x2d544484ef58496) (w 0x189e313882696ab 0x2084403849b1139 0x3bde43988611072 0x22024e2c9c51051)) (q (w 0x3be6438888f0742 0x220a739ce7310cd 0x1fd2733c8731cce 0x3bee14c885313fa) (w 0x201a77ec0b90079 0x3bfe44188390f2a 0x3c0643b87950ff9 0x92c4264f03905a))) (q (q (w 0xae619182b89e0b 0x2a82514ca290b89 0xc7c1b04f078d26 0x3c2e6f780f69e13) (w 0x20f2739ce731059 0x298463b4ee99dd2 0xaf409681f70126 0xea424989b894c3)) (q (w 0xaf42b58a909373 0x38544524f0d94c2 0x20ec530880a9c2b 0x3c3e42287f3107e) (w 0x26b65e5818f1359 0x201441b89631101 0x290a4b1c84d111e 0x222c43e8a439c96)))) (q (q (q (w 0x91c4b14e4b9006 0x3c462b7887692c7 0xdfa789c07d0701 0x3c5607b80c70196) (w 0x2f7a78bc9bb1d71 0x392c4244f159e2a 0x258c4264e4b9166 0x2936526810692c7)) (q (w 0x21ec42d8d691031 0x464231485b913e 0x35a601f81548233 0x3c660db811d02b5) (w 0x2a442b586bf08f9 0x262444d46bf857a 0x16a4c4c85f1102 0x9e45ef41938326))) (q (q (w 0x354c780427384e6 0xc3c18584289aa7 0xc3e1068ac88617 0x262e44d898b1149) (w 0x13ac2238bf70b45 0x2fde6a9882c9593 0x354e44d8b6f103d 0x51e3e181470f7d)) (q (w 0x2ce14280b30501 0x3c0643289eb10e9 0x219442a8da710e9 0x27c44344f1b910e) (w 0x27c6431886d10a2 0x29362dd8a4d0b6d 0x20a278ece890fdd 0x3241214d999b32)))))) (q (q (q (q (q (w 0xa0414386670322 0x18c410f82608487 0x330a10fcddb0072 0xf5c1764cc3988e) (w 0xbb64ba8c471986 0xf5e43288c91109 0xac01383930f51 0x232607e81368727)) (q (w 0x2f424bac12d0289 0xdb2113c22707ea 0xfd649289771d3e 0x231a5e8cec1110d) (w 0x2d9c40b421f843e 0x2b22463c84510b2 0x22c44518899117e 0x23842248916917f))) (q (q (w 0x77a564c83f108e 0x2a6a0efc24703da 0x48c2314a9b89de 0x210c56487f296cf) (w 0x136c4ce89ec9593 0x388c44e499d8892 0x81c6474c4790e6 0x3344a242078942)) (q (w 0x31ec18c804e8943 0x1e3c23381230236 0x23e434981748633 0x1d1a661c1fb0496) (w 0x92c39a8175167e 0x1afa59fc22b0ae6 0x12f475446bf8922 0x388e1048ee09bb7)))) (q (q (q (w 0x16e42db83fd014d 0x17f42dc4e9f8bf6 0x2b744f04ea9846a 0x42760c4231106) (w 0x15ac5304f1f8bf2 0x15fc4538da11106 0x218440388210afa 0xf2c64a80c49b43)) (q (w 0x6c64ac08b0416 0xf1c63e4f219b42 0x2b5a791c4b118fb 0x3c8c7908f25840a) (w 0xcf42214f219d56 0x376446b4f278662 0x139439e844914ca 0xb1466544e58dfe))) (q (q (w 0x25c0738aac9bb3 0xc9463d88aa955b 0xf3c17882ed0526 0x2ec560834d0732) (w 0x9d400186d91832 0xec0dd81b304ee 0x74c11886d1191e 0x2ba2001c20d155a)) (q (w 0x2c04f439998ca 0x2adc75c839b0082 0xe6e09b80590342 0x121459b834d05e9) (w 0xec058839b026a 0xd3420c833e8163 0x121459b8ab705da 0x1b642c081350906))))) (q (q (q (q (w 0xef411983c9191e 0x74c13c80b10182 0x44c0a480f301ce 0xec1068d3f03aa) (w 0x161c20d85d08467 0x8cc09b80590342 0x1b6405880c1077a 0x3cc073826d04f2)) (q (w 0x44c0e98d3f0076 0xe6410681d50292 0x14d414988aa8163 0xb241a6848705e2) (w 0x25c6ec802e8293 0x34fc36881490f12 0x6cc0dd81d50226 0x2ec60c82770db2))) (q (q (w 0x9d456083bd079e 0x74c01d80b102b2 0x312445f4149841a 0xaec45b8c871a1e) (w 0xbc2e88ccb0a4a 0xef404b80db0b0e 0x2a045d44233879e 0xef404f800b0006)) (q (w 0x2b040a482330f12 0x9ac13b86d91832 0x34fc0ea81130376 0x2ec0d98c8f0da2) (w 0x74c058815904ea 0x5242c3803b041a 0x9d436c8ac1077a 0x74c058815904ee)))) (q (q (q (w 0x220a001c20d0076 0x76402740b19bd6 0xbcc076831d0cce 0x83401d8ac105ea) (w 0x5644be827e8293 0x3b1402c80550366 0x2234609853883b3 0x22c4451889910fe)) (q (w 0xf4c5744233916e 0x222c4e5887c84d7 0x21fc4e5888c84db 0x345465887411336) (w 0x56213bcc87116e 0x13a09ac1350366 0xc74176c6671c02 0xb1404282f505e6))) (q (q (w 0x36407380531582 0xec099826b012e 0x27a029c4a9041a 0xb240a4807b0b0a) (w 0x12a409a80530f12 0x14e135820d0076 0x199c02781b503b1 0x310a099c06f0542)) (q (w 0x16bc002809f058e 0x526006811317aa 0x4cc17982c3013d 0x214057814900de) (w 0x83401d808900f6 0xe001805304d6 0xc320a4c8bd0465 0x3a5c67580b10742))))))))) (q (q (q (q (q (q (q (q (w 0x5240ecc57b15ba 0x6742de8a6d19ae 0x19141aa831f0642 0x73c15d828f009e) (w 0x55c1798105023a 0x364048806f0266 0xec72e805717b6 0x21460c809b00a6)) (q (w 0x83400180e71582 0x34622413384d6 0x39c72e8c190266 0xec00180570136) (w 0xe029826b041a 0x4ce08982350119 0xd5417782cb0879 0x73e089808c8293))) (q (q (w 0x2440e7821b04ed 0x313a0e7c133117a 0x21bc43f89cb1472 0x9de1b28b1c8467) (w 0x73a119c2331119 0x12d425d800d0292 0x36417680db097a 0x22f464382328293)) (q (w 0x73c11a85bc839f 0xd041aa831f0642 0x52403782a105de 0xbb425e84bb0122) (w 0x534046406f81b2 0x9b20a4c23504fe 0x25ec3a0898b13ea 0x73e36786d31202)))) (q (q (q (w 0x14940e7827710dd 0x223428c816509ae 0xca445e84d90292 0x34542448091087a) (w 0xbb402680db00aa 0x2b74568414981b2 0x1b3c2e985ef123e 0xd9411a83710506)) (q (w 0x21bc45e83e3080a 0x2a2c2fb88b8839f 0xa3c0068149039e 0xaec16f82e10082) (w 0x214176804d00de 0x39c06d8ac100e6 0xec02b809701b2 0x12ec029826b041a))) (q (q (w 0xc25e84b51a2a 0x104451f89ca80df 0x2234643887f178e 0x2bc368886f117a) (w 0x1bc5ef80df01e6 0x9ac048820d0076 0x1be00184bd0976 0xe046f383231a7d)) (q (w 0x1be135806f0112 0x14c25d85831171 0x1bc00184b5097a 0xc54195830280a7) (w 0x2b0204bcd0d0522 0x526106808501da 0xa8417f82c30521 0x378c089804f005e))))) (q (q (q (q (w 0x9540d9819f02a6 0x524106803b0b06 0x1bc04d809904d6 0x26c04b82ee8137) (w 0x534027827f0542 0x1b440e880af023a 0x8d4099802f0586 0x32f404c814900a6)) (q (w 0x9ac00184b500de 0x16f2001c20d0076 0x12ec1a68d83063e 0xbe15082f305de) (w 0xbc027811d0119 0x4cc00782350e06 0x30403d80890292 0xbe01d820d0006))) (q (q (w 0x2cc2f785fd0b0d 0x6cc16182c5046a 0x3c07382c1000e 0x1ec04481490266) (w 0xc3c01d820d0182 0x2ff42c340538006 0xb14029824f12fa 0xb0400381b30586)) (q (w 0x4cc007830f01ce 0x30403d80890292 0xbc001803b041a 0x106c2c1841e805f) (w 0x44c098800480a7 0x39c3818052800b 0x14e01d8003061e 0x22dc44c8bc717d1)))) (q (q (q (w 0xa4c45188b110de 0x12a425e82ef190e 0xcbc24484b50976 0x1c0c0298adb0672) (w 0xec10680c10112 0x275a029c02f0006 0x21fc5e382770822 0x223445e866310de)) (q (w 0x23625d806f990e 0xbd407e82c10061 0x6ec1a88159187e 0x234037820d0076) (w 0x1ec04480730e06 0x37c01d820d0182 0xc60178003061e 0x9cc13e8c9f1d89))) (q (q (w 0xec01884bd0db2 0xc18780e7041a 0x6d461f403180b2 0xbd41a6804f023a) (w 0x52401d84a90592 0x14c001846f0062 0xe741618dc08063 0x1bc53681d8812f)) (q (w 0x13c190835709a6 0x4745f5819b19ae 0x2f6c0ab81591cba 0x6cc15d80df00e6) (w 0xcc162828f000e 0xc40738005012e 0x524044802f00a6 0x834060807b0e06)))))) (q (q (q (q (q (w 0xce001830f0076 0xcc037c4bd0119 0x37c04480730e06 0xc40028097005e) (w 0x1ec029830f01ce 0xc01d820d0182 0xc7478c804e8067 0x1bc5ed82f31d72)) (q (w 0x4d40038c4280df 0x30404484a9040e 0xc3c073803b041a 0x1bc01980310006) (w 0xc400280970066 0x37c073802f00a6 0xc3c039808900f6 0xec06087030292))) (q (q (w 0xe1358003041a 0x21c444083e508b5 0x13c4a28a96800b 0x29c1558384800f) (w 0xbe39480890b66 0x329a018c2bb1881 0xce3448bdd1796 0x21c2029c22b170d)) (q (w 0x1be624888f07ca 0x1ee43383e51109 0x222c4438a351121 0x50c05281ca811b) (w 0x234c339868d03ca 0x22ea04bc6fd0e0e 0x39d42fc8c2b0ae6 0x22d403a8873078e)))) (q (q (q (w 0x9a44a681ab038a 0x26611484bd03f6 0x229c44e810b0a71 0x30ea04dc4a50962) (w 0x25ec64b40a58216 0x28dc45340af8d72 0x3bc464b88908167 0x15f4453857f1106)) (q (w 0x321428288ae8263 0x4c445a860d1872 0x39d41bf8463114e 0x15fc1e5857d1106) (w 0x266c35f41338966 0x1e4c5bf8135941a 0x1cc09988070fd6 0x30ac08281ed0392))) (q (q (w 0x283411585730d0e 0x4ce12b859f1336 0x3c4a0a4c36510e5 0x24c60a414d8796) (w 0x66e5528aca82a7 0x13a0cfc5770391 0x92c55041ab9ab6 0x256a0dac82b1082)) (q (w 0x9340f041c59676 0x92c783874e839f 0x389c2e241d98c46 0x8740e242079176) (w 0x83611085a8838b 0x8ce44085d9107d 0x93e42683ed1079 0x1fe443a8a1d107d))))) (q (q (q (q (w 0x9ae1f6867e84d3 0x9b642f82991135 0x171c2e784170465 0xd9c1b2886284e7) (w 0x9f620b89b684ef 0x26da13fc91703c1 0xa3e20a89851216 0xa8643b857510c5)) (q (w 0xb0e3a786930fb9 0xb163a7869311f1 0xb1e4de8a111c0d 0x188a164c3e91101) (w 0xb1645d8ce5058a 0x2132164c2c910e9 0x381c3fd42c5858a 0x25fc31142df9082))) (q (q (w 0xb86441883f04d2 0x22ea162c2c51009 0xc8c20542ed8826 0x32541db8bdd05df) (w 0x2fd44d742f18796 0xc3e2558b2e85ff 0x26aa18ac0db0185 0xeac190c41706ce)) (q (w 0xcfe19289308653 0xbfc20a856b1355 0x14ac2f08491074e 0xd3605789b885ff) (w 0x168c1b6817b0621 0x1cf449283651716 0xd5e5e584668623 0xa34027818309a9)))) (q (q (q (w 0x2f2c06884670646 0x18241e68e84851b 0xe6619d82f4870b 0x10ec22180cb01e9) (w 0x3d65ed805715b6 0x213c1cdc3a51d11 0xe764418873100e 0x1ffc1decb2b1005)) (q (w 0x21f21e4ca4f1e3a 0x101640888791656 0xef63ff83bd0fdd 0x203c4348b2b10d9) (w 0x10141e483bd074a 0xf263a785ce877b 0x15646ac80571b91 0x10162bf8e4901e6))) (q (q (w 0x235a205ccc70701 0x32a4380822909da 0x42c12586230e9e 0x1032114c1f9035a) (w 0x1794162441981a2 0x111c5f042c59102 0x107e464815a8837 0x1545ed855b18e2)) (q (w 0x1b641098f1500ae 0x2b1222dc3cb0076 0x3bc05e446f8c02 0x8745b04483810e) (w 0x107625b841c890b 0x15cc12581ed00a5 0x10761e6841c890f 0x12a634b86e31755))))))) (q (q (q (q (q (q (w 0x7bc049895d1e19 0x12e449944b5825a 0xd945048c0889db 0x29842b580aa8a6b) (w 0x12dc2be845a8157 0x24c5bd8b5888b7 0x156e3738c5a8a73 0x2b8a2c0c10b1441)) (q (w 0x11fa2c1cbab082e 0x12cc6de458594ce 0x12a625487948b53 0x16f22d7c6e30721) (w 0x14045c045d191a2 0x3841d984308bdf 0x15bc27589e88863 0xe6c42845f78bc2))) (q (q (w 0xe72300c8530fea 0x20f41b187dd0af6 0x1a643f9883f0126 0x8140f58ee90dca) (w 0x198e4b089f68c8b 0x285a35fc18103a1 0x28d443c46638cc6 0x12406780228da3)) (q (w 0x21a429c88868047 0x14e63ff88a710f2 0x21b4553852b0b05 0x1c1e4b083708e07) (w 0x26623c4c2990fe9 0x15c04e486f8aea 0x165c0078f17013b 0x2f041518c91022e)))) (q (q (q (w 0x75c1bf8381179e 0x233a43fc72903a6 0x11e438d8cf3145e 0xd042dc8b2d09b2) (w 0xbcc03384890b2e 0x8141048bcf1a16 0xbca033c2a308d2 0x63c01e85b90b12)) (q (w 0x2f0403381d11ab6 0x1ca415182c106fa 0x19e234887f0116 0x16f4160c32506f9) (w 0x150a23ccbc1009e 0x1a4c3918e0d0916 0x274c6a8874f0ea2 0x33cc45a488d88d2))) (q (q (w 0x1734555888c9147 0x142456e8d031146 0x16ec2de859709b2 0x22322cbcd0b08d2) (w 0x340c45185cd153e 0x142623484d90a12 0x2b74284858d0b71 0x814685859706f6)) (q (w 0x327c01e811703a2 0x20c3948067001e 0x11a443f808b08f2 0x2f3c2c88bda80cf) (w 0x22c23c804d06c2 0x2f6a08bc46910fe 0x63c01e85b90b12 0xd8408b81d11ab6))))) (q (q (q (q (w 0x22c23c804d0e52 0x15ec033846910fe 0x21dc745884280cf 0x190c2238e94822f) (w 0x2443ee43618d26 0x1ba434880dd08f3 0x393421984371b72 0x164477082510aca)) (q (w 0xfe42ff81eb0c5a 0x14cc63f857b031a 0x6240c188db0a62 0x301c1ff85b91516) (w 0x9da06ec5fb09f6 0x3741fc82518afe 0x2f8206ec5fb180e 0x20cc4148db90bba))) (q (q (w 0x118c219cee11046 0x2cb4468818d0476 0x16442bf83ff1516 0x18b42fd857b1646) (w 0x2f2428084328a13 0x2c8c2bf85090b6e 0x10ce31685fb0af6 0x16ec2db8087020d)) (q (w 0xfe43f18ba31af6 0x41e2c985fb0c5a 0x177440182131c59 0x173c76d8b470f2a) (w 0x1ba43a786911a56 0x10fc6dc840f0c86 0x64411f80c90a02 0x2c8c2c985bb0b6e)))) (q (q (q (w 0x15fc13b862d0af6 0x41c21980350386 0x6462fd80dd0afa 0x173c2e384171db5) (w 0x36e429286430e9e 0x6340c1846309a2 0xffc5458b2d11a2 0x10cc0e180350322)) (q (w 0x1644591810704ee 0x17ec316857b0afe 0xffc596403581ba 0x23846b340dd8b76) (w 0x41e2bd857f1646 0x228443c85dd129d 0x15fc01a8249088e 0x41c25e859d1cea))) (q (q (w 0xf342be81fb0c5a 0x6dc2b240358bf6 0x12dc1ad8a8b1cfa 0xf3401a8c0709f6) (w 0x247c05081c30c5a 0x86c32c868311a6 0x380a01ac5fb01ba 0x241a083c85906ca)) (q (w 0xec414c80750aee 0x1a0c2be8577020e 0x86c611868b125e 0x15b2083c5fb01ba) (w 0xd4422844706ca 0x308c34681070afa 0x17ec06e821b0c5a 0x186c33d40358aee)))))) (q (q (q (q (q (w 0x70c6b6821900a2 0x9c3508579038e 0x1f2a083c69903c6 0x1eec3df87e50db2) (w 0x1184191838a8323 0x10ce28081b78b6e 0x35ec0448d8f1909 0x18242ce45099caa)) (q (w 0x105c6e64589840a 0xd9420b86788b2f 0x186e1b38e2e8b9b 0xd242f083e91531) (w 0x19e61fc85ba8bc3 0x1a86013802903c9 0x1f8e4a7890b1755 0xf9c1ee86ed0999))) (q (q (w 0x1d3438a852915ca 0x1bdc20b842319fe 0xe5a266c92d0ea6 0x1bb62b5802b004e) (w 0x289243fc205022d 0xea420880e107d2 0x20cc401888b1166 0x36b4428488d90fa)) (q (w 0x21da455c38f1c3a 0x204442988630936 0x381c3ff48b98ff2 0x15f429c48bd908a) (w 0x266c3218ee9088e 0x45c53a89d30e9e 0x9dc2df8add19aa 0x16fc3af8da4917f)))) (q (q (q (w 0x38c4723801315ce 0x335456e88bf1b86 0x2d12009ca750b7e 0x41a01ac75f006a) (w 0x41e346821d0982 0x41c400817d0c99 0x71c611810d0f76 0x1a640b486a1043a)) (q (w 0x2c8c321856d0d1a 0x41e72382770b7e 0x4363b087bb0ecd 0xd653a8107006a) (w 0x45c3fe83a510ed 0x399c30a8938820f 0x38ea0bec2771106 0x107c0ac464d8aea))) (q (q (w 0x56625c83cb007e 0x6aa3afc08b0705 0x6ae1008ad70cce 0x1dfa100c4171101) (w 0x104c442445588aa 0x63c0934767913a 0x22fe1fd837e824f 0xac4027408b8116)) (q (w 0x232623184610246 0x134a483cc851965 0xa5446b490b98d2 0x2df2499c3650762) (w 0x114a4a6cbed131a 0x219c4348447091e 0x29ec410495b901e 0x22924b0c8a7109e))))) (q (q (q (q (w 0x2040074207840e 0xf0c483837f16d2 0x175c2098c6092fb 0x38944878d50931b) (w 0x1c9c49d49998b9e 0x179c1a484309277 0x218c13b8a408863 0x1b642bf87f719aa)) (q (w 0x2e4a4d5c86507c6 0x21d43fd89fd0c2a 0x179c50b46159056 0x39324dcc87d107e) (w 0x30ac44e81050966 0x7b42bc897707ea 0x220a4ebc7eb0f72 0x2eea504c83f1812))) (q (q (w 0x25fc4dc4a1d8a56 0x26e67848bda92ff 0x25fe504897f10a5 0x228442c86631125) (w 0x215c0bb88588cc7 0x198a504c85d10be 0xbf2331c8930aea 0x2e9430b86c511da)) (q (w 0x1b9c38a872307c2 0x306c2e2874d0ea2 0x6450683650a56 0x337214dc4470536) (w 0xf3473a42fd8afe 0xe940be46c58bf6 0x20e44418369100e 0x3ae2476c89107ca)))) (q (q (q (w 0x2c07c80570082 0xec25e808f1476 0x9644eb400b87a6 0x1bd445781e30856) (w 0x1b944cd8ba10d32 0x2c04883910dba 0x1b642e985f903da 0x22441f288ed05fa)) (q (w 0x12f441c85790d8a 0x15f42bf88a71106 0x248a047c36904ae 0x111c6838a690526) (w 0xf4c69c889d0aea 0x220c1b184bd0076 0xe741b4857f114e 0xda42fe857d07ca))) (q (q (w 0x17ec44883a106c6 0x15fc56e857f1106 0x259405340f98bf6 0x3c8c45380670b66) (w 0x3e4439857d078e 0x3e62bf85fb0bf2 0x15d412cc4471401 0x9dc6ed8add113a)) (q (w 0xe7c1e383cd10e6 0x1b642ce88a7100e 0x15fc44180f90afa 0x5f207cc4bd0412) (w 0x23c42785fd0db2 0xbf44488add07ca 0x12f407c88390d8a 0x388c1b4857f04ee)))))))) (q (q (q (q (q (q (q (w 0x1bd404c8296811f 0x1b944cd89770c52 0x1e4c56e81530dba 0x38444183a90f72) (w 0x3e477040999122 0x1b1404c8806852f 0x17e445a85d30afe 0x20e473a85fd109e)) (q (w 0x21cc1e384bd01f2 0x3c5c1be4099811e 0xec78a80571372 0x17f414b857d0132) (w 0x15fc1e38e750bf2 0x20e4362808f10e6 0x3b02047c4bd01f2 0x2b741ce409987ca))) (q (q (w 0x220a07cc2770846 0x15fc43086f514a2 0xbf62fb889c852f 0x263a1cec42315a5) (w 0xe9c45382bd1336 0x23b41ce829691db 0x4ec0ef439d90c2 0x24405984691646)) (q (w 0x4c4410801b017a 0x1a1c349899b0c52 0x7b452987410e8e 0x11342cf884f0c1a) (w 0x21841fd80cb019e 0x39d42e98759055e 0x2ce1e58f211072 0x15fc14b88ed1105)))) (q (q (q (w 0x2cc30388b50afa 0xabc73a88610ba6 0x3c843ac88911072 0x2ce43983cb07f6) (w 0x15fc791839d1105 0x224445a8cdb0afa 0x21cc1e58e49165e 0x82c04480c08263)) (q (w 0x3441bf40c18796 0xc8c1c041df810e 0xe762bf8cd4852f 0x2862476caf70c45) (w 0x1a3c46f492391ca 0x2084347c1ef12b2 0x317a4c7c89d114e 0x20a4413841707da))) (q (q (w 0x1f8a4dcc8231072 0x200c43e8093074a 0x39607285a293af 0x20e2510c5fb0b6d) (w 0x844747417d82fa 0x1e2c38886e31272 0x15f463c88a7116a 0xd942fe808f1042)) (q (w 0x3b5a512c4110742 0x15f42dc88a70a16 0x22bc5128861121e 0xe1c1b485fd121e) (w 0x6744574a258822 0xaf453484670896 0x30a418d88a70646 0xd942fe88610afa))))) (q (q (q (q (w 0x24c428a84110742 0x289411a88390af2 0x1e2588006945f 0x289411c8237145e) (w 0x28be7248ede944b 0x289651286031121 0x28de298853318fd 0xd4c5db819309a5)) (q (w 0x13420c9c55d0abe 0x6743988bb7066e 0x201a1a9c46108c6 0xaf44278a910262) (w 0x220c45383670266 0x22ec1b4857f0afa 0x7c440341339336 0x307c099874094cf))) (q (q (w 0x3a0427c88bb116a 0x218422684c109b2 0x4ce73a85d318fa 0x22ec4c880b314cd) (w 0x2041bf83e30806 0x47c08a804f001e 0x118c15882a9020a 0x174c1b4813308c2)) (q (w 0x70c1a940819cea 0x38f40e440b38102 0xb72099c073010e 0xd2409888070766) (w 0xdfc64288910c1a 0x1d0434386bd0266 0x89460f849d0526 0x22ec45a87590ae6)))) (q (q (q (w 0x3a0427c878f0a0a 0x20441080b309b2 0x13041b48e750ba6 0x20663e8861089a) (w 0x17ba059c6fb0861 0x141c2db831b0646 0x6341468ad88267 0x243c2db80d1009e)) (q (w 0x81471b428d8a02 0xa240cb81be85bb 0x13e43f3449d8506 0x17be1058ca48a0f) (w 0x173a0c9c1930a0d 0x145c5b346bd882e 0x1fe03f800e8df7 0x16e42dd85171515))) (q (q (w 0x4406883188fcf 0xc662808bc9121e 0x1f9a487ca8b1765 0x251448745ed8bda) (w 0x17b62f6823b047a 0x16ec4a2845d1a89 0x57c265445d8b72 0x1182265c56709c2)) (q (w 0x142c57484ab1e3e 0x12ac544838a89c3 0x17e42dc850b0bf2 0xc8c230490f8a16) (w 0x16dc2dc890f1262 0x20d425585f90a16 0x16e241ac7a70af2 0x8fa487c5b7163e)))))) (q (q (q (q (q (w 0x138441a423f81a2 0x20d66b586e089c3 0x2b746d382bd103e 0x3954440857b1d56) (w 0x298446a49918afe 0x201401f8d39103e 0x229425585671322 0x217c69b88b70afa)) (q (w 0x2202533c7a70ae2 0x15a4125857f1366 0x1e9c2b8884d116e 0x181c2f8888f1b2e) (w 0x217c53385d30c0a 0x15c445b857d114a 0x1a4c75f45f18f4e 0x365c604874f1d56))) (q (q (w 0x34dc45b857d114a 0x1e9c2b8884d111e 0x1e9c2b888b70af6 0x7dc096895c94cf) (w 0x201440f809302a6 0x15fc7388eab1102 0x15f4452888f14ce 0x1e9c2b88d37116e)) (q (w 0x2f3c07a4a678be2 0xd6c1e68e55040a 0x299c302857f1d3a 0x34dc2be84ab0be2) (w 0x1e9c2b884e1116e 0x335c2ff8db889c3 0x210c5d68ee48be3 0x26cc37085df0e1e)))) (q (q (q (w 0x1d9c150824d1be6 0x224c2bd857f113a 0x22642b485670afa 0x17c44428857075a) (w 0x210a45bc7a70aea 0x9344d98ea90bbe 0xa841ea88930b6a 0x15f42c98c9d113a)) (q (w 0x17e42b4857b0afe 0x221466b8db91132 0x1e9c2ba88570be2 0x13ec75445b5916e) (w 0x154c76e81d2916f 0x281a533c2351326 0x15f43a7889d19d2 0x41c4cd857b116e))) (q (q (w 0x22642b480a102a6 0x17d43fe41078aea 0x15fc1508b19020e 0x17c444285b5096e) (w 0x226466b8db90bf2 0x41e3d3857509c2 0x3aac3f68e5f1141 0x3a3c68d857b0afa)) (q (w 0x225c2b483190afe 0x108c2b888b30aea 0x41c41988b10416 0x383a150c7a70af2) (w 0x1d3c349857d1d56 0x17a442488b50c46 0x225c15085d30bfa 0x15e441988b10aea))))) (q (q (q (q (w 0x41c3d385711166 0x21245f886228543 0x15fc66f44e19a96 0x9344cc45b58846) (w 0x266c11a85fd0e9e 0x22841f285b509c2 0xebc2bd88b50aea 0x15c445982a11006)) (q (w 0x1e9c45885791066 0x41c458857d020e 0x104c2bd88b48543 0xa8608388b10542) (w 0x127c2588e9b0fd9 0x21221d7c87d0912 0x200c1d28e890c06 0x21f420b83af1caa))) (q (q (w 0x17b418c88b50afe 0x22cc150888b0bf6 0x41c4588833112e 0x15d42b885790ad2) (w 0x8f44a241078f4e 0xa862fd8e9f0fce 0xdda1d7c00d11dd 0x23341de44e18bba)) (q (w 0x16d656e8d2e877b 0x1bec10d85ef000d 0x2184258808f0e5e 0x2244453809901f2) (w 0x14fc2e985fd0bd2 0x289475588a281f3 0x1e9c07c83190af6 0x3e615081070a7e)))) (q (q (q (w 0x3e22f6c5e71481 0x15ec44140f98afa 0x1bdc13440f981f2 0x338c56e875307ca) (w 0x16fc29f87a70afa 0xa8443a85db19aa 0x17c607c824d020e 0x1c5426584df11ad)) (q (w 0x21ec4f685290e9a 0x17c42fe831915ba 0x1f443bb88750bb6 0x16fc15081070f52) (w 0x265426644cb81f2 0x176c2b489fb1ae2 0x2d6467f81db07ca 0x266c37386f70726))) (q (q (w 0x274c3a7874d0ea6 0x335408387a70bb6 0x13362df8add04ae 0x1fec126890d13f5) (w 0xc6456e84cd16aa 0x41c29f85690bfa 0xa8466a80f90b7e 0x15f467144cd8996)) (q (w 0x342c16f86930e9e 0x137e2df8b230a7e 0x266c7748eab0779 0x342c59189850e9e) (w 0x10542b485bf0a7e 0x41c15084cd09be 0x132e2be80f90996 0x1bec003823d0bdd))))))) (q (q (q (q (q (q (w 0x371a26fcd1b099b 0x2a4c6da88c717e6 0x41c29f87a70ace 0x36f478d8d511d56) (w 0x2b7426584df099a 0x1d3c506899b0d26 0x2c8c67187510e46 0x16fc083853f1a16)) (q (w 0x285a26fc2a101f2 0x12cc78d8db507ca 0x266c37b84df0962 0x2b743a787530d26) (w 0x342c3d3857d19c6 0x2c8c15081070a7e 0x133207cc0f90b7e 0x251475444cd8962))) (q (q (w 0x82c11a81d3010a 0x2162bf84cb01f2 0x1e9c13e857b1b2d 0x22041d182bd106a) (w 0x229442f85670afe 0x21424f84b3103e 0x278207cc7a70ae2 0x223c03784cb8822)) (q (w 0x174c1908d970be6 0x15c445283a3020e 0x34e440f44df8f4e 0x2644402803f14c2) (w 0x217c2b388a509be 0x2142bf888101f2 0x3e62be87a70ae2 0x1b9426fc6990fb9)))) (q (q (q (w 0x17c604989fb03ee 0x389c2f9c0930b05 0x14fc688857d114a 0x15c444083a5020e) (w 0x2142bd8d970f4e 0x17d43048e9c8beb 0x15c440280f9040a 0x365a2fac0850f4e)) (q (w 0xe942b4857b0eb6 0x1e9c2b88085109a 0x15c440288810bea 0x17d62bf80850f4e) (w 0x124c5dd8a0f1431 0x22044528d971c4e 0x15fc2be857b0ba6 0x207c2fa820b1d1e))) (q (q (w 0x159c04280f91d56 0x41c29f87a70ae2 0x3e6099828c810b 0x2c32083c5fb1cad) (w 0x2163d38579010a 0x2143d385750d8d 0x3745e58e9e810b 0xb7459641339792)) (q (w 0xa362fe82351612 0x2eda16ec0df04c9 0x2145744575866e 0x15e60fb8b52810b) (w 0x1a946278347043d 0x87e0f982470de2 0x2ca2f6c4110bd9 0x7fa059c0e103ea))))) (q (q (q (q (w 0x7fe12486ad154a 0x11122fac7890fed 0x31aa1e7c0f3079e 0x2f1465546c7846e) (w 0x1b1c54546f181e6 0x13f428d85208d8f 0x3ac227ec327031e 0x32c63144ad895a)) (q (w 0x172a290c7bd0096 0x132438e891f07be 0x17744fc871f0e2a 0x157a1efc4db0932) (w 0x20a20cac1a1032a 0x20e43f888230eb6 0x1ffc2258b508993 0x172e04287f71002))) (q (q (w 0x2144318cf11401 0x12ac2fc81b68e3f 0x67c40a41b78a16 0x142e6c288df1012) (w 0x1fc441188f91051 0x142c22d8bf7033e 0x173c3a786870d26 0xe040f58ee100e6)) (q (w 0x101c56e83c70b3a 0x15fc2be81b71cd2 0x157c292857b1646 0x34493419f8bf2) (w 0x6560ca81370a7a 0x3612397cef11ad1 0x21e21b0c68706c2 0x2e746b3475b882e)))) (q (q (q (w 0x1ba434c870b1b6a 0x1de43ad84470ada 0x1cbc1b0874f0b9e 0x16740f58ee1032a) (w 0x10d41ad808504ee 0x2b0c292819f07f2 0x62459185650abe 0x29c4988183031a)) (q (w 0x34410d81b7009e 0x15ec2fc85b70b72 0x281a0cfc57f0afa 0x21422386e90e9a) (w 0x93469181e0886b 0x20b440a81ef025a 0xfd462b4435886a 0x1ebc40b81ef049a))) (q (q (w 0x20bc43488930fb6 0xe7c042857d086a 0x111c73889a887eb 0x21cc4538edf091e) (w 0xfd421ac821113a 0x9bc0dd859d073e 0x86c1f181b7047e 0x9dc2bd8add0afa)) (q (w 0x17e42ae85250afe 0x3c05d809c847f 0x674089814b0a7a 0x20f204ec19903aa) (w 0x27ac71888511356 0xaec57e809d00e6 0xe444e0838f0122 0xff456e831b07c6)))))) (q (q (q (q (w 0x16dc200808504ee 0x266c36982091d52 0x44e53b8876813b 0x21413b81b7013a) (w 0x14942e7874f0802 0xff456e8ea91646 0x2bfa04ec5f90b6e 0x177c4db89f715f6)) (q (w 0x21a443c88871126 0x266c04e8783108a 0x6dc2e7874f0da6 0xff456e857d07c6) (w 0x1004042857f04ee 0x2c8c29285f90b6e 0x229a04ec57b1d52 0x23c44e88731c82))) (q (q (w 0x6740ea414b810a 0x3ec02b80b50a7a 0xe7c0a5809d1e16 0x3aa475e82090b3a) (w 0x9dc2ae8199047e 0x38e41fe8401063e 0x6dc0cf804d0636 0x16dc2dc80d107c6)) (q (w 0x15fc2be857b0bf2 0xae41ad8406813b 0x11e45dc40b58646 0x1d3c10a80f70d26) (w 0x14f42e7815500aa 0x13540f58ee105ce 0x2edc0ca859d1cd2 0xde41fc837b15ba)))) (q (q (q (w 0x157c5618525016a 0x6340c48b230aca 0xc8c02789310306 0x15f42bf809d0022) (w 0x16dc2dc80d10af6 0x3612008c1b70bf2 0x1a0c2e78bb50a5a 0x19f4320874f0dc6)) (q (w 0x2f40488b2306c2 0x2765368085042a 0x33542e58b510e3d 0x132205ac0851ce2) (w 0x2747298cd50026 0x16740118ee1016a 0xb2c17182e7001a 0x2f2c1f182931d66))) (q (w 0x15f453680cf0196 0x9dc4aa857b15ba 0x8240e940138afe 0x9346938d70813b) (w 0x19f43a786e31ae6 0x1b640478cd50c86 0xb5810a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,477423346976653316),(1,905329640121639065),(2,7140032166950541166286823842578464),(3,9335174023511820042396),(4,616563056232003240548117979272),(5,22747295633483000631427796039807103813679098044566),(7,13020446866),(8,1139547611097563368),(9,23386802968143248591658205781458799327573540438173),(13,13423149193),(14,8855013685959661625385),(15,125351037075500),(16,6896831388970025237053878909345862),(17,75264044981707161570918557),(22,131954281685163),(23,636377653938227529931797471385),(24,8560262138230789955653),(25,77380587480732194064212121),(26,189339823255118044912966179585527211583253193425428533),(28,34154958601973392925048836),(30,11275534473),(31,13423018121),(32,1035945575865442498),(35,277331515939669825595971338244),(39,13691617436),(40,163834346430501),(41,172884213936191343719025769239057285562372),(45,11678343333),(46,9335124487215796363453),(51,2821383228733041899713414140845285465445015655),(52,1153060609002537121),(53,14093884498193632993367),(54,633898146676441619514552549552),(55,138553499222109),(59,8264898020136545321013),(60,151738241974293),(61,1026943874570682461),(63,873797844385112213),(64,5152348604500040630112243055312949),(66,1736821),(69,1013428677709832349),(70,945862965659049165424297771102),(71,9372085537052864880766),(74,152837887819799),(75,7241107462026898133602882107506713),(76,5152261916354613746578356301373513),(77,59155798161032650777777665744841383977),(78,1121499673456353428),(79,117658348609682),(82,15532613406614914244649),(83,139101912670389),(84,103668635911126749116792840),(85,3800421132488285691929),(87,1481740908763996233),(88,76776087785532471916544086),(89,2596428233036137965570206497996825),(90,191585146768111963114781329583838021702713089758838866),(96,9187437914944057819272),(106,7969853728537095381128),(107,633893310309008307953239031960),(110,1153060608600187068),(113,158333969637400),(114,316950433269051373079478550602),(122,348487696004430096294262829559210600235144),(124,633901773859742346571750473896),(127,463926291318874153),(128,15436439719),(131,9335174025162698072217),(134,1245208),(135,22971509232241996432801796),(136,1315106069726691365),(137,127247855193571431037976658),(139,564565342529717114444565905490),(140,1062977070777606307),(146,810742502202319010),(147,1067478467288015010),(148,4706088549380819743877706238148744),(151,1324119320389025831),(152,5152348603593235422772601876881492),(153,9445872513349985247413),(154,1042379669033115437224849178628),(155,126455515504802),(157,435612607533096897602759495174307313000487),(163,89468923177520469366997009),(164,139652204838995),(165,345768926677929689487200293237005277134930),(166,1121513418358202515),(167,101716705083529),(169,188022998622233),(171,70126183868677649702600840),(172,41377109999037996752905982617736036521),(176,8855193830495250972725),(180,1387172460663054341),(183,114859537995197540760797229),(186,69787045954232404243156014271750520836),(187,572025879736934501),(190,5152261941744048382498559251677272),(192,125355802558629),(194,130857655943341),(200,1152961089709998097),(201,42540346781867655928599427993873162437),(205,115759370031468515267354649),(206,129758144315557),(213,959378883769442473),(215,342312607295864836),(216,504438345926279174),(218,93700016026268875944099862),(219,139104932995301),(222,864788446912544936),(223,1080961229026328744),(224,1080969475564880044),(226,38689906165057999868264468),(231,170432825589798),(236,4722938491703730282518),(237,188421),(239,972894630185246873),(244,170432825442326),(255,38690312137547757021110297),(256,1135024762365378655),(257,918840439003775129),(259,945862966101816062488135827550),(262,14020102025498287898689),(267,2596462900193347171148377971400777),(271,560806610625791618319140751507120338288644),(273,856682920078523877109178351620),(275,7870515799336943449666702698217476),(276,11693429353877125685711003551827508015396932337668),(278,96718677764131257546375213),(281,9298122889031645651030),(288,76170481055981100793766041),(289,633901471185425953764293410992),(295,1135023667215573056),(296,16711843923),(297,75264524574546076341141640),(300,287233222680728990116498522137),(301,2231322579063310919007277553336328),(308,58490575604183887243813445537062649942),(309,316951038064038611315023585342),(310,9298185943824139460677),(313,115461713896086117695733822),(315,14363033683),(318,12618144951954360148038),(319,4280086022948236230694),(326,1139547610694557877),(327,316951037030894829751794974782),(330,102763306749625409194270793),(331,995414279200546964),(333,573056776118938756674801733786278564634693),(334,1459212463790161989),(335,1459221259950293061),(336,1139547610292166837),(339,76171182144862936817508547),(345,954875284611965122),(346,1067478469435760834),(347,1026937276964839618),(351,179227241021511),(352,1067474072463122637),(353,210565000003606),(354,76776087713466079369166972),(355,572010484829003801),(356,1135030265761734742),(357,1026942225304035522),(359,871548476862227120909634297925),(360,126450682921004),(362,633898146454499658650155130953),(364,12654934865557425012774),(365,99139812883294132015538193),(366,96720005997258559044681776),(367,11437990237579770593367),(368,42207532655818667800741809048628428886),(372,77379849651506592546889925),(374,1144052852139499615),(375,1135030266232348828),(376,623997043697212405267184165000),(382,114857324836269208711864417),(383,38388006967746292936794185),(386,1513271052884074568),(389,106390194929471083827011653),(390,35062464754049442462212166),(391,9187564042126131470489),(392,69288605738238079353636374296209178628),(394,67405584265705722054123656),(395,116561857282245),(396,1153060608600219829),(397,140754468577483),(400,38690312209626244464697417),(404,38690312209626244397473817),(415,1139541011074654397),(417,106390194929471083827011657),(418,287231711375871510391495761945),(421,1513271052884082760),(422,34155954870289455863111705),(425,8707921676262058655912),(427,1031445823857598628),(430,1008921229322191048),(431,1080978823360118984),(432,1042415034725498120349940613202),(437,38387342839922542802018345),(439,1966192),(443,1720445434923434049),(450,1121520015763841193),(452,13135203304895010471941),(453,9445872506202958373068),(457,1540348726211158023),(458,4868357730335917248893800699117652),(460,72241877984116177035141256),(461,3468379745759724576793),(462,1121519466745888857),(471,8560320691077555454115),(474,1121515618521759768),(475,968391031027835033),(478,39881505357658732152684678414357643329),(479,1720445434923327575),(484,1891581669866717246),(487,77379554481075717200683161),(491,8412724220489741631557),(495,314470926191656340004492787753),(504,106390158108042179646234701),(505,8458339278116701085667678483046485),(514,75263934305752916815978632),(516,1144046262788374758),(517,66801121486520940615868564),(524,1135028616360984765),(525,38690312223137044219224126),(526,9187564039926101622920),(527,574473698252238837059125829768),(530,2109625644049796111800783270649881),(531,4103772719998725254210735093684539942735642672),(536,106389641527147772022104089),(537,1153060608600244453),(538,1557201815456916430610952539192807279813278040686234107964),(540,616566985757479875799370072233),(551,126034538539947305950945362),(554,1603406818918072325),(557,5050916746115943553115382854525081),(558,9445872504553489268917),(567,1139543212648046780),(569,72544035706077933556703296),(577,68010047306115776165101704),(578,255046176606008897057189175337),(579,314474551308664978344769536004),(589,30528513261097222461005849),(590,633897842784581568847280406688),(592,1139541013222105237),(596,38386641791568705176674326),(598,132506520756425),(599,1085497267937779881),(602,3800421132487480385561),(611,1139534415280119829),(612,628938224572683018115786358836),(613,316946806011927642579757867081),(614,9335174023511820116121),(623,238052790698006),(624,1720444884228096065),(626,567612258207646350599051369677699376267268),(630,9187564022331767832712),(638,9298244510966770606236),(639,42540448193913860576739585414705561773),(643,1121528814138859684),(644,9445854485755859476633),(645,422001314925320181488570566707997282074644),(652,1135039063399416036),(653,132507057823900),(654,633901773527696449094320324789),(655,9298240007368016109740),(656,633897843965326329546490314909),(657,9298240007367613456556),(659,316946806196440125361112145993),(666,314471832406338143920031563841),(667,13134590746069744132137),(668,628943061456706252726871048257),(669,628946084324756703352515576010),(672,3481929),(674,35062833733974060490702916),(677,911162558709718157057434591273),(682,72846525401904322818277536),(684,75264524615086170441261209),(685,1032474032766629199047190478852),(688,9445818463006825767088),(694,237502297030738),(698,16040681669),(700,38690312196115443837378585),(704,8458299659198855123228537540485161),(705,4722938500501367087126),(706,2231322579063163345058536771600422),(708,9187523507530461880501),(714,75264229467180991491211424),(715,2576130970268040995880819868975174),(720,319426918142550820120454406217),(724,76473745627645823399035049),(726,114852675792881974466060341),(727,15827729801992118878230),(728,14020102025498287677493),(730,42207857223901415250888663238337085544),(736,4686036008454704693313),(742,314470019275912684101796798537),(744,1139539913106489500),(752,309520072839573508968824971337),(754,1144052858851164289),(757,1148557009375559900),(758,279803768724218871048714067993),(759,1121499673456255129),(760,38386863157014935160299545),(761,4722938500501367087129),(762,7822320290747986255896),(763,1711436585461653601),(767,139104395993269),(768,529902417261964561312815579201),(769,139103590686913),(773,521333855799291433825796119379737489489924),(775,3800475159739217780742),(776,26105397252),(777,118761550749717),(778,4543789643962058442975809127489618),(779,26642268164),(780,26910703620),(781,35062907520951454840578121),(782,22971951954095916298928132),(783,27447656454),(784,15237479035876762239014),(785,1720445434923302977),(786,9187564045975026213039),(787,5152356028815066179092618656055380),(788,3547457),(789,4686036008453630820417),(790,139103993340097),(791,1747438439814529028),(792,1769956437951381508),(793,1783467236833492996),(794,1153060608600219861),(795,1823999633479827460),(796,233104250519634),(797,26105479174),(798,1073790980),(799,26575241222),(800,227056936566866),(801,231454983077970),(802,616558824917721512260527702080),(804,3252501),(805,13208440772759567261737),(806,31133566511759140512743497),(809,3449113),(810,963886877013434452),(811,1135037413930598557),(812,11363577191111565156377),(813,22971546112217694292983812),(814,96718751479049958212435993),(815,3350817),(817,39881505392317424999251759853202014293),(819,112163139592373),(820,3252519),(823,3449129),(824,3481897),(825,3547433),(826,72846082657525256110481568),(828,1153060607929000124),(830,235303273775186),(831,316951038064038611315023642686),(832,3984965149814424248393),(834,14130782489941082210396),(835,3449141),(836,959370087072440473),(838,3547445),(839,3984960646212380696617),(841,3449143),(844,3547447),(845,3383611),(846,3416379),(848,20804206599),(849,14020088508101866037301),(851,115154906977544363202510880),(853,35062464699988652465618964),(854,1720445434923327553),(855,3383643),(858,2679109),(859,38690312223139243376754770),(862,1720444884026581054),(863,8412562075508719050920),(864,35062464727027294606508054),(866,76473745614132824754864181),(867,633901773564549400996802396320),(868,69827377766453),(872,945855711144441365327040462934),(873,3449173),(874,4169446101349327872041),(875,27808503967444253914079257),(876,1153058407294771353),(877,4685887373722404691993),(879,15532581896812766052374),(881,3514711),(883,3416411),(884,229255959822418),(885,911162559152462536124746473552),(886,1540285504695230471),(887,31133566520768538924982345),(888,4888617853996620934835333728772246),(891,3514721),(892,107599010140683813457141833),(893,1139538264442970285),(895,3416421),(896,3449189),(897,39881180834135178205670025639129440340),(899,106691983639995675218427924),(900,628949711139100025436874539134),(902,1616862643493912638),(903,3481959),(906,3416427),(908,1824041417069395992),(909,1144042955796766823),(913,3481969),(914,2576175539736601708340871392886832),(915,267426182052153898518723575881),(916,1121513417821560985),(917,38388006922709195003633705),(918,42207857213986408517798591808230367294),(919,5050916748534200962153722219380900),(920,98967523492005),(921,4722659249833994698793),(922,14020097521897586565173),(923,114856217815453103536636012),(924,11363757354887600840745),(926,3416445),(927,76171182144862937824198858),(932,3137905),(933,114856365389405693213024348),(940,118761551593629),(941,1035945570563047519),(942,6896643251706721355402032425140292),(943,990909029164687517),(945,38690312223140892308553790),(946,15532581896262674595862),(947,1144039664710877279),(949,8560320682280120287394),(952,633897843965317322347101356192),(954,4340960587701981653321232555712565),(956,1026938371308290143),(958,1396172513696268329),(960,732891939054790169103742320648),(962,75263934175139728844816520),(963,128649974612012),(965,1612350796187099177),(966,2031632),(967,130307900350620),(970,1396163717401845785),(971,38388006850642804872822837),(972,767592345413739787173973622840),(973,940906974040169004262061146172),(992,8449581680389160009876),(994,2080894),(996,4612082381927599218713),(998,38690312124049605140299801),(1001,106389641527147772961693761),(1003,345768760341814223311101609053982605115479),(1009,4722938488406671867926),(1011,1153060608197533884),(1038,1724935286292938793),(1061,11363716802700013641748),(1069,886435798775245886823582220386),(1079,3813548622128664881396347023540297),(1087,41376846288089395436693545788782608466),(1094,5111761499046819844980944776593473),(1105,76775645036653102706786430),(1108,1121520017039073476),(1109,846815067319021911687327006790),(1116,4624919292049842893310766252441653),(1118,11438017259177534865495),(1119,1013428677709635732),(1120,1035937876733141093),(1121,1071986469458452675),(1122,1153060607593382069),(1124,8707908163812835369116),(1125,38690238400129203314548821),(1126,92369177813049),(1127,210015311880302),(1128,139104127639708),(1129,3383607),(1130,138555176222806),(1131,342297762009759748),(1132,14020102025498824900673),(1133,1071985916615409820),(1134,3137877),(1135,1396172513494892585),(1136,1396163717401870361),(1137,3481957),(1138,2941239),(1139,2353017035173473227085684985331720),(1140,14020102025498287972417),(1141,14020097521898660306997),(1142,38690312223134294970351681),(1144,1085495068914385052),(1145,948300759998766351871602237465),(1146,1121526064956743849),(1147,4722929494952386240553),(1148,1396185709312221209),(1149,107598235323386772274618404),(1150,30528513202539431114964998),(1151,9335174023513430892737),(1152,3383655),(1153,2353017036685220860471322213646356),(1154,1387177408465379364),(1155,8449622214436684398748),(1156,911162559152462536124746014761),(1157,8781713157804114108586),(1158,1544804498559189054),(1159,9445872506202421362892),(1160,1135033556780425301),(1161,8486529212276762550358),(1162,1396172513494868009),(1163,170981843550290),(1164,13134604255219493412869),(1165,14020102025498824810556),(1166,995412079304810690),(1167,3383679),(1168,32644834507263269090533417),(1169,11474370266987869519913),(1170,3416405),(1172,2793781),(1173,2109620692289786548737523050905636),(1174,14093889002892973400151),(1175,3514709),(1176,139101912703165),(1177,6896328775943756378828550348783620),(1178,38690238400108309841879060),(1179,4280153590689293811753),(1180,846827759269123340627299983442),(1181,2776753150793194617947578662564612937230205001),(1182,316950432973880953750279594057),(1183,9445854489604351598745),(1184,309520072839564495721450889289),(1185,139104395894977),(1186,139104127590556),(1187,3800484187830871302185),(1188,257517220538489256133364318233),(1189,14020102025498824769601),(1190,4722929492202600701972),(1191,1720445434923245630),(1192,1261091464453488645),(1193,231454983077975),(1194,8744810658610559033516),(1195,11363716802699745206292),(1196,13134568225872584024105),(1197,7221107340234659840041307184201764),(1198,188570002571286),(1199,1711438235534327861),(1200,11438125366461997580414),(1201,623989487541801331425333477500),(1202,990910679573176521),(1203,1013428677710029001),(1204,13208440772759499882534),(1205,1121522215592468644),(1206,4722938500499622002726),(1207,12544348973408069525572),(1208,1153060609002741948),(1209,77380440019376194557911200),(1210,89464348038151441681293320),(1211,3416373),(1212,2629941),(1213,3383639),(1214,75264081893227301833113762),(1215,42207857174374745554707735771314045013),(1216,1589841045729689694),(1217,2353014560199572512202043200667656),(1219,13208337187768912887846),(1220,7261726628803765668717177940533286),(1221,886441238941497161264317399110),(1222,38388006981260940847882332),(1223,628943061604072992451735306293),(1225,139104396091548),(1227,1062977070777934025),(1229,3449175),(1230,2596462901100410515782318479360068),(1231,1153060607593291957),(1232,130857655681133),(1233,33249445000048516363100233),(1234,12987079853770187407440),(1235,12544348973408136634373),(1238,8744752103567186632877),(1239,108202919607636519910301769),(1240,107900909459610304393134148),(1241,316951037252296291032754626622),(1242,13135203309295204466693),(1243,12617996333166656921670),(1244,5152261941744491230456569568002100),(1245,1035945575865442501),(1246,1720444883154165825),(1247,287230502265566441726429151252),(1248,103366958029716727928602697),(1249,13134590746069744394313),(1250,6896549157983623052286785200209945),(1251,1616862092597116990),(1252,881444743769184438473674104873),(1253,1540284404780949526),(1254,30528513202534481903271940),(1255,101167216762901),(1256,93997229354213564211183624),(1257,210015311880286),(1258,1032497610030007306369725431909),(1259,594275901996718643598938775614),(1260,107599010100150317097787465),(1261,13208440772759567261734),(1262,42207735519535436880519686480903176296),(1263,911162558709727166457323462729),(1265,13245334264205454090327),(1266,38690312182605197462782014),(1267,5192925800084979486310151656571038),(1268,14020102025498824900705),(1269,102762974726248130534875156),(1271,3468379745758248083481),(1272,7261696918847285783482872120541268),(1273,102762974726248130534875204),(1274,14020088509751939137633),(1275,102762974766785475319078985),(1277,12617996333166656897049),(1278,12544200349122673680409),(1279,1441220607819128873),(1280,35062464754049442462187545),(1281,316951037768877191486149017662),(1282,2810167),(1283,210015244632158),(1284,76171182108830290634858568),(1285,250093509754502662236932579369),(1286,3449191),(1287,3137895),(1288,3137847),(1289,9187564034978299257016),(1290,871548477452536443168008888393),(1291,871548477452536443168008872009),(1292,13208364209916567371817),(1293,1387155418031357977),(1294,14093889002892973367383),(1295,15385161086953331589185),(1296,1139547610761928924),(1297,13208377722364784074822),(1298,628950013702573784077408329813),(1299,326709956828248793592070295609093252694108),(1300,316951038064038611314084118588),(1301,65289853400927223680278664),(1302,11437553318590282858500),(1303,345768261719118450135552329788500914978876),(1304,115154796526765150940078116),(1305,108505815239909570754994268),(1306,14093889002892973367390),(1307,132507192090782),(1308,2892119),(1309,9187383865151929393302),(1310,127558718095469),(1311,103670111835338168452448288),(1313,563003285574262809),(1314,114852675792886373922201692),(1315,115759370031484460199510048),(1316,1396185707835752486),(1317,1139534415548391612),(1318,633901773527696449096132329652),(1319,38386863157014935160496153),(1320,106390195001530327400898633),(1321,14020102025497213935669),(1322,1616862643493912670),(1323,2941271),(1324,2231322579063310946033274303692870),(1325,129758144053359),(1326,7342861222606044955649991049494602),(1327,1144052859924906113),(1328,3800470679781305032729),(1329,4686035995257544810518),(1330,14020102025498220863580),(1331,633901773564603450789400608949),(1332,35062464754049442462187590),(1333,1139543212782231701),(1334,128658297356387),(1335,1053965466496483421),(1336,1753174),(1337,1121517267924459668),(1340,14056941452306894463044),(1341,170431215050793),(1342,14020088499305169035317),(1343,13208440776058035019814),(1344,1035950524204638402),(1345,940906974040006874675475808348),(1346,102762974748768327694983236),(1347,111225787599529900138831945),(1349,139103322218668),(1350,8855504637149964837036),(1351,3210116308882675900441),(1352,12617964804669790797849),(1353,1080990367829262441),(1354,1396149973103542276),(1357,114852675792886373922021453),(1358,72846562326919315621159088),(1360,1396151622773940246),(1361,316951038064038610214572245052),(1363,963886878691065879),(1364,871548476862227120910104010777),(1367,11363865449525263401013),(1368,1026937270186041428),(1369,314474552895283164455555997766),(1370,28413003779752412531965977),(1371,9445818464106941358256),(1372,114852675792886373922201660),(1373,1540300897455366214),(1374,255046176938117856474744537141),(1375,15532680960609324802084),(1379,287233222680728990116498522185),(1380,38884543795994792725109937392455237688),(1382,129207583236258),(1383,1085498367852232860),(1386,12617996333166656798745),(1389,8560293671679284551816),(1390,139653010866271),(1391,35186586877958),(1392,7139725122455364574499970035679238),(1396,248),(1397,1878064823200948306),(1398,139654687866982),(1399,102762421346443917250936909),(1400,871548477452536443168008773657),(1401,3121463),(1402,228707009552478),(1403,210564262150226),(1404,6896269359053812223693831361060868),(1405,454917993022414852),(1407,4722938503800573116498),(1408,14020102025498623123501),(1409,4665508844667796271006966975545426),(1410,188574835138654),(1411,1008922878186037335),(1412,1153060608600146113),(1413,3689691127900639641604),(1414,1474612),(1415,8855473106448706035808),(1416,1376296),(1417,1572928),(1418,35062649239501277854367785),(1419,1720445434923458667),(1421,1139547610694721729),(1424,12987084341976450662417),(1425,17047224383),(1426,11363716799950764711972),(1427,9445872505653202559200),(1428,7379508332947789357108),(1430,1153060608599883932),(1431,9187564043775398912153),(1432,4868347821979383034426240678101086),(1433,911162558709727164258098880589),(1434,14093889002892973400126),(1436,1042380575395461280568703197209),(1438,421971239011985213912505286237561066405892),(1439,21104029962086610280503688370671632388),(1440,136904499298390),(1441,14130777986338031837225),(1443,8855473088856519991360),(1444,6491133682922640494973756876693549),(1445,7221379648655480272054603433189412),(1446,35062833733974060490702884),(1447,227807566806657800206178230292),(1448,35062464745042243073228868),(1449,38690312196115443837501481),(1451,8634085102639039438944),(1453,8855473082259450224692),(1454,1053941275630002228),(1455,1835104),(1457,8560262138234816569415),(1458,1139539913710731452),(1460,1031445275444158659),(1461,762606125852706886109091643396),(1462,1031445275444158665),(1463,107598678054253388684927012),(1464,954870333856481429),(1465,16710811655),(1466,1878071421746978869),(1467,172634801684540),(1468,1031432079156879533),(1470,1531292598688981012),(1471,139654687866966),(1473,1085496718383685828),(1474,12618253041644019048533),(1476,58488628203154346446662236952544198660),(1477,1711438235534270524),(1478,9371954894728305049716),(1479,125357950304453),(1480,114852675792886370364923941),(1482,1540282755446382617),(1483,7261949422343466637974875094573129),(1484,1715941835296063553),(1485,75264192573681297723523208),(1486,13208364209366677250121),(1487,76775977037510186219716766),(1488,1878064823469400146),(1489,1139534415280119956),(1490,13577380161132323209233),(1491,15435874308),(1493,1540300897455366166),(1494,1121528812863496361),(1495,9187564039926101582008),(1496,3726584599003481112582),(1499,13826089157),(1501,1720445434923434071),(1502,93700237486270352439361592),(1503,93700237486261554735677481),(1504,139103053717676),(1505,11363640238757300838436),(1508,1153060608600146101),(1509,15906611389),(1510,2231322579063310946032724212260889),(1511,136901614280841),(1512,11438017276772405805152),(1513,1067465274222354596),(1514,1044961019980849315),(1515,77380144857966264442167465),(1516,71939794188745597435625671),(1517,574473699433001613256558190728),(1518,990910679572979865),(1519,65289890294403826093072520),(1520,4722938503800573059134),(1521,35062464722520944857776153),(1522,2292184663154737381867864755609625),(1523,13171551798108185526364),(1526,1711438235534458965),(1527,940873120095325175170676301909),(1531,93700163699307258049658980),(1532,13134644789265474297892),(1533,42207857223901414881890698379047714898),(1534,9187383869000824176793),(1535,7768737351592544291240277195792466),(1536,129757943210053),(1537,12618144960200764481609),(1538,11363757335096391540756),(1539,1153060609002922204),(1540,210015244525633),(1541,5111761500860725137288944027689084),(1542,13208364209916567396390),(1543,14020097521898660569173),(1544,316951038064038611313949655100),(1547,14020097521898190544941),(1550,1396185707835727910),(1551,1711438235534458933),(1552,959366237774971033),(1553,1387155418501259289),(1554,4722929492200452956180),(1555,114852638899398226167472220),(1557,11363716802700013641764),(1558,11363757363134542028836),(1559,9187451432341821792308),(1560,878300894927847589),(1561,846827762958868537010020950038),(1562,4612077878328575827993),(1563,14093889002892570714174),(1564,13208377722364716834889),(1566,4764860420),(1571,9371972926721148043333),(1572,123159530414173),(1573,93699573304411104028901398),(1574,1080973868778971237),(1575,12987084341975980875856),(1576,9187564039926101622980),(1577,32644797613788317623165001),(1578,4686036008454570360897),(1580,38387674912839418302316606),(1582,76776087785532471916265524),(1583,38388006981259840396689473),(1584,316951038064038611315023659100),(1587,112162870960284),(1590,521354461673102681211803563354076734292076),(1591,10773362438398252736549),(1593,8634112153374935605300),(1594,8855491096657825472564),(1595,13208332681418627399721),(1598,1121523865933750473),(1599,13825851550),(1600,14093884491596563202113),(1601,103366958043230825345597513),(1602,123709890928812),(1604,8855193830495251046453),(1605,1035951070872600615),(1606,1144046259633258559),(1609,76776087785532469500248190),(1610,9187437914944326279304),(1611,1540287703919812681),(1612,4686036008454704562241),(1613,1153060609002741941),(1614,1153060609002799285),(1616,130857723322411),(1617,38690312182605197462978598),(1622,1013427025690697876),(1623,1080961229026295973),(1626,594281343638898662748470952072),(1627,633898146676441610717519790248),(1628,1558357077809397842),(1629,5192891137763879504668554090315936),(1631,12544222866021097578521),(1632,9445872506752512786625),(1633,2576175530970118380962317705723908),(1634,70126147101307336293425315),(1636,9298122893429356421191),(1638,114852565071887885348118581),(1639,9445746394416463519904),(1640,138552223965364),(1641,977397681399308482),(1642,1008923978503487577),(1644,1135039062526656641),(1647,846827762516191716342683074672),(1648,5152326321277027976619380179796062),(1649,945858734049718605652673159230),(1650,9372081019710214209631),(1651,1121499673456353444),(1653,76776087785532471916626016),(1654,108203546810446375008526409),(1655,7261682063567330876760837795414116),(1656,1053968770869780564),(1658,13208364211565901963305),(1659,886437612311621326649788104756),(1660,5152356031837970825745978564083806),(1661,9371954894725687779380),(1662,5152326321277028228868244218740788),(1664,1873567822254030913),(1666,1135039063198040173),(1668,5111761502069724842976653639385182),(1669,1144046261781397633),(1672,1144052859925168257),(1673,126456722931775),(1675,76473450493255290950525104),(1676,287233222570048525674241237065),(1677,1008923978503880793),(1678,9298212981914779746415),(1679,8634112159972005371968),(1680,138553767395445),(1682,41875428520589206731485918676185235518),(1683,14093884488297558556734),(1684,945856920660845021241767624766),(1685,945862965659049147832111980638),(1686,1878069770667597906),(1688,9371909876326364856409),(1689,628946083402167261247419949142),(1690,628949711138856796967840743540),(1692,9187514502527881388168),(1693,17047347391),(1694,573074390479255855444314225217908931100740),(1696,940906973818645945790961188956),(1697,105565196886077),(1698,121508182917277),(1699,42207857213993058347730278411997265972),(1700,628946083328380284952581668948),(1702,93701049143016197159092286),(1703,1121502422705283220),(1704,1080992568865448047),(1705,7221161809594764885136532365148196),(1706,1053947874444656703),(1707,945856920439583206733494870122),(1708,75263934269720269157507208),(1710,14020102025498623516725),(1711,1144046262788341919),(1712,115461271264300341281153118),(1713,42208100627671939689977302483515138068),(1714,6937153604574684619672273482842194),(1715,93700237486283552082018360),(1718,1387207649061699589),(1719,415993796661186718964038385688),(1720,846821716927538632809194913874),(1721,846820508001719015980996952146),(1722,1013427025690730649),(1723,940911205944674543591857569908),(1724,72542190761419400587149424),(1726,115461271246285942771671134),(1727,114855037223832386125332572),(1728,945862361195968168547245326439),(1729,1080994217730908366),(1730,93095774639526633083830374),(1731,628949711139081990146033188990),(1732,76776087713447386060685438),(1733,569510453152200970303147835444),(1734,886419475988816397047572480052),(1736,38690312209626241310179353),(1737,594280738733194927973436743805),(1738,76776087785529170160058484),(1740,35560905844590612880291238397497483329),(1741,1035933475935141951),(1742,9372026979807516401766),(1743,628946084139982957909723897938),(1744,76775976924903149816447102),(1745,115461271264321232002080862),(1746,9371954879332524498968),(1747,12618036868861838139465),(1748,7822230227551531991077),(1749,38219929798108381188643547982192164952),(1750,900803494331211861),(1751,963880281621340245),(1752,1121502422705283236),(1753,1121517267789979801),(1754,11438017263578266271816),(1755,75264229323048209081565344),(1757,1135039062794477680),(1759,76775644937546421503000688),(1761,9371954913421613342806),(1762,954855486892179495),(1763,886435798775245869227503845462),(1765,886435798775290905224918335561),(1767,1414199006632255530),(1768,8744815164959233605813),(1769,8633940987450963583040),(1770,107599010113662765448470569),(1771,107599010100150317097853005),(1773,1121522214786998441),(1774,77379554359467530467483801),(1775,72846082585455016682102953),(1776,115459500133639700846723124),(1778,215426352508498188553651798041),(1780,9445872508950931808405),(1782,76171182099814290387951700),(1783,101167217778845),(1784,940902136786913681941151350876),(1786,6937153605783610439286903060283480),(1787,99140403674553777119756305),(1788,93699573196282381774340152),(1789,3800470672084522508329),(1790,3800470679781305229353),(1791,841875396936855634204349661276),(1794,1035953270701187124),(1795,170430141308953),(1796,896341132478321409053808050250),(1797,93700385060214147364929592),(1799,11438062316067214393456),(1800,1396138427023564822),(1801,35062649239501278592679977),(1802,623991300930566788764257976418),(1803,9371999958215322099796),(1804,9371999958214516793416),(1805,9371999949412451016790),(1807,209465556066398),(1808,628949710770120080477008068710),(1810,9372026978706796634212),(1811,9372081028500267327591),(1812,126456656355490),(1813,4868347826211140056044284234530908),(1815,287235338411634318054016041033),(1817,4665518774183152000602024262205492),(1818,1035953272043929705),(1819,995401632870473885),(1821,287233222680719982917109563465),(1823,127242910898690179500998660),(1825,21104030021517706763498503882015817732),(1826,9187514495925509226520),(1827,105563317280821),(1828,1121523865665151129),(1829,76171182081800995752575088),(1830,1139539913912131748),(1831,77380144830940816776470684),(1832,98966247579705),(1833,9445854494552153727129),(1834,9445854489604955480217),(1835,9445854489604955381913),(1836,767592345487526763467133878296),(1837,628943061087762357457429659732),(1840,9371954912317873823828),(1841,11474370266987869290534),(1842,9371954901326180130868),(1843,841876001399765426124029132853),(1845,11437945212581297979476),(1846,11806492703664571351057),(1847,1531277205324603417),(1848,1121528811856863385),(1849,762639980793796560548371660860),(1850,9445854489604351049781),(1851,5050894465009030978569448900337857),(1852,9372026971011423379542),(1853,108203030315122559931834441),(1854,633900564306647844700418277528),(1855,14130669882906021371977),(1857,77380439965332997753782325),(1858,9445854480807251943593),(1859,2596428236965737310255892467818537),(1860,3468384250458863575065),(1862,108205945161900482590728256),(1863,9445854487954077450393),(1864,9187505488732898492440),(1865,15348154993968935387177),(1866,11438008251979353874532),(1867,76776087785532471916527700),(1868,314471832886003036579810656318),(1870,9445854487955688202424),(1871,1139547610761928885),(1872,1121528814138859716),(1873,594281343638898659999490498696),(1874,594281343638898659999020548135),(1875,77380624522814937849905224),(1877,136904567070889),(1878,1085495068914524333),(1879,1135039063399415965),(1882,345766766296976642860257762572501194080316),(1883,98967321321529),(1885,13208440772759499907113),(1886,633898146602654634422681567400),(1887,11438116338370410938471),(1889,864783494344605735),(1891,93096586080071100198985764),(1892,5111736737223203025461614192771137),(1893,127558718357677),(1894,115461271264321232002080830),(1895,72544035706055943324147736),(1896,314474553190503139324984000574),(1897,70125077064037075755761816),(1898,9187491980684071280793),(1900,8855337980867833225288),(1901,8855401031262616412246),(1904,1144051206966378622),(1905,35228436430371089895223105090130354240),(1906,886434589775639295899569258594),(1907,38690312209626242719612966),(1908,103371053738383026445598784),(1909,5152356033651359663282903638310974),(1910,13355938164705535516714),(1911,76171182108830287413633048),(1912,1121528813467279513),(1913,255046176938117856474744561717),(1914,4722938500499823329318),(1915,5152296604065886369033088012370002),(1916,9298167937128117272665),(1917,6896549164030281332743734305529909),(1918,101716101177481),(1919,93701122929992491997315134),(1920,6896573927064521085845473449410580),(1921,93700163699300659100418110),(1922,1135012667737473087),(1927,569517102982186722095897788480),(1928,1026938371174211670),(1930,4543794606000335986393295954845832),(1933,846820508370933181112338088030),(1934,415993795849417378733608149032),(1936,76775977055519084754739326),(1937,136904567333065),(1938,1121513418157105309),(1939,9445809449759787311264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1496294 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f407bc24d1a4d 0x3ee66a8d731ae2 0x173c2e485df1ba5 0x2c8c6c2896117a2) (w 0x1a0c34c80fb1ce2 0x19042b6874f0dc6 0x29b404286430cfa 0x211c604888881f7)) (q (w 0x2114604888682fb 0x15f42e7817d0a5a 0x5f62bd857f15ba 0x15ec56e857d01f5) (w 0xbca0c6c57f04ee 0x3401e85930082 0x63401185ef03a6 0xf8c2fc8351016a))) (q (q (w 0x29b44c980cf1796 0x25542bd8add0afa 0x15fc13b81b709f6 0x65600885131782) (w 0x191429c87270c01 0x74c04e8e5b10fe 0xa120cccd1b0bde 0x67e2bd82151a76)) (q (w 0x8565918af702f9 0x214770819f0422 0x15fc13b857b14da 0x8544ee419f8afa) (w 0x38d40cf8289042b 0x15f4536857b010a 0x5f20cfc57f04ee 0x190c1428b230e9e)))) (q (q (q (w 0x6640cf814b1a76 0x4c0ca8d1b06ba 0xf8c28884d90bf2 0x264c06780cb1796) (w 0x2b742be8a6d010a 0x6dc27d89550af6 0x144c5e0857f04ee 0x1d3c50340138022)) (q (w 0x346c321814b032b 0x2141f185f9016a 0x9dc56e81b714da 0x68c1428214847f) (w 0x21471a819f0a7a 0x9dc2be8a6d0af6 0xf8c11f818d0afe 0x15f44c980cb1796))) (q (q (w 0x6dc27d89550af6 0x442898bc10afe 0x17e400985630a4a 0x164c15b8252831b) (w 0x2740cc800d007a 0x63401185ef03a6 0x15fc56e82770026 0x144426c857b0afa)) (q (w 0x13ec4aa8bcb07c6 0x33c2898bc1036e 0x9a2009c0111326 0xa6470c409d9b86) (w 0x21462c8dab16a2 0x1a3c407418d94da 0x209c126886910ce 0x68e5ae882c833f))))) (q (q (q (q (w 0x21dc43c836b10f5 0x220c41488631022 0x1fbc1e9880c842b 0x8fc4ac8e44847f) (w 0xe7c4fe8b510532 0x19f4497863911c6 0x8fc6d4895a847f 0x8fe042863911c6)) (q (w 0x219c6fa83451d21 0x1b741cf823f110a 0x192a11fc0850dd2 0x20c4404882f091e) (w 0x1ba4385823f105a 0x9be5368277010a 0x9dc137823f1071 0x8fe10a8a6d15ba))) (q (q (w 0x114c0a388fd1ac9 0x1b7447186a10a8a 0x38d46d5866d0d22 0x1ba431c8d1b1c66) (w 0x8fc2ce81eb01f6 0x2b7413b808507c6 0x2f6c0cc40fb94da 0x8142c981bd00b2)) (q (w 0x15f407d81d3179e 0x2f2c1f184d90bf2 0x4c2ab8993019e 0x15fc56e8bc104ee) (w 0x4427d851312aa 0x5f40a540fb836e 0x2d43218d1b0e9e 0xf8c0db857d14da)))) (q (q (q (w 0x2c8c56e8277010a 0x15fc07d81bb0bf2 0x2f040db84fb12aa 0x15ec00980110a26) (w 0x208c70387f08027 0x2d65fb85771052 0x3ee22c81c71651 0x211c400865910d5)) (q (w 0x51e0d18e730892 0x151431f8669025d 0x18420789cd18b2 0x6942ab825f0882) (w 0x136413f812b0e5e 0x5ac32186a90272 0x39ac1c980fb020a 0x1b8c47182191dfe))) (q (q (w 0x19f431c869f0d32 0x39cc0a386430ada 0x21456484d91ada 0x1c400740fb9646) (w 0xad4006812880e3 0xe0c2c983cb007e 0x4a62be837f078e 0x13247288c230fe5)) (q (w 0xd207dc27701f6 0x1554414883f081e 0x5f407d839f1b5a 0x86c7398eff1cd6) (w 0x264c11c8b230192 0x1a6434686430e9e 0x29b42bf82770ada 0x29ac09480850afa)))))) (q (q (q (q (q (w 0x32740db85130b76 0x13ec2fc80130af6 0xf940a540358022 0x2b740be8d651e36) (w 0xd47298107073e 0x1d3c4c982391646 0x9dc33e86e30c86 0x2142be8a6d0afe)) (q (w 0x144c2dd8a6b0252 0x4c2bd8c9d036e 0xd600884fb0bf2 0xd4047897302f9) (w 0x21413b86430e9e 0x15fc5918a6d0252 0x13ec0db857b0afa 0x29ac11c8c9d0a26))) (q (q (w 0x17e400985bb0192 0x36a201ac0111326 0x36d4772845305aa 0x25840be89731c6a) (w 0x1a6438588e31b0a 0x1ba431c874f0d1a 0x85413b86430ada 0x15ec591857f010a)) (q (w 0x34f207dc57d14da 0x5f43a78693016a 0xf2c71a8da10526 0xdfc1e383c30706) (w 0x15f42bf8b2301f6 0x13ec26c81b70af6 0x3245358239193a 0x264c2fc80130b76)))) (q (q (q (w 0x2042008c0350022 0x4e40c880d19da 0xd602b80550a79 0x15e40c85f11001) (w 0x20a205ac24d11c1 0xf9429a40fb9172 0x69c37b8b888253 0x20946f081ff0ea6)) (q (w 0x20ac4118e650fe2 0x20243e187a10ed2 0x54a097cadd0aee 0xd9c08b41478dba) (w 0x17c4086414b90ee 0x3a24427419986ce 0x66c31141a3900e 0x1fe46e18829107e))) (q (q (w 0x36920cdcb2310ea 0x4bc1b38b8d149e 0x2ac453412f8336 0x218444188071042) (w 0x66441f412f825e 0x52c097884f1016 0x52e2c78010825f 0x111c5308f1d1e1d)) (q (w 0x27ec36e89771b0a 0x391c2424199822e 0x1fdc3f787f30ffe 0x45c07d81990fe2) (w 0x45c300883a822f 0x45c6d68e5a822f 0x2e8a08bc27701f6 0x6664b883f91bd2))))) (q (q (q (q (w 0x5f4292805d180d 0x1762fc89710b9e 0x1a4c16f83a71b69 0x66c097805d0e9e) (w 0x368408b8b230332 0x6dc2fc814b0af6 0x4425c84a3096e 0x209c4a3883c80bb)) (q (w 0x45e433880f10d2 0x203441d894710b1 0x21e2097c857104a 0x20a441f8811128e) (w 0x2684536414b90ee 0x2ddc14c8a0b1242 0x211440b8eb7043a 0x2c520bec3a31de6))) (q (q (w 0x208c702882f03e6 0x1a7c244817d1012 0xd843a785cf0a4a 0x12dc0978117010a) (w 0x12e425182770296 0x29ea0bec1b70022 0x210c6fa8893140a 0x52c1d1817d102a)) (q (w 0x12e40db8117025e 0x9dc00884a3096e 0x20844a388a682fb 0x66641c889d109e) (w 0x9dc0cc8b2302f9 0x6dc00884b90946 0x66e3c18ba682fb 0xe8c74a8a051381)))) (q (q (q (w 0x219c43b88571126 0x6f61d18ac6834f 0x136410c852f1941 0x282c490869b14da) (w 0x344c75b821d0d06 0x20bc42288171b0a 0x366441f41ff8532 0x2140ff8447037a)) (q (w 0x45c0978277034e 0x12240db817d04ee 0x4425184b70972 0x15dc63985ce822f) (w 0x17ac31c8b230332 0xfe42418c071326 0x320c1cb8bd10122 0x1c4437182bd088e))) (q (q (w 0x1c3c3a887130d32 0x131c285412f86ce 0xe9c34186991026 0x15dc77986410ada) (w 0xd9c1238eb7043a 0x111c63b880b1012 0x45c1e5812f057a 0x128c25b801b00ba)) (q (w 0x17e40db80110972 0x13541f18cb880bb 0x29b40ae8c0709f6 0x1a6c35786410432) (w 0x15dc1b3821d0d06 0x20bc4228d851a26 0x12e40db85f900ba 0x21e202ec0110946))))))) (q (q (q (q (q (q (w 0x20a441f881101fe 0x4425184b900ba 0x301c1fc888480bb 0x37ec3718a6d192e) (w 0x224c74a82bd0d2e 0x17440a88771086 0x128c25c81b70bf2 0x245a02ec1170022)) (q (w 0x36d42bb8367088e 0x215c412885310b2 0x128c25c81b700ba 0x2dba02ec011096e) (w 0x31dc085878105a6 0x1a4437f8447025a 0x15dc34a870f0ce2 0x1762bf805c81ff))) (q (q (w 0x9340f088e513b5 0x2d0208bc62d112a 0x215c34b86e3192e 0x7bc08b8885096e) (w 0x224c25c8815025a 0x6dc00884890946 0x20540f7812d039e 0x4425188930972)) (q (w 0x15ec44e4117836e 0x1740db882d022e 0x20444e08816822f 0x29b4374412f901a) (w 0xe4c5778b6a82fb 0x359478d8df7025e 0x6dc0be862d1a36 0x17425b84b90912)))) (q (q (q (w 0x15044bb89250946 0x26d434b86e30d2a 0x15dc00886910dfe 0x6340cf41a7822e) (w 0x73e4ee824d031b 0x345a0ffc4d909f6 0x2ec13a80e7146e 0x2440398e590422)) (q (w 0x2ef40f186d7169e 0x12dc25c801b0946 0x2ee237821b0022 0x20344088c53102d) (w 0x67c12680bb03de 0x243c10d831f086a 0x69c2fc81cf08de 0x17468d83e303fe))) (q (q (w 0x12dc08b85770af6 0x4424484b90946 0x1e0c31e40bb836e 0x4bc1c981ef11be) (w 0x346c35d86dd1bee 0x4be68d844f01cf 0x4bc407891510d1 0x67e1268872825f)) (q (w 0x6f644181bd114d 0x73e0cf824d10c2 0x2ec4c78b090319 0x69c25c8489025e) (w 0x15ec02e81cf1a36 0x128c25b81170aee 0x2ee2fc81b70022 0x5f436e80e71ac9))))) (q (q (q (q (w 0x73c05d83e31612 0x12e424481b70bf2 0x69c08b8577096e 0x1742bd80110946) (w 0x205c4e488688177 0x238c42d80f710b2 0x5f431c870b0e9a 0x2ec3168a6d13ba)) (q (w 0x12dc25c8489036e 0x15ec08b857700ba 0x1744a180110946 0x39e1b388828177) (w 0x29ec07f8c9b1051 0x21dc429881110f2 0xd9c2bf80f7907e 0x12e424481b70bf2))) (q (q (w 0x250c00884b70946 0x21e4651887a81ff 0x3fe07f8250825f 0x81411a8a670b71) (w 0x66420b814a831b 0x12e40db805d0afe 0x69e07f80110946 0x20bc40b849b0ffd)) (q (w 0x30242ff8884839f 0x210c74a86930e9e 0x12e40db889d1126 0x1ab20ffc0110946) (w 0x27dc2ef86cf123e 0x8561b4808507ca 0x165c1f18bc91111 0x21d422382bd0dde)))) (q (q (q (w 0xe8c68c4239910e 0x213c41f8447082e 0x8fe1b48085108a 0xda468d82150471) (w 0x8fc2ff8add037a 0x128c24485f90afe 0x21407f8011096e 0x69e1b481a703fe)) (q (w 0x1f2c3b787a50c79 0x69e00884b7034e 0x69a0dec24704fd 0x1a414441a78af6) (w 0x1a628885531262 0xa642fa8e6f1049 0x73c42c41ff86d2 0x17e40c641cf9126))) (q (q (w 0x45a0c6c011034e 0x24bc1eb81ff0826 0xe74042867d16a2 0x15ec25c83691dee) (w 0x4425b80ff031a 0x1d9c08b41ff836e 0x45e0c6857b036e 0xf945848dcb10a9)) (q (w 0x1ba40ff870b07c6 0x3bdc0d380850bf2 0x45c223857b06d2 0x12dc07f818d039e) (w 0x6dc00884b90946 0x20bc71d882483ff 0x1a42db83e30176 0x15fc1088add1a36)))))) (q (q (q (q (q (w 0x12dc2fc811703fe 0x69c1b4808501fe 0x6342bd80110946 0x1b1c06d86f080d3) (w 0x8446ac83d10ab2 0x6c2fc857f01e6 0x69c00884b70972 0x192c02b411780d2)) (q (w 0x3ec0098dad082e 0x3bdc2bf81cf06d2 0x18b40be870b022e 0x69c2bd818d00d2) (w 0x12240db8369010a 0x4425b84a30972 0x12d443b405781fe 0x215c44987fd0afe))) (q (q (w 0x12e40db882d102a 0x1a600884b70946 0x3c3a07dc03711cd 0x3fc25c89471286) (w 0x12dc2bf8069088e 0x20a208bc0110946 0x111c08b87f114c2 0x79208bc57f00d2)) (q (w 0x15dc0f7818d922e 0x214c41287f50126 0x111c07f812d022e 0x4425b857f00d2) (w 0x24c2bb86c0822f 0x20243f782bd0756 0x12e408b880d1022 0x15fc034844701fe)))) (q (q (q (w 0x3ea08bc011096e 0x209c6d48dc503fa 0x214428880f0fee 0x12e42448447022e) (w 0x15c07f8011096e 0x15ec453406980d2 0x15fc05d875b01f7 0x442518069105e)) (q (w 0x15fc431406981fe 0x1fdc2238a610177 0x6dc4338851101e 0x15c00884b70972) (w 0x45c2fc8c9a822f 0x326c434411780d2 0x128c2fc8069022e 0x172034c0570022))) (q (q (w 0x6c0db80090eb6 0x21a403484b70972 0x3ec02b80110946 0x250c00884a30afe) (w 0x15c00884a310d2 0x2194316817c822f 0x1c2c38886e3192e 0x218c22382bd18ee)) (q (w 0x2144338851101e 0x12e40db857f1286 0x3fc00884b70946 0x2ea0d3c11700ae) (w 0x203c41e84471bfa 0x12e40db886710a2 0x45c02b8011096e 0x15ec0cc4057834e))))) (q (q (q (q (w 0x105c41040bb882e 0x17e405d80f6822f 0x17425180ff0912 0x6c034857f0012) (w 0x4425c81b7096e 0x2702008c1a700ae 0x20ba02bc2bd05b2 0x1763ff8887197e)) (q (w 0x1a67288e471045 0x203c435893710d1 0x1ffa05dc08510da 0x1ff207bc8011ade) (w 0x352207fc7f50d02 0x3bbc40341a7810a 0x73e6c088a4836f 0x32ea0ffc4731099))) (q (q (w 0x85666882710832 0x1f2211ccd9d1149 0x200c419823f8762 0x20e2128c5d510ba) (w 0x9444038861047e 0x21b42ea8872847f 0x97e2598cc484a3 0x1d02137c0851719)) (q (w 0x7e4351822b014a 0x9c60fc8b3e814b 0x2d6c15cc24b16a5 0x11a441188091072) (w 0xb562958ef485a7 0xb664058937108d 0xb8e40489371061 0xb9e2178a3913f5)))) (q (q (q (w 0xc7e4308527114d 0x22d444e86d51041 0x355a1a2c8af1072 0x92c41c4351966a) (w 0x7c43fd435d9046 0x22bc18f88b486d7 0x22742b788ba863f 0xf5e788888086f3)) (q (w 0xf1c0ac805900d9 0x83c5d686070376 0x2d5c448406d8972 0x28c452943f5910e) (w 0x5d41158abe885f 0x113e0858b4c886b 0x175c49286f315c1 0x42c21a4459882a))) (q (q (w 0x30f44c3443583e6 0x11be4a7874f141a 0x4fa146c28d0a39 0x123c096866d0362) (w 0x7bc247858088e7 0xad42674479888e 0xfa44c642a7854e 0xa9e5c782a6856b)) (q (w 0x27a241c7650e9d 0x28ac069814d076e 0x27e060820b0796 0xac43448c6703a9) (w 0x325404f857f0012 0x26044820b0036 0x3cc6ac83150809 0x30610d85d0813f)))))))) (q (q (q (q (q (q (q (w 0x27e2bf8211013d 0x34e20b8e7f129d 0x13a0a6c197195d 0xa0c14080cb0316) (w 0x2a342034197864e 0x63c468832712aa 0x267c2dc80cf128a 0x20441c4315846a)) (q (w 0x67c1128aa2876f 0x1016042882710e6 0x21cc0cf8ee710d1 0x278c73d440790da) (w 0x3394440885f0fae 0x12162958d11111e 0x20e40fe80751849 0x7f643988071042))) (q (q (w 0x37e224dc2450505 0xbfc6078db518fa 0x1cf45de8bd1117a 0x338c3a7874d0d26) (w 0x2c8c26c82c51c96 0x140427c8a5f1b0e 0x1cf45f68df88947 0x233c3a7874d0d26)) (q (w 0x275c43644c78a56 0x1d6c62a884489f7 0x73a263c085098e 0x73e4528ebf1422) (w 0x128c04584fb098e 0x164452f8b231b0e 0x7ac10582050b26 0x14043c784f909b2)))) (q (q (q (w 0x3ba2251ceab0afe 0x266c39e85ef11b2 0x2a8c3a7874d0436 0x142e042857f13a6) (w 0x1446220858b0879 0x151c249825d1015 0x1cf439185a50a86 0x14ac467874d0ea2)) (q (w 0x14441a0836f098e 0x142c207875b15ba 0x297c5918d87039e 0x1a1212ec0850afe) (w 0x131e0428ce300de 0x536144814d0505 0x131c4e98bff033d 0x131e0378add04ee))) (q (q (w 0x220440f85f11009 0x266c49c45119176 0x168c26387411106 0x1bc66a85d30a22) (w 0x80c0a6860915ba 0x21413b825d0cce 0x1d7c6f78eab0afe 0x128c6e88bd308be)) (q (w 0x140c28084f909b2 0x1d6a0a6c5050f1e 0x142c33f82038a56 0x1d641b781cf010a) (w 0x164c52f8b231b0e 0x35140e9845f040a 0x5341f18bcb019e 0x13e426c857f1d56))))) (q (q (q (q (w 0x205a0a6c5010f1e 0x18a4707852b13fe 0x1d043a38b470d26 0x21a212ec5a30cfe) (w 0x371420344a39222 0x73c12e84a307da 0x81452f8b231b0e 0x15e212ec08503d6)) (q (w 0x207c402824d1c4e 0x3a22203c8bb114a 0x24e4170450b8756 0x9dc56e8cd51a56) (w 0x152a170c06f14be 0x13ec45a45138926 0x24443ad8c5e8a4f 0x214452884510d2))) (q (q (w 0x10f42cc84408a5f 0x105c125883e887b 0x5362bd814c8a6b 0x20fa081c11b0205) (w 0x220443c881111ee 0x1fec74488748237 0x7dc40545399082 0x25f22a1c8cd0fe6)) (q (w 0x24c3fa454587f6 0x151e6b983911382 0x21322a5c3a90bd9 0x223442445539d92) (w 0xcd45db455999b2 0x15e653c85ac866b 0x160643c84931021 0x22ea2c5c3651079)))) (q (q (q (w 0x15fc10145939e0a 0x1cec551891f0b8e 0x80e2b988eb0456 0x3adc10182d3105d) (w 0x2d4a2cbc36f0e5a 0x208c405859983de 0x1cb42cb8b47108a 0x13645918a5f1dd6)) (q (w 0x14042bd814d09f2 0x16b607887708b2f 0x172e30483fb0786 0x172c688824d1b11) (w 0x5343c7850309f2 0x3c8c2cb857b0a02 0x344426384068ba3 0x174c3048b8c898f))) (q (q (w 0x33542638d888bbf 0xfb436d44c79a22 0x16741268ee08bd7 0x13642bf84c70c12) (w 0x15ec0a6850109f2 0x17b625885d10b2e 0x17b41e683bb098d 0x15ec28084f909b2)) (q (w 0x131e0a684b10ba2 0x12c42638e491b29 0x15ec0a6850109f2 0x131e2e880850b2e) (w 0x34d22efc0850bbd 0x34446c48e210e4a 0x69410d80cd0f0a 0x8442ef82430506)))))) (q (q (q (q (q (w 0x140426c836f01da 0x15ec0a6878f0a06 0x174404282450b2e 0x13e42638a930036) (w 0x36fc392840681db 0x2146888d891c42 0x11145cf85948487 0x16402a835f0486)) (q (w 0x90e54981a5037e 0x854222832f087d 0x90c143859b1b2a 0x21410d84190192) (w 0x2146ca40c98bbe 0x90e34289d2842b 0xcbe042840703fa 0x8fe126823f1175))) (q (q (w 0x111420783e3065e 0x6fc02c835f0a42 0x12746db81eb0b36 0x177c064821501e2) (w 0x21a2064c245033e 0x1364064405d80ba 0x1e3c281850109f2 0x165c2bd814d0a0a)) (q (w 0x32607684c70ba2 0x1541af84210879 0x127414281bf00b2 0xd7c4f341bf8c12) (w 0x364a10ac05900aa 0x2cc42888a2f0baa 0x592142c57f04ee 0x7f20b2c05b075e)))) (q (q (q (w 0x135a0fec4071b26 0xd7c195833102ca 0x854142840f0882 0x16b41cf81bf0436) (w 0x1e3c07885050a06 0x15fc12284c70c12 0x174407685970192 0x13e4280814d0af6)) (q (w 0x65c0f5823e8193 0x67c0fe80c91796 0x140427c84d90c12 0x9142cb857b029a) (w 0x32607684c70ba2 0x247c37b842b0119 0x3652076c73b0e8a 0x13e42e880850192))) (q (q (w 0x3262bd8501029a 0x13e4688814d1719 0x36320b2c57b0a02 0x20e44178b5b0e1a) (w 0x5340b285670ae6 0x13e46888a930192 0x16620b2c57b0a02 0x20dc452881f1c4e)) (q (w 0x34440b2819f9176 0x15ec280814d09f2 0x9ac41341658192 0x32240dfc08516b6) (w 0x237a0fec19f0b96 0xfb40f785a315e6 0x229c41c882110e6 0x2140cf81fd042b))))) (q (q (q (q (w 0x84440341fd8b96 0x86c117849d1266 0x1a44492873d0b56 0x21841f681ef11be) (w 0x1fac41c882110e6 0x8fe04287b90f26 0x8fc135c5d506dd 0x173c20b88d4847f)) (q (w 0x7bc46f86930e9e 0x22ec41b881f1c4e 0x172c0fe8239047e 0x13640b2860901e2) (w 0x14143c7850309f2 0x165c2bd8501029a 0x105c2d741658192 0x220434b8093074a))) (q (q (w 0x9dc4388d4d100a 0x200c2f5886c83fb 0x7f473c85d51066 0x39242bf8f231dc2) (w 0x12c42e98d111d3a 0x1cf45f68798847f 0x253c3a7874d0d26 0xfb4295867e850b)) (q (w 0x214142886310f2 0x3a740f58f2306de 0x12c43048e490afe 0x59411f819f04de) (w 0x14042bd85970192 0x85426c84f9029a 0x8fc0cf8f23010a 0x13642cb80c902ca)))) (q (q (q (w 0x14042bd814d09f2 0x5962598c7c8193 0x217c40283291101 0x67e45988bb114a) (w 0x8563f885b10fe5 0xeac41285b11075 0x266c39e8547042a 0x105c695874f0e9a)) (q (w 0x20fc1258202842b 0x80e10a882910fa 0x8fe2b983e91281 0x20ea137c7f10fea) (w 0x9bc5218823047e 0x20fc12380b2847f 0x8fc16488530ff2 0x59426c89631a86))) (q (q (w 0x5342ac8cd90192 0x1d02059c4f90a02 0x1fec43a85b1026a 0x1f5444388551082) (w 0x2cc415888f0ef6 0x13e426c8cd90ab2 0x3240b2814d0a02 0x1d3439e87368167)) (q (w 0x67c2b9808113a6 0x30bc2bd8d1115ba 0x140427c84d90166 0x3240b284b3029a) (w 0x209419088288103 0x15cc4198839105e 0x39c49c40b393d2 0x266c48f89d31106))))))) (q (q (q (q (q (q (w 0x136405987410e76 0x2b74040839f029a 0x5942bd8d11033e 0x2ce27c85010192) (w 0x215443a83211121 0x3444059888b110e 0x59428084f90af6 0x206040839f0192)) (q (w 0x80c059c3671051 0x297c0cf83b7184a 0xdfc2bd807300d2 0x2042e583fb0786) (w 0x140c28084f909b2 0x594259814d0f1e 0x15cc12140818192 0x4c61f184d90262))) (q (q (w 0x223c44083a70909 0x4c445d88a510be 0x344456e860d185e 0x15ec1bf8cad0b3a) (w 0xdbc1e580870426 0x1e3c28084f90102 0xda4259814d0a0a 0x2062bf80c902ca)) (q (w 0x81a098cec710e1 0x2ce44e2413585da 0x2b743a080ed0da6 0x37fc46e82068407) (w 0x21cc51a8868847f 0x247c046820310da 0x28411f85a30e76 0x2b740378277010a)))) (q (q (q (w 0x220430582068407 0x1edc41b8871111e 0x81e56e806f0f22 0xa7c071865f0d65) (w 0x80c076830b059e 0x2141d089f3071e 0x266c369806f04ee 0x2343a286f70e82)) (q (w 0x38e56e873b123e 0x3b643e86d11105 0x247c07680e30809 0x2b7410385a30e76) (w 0x21422682570af6 0x285c75340e380de 0x1bdc170808d1a56 0x1cec3a2899b123e))) (q (q (w 0x81c31385a30e82 0x113456e860d06de 0x2202076c06f010a 0x3b2101c88f0822) (w 0x3442071c0e30af6 0x2a42071c0e30af6 0x399c15e86cf12f6 0x3b641c8861100e)) (q (w 0x175441986db1005 0x81e73c83ed01da 0x8fe45d824d03f9 0xe1411f820704a1) (w 0x15ec13b8a5f0472 0x38c25985d31cae 0x53406480810afe 0x81e26c84f90a02))))) (q (q (q (q (w 0x25320dfc1bf1071 0x34c3ff423f80ea 0x8fe11f87f90fea 0x229c44183ed01d9) (w 0x8fc0df40ed84ee 0x105c2a341bf81da 0x86c2d287411336 0x85410780f10506)) (q (w 0x3c61228277010a 0x1fe44a680751051 0x36bc07681bf01e2 0x21441d5870281e3) (w 0x21cc43488630fee 0x8ac4798272837f 0x20fc29587f90496 0xdbc4dc852f042a))) (q (q (w 0x6fc07680f10c12 0x20f2076c277010a 0x16c2078c8730eea 0x93c36d42159732) (w 0x14ac10a87f3107e 0x30d4427423f8a5e 0x3c411f8883100e 0x3b41c2836f1372)) (q (w 0x107c65a40ed810a 0x3c65ef80550382 0x213c1f681ed085d 0x30b20e0c08510e6) (w 0x8fe2d887410d0e 0x93c121c41718c1 0x14ac11f8251907e 0x70604281c10a5e)))) (q (q (q (w 0x14ac10a808504a1 0xfb42bc42158a5e 0x8546988873109e 0x70408284650526) (w 0x3bc4dc80f10076 0xdbc1e882131c92 0x3b604284b301da 0x7f404880ef1475)) (q (w 0xe14426859303b2 0x1d3c4cd8da710be 0x22ec71384171776 0x20dc45288711102) (w 0x38c103857b01da 0x53406480810afe 0x141428084f909b2 0x164c2e340818f1e))) (q (q (w 0x93a071c8bb1c4e 0x3b60428a830442 0xdca078c3ed101d 0xd8c1b480850032) (w 0x1f40074019802a 0x3e041800e80fb 0x2aca041c5731999 0x15c45f741c18742)) (q (w 0x8562b88a9a840f 0x27d211fc00d04bd 0x2147804251810a 0x7160f681c484bf) (w 0xf7a137c3690739 0x39e469942858a52 0xb862238e86859f 0x116a113c571044d)))))) (q (q (q (q (q (w 0x5446b42ed9de2 0xb562ee82d48617 0xa3a173c3a905cd 0xe1c2a3428f8742) (w 0xd7e00c8af8865f 0x26e204bc1f7012d 0x176c10b439d810a 0xebe2bb844e842f)) (q (w 0x38a146c0110519 0x15cc72140e394be 0xf7e2b883f2876f 0x289a1f9c5bf1d69) (w 0x15cc02944058bae 0x101e20a8af480a7 0x139220fc5e7084d 0x179c10f44278aee))) (q (q (w 0x10ae3c788c8843f 0x35f2217c0cd11a1 0x7e415c443d8826 0x110623b81e48573) (w 0x1d3c369829b06d9 0xd9424585db143a 0x1472227c41307ca 0x11de2fd845b840a)) (q (w 0xdf42dd833f0b6d 0xcfe2fd83f90786 0x2eb4738801b013d 0x28fc64b44858786) (w 0x135e1f484c78822 0xae2272c3cb165d 0x265a15cc52b0bba 0x12c44cb45039b06)))) (q (q (q (w 0xf9420982168a0b 0x132e1f284ca8a3b 0x10f62098a470879 0x3182290c3670a95) (w 0x8e42518d510eb6 0x15fc2bd88a7114a 0x21da294c57d010a 0x7a297c87b09c6)) (q (w 0x1e1a274c4e909c6 0x13a6274889509ea 0x13a427984e71129 0x42c23c847289d3) (w 0x139425c800888e7 0x152e5d881428a8f 0xc422acc6a70b4d 0x53c07a457187da))) (q (q (w 0xf342b2859d029f 0xa722b2c4b706b6 0xf0c2ce429d8d62 0x1d245dd45798c0a) (w 0x165e0b088228b2b 0x24ea113c63b044d 0x6f22ccc39f09d2 0xfb462941bd825a)) (q (w 0x7dc3f8459b89d2 0x178c52245ad83de 0x214424889f08b5f 0x21122d8c86910d6) (w 0x21444f84a30b5e 0xc6407c45af8b3e 0xfb42f1894a81f3 0x225461c88968633))))) (q (q (q (q (w 0x22942d788a08b97 0xf740af82228b5f 0x24bc10c837107b2 0x1a0c345869b0d5e) (w 0x20a403a821d0cb2 0x57e3d487770fa2 0x21ea10cc0111009 0x3bc41b7415f82be)) (q (w 0x6b447087ee843b 0x18a470785e304c2 0x8843a087470d26 0x276401b854a8447) (w 0x214c3e887a90ff2 0x1a541b386ff0ce2 0x4b45df81bd0d22 0x15bc123844708d2))) (q (q (w 0x111c4918a7a837b 0x91e42688a5103e 0x321421d831d06f9 0x3b0c6cd431d809e) (w 0x1a4c0f281e30496 0xf6652f8d2b0e9e 0x34d40b08d431b15 0x164c77543dd9926)) (q (w 0x20bc75b82d28a97 0x1df440c42d39046 0x13743498847113e 0x35447668ed10e9e) (w 0x35545198e8c8ba3 0x17462e88d9b0496 0x177e44d85d5112d 0x2960bb80a5102d)))) (q (q (q (w 0x178e247812d08dd 0x16fc41985dd05a5 0xdec23342d39046 0x2f040918403128a) (w 0x8ec5e0812303ae 0xaf441d44039782 0xaf41d58ad488cf 0xbcc19685028bcf)) (q (w 0xabc25883c705ee 0x28745078a7e855f 0x167c2bd8a5e865b 0x48c3e081d28a07) (w 0xeac60141d583aa 0x8bc5c88bc28bdb 0x1e0c6cd84348bdf 0x15bc42287af0fb6))) (q (q (w 0x17d671388a4886b 0x1c6a2fcc57b115d 0x354407d45ff8af6 0x1e1207dc36f0bfe) (w 0xec403988070422 0x17e22ffc36d06ea 0xeac3f145f98baa 0x3ea306c0930c03)) (q (w 0x42c40540fb8afa 0x18ee2be8d508c4f 0x2e2a31fc3ab0be1 0x15dc41446458e7a) (w 0x24944f9465990ee 0x68a32fc9b70dba 0x1f120d1c8070752 0x13745f646698af6))))))))) (q (q (q (q (q (q (q (q (w 0x17fa338c8af116a 0x311c4e18705125e 0x129c25288610036 0x17fe44e8369010a) (w 0x377403981510189 0x24bc403837501e6 0x1c9c2cc87050762 0x311c107859b0df2)) (q (w 0xda404284bf10c2 0x229c44e84dd0846 0x31645a88af0bfe 0x17fc4538085126d) (w 0x12f441088b5115e 0x86c1b48149018a 0x3162e9850307da 0x162424c83af1071))) (q (q (w 0x11241c283cd1042 0x270c1d889b08847 0x201c2118861188e 0x21444e80c51c92) (w 0xfb445788b509ba 0x3161b485030292 0xdc441c80731a9d 0xe941b480851cce)) (q (w 0x126672488071106 0x22d44308c390a51 0x15fc4418369115e 0x3a0c2c488388b33) (w 0x1b3c4808599079a 0xda40a4857f0932 0x34c418583708933 0x3bb417d816d0afe)))) (q (q (q (w 0x1c2c492871514ba 0x229c410844b19ea 0x122424f84b30962 0x86c0a480c50932) (w 0x174c28183ed0b56 0x3ec2cf84dd0ce2 0x1fac3dc88af116a 0x2dfa062c369010a)) (q (w 0x11dc41c416d944a 0x22d426d8821075e 0xbee457889d0892 0x12f445389a310c1) (w 0x15fc44182fb094e 0x12240b6889d09b6 0x5b645788b501f6 0x21842be89a3114d))) (q (q (w 0x289444e84db0846 0x3ec0b6857f1106 0x228a0b6c8af116a 0x186a17dc57d011e) (w 0x15f4453844b0922 0xbec430857f1106 0x21445788b501f6 0x22ec1b4814902da)) (q (w 0x15fc2da40c5818a 0x22ec688820682db 0x262103c891116a 0x224445a88610afe) (w 0x367a04cc57d114e 0x15f44538099011e 0x2661b48149010a 0x23c430849102d9))))) (q (q (q (q (w 0x21445a88a71b3e 0x314103857d0292 0x367a062c8af06d2 0x526157889d0aee) (w 0x220c0738add17c9 0x5b6047857f10c2 0x19a0d1c1a31121 0x20e40d182351e46)) (q (w 0xd9c43083c70292 0x22441c3834d0822 0x201c0b6803d1042 0x3ec45a88af0896) (w 0x15f4453887316fe 0x5b626d82e08293 0x342c0b68f231139 0x20e20b6c8b5109e))) (q (q (w 0x367c146889d0aee 0x5b42fe82111e46 0x5b609c88af01f6 0x68e15e83a714b1) (w 0x39c56e816d10c2 0x3ec249857f1106 0x229c2258891116a 0x12440d1416d915e)) (q (w 0x218444180e715ba 0x5b4410808f0afe 0x15f4453844b0292 0x21cc45788b501f6) (w 0xc7c5bf41499122 0x22bc2be88b509ba 0x5b479182fc82db 0x22ec4488873116a)))) (q (q (q (w 0x5b606281491a22 0x1c2411881231b61 0xf0c2be8eab120e 0x3144398f2102da) (w 0x367c2bf80e68347 0x39d42be84b3114e 0x15cc041884f0c12 0x22d445d81a31072)) (q (w 0x21cc0b683c3115e 0xcfc45141a3818a 0x20e473a84b30afa 0x5b41e181a30bf6) (w 0x68c15080c510e6 0xc9405341a382da 0x17ec45486791d3e 0x314439820787f2))) (q (q (w 0xcfc52642af82da 0xabc170c3f90bf6 0x68c062887302da 0x38bc25e8860855f) (w 0x220c07388a7068a 0x112407d857f0afa 0x39d42448379113a 0x22bc041884f0c12)) (q (w 0xf0c41c88bb116a 0xabc062887302da 0xde46bb42fb8346 0xc7217ec2af0346) (w 0x14245fd804d081e 0xbf430483850356 0x22c2bf857d01ce 0x21cc0b683c305f6)))))) (q (q (q (q (q (w 0x39c49b40c5818a 0x15fc45380c51042 0x68c15783790afa 0x254a062c8af116a) (w 0x20840478ddb06f2 0x112c61c878b10c2 0x15f42bf88a71106 0x1d0450688af116a)) (q (w 0x2640a4416d818a 0x220c22588ca8133 0x22ec26e857f0a52 0x344444888af116a) (w 0x39c32041a390e6 0x15fc791889d0892 0x31439d88af0346 0x5b441c88bb0ae6))) (q (q (w 0x22445438aec81cf 0x22bc45a88bb10c2 0x39c06287430e46 0x2274224895281cf) (w 0x22d461c8aec8347 0x3143a08a0d115e 0x39d20d5c57f1106 0xe1430488210136)) (q (w 0x4144b581a28137 0x26c427822b1856 0x1c041e181ab10c2 0x22d406287410d0e) (w 0x20e445d8573115e 0x15fc44180e702da 0x190c22585288137 0x137406280e78e82)))) (q (q (q (w 0x22ec2b988af116a 0x26c13b816d1072 0xf4c73a409b8afe 0x26473785d3100e) (w 0x12c436288910292 0x23c4108537113a 0x20e404d81ab10c2 0x1d0438086d302da)) (q (w 0x23e45a88af018a 0x174204cc5811b8d 0x8ac418857d1d56 0xfb44238d551822) (w 0x222445685f91c92 0x2141b780fb0962 0x15f42d7409b86d2 0x171c3a6873d1742))) (q (q (w 0x223c7248a5f0b26 0x2141b280fb0962 0x316047809b06d2 0x13741f680e71489) (w 0xdbc04d80c50baa 0xda40428365011e 0x13741ef887a8137 0x368c202874d0afe)) (q (w 0x176c1b480850962 0x1adc45240c586de 0xf942be80c5115a 0x21404d85db0826) (w 0x23c1b7836906ca 0x21ac26e82b48137 0x3ec791808510e2 0x2192062c08f06de))))) (q (q (q (q (w 0x13742e040e79e46 0x3ec042886b107a 0x39240478f2306de 0x23e25880c501ce) (w 0x26c0478f2310e1 0x26e40e894e811f 0x20a41ae88090bb2 0x3162df8823105e)) (q (w 0x9c2073cb43129d 0x1f443d4881107da 0x3d20a4c8630eee 0x5b601e857d0afe) (w 0xd6c30284b7079a 0x16419d8cb68347 0x5fc26a41ab9376 0xc0427f853d0a9e))) (q (q (w 0x10820bfccb71e4e 0x5fc157c05900aa 0x2dc05c8cad0886 0xa8c15581ab083a) (w 0xf342ce835b0af6 0x12dc2bf857d0346 0x2dc129417f8c0a 0x16741ad817f0702)) (q (w 0x68c1e684b70c0a 0x2c8c1b083c8816f 0x32dc0d5c52502ff 0x108400680550ed6) (w 0x15fc5408ee104ee 0x21472a857b0afa 0x110c19c840f016e 0x16740d182530172)))) (q (q (q (w 0x18141ad83cd096e 0xc9c75e425398a2 0x6ac0cc42ab809a 0x9dc2108055196e) (w 0x2b3202ac40f010a 0xadc32b8055001a 0x14f202ac0491d7a 0x13e41578cb71e4e)) (q (w 0x3bc75e844300aa 0x15f42bf840d0092 0x39541ad80110af6 0xf3425b86050346) (w 0xada02ac253016e 0x31fc14586250a36 0x3a40778adb083a 0x1544b9843b0172))) (q (q (w 0x12dc302859d06b6 0x94c05b81a3079a 0x1341928ebc80ab 0x18141ad825300aa) (w 0x15fc5ed4055896e 0x2b6c05bc3cd0afa 0x10ec06b80b90333 0xf342ce8323199e)) (q (w 0x15f41ee40d78096 0xff41fb8a5f010a 0x2f3c05c836f088a 0x15ec06b82f7007a) (w 0x35e1e6859d00aa 0x35fa0d1c3cd0331 0x1d34169873d0ae6 0x103c2ce8ee11a56))))))) (q (q (q (q (q (q (w 0x6ae2a58a5f07c6 0x133c16985730ba1 0xf340d542539dc2 0x2d1a0d5c0550af6) (w 0xabe0b0817f0bba 0x21413b838b05a6 0x6ac2bf83f91dc2 0x103c1e6859d0af6)) (q (w 0x11142be805506de 0x68c01e8bcf0172 0x2e606b83cd0b3a 0x68e52f82530a95) (w 0x68c1fc838b0595 0xcec07a8e5506de 0x15f405b857f0666 0x3bf417b82f50516))) (q (q (w 0x2e421d844307c6 0x167402a857b01ae 0x4b43ad40b9879a 0x52c0bf827f022e) (w 0x3ec59180d794da 0x2cb43f38277010a 0x7ac5e583f907fe 0x3b842bf80550172)) (q (w 0x15ec1e6859d1caa 0x111477e819881eb 0xf342ce80f50876 0x5fe047851881eb) (w 0x2040cccd2107b9 0x15ec07a8a5f02fe 0x1541b78e550172 0x126024840c8173)))) (q (q (q (w 0xf340b6857d0171 0x148c18081848173 0x3abc20640f58a32 0xd5407a8f230192) (w 0xa8416540f5869e 0x3d62be80f5040e 0x8c0938b7103ad 0x2f2c00682a50546)) (q (w 0xadc4d6852282db 0x3d4204814d01ba 0x2f2c1aa857b02da 0x88c10640f58afa) (w 0x2c464981cf03fe 0x2dc459183f914be 0x15ec011812703ae 0x345e583e309b2))) (q (q (w 0x3243f3851e8047 0xbcc02080231d96 0x15f473e857f01ea 0xf342ce81eb00aa) (w 0x2f2c01e80b9069e 0x224c28988148047 0x236447487231b76 0x2d40ff82230d2a)) (q (w 0x6dc52f8c93039e 0x10626c80b11646 0x23140208f2304b9 0x8c2be8e7d0afe) (w 0x16740f580550af6 0x2e41aa8341079a 0xb64422402389b2 0x9dc16981610bba))))) (q (q (q (q (w 0xdbc79180c9010a 0x9dc06b404180aa 0x15fc07d82e1010a 0xaba06bc57b1646) (w 0x10fc0428277081e 0x23445e580ef03be 0x15ec1b780d701ba 0x66207ac2d30afe)) (q (w 0x3b8402080f514be 0x7ac2bd857d0afe 0xdbc1e6859d1caa 0x1522011c0550046) (w 0x105c51440418b2a 0x20fa07ac81101e2 0x2d0c07a41278292 0x237a07ac5730456))) (q (q (w 0x3d440588451646 0x49c5dd874f0d26 0x29440a40f594be 0x2c40ff8bbb1686) (w 0x16740f580f51e46 0x297c1e6857f0afa 0xf62052c57b00aa 0x2c476784170126)) (q (w 0x3d602a857b1e46 0x3ba4105857f0779 0x105c5dd874f1336 0x1542bd8a5f0afe) (w 0x3d413b811b0416 0x7ac05282d30416 0xf342bf857d0b3a 0x2962bd805514be)))) (q (q (q (w 0x22040d684930081 0x294426881f114a 0x15fc2be80b90682 0x29602a857b14be) (w 0xbcc5a18bcf18b9 0x205c5db894f08c2 0x2f642678d9b10f2 0x18ec2fa8b470a56)) (q (w 0xd3c2ce80a50a4a 0x15fc2be80230172 0x1542bd8a5f079a 0x15ec649805506de) (w 0x1af2052c57d00aa 0x236c0a5874f0a4a 0x60c042827706c2 0x2a2c1ff83f901ae))) (q (q (w 0x16dc2dc8b231dc2 0x15fc0528e9f0716 0x2e41aa80230afa 0xf342bd859d03d6) (w 0xcdc180402380aa 0x6a052c4d109aa 0x334222878505d6 0x33440c4804f01a2)) (q (w 0x84407982870506 0x18d407c40b99c92 0x1f41bf40cd8bf6 0x35e0428a1e81a3) (w 0x342a07ac07f1a9d 0x29208dc5e50022 0xab4152805900b6 0x1660ce8461176e)))))) (q (q (q (q (q (w 0x3c7202dce4d0a02 0x2b74590809d043e 0x39ac774839307ca 0x1a4c4cd86f712a2) (w 0x1d3c3a9891f0ca6 0x9dc56e83510a72 0x150c59184fb19aa 0x74a04ec7c50236)) (q (w 0x49e10285fd062a 0x16c266857f0139 0x8f409382a10962 0x16e25886fb000e) (w 0x7446a2858d0b75 0x1bec003823d00b6 0x24fc08d405b8962 0x8a04ecb8d0ba6))) (q (q (w 0xf4c04e8e490bf6 0x23fc011409d8962 0x21f2011c4b10bf6 0x49e40d88030be2) (w 0x204c3fd85f110e9 0x2b7466a81270bb6 0x2745c6857f04ee 0x8c02d80850f8a)) (q (w 0x27630a886480b7 0x1b4c1d080190c15 0x2d8c4db41278e9e 0x2a141d082930852) (w 0xab415280a48293 0x164231414b8e62 0x12c4047857d0192 0x14ec267405980b6)))) (q (q (q (w 0x5b60d68732829b 0x205c078852b1931 0x5b6042822102da 0x202c4228b4716a5) (w 0x21b4322869082ff 0x5fc110816d1c1e 0x5742a181cf1646 0x37e20b6ca5f0f8a)) (q (w 0x1a4c39e84a31716 0x1d3c3a682211932 0x73c59188cf02fe 0x5b426985250a86) (w 0x297c04287c5176e 0xbd41e68c488313 0x149419d83311932 0x2b743154199810a))) (q (q (w 0xbd41e683bb1892 0x664269890b0656 0x5b40e78b2302fe 0xf452f80850f8a) (w 0x12c42308189055a 0x1642a1805b0192 0x2e5443d416d8afa 0x149c522886b1002)) (q (w 0x21aa0bfc0850496 0x3b455c418987da 0x3ba40bf8189010a 0x1d3c4cd874d0e7a) (w 0x16c52f80591ac2 0x149a076c16d0f8a 0x291443d417f991a 0x1d3439e841707da))))) (q (q (q (q (w 0x3b432a85350b8e 0x1f140b6863b010a 0x16c52f805902fe 0x20141d285f281db) (w 0x297c07688711102 0x5b431d805b00b2 0x21f202cc57f0f8a 0x3b640188491c0e)) (q (w 0x52e231814b08c1 0x1bc14982bb1735 0x266c6ff875d1576 0x24b41d2874f0da6) (w 0x21c44408805115a 0x3240a5416d9166 0x13a0a5c57d0962 0xab4152866701ea))) (q (q (w 0x32423184610246 0x12c41028bd50afa 0x22b207ac0590296 0x9ac40f88b3126e) (w 0x15fc2be82770472 0x3d402d80850f8a 0x5fe04281608297 0x31d441483ed0485)) (q (w 0x15fc0b6817f104e 0x1f1431d84b1010a 0x16c07a808f007a 0x295c3c5414b8296) (w 0x22044528417172a 0x22cc43888ad100a 0x3a74688416d903e 0xf342c4417f8ba6)))) (q (q (q (w 0x337c5228d708313 0x1d3c3a6899b0e7a 0x5b466a80851b46 0x62456e806f04ee) (w 0x8142bf857d02fe 0x16407a808f0296 0x16e3e284b100b6 0x23e10285fd0519)) (q (w 0x97c43885f710cd 0x1d3c369808506e2 0x1bc13b874d0e7a 0x5b63a789d28297) (w 0x2c43e28d110f99 0x52c51a417f95ba 0xe8456e8d111ac6 0x52e74b80b119d6))) (q (q (w 0x2fc3a780910dbd 0x1cc6a7827913a6 0xdbc1e9859d0296 0x2b741d0817f036e) (w 0x3a5c67580b104ee 0x23c688857f0afa 0x52e102805b0f8a 0x10120bfc41319d5)) (q (w 0xa6c3a74199810a 0x22b44528135133a 0x34140cc889b1166 0x3a5c6888489010a) (w 0x23c0bf806f19d6 0x1f1402d814b094a 0x2ccc08480008333 0x1b9c3918d5307c2)))))))) (q (q (q (q (q (w 0x1d343a887010536 0x17d409a83650e9e 0x207c44d88b3114a 0x5dc0cd41098f22) (w 0x85448488d68347 0x1d343a8873d0e46 0x1eb43bf852b0b8a 0x68c3ec8893102a)) (q (w 0x664260810906de 0x3a5c675806f02fe 0x1224252808f1a22 0x16c04287c50296) (w 0x13ac48885a2811f 0x89a084c5d502ee 0xe2437681090fb2 0x1d34380899b0e7a))) (q (q (w 0x17544e98aff0e9e 0x22942fa8e988297 0x2c41b7814b1136 0x2c420b87c5049a) (w 0x62414682771d2e 0x23c2bf86090afa 0x16c04287c5040a 0x52e20b80b0811f)) (q (w 0x1f140478a5f1815 0x21464c417f80b6 0x23c29583ed03fe 0x66c02d8e970f8a) (w 0x2f9c6eb417f82fe 0x5fc1b7419989e6 0x1ff45ca887682ff 0x14d42e341a38ef2)))) (q (q (q (w 0x105c77441ab8b8a 0x15f40bf41cf907e 0x74e70f8d4082ff 0x7920ebc6650221) (w 0x1ad415f420d93a2 0x26dc1838afb053e 0x134024421f87c2 0x1c6436d87d08093)) (q (w 0x12ac38b857f1c92 0x1ba422387d909ee 0x1f842be82d11742 0x1fac39a85d50f8e) (w 0x16ac02280430af6 0xfb44af82250ae6 0x1faa111c3650e7a 0x1f542eb82278af6))) (q (q (w 0xfb44af8223047b 0x96a111c7e50e7a 0x1ba2121c2bd0a5a 0x7c43dd425387b6) (w 0x96a12ec48504b7 0x175c03b8bad0796 0x15ec3f5825d0faa 0x12cc51e425b8ae6)) (q (w 0x5dc2ea87d9183e 0x15f42bd82d10fd6 0x96c3f081ef0f7e 0x15cc0e481cd020a) (w 0x10c4bb873d044a 0x88c3e787e5008a 0x1eec1e5837e84bb 0x3224113427983e2))))) (q (q (q (w 0x241408284630966 0x13ac1f187d904f2 0x15cc60f85a709b2 0x1f944bb873d044a) (w 0x9e63f082230f9e 0x9e4143c5d5044d 0x97403987e50fc2 0xf2c1e38ed284bb)) (q (w 0x2eb425c820f0376 0x2d41d589d084f3 0x1f443dd82270126 0x3c8c2bf84e50f96) (w 0x1efc08587d90956 0x96c482810504f2 0x17c030897704ba 0x2d611187cf0fca))) (q (q (w 0x96e539894f0fa1 0x247c12d80730389 0x1cd413283e30d4a 0x8942b985d90492) (w 0x1f9403180610e7a 0x2d43e382230f9e 0x75a05ac7e5044e 0x5c1b786370d46)) (w 0x15cc0e481cd03f2 0x35e40418050802f 0x17642b981c30272 0x838222))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,477423346976653316),(1,905329640121639065),(2,7140032166950541166286823842578464),(3,9335174023511820042396),(4,9187437925391297478809),(5,22747295633483000631427796039807103813679098044566),(7,959373385405841557),(8,16980582641),(9,7261682058730594373428476784730152),(11,517280377865751996583647366336827778826256),(12,1531272257656758277),(13,13423149193),(14,8855013685959661625385),(15,125351037075500),(16,6896831388970025237053878909345862),(17,9335174023513430892712),(22,131954281685163),(23,636377653938227529931797471385),(24,8560262138230789955653),(25,77380587480732194064212121),(26,1144045712696983711),(28,34154958601973392925048836),(30,11275534473),(31,13423018121),(32,316951037621289728648285913136),(35,277331515939669825595971338244),(36,138553297895597),(39,13691617436),(40,163834346430501),(41,21104029895236941464728431009365803012),(42,9187564039926101573800),(43,2109625644050017477236016997277734),(44,628948804444712786571856183464),(45,76775977105067478829572264),(46,841868748213782635218079629394),(51,2821383228733041899713414140845285465445015655),(52,105565197107257),(53,14093884498193632993367),(54,616566986126437288467179774121),(55,138553499222109),(56,106663500759188),(59,8264898020136545321013),(60,151738241974293),(61,1026943874570682461),(62,959373384130699413),(63,873797844385112213),(64,1121526615115612389),(65,4237547252823878094469093176217077238173360165),(66,1736821),(69,1013428677709832349),(70,945862965659049165424297771102),(71,628948804444636219330339971240),(74,152837887819799),(75,883924250735691821178417348633),(76,886435798775245869227705221206),(77,38690312164581450352885801),(78,4543789653634498269763649038680146),(79,75263934278731319051755656),(82,1062978718367498410),(83,139101912670389),(84,103668635911126749116792840),(85,3800421132488285691929),(87,1481740908763996233),(88,76776087785532471916544086),(89,117659824447540),(90,229256563433489),(91,75264192573685146551132296),(92,42540407648899577765204099463430602905),(93,72544183289048720355262546),(96,1139539913106227261),(98,4665484105211779266308825221103668),(100,9187546031027096690856),(102,9335174026812234408104),(104,8117540287062723543193),(105,38690312164581451896528958),(106,7969853728537095381128),(107,15385539390971902132289),(110,1153060608600187068),(113,115461787854225591015276647),(114,316950433269051373079478550602),(115,316951038063907982183730946089),(118,11438062307271121240176),(120,954855488368648232),(122,628948804444739817516207513768),(123,579425457818976429519363784728),(124,77380587629363079415496872),(125,136905305702511),(127,564561109813410781161377669144),(128,15436439719),(129,1031423831880024227),(131,9335174025162698072217),(132,7707939640685355256608137098862677),(134,1245208),(135,22971509232241996432801796),(136,1315106069726691365),(137,127247855193571431037976658),(139,1144006670704893992),(140,1062977070777606307),(141,1144051209583722625),(146,810742502202319010),(147,63639386694249442605688002853971861510),(148,38387674854287124984266817),(151,4746653364354816442009974479700006),(152,93096586224201683316998180),(153,9445872513349985247413),(154,945862966101816062488135827553),(155,126455515504802),(157,435612607533096897602759495174307313000487),(163,228704928849945),(164,32156849911531383942890506772546369451397944631381),(165,628949711139082009940329488479),(166,76775645045663053291045066),(167,2854811205668291348842601099749053239341228184),(169,188022998622233),(171,70126183868677649702600840),(172,41377109999037996752905982617736036521),(175,318539855938006605647274948282851925671961),(176,8855193830495250972725),(178,1121522215592468649),(180,1387172460663054341),(182,230906032808030),(183,114859537995197540760797229),(186,69787045954232404243156014271750520836),(187,572025879736934501),(190,15385638526245709709394),(191,628949711471168430466410127528),(192,125355802558629),(194,130857655943341),(196,9187523507529455247541),(198,4280086022947833430038),(200,1152961089709998097),(201,42540346781867655928599427993873162437),(202,230905965559902),(203,77379997207428838781845688),(204,2596457949339921305842995207774285),(205,1884262),(206,129758144315557),(207,5152356033651359762373089483030652),(209,103371570256202297657557077),(211,76775644937546421503000660),(213,14094276348196061962350),(215,342312607295864836),(216,504438345926279174),(218,93700016026268875944099862),(219,76776087785532471916036120),(222,35560905745538784646266882666705387561),(223,5152326320067512059392361006891092),(224,38388006945224995593953350),(231,103371053738383026445869120),(233,4868342863567477315163644278587484),(234,8449581680388824539284),(236,4722938491703730282518),(237,188421),(239,972894630185246873),(244,170432825442326),(254,623986465153411259967189516350),(255,76171182108830290097987648),(256,1135024762365378655),(257,1135030265761988703),(259,1139547610023633077),(262,26598434238012477017341960),(266,14020102025498623385677),(267,314470925933356883129806790729),(268,1121528808567963672),(270,1121520013616029808),(271,31608786473561381149676928852361945277752964325380),(275,16711139345),(276,11693429353877125685711003551827508015396932337668),(278,96718677764131257546375213),(281,9298122889031645651030),(284,9372081028507381014630),(286,1121519461175631889),(287,9187509989583680250019),(288,76170481055981100793766041),(289,21103664908435791838255676366510432264),(291,623991300118765896945674027109),(295,1135023667215573056),(296,14020480327867322695777),(297,229255959822429),(300,287233222680728990116498522137),(303,841866934456118285616611524628),(308,58490575604183887243813445537062649942),(309,131950053417085),(310,9298185943824139460677),(311,1121519462718840917),(312,2576175532481275655489400267128836),(313,115461713896086117695733822),(315,14363033683),(316,9187564033328494747812),(318,12618144951954360148038),(319,4280086022948236230694),(322,38387564218865824484016169),(323,1121467234104778769),(327,38690312137559854132281406),(330,102763306749625409194270793),(331,995414279200546964),(334,1747442839941873733),(336,1139547610292166837),(339,623994324130717186656441008325),(341,633898146455031142237976658088),(345,954875284611965122),(348,4685981958109330317353),(352,1067474072463122637),(353,210565000003606),(354,76776087713466079369166972),(355,572010484829003801),(356,1135030265761734742),(359,76775644946553620757717078),(360,126450682921004),(361,72544035543941752653078580),(362,4685981958109330341926),(365,99139812883294132015538193),(366,96720005997258559044681776),(367,11437990237579770593367),(368,626472924366164552817898594484),(369,579410346246069115418156089396),(371,316941969976562749241985073177),(372,77379849651506592546889925),(374,616566985240916999089662795929),(375,1135030266232348828),(376,623997043697212405267184165000),(383,38388006967746292936794185),(386,1513271052884074568),(390,35062464754049442462212166),(391,9187564042126131470489),(392,69288605738238079353636374296209178628),(395,116561857282245),(396,14020088509751938949185),(397,140754468577483),(398,77379554490087315307069596),(400,38690312209626244464697417),(404,38690312209626244397473817),(406,38690312209626245337112614),(407,846820507485210177518680334418),(410,14966939845),(415,1139547610023633089),(417,106390194929471083827011657),(421,1513271052884082760),(425,8707921676262058655912),(427,1031445823857598628),(430,1144019870548484148),(431,841829755743873562462625898567),(432,1042415034725498120349940613202),(437,1008889885857620021),(439,1966192),(443,1720445434923434049),(450,1121520015763841193),(458,4868357730335917248893800699117652),(460,72241877984116177035141256),(461,3468379745759724576793),(462,628938225310606839655342899252),(471,32644834507279763241345065),(474,1121515618521759768),(475,2576175534295291628259642752155652),(478,39881505357658732152684678414357643329),(479,1720445434923327575),(487,77379554481075717200683161),(491,1135032464785186902),(495,1032512118910730112995267633237),(504,106390158108042179646234701),(505,39881505303163981469161421824691241020),(506,9371999958216127406176),(513,1139536614638919861),(515,1873567822253924439),(517,66801121486520940615868564),(524,1135028616360984765),(525,38690312223137044219224126),(526,9187564039926101622920),(527,500948818359182252274793814245861390483504),(530,2109625644049796111800783270649881),(531,69288605738235359713322628352565100548),(533,8671014675665416265884),(535,1139541013624758421),(536,106389641527147772022104089),(537,1153060608600244453),(538,569510451196652429411501908009),(540,616566985757479875799370072233),(542,4868347815327634456669349101633568),(544,11437445250892131926038),(551,2576153255908831240374430447886421),(554,1603406818918072325),(556,56660919495866032511736614890447765510),(557,633901773859764867319740244149),(558,9445872504553489268917),(563,7379562377242963664960),(567,21270224056100979466453078289986748420),(569,294039357986963527602289981244289690443782),(571,626472924366164552817898430645),(572,126038486647588286246592553),(577,14130629346660748673046),(578,9187564039926906888345),(579,314474551308664978344769536004),(589,9445602263833815285823),(590,633897842784581568847280406688),(592,1139541013222105237),(593,1135033564162474077),(596,38386641791568705176674326),(598,132506520756425),(599,1085497267937779881),(602,3800421132487480385561),(611,316943783475995156925146275872),(612,628938224572683018115786358836),(613,38689795655752885721538633),(614,9335174023511820116121),(619,316950432789386484268258631712),(623,238052790698006),(624,1720444884228096065),(626,9187564043775197585561),(628,128658162294893),(630,9187564022331767832712),(638,9298244510966770606236),(641,1121528261496545405),(642,1121526064957006025),(643,1121528814138859684),(644,9445854485755859476633),(645,3468379744109853155353),(648,5152356025791054259347897631572050),(653,132507057823900),(654,4685981958111478063177),(656,4169401060405587484697),(663,8634103164867244302422),(666,963875881897156671),(672,3481929),(673,105564391800889),(674,75264081893223450790871197),(675,75264524561030878875525273),(677,628949711139081990146838823036),(681,5111736737223203133556803222077522),(682,72846525401904322818277536),(684,2596457949339478421835846236176416),(685,1032474032766629199047190478852),(688,9445818463006825767088),(690,42540346781867051244283645901013516440),(694,237502297030738),(696,8458081755156015528082137814188036),(698,16040681669),(700,9187564043776003055800),(705,4722938500501367087126),(706,2231322579063163345058536771600422),(708,9187523507530461880501),(709,116561118126144),(713,1144052856703123519),(715,594269253937908575802070302784),(720,319426918142550820120454406217),(724,76473745627645823399035049),(726,98966247514153),(728,7261696920056801907921662566604884),(741,886437612311612258420926373961),(742,314470019275912684101796798537),(751,9298240002413166583908),(752,309520072839573508968824971337),(753,2596462897170958790081918313562116),(754,1144052858851164289),(755,12618036868861838041113),(757,4686035992510107918361),(758,12618144960200697258009),(759,7708078259142072991507840686792749),(760,38386863157014935160299545),(762,9372081028507380973679),(768,38690312092516159733309462),(769,139103590686913),(773,521333855799291433825796119379737489489924),(774,4722938487855976529945),(775,3800475159739217780742),(776,26105397252),(777,118761550749717),(779,26642268164),(780,26910703620),(781,35062907520951454840578121),(782,22971951954095916298928132),(783,27447656454),(784,15237479035876762239014),(785,1720445434923302977),(787,7084306384571498668069),(788,3547457),(789,4686036008453630820417),(790,139103993340097),(791,1747438439814529028),(792,1769956437951381508),(793,1783467236833492996),(795,1823999633479827460),(796,233104250519634),(798,1073790980),(799,38386863152508586149879833),(800,227056936566866),(801,231454983077970),(804,3252501),(805,13208440772759567261737),(806,31133566511759140512743497),(810,963886877013434452),(812,1026938374865199190),(813,22971546112217694292983812),(814,96718751479049958212435993),(815,287230502265566441726429151300),(817,39881505392317424999251759853202014293),(819,112163139592373),(820,2039934),(823,3449129),(825,3547433),(826,72846082657525256110481568),(830,235303273775186),(831,316951038064038611315023642686),(835,3449141),(836,959370087072440473),(838,3547445),(841,3449143),(844,3547447),(846,3416379),(849,14020088508101866037301),(853,35062464699988652465618964),(859,38690312223139243376754770),(863,8412562075508719050920),(864,35062464727027294606508054),(868,69827377766453),(873,3449173),(876,1153058407294771353),(877,4685887373722404691993),(881,3514711),(883,3416411),(884,229255959822418),(885,911162559152462536124746473552),(887,31133566520768538924982345),(891,3514721),(895,3416421),(896,3449189),(899,106691983639995675218427924),(903,3481959),(906,3416427),(913,3481969),(916,1121513417821560985),(917,38388006922709195003633705),(922,14020097521897586565173),(924,11363757354887600840745),(926,3416445),(927,76171182144862937824198858),(933,114856365389405693213024348),(941,1035945570563047519),(945,38690312223140892308553790),(956,1026938371308290143),(962,75263934175139728844816520),(963,128649974612012),(965,1612350796187099177),(966,2031632),(970,1396163717401845785),(971,38388006850642804872822837),(972,767592345413739787173973622840),(973,940906974040169004262061146172),(994,2080894),(998,38690312124049605140299801),(1001,106389641527147772961693761),(1009,4722938488406671867926),(1011,1153060608197533884),(1038,1724935286292938793),(1061,11363716802700013641748),(1079,3813548622128664881396347023540297),(1108,1121520017039073476),(1109,846815067319021911687327006790),(1116,4624919292049842893310766252441653),(1118,11438017259177534865495),(1119,1013428677709635732),(1120,1035937876733141093),(1121,1071986469458452675),(1124,8707908163812835369116),(1125,38690238400129203314548821),(1127,210015311880302),(1128,139104127639708),(1129,3383607),(1131,342297762009759748),(1135,1396172513494892585),(1141,14020097521898660306997),(1142,38690312223134294970351681),(1144,1085495068914385052),(1146,1121526064956743849),(1148,1396185709312221209),(1149,107598235323386772274618404),(1152,3383655),(1153,2353017036685220860471322213646356),(1154,1387177408465379364),(1155,8449622214436684398748),(1158,1544804498559189054),(1159,9445872506202421362892),(1161,8486529212276762550358),(1163,170981843550290),(1164,13134604255219493412869),(1165,14020102025498824810556),(1166,995412079304810690),(1167,3383679),(1170,3416405),(1172,2793781),(1173,2109620692289786548737523050905636),(1175,3514709),(1176,139101912703165),(1177,6896328775943756378828550348783620),(1178,38690238400108309841879060),(1179,4280153590689293811753),(1182,316950432973880953750279594057),(1186,139104127590556),(1188,257517220538489256133364318233),(1190,4722929492202600701972),(1191,1720445434923245630),(1193,231454983077975),(1195,11363716802699745206292),(1198,188570002571286),(1199,1711438235534327861),(1202,990910679573176521),(1203,1013428677710029001),(1204,13208440772759499882534),(1206,4722938500499622002726),(1207,12544348973408069525572),(1210,89464348038151441681293320),(1211,3416373),(1212,2629941),(1213,3383639),(1214,75264081893227301833113762),(1215,42207857174374745554707735771314045013),(1216,1589841045729689694),(1217,2353014560199572512202043200667656),(1219,13208337187768912887846),(1220,7261726628803765668717177940533286),(1221,886441238941497161264317399110),(1229,3449175),(1230,2596462901100410515782318479360068),(1231,1153060607593291957),(1234,12987079853770187407440),(1235,12544348973408136634373),(1239,108202919607636519910301769),(1241,316951037252296291032754626622),(1243,12617996333166656921670),(1246,1720444883154165825),(1247,287230502265566441726429151252),(1249,13134590746069744394313),(1251,1616862092597116990),(1253,1540284404780949526),(1255,101167216762901),(1257,210015311880286),(1258,1032497610030007306369725431909),(1263,911162558709727166457323462729),(1266,38690312182605197462782014),(1268,14020102025498824900705),(1269,102762974726248130534875156),(1271,3468379745758248083481),(1273,102762974726248130534875204),(1277,12617996333166656897049),(1280,35062464754049442462187545),(1281,316951037768877191486149017662),(1282,2810167),(1283,210015244632158),(1284,76171182108830290634858568),(1286,3449191),(1289,9187564034978299257016),(1290,871548477452536443168008888393),(1291,871548477452536443168008872009),(1292,13208364209916567371817),(1293,1387155418031357977),(1294,14093889002892973367383),(1296,1139547610761928924),(1297,13208377722364784074822),(1300,316951038064038611314084118588),(1302,11437553318590282858500),(1314,114852675792886373922201692),(1316,1396185707835752486),(1317,1139534415548391612),(1320,106390195001530327400898633),(1322,1616862643493912670),(1325,129758144053359),(1327,1144052859924906113),(1329,4686035995257544810518),(1330,14020102025498220863580),(1332,35062464754049442462187590),(1334,128658297356387),(1335,1053965466496483421),(1336,1753174),(1342,14020088499305169035317),(1349,139103322218668),(1351,3210116308882675900441),(1352,12617964804669790797849),(1353,1080990367829262441),(1354,1396149973103542276),(1358,72846562326919315621159088),(1360,1396151622773940246),(1363,963886878691065879),(1364,871548476862227120910104010777),(1367,11363865449525263401013),(1368,1026937270186041428),(1370,28413003779752412531965977),(1371,9445818464106941358256),(1374,255046176938117856474744537141),(1383,1085498367852232860),(1390,139653010866271),(1391,35186586877958),(1396,248),(1397,1878064823200948306),(1400,871548477452536443168008773657),(1402,228707009552478),(1405,454917993022414852),(1407,4722938503800573116498),(1408,14020102025498623123501),(1409,4665508844667796271006966975545426),(1410,188574835138654),(1411,1008922878186037335),(1412,1153060608600146113),(1413,3689691127900639641604),(1414,1474612),(1415,8855473106448706035808),(1416,1376296),(1417,1572928),(1419,1720445434923458667),(1421,1139547610694721729),(1425,17047224383),(1426,11363716799950764711972),(1427,9445872505653202559200),(1432,4868347821979383034426240678101086),(1438,421971239011985213912505286237561066405892),(1441,14130777986338031837225),(1443,8855473088856519991360),(1444,6491133682922640494973756876693549),(1445,7221379648655480272054603433189412),(1449,38690312196115443837501481),(1453,8855473082259450224692),(1455,1835104),(1458,1139539913710731452),(1460,1031445275444158659),(1462,1031445275444158665),(1463,107598678054253388684927012),(1465,16710811655),(1466,1878071421746978869),(1468,1031432079156879533),(1470,1531292598688981012),(1473,1085496718383685828),(1474,12618253041644019048533),(1477,1711438235534270524),(1482,1540282755446382617),(1483,7261949422343466637974875094573129),(1486,13208364209366677250121),(1488,1878064823469400146),(1489,1139534415280119956),(1490,13577380161132323209233),(1493,1540300897455366166),(1494,1121528812863496361),(1495,9187564039926101582008),(1499,13826089157),(1501,1720445434923434071),(1504,139103053717676),(1505,11363640238757300838436),(1509,15906611389),(1510,2231322579063310946032724212260889),(1512,11438017276772405805152),(1513,1067465274222354596),(1514,1044961019980849315),(1515,77380144857966264442167465),(1518,990910679572979865),(1520,4722938503800573059134),(1521,35062464722520944857776153),(1532,13134644789265474297892),(1534,9187383869000824176793),(1535,7768737351592544291240277195792466),(1536,129757943210053),(1538,11363757335096391540756),(1542,13208364209916567396390),(1544,316951038064038611313949655100),(1547,14020097521898190544941),(1550,1396185707835727910),(1551,1711438235534458933),(1552,959366237774971033),(1553,1387155418501259289),(1555,114852638899398226167472220),(1559,9187451432341821792308),(1560,878300894927847589),(1561,846827762958868537010020950038),(1563,14093889002892570714174),(1566,4764860420),(1573,93699573304411104028901398),(1574,1080973868778971237),(1575,12987084341975980875856),(1580,38387674912839418302316606),(1582,76776087785532471916265524),(1583,38388006981259840396689473),(1584,316951038064038611315023659100),(1590,521354461673102681211803563354076734292076),(1591,10773362438398252736549),(1595,13208332681418627399721),(1600,14093884491596563202113),(1601,103366958043230825345597513),(1602,123709890928812),(1605,1035951070872600615),(1611,1540287703919812681),(1612,4686036008454704562241),(1614,1153060609002799285),(1622,1013427025690697876),(1632,9445872506752512786625),(1633,2576175530970118380962317705723908),(1636,9298122893429356421191),(1640,138552223965364),(1641,977397681399308482),(1642,1008923978503487577),(1648,5152326321277027976619380179796062),(1651,1121499673456353444),(1653,76776087785532471916626016),(1655,7261682063567330876760837795414116),(1656,1053968770869780564),(1659,886437612311621326649788104756),(1660,5152356031837970825745978564083806),(1661,9371954894725687779380),(1662,5152326321277028228868244218740788),(1664,1873567822254030913),(1666,1135039063198040173),(1668,5111761502069724842976653639385182),(1672,1144052859925168257),(1677,1008923978503880793),(1678,9298212981914779746415),(1679,8634112159972005371968),(1680,138553767395445),(1682,41875428520589206731485918676185235518),(1684,945856920660845021241767624766),(1685,945862965659049147832111980638),(1686,1878069770667597906),(1692,9187514502527881388168),(1693,17047347391),(1697,105565196886077),(1699,42207857213993058347730278411997265972),(1702,93701049143016197159092286),(1703,1121502422705283220),(1708,75263934269720269157507208),(1710,14020102025498623516725),(1711,1144046262788341919),(1714,6937153604574684619672273482842194),(1715,93700237486283552082018360),(1718,1387207649061699589),(1722,1013427025690730649),(1726,115461271246285942771671134),(1730,93095774639526633083830374),(1734,886419475988816397047572480052),(1736,38690312209626241310179353),(1737,594280738733194927973436743805),(1741,1035933475935141951),(1745,115461271264321232002080862),(1747,12618036868861838139465),(1748,7822230227551531991077),(1750,900803494331211861),(1752,1121502422705283236),(1753,1121517267789979801),(1754,11438017263578266271816),(1767,1414199006632255530),(1770,107599010113662765448470569),(1774,77379554359467530467483801),(1775,72846082585455016682102953),(1778,215426352508498188553651798041),(1782,76171182099814290387951700),(1783,101167217778845),(1784,940902136786913681941151350876),(1787,99140403674553777119756305),(1794,1035953270701187124),(1795,170430141308953),(1796,896341132478321409053808050250),(1797,93700385060214147364929592),(1800,1396138427023564822),(1801,35062649239501278592679977),(1802,623991300930566788764257976418),(1803,9371999958215322099796),(1804,9371999958214516793416),(1805,9371999949412451016790),(1807,209465556066398),(1810,9372026978706796634212),(1812,126456656355490),(1813,4868347826211140056044284234530908),(1817,4665518774183152000602024262205492),(1818,1035953272043929705),(1819,995401632870473885),(1823,127242910898690179500998660),(1828,1121523865665151129),(1831,77380144830940816776470684),(1833,9445854494552153727129),(1834,9445854489604955480217),(1835,9445854489604955381913),(1840,9371954912317873823828),(1841,11474370266987869290534),(1845,11437945212581297979476),(1846,11806492703664571351057),(1847,1531277205324603417),(1848,1121528811856863385),(1849,762639980793796560548371660860),(1851,5050894465009030978569448900337857),(1854,633900564306647844700418277528),(1858,9445854480807251943593),(1860,3468384250458863575065),(1863,9445854487954077450393),(1865,15348154993968935387177),(1866,11438008251979353874532),(1867,76776087785532471916527700),(1870,9445854487955688202424),(1872,1121528814138859716),(1873,594281343638898659999490498696),(1874,594281343638898659999020548135),(1877,136904567070889),(1878,1085495068914524333),(1885,13208440772759499907113),(1886,633898146602654634422681567400),(1895,72544035706055943324147736),(1898,9187491980684071280793),(1900,8855337980867833225288),(1901,8855401031262616412246),(1905,35228436430371089895223105090130354240),(1908,103371053738383026445598784),(1912,1121528813467279513),(1916,9298167937128117272665),(1917,6896549164030281332743734305529909),(1921,93700163699300659100418110),(1930,4543794606000335986393295954845832),(1933,846820508370933181112338088030),(1937,136904567333065),(1938,1121513418157105309),(1939,9445809449759787311264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1496294 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c0fd831900f1 0x19241b786a30106 0x18dc31986650cf6 0x25dc1128017002a) (w 0x15cc2ec816f016a 0x92447583131b9e 0x5e39e87350d3a 0x1cf439a857304a5)) (q (w 0x1c5c27b8dcf0986 0x25dc0f681690c6e 0x5bc39a8313016a 0x15cc34e82490bb2) (w 0x1cf447580170a7e 0x5be1ed8aea8107 0x2edc1c180731095 0x89426884d50a62))) (q (q (w 0x113427483e312ee 0x373c0ae80170106 0x23ac26c869d0492 0x5e2b9873d0e6a) (w 0x15f400b816f10d1 0x176439a808316ea 0x203a00bc73d0ae6 0xee45d68da9164a)) (q (w 0x21b41ed895f1cc2 0x8942b981c306ca 0x162c13b89770e7a 0x15cc0bb84470dd2) (w 0x235a041c0170b7e 0x16ac27984f5016a 0x20c3c187af0946 0x1cf411285730b3e)))) (q (q (q (w 0xe7c0f5859c8107 0xa4c082836d038e 0x2494255846108c6 0x15cc2d584d912ee) (w 0x2aba0b7c73d044a 0x6c40a878503de 0x1ff41088e711de2 0x210c4bb85731846)) (q (w 0xd941f6816f110a 0x89439e8b8b0ba6 0x2e2c2ea85d706de 0x5be00b873d044a) (w 0x12cc2bf8e49037d 0x169c0d3806f070a 0x16fc2cf886d0baa 0x21ac0828506834f))) (q (q (w 0x9dc0f88ba1120a 0x2194724857f0fee 0x21a40d384ab0d92 0x70c0b7883d10ce) (w 0x25dc39e82250ae6 0x3572041c083002e 0x15f4041416f8baa 0x16fc688891a8107)) (q (w 0x1cf42b982250b3e 0xdfc1cf8320834f 0x21d408281cd00e6 0x2154259857f08c6) (w 0x22144458f2300ee 0x25dc2be81a7110e 0xf8c60f84d90106 0x167c2df8d110b4e))))) (q (q (q (q (w 0x1de39e8573044a 0x1cf403b816f06dd 0x7c416189d280ef 0x8942eb891a82df) (w 0x12a20d3c73d0ae6 0x21d412680930756 0x13942bf88550ff6 0x210404184ab1e46)) (q (w 0x71603b8017034e 0x41408582791025 0x12e4272836a839b 0x7340e381ef1026) (w 0x69c42081c5110a 0x25dc112857300ee 0x1fba03bc083002e 0x69e0e185ad03e2))) (q (q (w 0x19842d584f30221 0x5ac46b861107de 0x1cf43cf824d1b9e 0x24140b480b50d3a) (w 0x25dc1128573034e 0x16ac27380508223 0x196c30b83ef0cee 0x12140d381690e7a)) (q (w 0x25dc2b983c3175a 0x12ac45f88f080a3 0x1446e7416b8786 0x1ce40b587ad049a) (w 0x72408280730222 0x2eb424281a7120a 0x1a744bb82250ae6 0x1dc04183c3016a)))) (q (q (q (w 0x15fc1b3883e80a3 0x21142b984470dd2 0x4462be801700a2 0x724082807302d5) (w 0x12ac2ce81eb120a 0x181402881111086 0x5c4bb82250ae6 0x14604180770786)) (q (w 0x41423184b30b2d 0x140c2b981c3120a 0x1a408a80d08223 0x4440b084b308c6) (w 0x13641f1884316d2 0x212460f85a709d6 0x8942b981c30a06 0xf0c00b89770e7a))) (q (q (w 0x5e028808300ee 0x12cc00d809f034d 0x18240f5859d1e46 0x15d445440d18786) (w 0xf8c26c84d509a2 0x17543a58c1f0f36 0x9346e7836f02ba 0x8942b981c301a2)) (q (w 0x20c028869d0e7a 0x257a00bc077002e 0x1cc1bf83e304d6 0xf0c02880170392) (w 0x8942b9808300ee 0x5e33489770e7a 0x14646f812d1cc5 0x1e3203bc3ed10cd)))))) (q (q (q (q (q (w 0x21da041c017016a 0x112c12140b5888e 0xc2402340d1892a 0x146c2878d748223) (w 0x5ae04186ba82bb 0x7161c081df05dd 0x84c044868917ba 0x45408f897c838f)) (q (w 0x41410d8ce68393 0x1bf439d84530b4a 0x47c2a2804e83af 0x118423182b1022a) (w 0x77e1e08966823f 0x7e62d184f30c6d 0x7e60fc83ef0c6d 0x1f92111cbbb0f51))) (q (q (w 0x17ec06e42438afa 0x1eec17887d081bb 0xeb41d983a70f9e 0x88473642498faa) (w 0x94e11a8db08443 0x89a12dc5dd044d 0x8ac3e1425d8bb2 0x17c4ba42658f8e)) (q (w 0x11412182d100c6 0x30da13cc66f0086 0xb4428387870496 0xa2e02180450486) (w 0xa2c082812d0279 0x123c3ec857b0fd6 0x1a94337891f04f2 0xb44031805f0d52)))) (q (q (q (w 0x97402180450486 0x4f60f9825d0442 0xb6c15e86210d71 0x4b43e5857f0fa2) (w 0xb4400f8447091e 0x88602180450486 0x105413b85d705cd 0x1eec3e883c70fd6)) (q (w 0x15fc509857b0faa 0x19425b81891ce2 0x50213cc20500c2 0x1f7c3398507020a) (w 0x1f4416d80d10d86 0x1942bd857f0fd6 0xb4424a806300be 0x88402180450486))) (q (q (w 0x1f1c13c87cb025a 0x11412182d1027a 0xeac3dd41418086 0x9242bf809f0fa2) (w 0x1f2c00d8141073e 0x1f1c2cf813904f2 0x12143ea4141827a 0xe8c1d387bb0f9e)) (q (w 0x11412182d1096a 0x15fc3e842218086 0x1f0c3e582210493 0x1a4423c801e8443) (w 0x24c3e781e51e46 0x15fc3dd87d1074a 0x7bc09682211ce2 0x11412182d1073e))))) (q (q (q (q (w 0x832110c7c30086 0x7bc3e88093025a 0x184738857f0f76 0x11412182d100be) (w 0x7bc4ba420d8086 0x90c168806300be 0x1f0a13cc043008a 0x37da0b5c14102d6)) (q (w 0x1f2c24a816b0afe 0x5043e18221041a 0x10c022824305a2 0x10209ec13d0f8e) (w 0x15ec3f581418a56 0x114168806300ca 0xb44249816b8086 0xa1c02180450486))) (q (q (w 0x15fc3e8813d0fc2 0x136c1d787c2827b 0x1f1c316878708ee 0x19402083670bba) (w 0x1f84295849300c6 0xb4400f84470022 0x1fa41218043008a 0x9242bd87eb027a)) (q (w 0x4f43f481390046 0x28342238a188047 0x14ac2498ba50e42 0x4f43f480110fc2) (w 0x10c022824305a2 0x886791805a841b 0x16fc2ed820d0fb2 0x1fa400887e10272)))) (q (q (q (w 0x89c01187d5027a 0x8362f487ea8047 0x15fc3e880af1bed 0x1fa400887e10926) (w 0x11412182d1027a 0x2be01187cb0086 0x1f2c05783a70491 0x10412440af8046)) (q (w 0x18c03287c704b6 0x15ec3f5852b0926 0x11416880110fc2 0x4f43f482430086) (w 0x1fa405787d5067e 0x111c00f4041827a 0x19b43ef86e901f2 0x124c09c8279126e))) (q (q (w 0x4f43f480110fc2 0xb443e78365010a 0x90c0208043008a 0x167422e84be803f) (w 0x7c3e18205046a 0x8c00882430272 0x7e09e87e90bfa 0x15fc3c380d10fa1)) (q (w 0x19428e87d50c5a 0x1fa400887e100be 0x1f3c01187cb027a 0x11412182d10082) (w 0x1fac00f839f0086 0x247c270401f8af6 0x124c2958ba50e3a 0x90c021804505a2))))))) (q (q (q (q (q (q (w 0x1f8400f87c704b6 0x89c09e87e90022 0x474656401f8fca 0x241a011c0891842) (w 0x1061e28cad010e 0x1f0a057c3f70ce9 0x1f644df812100ea 0x168415e83ed082e)) (q (w 0x2143e787d102b6 0x1fac3dd87cb007e 0x395c1c285790772 0x11412182d10af6) (w 0x12e410785d30086 0x1f845d6839f0376 0x1efc12e87c7050e 0x1f9411e87e5003e))) (q (q (w 0x4762bd87e481a3 0x14ac2e6833f0f9d 0x1efc1c287cb0922 0x18b43c3844b003e) (w 0x4743f585db0faa 0x443f0825b0f8e 0xb443f280d10fd2 0x92402180450486)) (q (w 0x15fc3f240d18fca 0x247c50e87ea8243 0x7ec05686510af6 0xb4402f8061074a) (w 0x1f440688043008a 0x1f9412187cf0242 0x64412580d280bf 0x7c2bd85fb0fd6)))) (q (q (q (w 0x344021804505a2 0x90c3e781210fa2 0x1c1c62740ad8fca 0x2b43ea83e50742) (w 0x1f44068806500be 0x1f3c04280110fc2 0x17e3f2812104ee 0x1f2c4cd8b850015)) (q (w 0xe8462784cb0dea 0x2b410987d50822 0x70c02f80750f76 0x34400f87bf00ca) (w 0x11416881210fa2 0x1f3c00887e10086 0x17e12b87e50486 0x132c21e820d0321))) (q (q (w 0x2b43ea83e50742 0x114168801f00c2 0x4843e880d10086 0x90c3e780110fc2) (w 0x1482056c7e504ae 0x1f9400887e107ca 0x1f3c09087d1015a 0x105c2258a00827b)) (q (w 0x17ec09987eb0f0e 0xe9409e87d50af6 0xb4402f87c3015a 0x2143e88043008a) (w 0x90c09082770f9e 0xca43e5405f8fca 0x1efc2bd83850fd6 0x90c16887e5003e))))) (q (q (q (q (w 0x1f440688043008a 0x104417340ad8242 0x194056813d8faa 0x1f843e880d100c2) (w 0x1f1c09082770022 0x5aa056c7e500be 0x17f405681910922 0xb4400f805f0f8e)) (q (w 0x34402180450486 0x443f081210fa2 0x1940a0405f8fca 0x11412182d100c6) (w 0x4843e880d10086 0x1f6479187ca80c7 0x18c24580ad8922 0x90c168811d0fd6))) (q (q (w 0x1f840a0c043008a 0x17e02f87e50022 0x7b473689791809 0x17c3f4822b01a2) (w 0x5ac309855882d7 0x34403081ed0496 0x17c3f4822b0ae6 0x64603187e082d7)) (q (w 0x84c2ce8e530912 0x1f941e5801f0f7e 0x5dc056806283f7 0x11412182d10fca) (w 0x2b602f87e90086 0x71c0b5c16b0f85 0x1f845d686050f8e 0x1efc02f81fb015a)))) (q (q (q (w 0x89c3f283cb003e 0xc44db40ad8fca 0x12f41e9803b12de 0x1bd43e586d31336) (w 0x1941d08c4f098e 0x34400f87bf00c2 0xfb4021804505a2 0x105c3e7805f0fd2)) (q (w 0x1eec056811d0fd6 0x4843e887e50486 0x3aac72482648063 0x18c3ec8a290912) (w 0x3bc43f081770a56 0x1fac20b80310faa 0x2143e783ed023a 0x7c3df87bb015a))) (q (q (w 0x4843e880d10fca 0x10c022824305a2 0x1f1a018c05f0fd2 0x1f8c3e1824b0b12) (w 0x1fac06880930db6 0x1f441d287e50af6 0x642031c0310242 0x7c3df84890972)) (q (w 0x5043f240ad8fca 0x1f1c104816a823b 0x1f840a0cbad0af2 0x1efc03187cf023a) (w 0x15ec3f580ad003e 0x5043df40638fca 0x1f942bd87eb003e 0x1f645b687ca823b)))))) (q (q (q (q (q (w 0x4743f081770652 0x18c1f183ed0f9e 0x10c022824305a2 0x1fa409087d101a2) (w 0x1fac056803100be 0x1f0a031c7e50af6 0x26fc3ec80751a72 0xfc1f682bd0dde)) (q (w 0xf3404287cf0f96 0x105c031839f0786 0x7c3df857b0fd6 0xb4409087d10fca) (w 0x1fa402180450486 0x4f401880a100be 0x344030806506ce 0x7e01881210fa2))) (q (q (w 0xc620883a91569 0x80c438826d0cbd 0x346c03780851102 0x1161b1839a8087) (w 0x16e202fc4bb17ad 0xb8c4174061846a 0x105c1cb40639066 0x15ec3dc806586ce)) (q (w 0x1c443718064815b 0x15ec3e2852b08fe 0x122401480270056 0x1963da84ab0f66) (w 0x2b2068c5db0b89 0x1c4437187b5004e 0x122403287ad130e 0x342032c02b0052)))) (q (q (q (w 0x10cc3db40ad8a56 0x15ec20b87b881a3 0x47638886e3072e 0xac21987ad130e) (w 0xd9c0328029004e 0x120c50e41218f6a 0x17ec2f487b915ba 0xe1c013802b0ba6)) (q (w 0x4f600887b306ce 0x4843d8811d1445 0xac00887b3027a 0x4763da8367004e) (w 0x442090c4170cd1 0x27a42d383e102f6 0x44600f85d707d2 0xd041ad82d70f49))) (q (q (w 0x4443d586050aba 0x15ec3dc852b0f66 0x1ec404084610526 0x1eb42b3844b0a4a) (w 0x1c3c4c3847d08fe 0x1b8439e86e70a82 0x1edc09083970dba 0x1d5c01587b5023a)) (q (w 0x11a40148025004e 0x1e7a012c36700ca 0x7c40fb87a1095e 0x1e8c724879d03ca) (w 0x2042ea85d90f66 0x111c23587ad0446 0x94032838708d2 0x266c3a786e50d32))))) (q (q (q (q (w 0x1b8438789690f62 0xd9c0138417072e 0x3a8208ec02b0052 0x48630280810326) (w 0x4f62ce814f0ac5 0xf341ad8ef11d0a 0x123424787a50f3e 0x1ecc30281210f5a)) (q (w 0xe1c23485250a56 0x25a43d8802500ca 0x105c1cb86e10e1e 0xac0148367004e) (w 0x174c06887ac8283 0x12041118447023a 0x1d3c03283870282 0x1c3c4b487b11336))) (q (q (w 0x9c20b83970dc2 0x196015802906ce 0x1e9447a84950f3d 0x2142b985050f42) (w 0x1d5c3d681110102 0x1b9c39e802508d2 0xa44b487b10dba 0x2b43d980110f6e)) (q (w 0x1b8438780650f56 0x105c1cb899b0e9e 0x961b380270056 0x27a427a84f30001) (w 0xfa41f080250ade 0x1ecc00887b70bae 0x1d5c03287ab015a 0x1d3c36e86e70e7a)))) (q (q (q (w 0x1b8438789691336 0xd9c0138417072e 0x963da802b0052 0x943dc857b0f69) (w 0x1eba012c7b516e6 0x963da80250afa 0x9e144818b0939 0x18f2014c2eb0885)) (q (w 0x229a015c01f004a 0x3b8c41d406593a6 0x2b64228843109a 0x4b422383a300ad) (w 0x226c42f820110e2 0x2b42ec88a5103e 0x15e1198e3504ee 0x110a056c2471135))) (q (q (w 0x30c068c55101b6 0x18141e8820b1caa 0x3442ce40db81d2 0x3a430283d10186) (w 0x36145ce8e9481a3 0x44406483528223 0x1a4c5068d671b6a 0x2c8c2e7874f0d0e)) (q (w 0x6c04f87c5081e 0x186a064c58707a2 0x210c41f883b088e 0x34840568c99108a) (w 0x240a056c3531c6a 0x111c411880b0216 0x205c21a88a48223 0x9c444d411d905e)))))))) (q (q (q (q (q (q (q (w 0x20b43bf8843102a 0x20ea0a0c01f004a 0x217c3b7880d04e2 0x53e00f8025104a) (w 0x204441f82711101 0x7c01287771052 0x153429280ac82d7 0x10fc1f1857f0886)) (q (w 0x442bd87c50c0a 0x3440f585910192 0x149401a80e901b6 0x6c04f857f0af6) (w 0x1a440f1403587a2 0x2b60f580c5002e 0x316664849500a1 0x244056881f114a))) (q (q (w 0x14941bd80bd1646 0x53c0f5801b0afe 0x3262bd87c507c6 0x3240248c311239) (w 0x110c2a6846108c6 0x12ac73e859d0022 0x393c02740c98c0a 0x34621b80cb0556)) (q (w 0x34479384210191 0x39f401a857f0af6 0x108201ac6050956 0x31442f40c9867a) (w 0x8ca062c81f114a 0x4b4028896d057a 0x17641bb40d1892a 0x20bc42280db9686)))) (q (q (q (w 0x176468040d181a2 0x3a6404880b002e 0x34441280db1075 0x3463e28b2301d2) (w 0x353c230850d0ccd 0x353c063849a81b7 0x2ffc333804f0b92 0x15ec3e284ad1d5a)) (q (w 0x12dc0c4826f040a 0x152074ce710c0e 0x23220bdcef11ce2 0x5620c4c4ab0a36) (w 0x83c0dd8533078e 0x19a036c06d175a 0x2f044b24067878e 0x19c1e3823b014e))) (q (q (w 0x29e1d0844e80cf 0x1d4c37b8a1506dd 0x179c5ce87fc82b3 0x1fd20c8ca0d1336) (w 0x2f4a0c9c83b058e 0x206a0e3c2b108be 0x78e40b881502ee 0x182a0fdc0250c1d)) (q (w 0x7c3174203804a 0x88e00f8630841b 0x89e012801f0c3d 0x186211ac0250c21) (w 0x9456f423b804a 0x7c01288d6847b 0x6be00f81ae8487 0x5d2123c01f1879))))) (q (q (q (q (w 0x6c20bac01f004a 0x7c01c41b1804a 0x7c59e4039804a 0x941db4249804a) (w 0x7c516425b803e 0x9960128b0a84bb 0x2a52136c01f1c7d 0x7c087426f803e)) (q (w 0x7c0128228821f 0x7c0128cc28453 0x7c012842684e3 0x9400f805284f3) (w 0x9400f848680a7 0x7c0128310850f 0x9400f89328517 0xa6e00f846e851b))) (q (q (w 0x11ca14fc02508b1 0x7c2f142a3804a 0x9400f85708557 0x960128126855f) (w 0x11a093c01f0c39 0x7c0fc4047803e 0x44615e8110803f 0x7e668e85d91a3d)) (q (w 0xad604981f703cd 0xade40f85d71025 0xafe34884790bbd 0xb0e40d85d5103d) (w 0xb2e0118d210c35 0x226c2238bcd100a 0xd9c1b785d50a56 0x15fc0588239082e)))) (q (q (q (w 0x15ec3e2857d1412 0x332452a898a85a3 0xb5e45282010bea 0x77410d81fb1785) (w 0x5441cb8b010512 0x3cc04f856b1c0a 0x26bc23f802306de 0x266c50681910e7a)) (q (w 0x17143a7874d0d0e 0x2c415e848905ae 0x16742598a090afe 0xf0c3048e85067e) (w 0x8e2bd87c50afa 0x8c0a8c52b06dd 0x612011c57b0f8a 0xf8c64280e505f2))) (q (q (w 0x1f140a582a71152 0x15fc2bd80b106ce 0xd0437541858afa 0x1d441f187230876) (w 0x357c2e28c610192 0x13ac2b781850a4a 0x52c01188a11126 0x3a1425982d105ae)) (q (w 0xcfc3e2857f0afa 0x18242ce84890af6 0x27c3f741858786 0x266c00d880d0bce) (w 0x287440a874f1e46 0xb0c40b811702ee 0x61440d881f1022 0x15ec3e2857f0afa)))))) (q (q (q (q (q (w 0x38420c2c33f0786 0xaf419787f5071a 0x11fc2b58a71025a 0x1a4c4cd8a0d08f6) (w 0x77609685c50e9e 0x1f142bf857d02a2 0x1fe2153cf230af6 0xa9c20b887d1b22)) (q (w 0x15ec3e2857f025a 0x18fa168c59d0912 0x21e43ad87ff06ce 0x6c04f82d110b2) (w 0x1f142bf857d1e46 0x4e42bd86090786 0xcd417442d9830a 0xbe407283e306fa))) (q (q (w 0xf8c174837c81cb 0x14946af8c610192 0x15bc1b380e50e7e 0x2284452889309d6) (w 0x52c05886090786 0x15fc2bd87c5067e 0x1102072c1df0afa 0x356216dc09303ee)) (q (w 0xb6c76780f30052 0x303423d847f1136 0x3243a78693141a 0x18242928d5f0b8a) (w 0x4e425f80b10912 0xa609687c50296 0x3b3c1be82e5079d 0xf8444d82db07c6)))) (q (q (q (w 0x1b9c606847b08fe 0x1d3c3a68693141a 0x122430483c30b8a 0x1f140a58139097e) (w 0x15ec0588367025a 0x54419f857d0afe 0x1cfc17c857b0f8a 0x12fc0ef80e50052)) (q (w 0x15ec2bf857d05b2 0xf0c304859d067e 0x1f12014c1850272 0x3032064c57b049a) (w 0x4b40648151138e 0x15fc3e2814b0472 0x177c2bd833f0afa 0x122419f857b0f8a))) (q (q (w 0x77e13587c481cb 0x20141b383ab0b09 0x8042fa885f1992 0x6c04f81df1102) (w 0x8e409680e51e46 0x15f40c281390052 0xcfc2bd87c50afe 0xf0c304859d0912)) (q (w 0x6161008d088053 0x27c0c281df05a1 0x12cc3e280290036 0xf0c304859d1e46) (w 0x15f42bf857b067e 0x24c1d5858285a3 0xb6642c88790ffe 0x206c40883290fdd))))) (q (q (q (q (w 0x77c16c82d1101a 0x12cc00d809f030a 0x1f142bf857d1e46 0x18242ce857b067e) (w 0x61601480fb0786 0x227c0eb827918b9 0x33bc09c80230ade 0x1d3453684bf05ae)) (q (w 0x1c0422a8a0d123e 0x1f140a58da30e9e 0x12242bd857d0afe 0x34141e186090b3a) (w 0x8e0c28029067e 0x75e40b81771029 0x227c4ea8dd518b9 0x33840eb8a191126))) (q (q (w 0x2834011838519f2 0x368c3a7874d0e02 0xf0c304859d0912 0x52c0148a6d01f6) (w 0x15ec3e2833f030a 0x6da011c57d0afe 0x3a145048bcd0596 0x8e407283670586)) (q (w 0x29b4058814b0046 0x122401480fb030a 0x1f142bf857d0b3a 0x15ec19f86090786) (w 0x4b415f81e48047 0x1f142be82390586 0x6dc04981610af6 0x7ac2bf80b10422)))) (q (q (q (w 0x1f142be8c5d0786 0xcfc1028d210af6 0x2032014c023041e 0x205c40d87ef0652) (w 0xb3a072c8110586 0x2a4c0cf81dd082e 0x15ec3e28f2301ca 0x20da0b0c57d0afe)) (q (w 0x220442f8805096a 0x77c0a88160830b 0x1f1479180e5030a 0x5462be857f0af6) (w 0x54411c8d931149 0x81410782110052 0x1f142be833f0046 0x39c40b40238af6))) (q (q (w 0xaa014cd9b108a 0x6ac3a7868702d2 0x15cc1b780290a56 0x1f142bf82d30a96) (w 0x7ac2be857b14be 0xb6420b81dc81cf 0x395421580e501f6 0x16342c880e70116)) (q (w 0x297c1e187c50afe 0x15f454980230af6 0x3ec4b640e79e46 0x60c08180a50256) (w 0x71c0e8800f1646 0x1345bc81230552 0x240ea89070a86 0x3c8c1e187c50116))))))) (q (q (q (q (q (q (w 0x3e011857b14be 0x15fc0728417054d 0x15f4549857b0f8a 0x119c23f41039e46) (w 0x4b45884123983a 0x1d3c3498a0d0246 0xa41b7852b0356 0x39c00782d30a96)) (q (w 0x15ec52f87c50afe 0x3c8c2be8a930046 0x92c0f98b52801f 0x21f441f88110a56) (w 0x15fc2be800f10f2 0x8c2bd8a5f0f8a 0x3ec63681aa801f 0x3aac08f84d90102))) (q (q (w 0x15f452f800f0966 0x8c2bd87c50afe 0x12842db400f9e46 0x2e8c2fd83f90fce) (w 0xb82007c3c3001e 0xfe42db85bb085e 0xf0c5d185fb040e 0xb040274029801e)) (q (w 0x106c44d40e7990a 0x348439a8123914a 0x6da0a8c24b18ba 0x82c12041619c0e) (w 0x7fc058816107ee 0x52c695874f0d26 0x15f43e2857f001e 0x8c2bd802914be)))) (q (q (q (w 0x60c6d981608307 0x1d3c34981ff0162 0x15fc007814b1a56 0xa452f857d0f8a) (w 0x48a0b0c0230af6 0x76c1bf807300a6 0x5440ec81ed07c6 0x1cf40b08c5d1a42)) (q (w 0x7fc695824b0e9a 0xa452f80b10296 0x15fc2be8023001e 0x3e1e1857b0f8a) (w 0x229444d844712a5 0x38145f040239a42 0x17243a78023050e 0x76c12580111a42))) (q (q (w 0x3bc40bd8e148053 0x229444d8805088e 0x4404980290bb2 0x245c550402984ae) (w 0x226c41b844706ce 0x115a029cd21114a 0x79a091c47118de 0x2094091817b00d2)) (q (w 0xe5c00f82bd0cca 0x266c39e8367182e 0x381441687010d26 0x1d3c3a6882f0ed2) (w 0x14c2ec85c903b2 0x95c0088d210052 0xa1c414401f8496 0x7a014c7771102))))) (q (q (q (q (w 0x7e0088029082e 0x48e2bd84df0f89 0xaec15e841d10ad 0x1b942b68397088e) (w 0x111c35541518246 0x24c3f787fd0216 0x5460d3803d02a2 0xeac15d841d10b1)) (q (w 0x48c3728bab072e 0x69c0a887ff0126 0xd9c2bd87c50afa 0x4b40c64151807a) (w 0x1fc4404809303ee 0x2eb40a8882f1c0a 0x1cc1b384171a42 0x15ec3e2800f0022))) (q (q (w 0x5461e1837f0afa 0x111c04981230ad9 0x211442180690fe6 0x7c1b38d2102a2) (w 0xdf4149837f00e6 0x1f1400780110786 0x48e2be857f0af6 0x210c71a81111075)) (q (w 0x3bc4242817b108a 0x1cc00f8d210246 0xf0c1be829306fe 0x15ec3e2800f0022) (w 0x2dba088c57d0afe 0x4b4085848f012e 0x12145d687f91022 0x21e443b883f1052)))) (q (q (q (w 0xa4c039801f0222 0x15fc2be837d06fe 0x34842bd83c30f8a 0x204200fc00f0022) (w 0x14fc12b8bad0546 0x156204bc1f10afe 0xa4531822b0146 0x25c41f82330496)) (q (w 0x220441487f903e2 0x15ec3e2857f10ee 0x14a04bc0111a42 0x2f82029c24b14c6) (w 0x14c04988050bb2 0x44586824b1a42 0xd9c5918be280a7 0x1f142be80530fe6))) (q (q (w 0x3c0088d210af6 0x14e034801f07c6 0x226c42182710ff9 0x14c2238e050efe) (w 0x442bd87c50afa 0xf8c6428167012e 0x14e1e1800f003e 0x107454e833b016d)) (q (w 0x215a051c4b706b6 0x203205bc815096a 0x1b740f285e7025a 0x111c2b686e90d32) (w 0x384a05bc093016e 0x48e15e8111888e 0x2dc3fa87fd0fde 0xeac21240b7834e)))))) (q (q (q (q (q (w 0x38143f88809057a 0x28c71a80b7104a 0x6e401e841706ce 0x15f404b8053175a) (w 0x34842bd83c30f8a 0x59c1f1800f0022 0x2162029c01f190a 0xf440b80a30c7e)) (q (w 0xd9c4228bad0372 0x1d6c41787ff04e2 0x14c3c188a510f2 0xf0c3e2857f0afa) (w 0x321400780110af6 0x11e47494053803e 0xd9c4764097888e 0x202c08b881f0bb2))) (q (q (w 0x111c2bd87c5012e 0x4b414d4151857a 0xd7441188090bb2 0x4740a88769106e) (w 0x5040b58e35029e 0x14c778848502f6 0x15f4690801f07c6 0x441e187c50afe)) (q (w 0xa6a00fc57b001e 0x1fcc029c24b0bb2 0x1bfc37189191522 0x31dc2b7870b0e22) (w 0x4b41b382bd0aa6 0x6f441f414f888e 0x150c008857f1102 0x38d4302801f0a12)))) (q (q (q (w 0x5462be800f00aa 0x154c41d876f00a5 0x15fc0a88367029e 0x14242bd80110f8a) (w 0x15471a8605003e 0x14e096857d001e 0x210c3fe80ab10ad 0x14242bf805310ee)) (q (w 0x3c02a8605003e 0x92c2ec860c80a7 0x204440f880d0fde 0x15fc02a80531016) (w 0x1424008857b0f8a 0x14e0078605003e 0x2ae25c82090af1 0x15bc1d582bd14d1))) (q (q (w 0x1fbc4068367088e 0x204408b8815103e 0x14242bd80110afe 0x14c2c484b70c0a) (w 0x3c00f83c30156 0x7dc4ae8a90829f 0x54615e812d0126 0x20143fe856f0221)) (q (w 0x4461b382bd02a2 0x3ac13a85610841 0x8c4057831d01ce 0x18142bd857f0cce) (w 0x2be1e1808b001e 0x11ec27e8a5b10f5 0x1bfc48088a917f2 0x260c336866b0526))))) (q (q (q (q (w 0x111c01b81f70286 0x21dc44083d70ff2 0x22c008857f0222 0x162424486050a12) (w 0x4140a7812d0786 0x81405781d10302 0x3c00f80ab00a6 0x3ae374866c81cf)) (q (w 0x694140824504fd 0x15bc0fb80eb027e 0x217c3fa8367088e 0x414073885310ae) (w 0x53c09680af03a2 0x16241028489096e 0x441e1857f00a6 0x7c05586050a12))) (q (q (w 0x2a45d54053801e 0x216403983ab006e 0x162405784b71a9e 0x24c1e1857b0f8a) (w 0x1ffc0fb857f10f2 0x14c40b86050a12 0x15f4007801f0156 0x21642ec86008153)) (q (w 0x2a402a88451b36 0x229443c87ff0126 0x7c28480ab00a6 0x15ec3e2857f0afa) (w 0x7e00786050022 0x3c1e1808b0311 0x4ec5244053803e 0x1d5434386930c52)))) (q (q (q (w 0x366c2ec86230e9e 0x18fc40b408b908a 0x22c2428bad0ffe 0x1d6c42c8367105e) (w 0x15fc2be88a510f2 0x15ec00883c30f8a 0x15e40f58f23089a 0x14c007801f0956)) (q (w 0xeac22586c08117 0xaf43f788190126 0x384c22588008153 0xd9c15e80a9096a) (w 0x1fc42f688248153 0x3aec43d40ab9052 0x207a057c0a91022 0x28142f340e7830a))) (q (q (w 0x20243f7880d0f2a 0x1a42075c811022e 0x15e40f588df002e 0x39c06480eb0956) (w 0x12141e18bad0022 0x3c8c029808b001e 0x4ee2bf857b003e 0x20941b382bd1bc9)) (q (w 0x4b409d88290fe2 0x12145d680c901d6 0x3c1e1857b0afe 0x22c029801f1e46) (w 0x5c37180aa81d7 0x78469286910d2e 0x103c0aa812b1646 0x31c22285550aae))))))))) (q (q (q (q (q (q (q (w 0x146c1fd837f0392 0xfc73e811f0102 0x15ec3e2857f0afa 0x3c8c30280110786) (w 0x7c255857903d6 0x3ac0458053001e 0x157c01a837e8117 0x464154818700fa)) (q (w 0x574020846108c6 0x14c075808b1de2 0x181400f8f230956 0x3e2be83c3001e) (w 0x149459180d10189 0x15ec2bf857d0abe 0xf442ce81eb0022 0x31200fc6050956))) (q (q (w 0x2c8c05680359a3a 0x146c07780bd0122 0x1f142bf857d0102 0x7ac008801b0af6) (w 0xf4430284ab0b3a 0xd6400682b28083 0x7c0c38ebd024a 0x12ac302800f08c2)) (q (w 0xe740fc8934801b 0x2c8c01a8d4301a2 0x1364040804100e6 0x1f142bf857d001a) (w 0x7ac2bd8011001e 0xf4430284ab0b3a 0x34a400a825c801b 0x7e4348874d126a)))) (q (q (q (w 0x1f146a180d1002e 0x13645918035073a 0x7ac006850708c6 0x15fc2be84ab0b3a) (w 0xf44007857b0f8a 0x21c2006c6050022 0x22042c9885f01a6 0x34c5584015914a)) (q (w 0x224a00fc08517c2 0x48c41d4035823a 0x92c41f88431016 0x96c31388fa8083) (w 0x1bf42e489190caa 0x111c37486410e9a 0x502029c277010a 0x34c413407780ee))) (q (q (w 0x96a029c0531052 0x14c41d88250ede 0xd40208077088e 0x3471a8057002a) (w 0x15ec3e2857d0022 0x15fc0078277010a 0x205415c882c801b 0x203a01ac8931086)) (q (w 0x2044020c80d01a6 0x1de2ee82b900a7 0x211440b85dd0451 0x2143c1875b10d2) (w 0xaf40f780508117 0x1dc41f880b1076 0x1463e2852b1646 0x211440b85dd0039))))) (q (q (q (q (w 0xdbc54982d300a2 0x1f142bf857d001a 0x3600780850af6 0x30c31480df04cd) (w 0x1f8c6be80910eaa 0xe8c2ee81f3035a 0x21a44228d9b102e 0x6c43c875b10b2)) (q (w 0x105c40e8c80803b 0x104028c52b03e6 0x7cc16a40418bba 0x1060208811025a) (w 0x4b415e83a30b09 0x202c41d883d082e 0x10203bc277107e 0x7429580770496))) (q (q (w 0x26a00ec36f1526 0x15ec3e2805303e6 0x66412140778afe 0xfb404dc4470e56) (w 0x1dc3bb886310ee 0x14c2558489010a 0x14e2bf857b0f8a 0x20fc41d80d31079)) (q (w 0x12ac02b801500a6 0x15fc2bd87c50022 0x1bbc42140538afa 0x20fc41d883d049e) (w 0x15fc029824b0a6a 0x12ac008857b0f8a 0xe8c157874c80a7 0x21644348d9b129e)))) (q (q (q (w 0x54029878310f2 0x18142ce84ab00ae 0x34105801d0022 0x15ec3e2857f0afa) (w 0x361e8800f010a 0xe405f821b05b9 0x128c1f5807301ba 0x270c4f98373113e)) (q (w 0x1e0c1e880850532 0x229200ec8690746 0x3aac083882f0f2e 0x18a400e88930966) (w 0x1d3c3aa87010da6 0x17743f1894f0122 0x21a44228d9b0746 0x1f142be887910b2))) (q (q (w 0x15fc00782770af6 0x34778836f0426 0x105c486827c803b 0xdbc2bd87c50a56) (w 0x2c8c1d182bd1de2 0x14e006857b003a 0x5202bcaeb10ad 0x3aac08388250f2e)) (q (w 0x2eec3a680570966 0x14c41d8ed90496 0x3c13b80850afa 0x1f1400e852b0afe) (w 0x34778836f0af6 0x54124882680a7 0x21ac00f85a91d56 0xaf43a789e50d26)))))) (q (q (q (q (q (w 0x17741258bbb0922 0x14c3b9883d10a2 0x3c13b80850afa 0x1f1400e852b0afe) (w 0x34778836f0af6 0x20a41248014803f 0x15f42598eab020e 0x1ddc0078277010a)) (q (w 0x3b6c2e3874f0d26 0x3bc41b7801d0a56 0x7c41f824b001a 0x44c2bd87c50afe) (w 0x20fc12585c70e9e 0x74295801f1db6 0x1f140068ef106de 0x3c13b80850af6))) (q (q (w 0x14ac3b1400d8afe 0x9dc042887d1db6 0x56223883f0496 0x66449584f5021d) (w 0x8cc1f6825b127a 0x123400a80111102 0x9dc0428299088e 0x5641f88630eee)) (q (w 0x1d401485a902bd 0x5443b8eab1052 0x20fc42983b10496 0x15ec3e288630ff2) (w 0x15fc0078277010a 0x34a00ac139001a 0x2a3c3fa836f0bba 0x1f141258dad0992)))) (q (q (q (w 0x7432a8394803b 0x17ec3f385a90436 0x15ec3e2857d0022 0x342bf800f04ee) (w 0x209a00eceab002a 0x7e3b987f704e2 0x176412580930fc5 0xa43cb87f08053)) (q (w 0x740fe801f1b5a 0x15ec3e2857f0496 0x3aac00a800d001e 0x211c10d8b64803b) (w 0x2e844f783e3049e 0x208c36e84170db6 0x740e787f3107a 0x2142bd87c51d56))) (q (q (w 0x342bf800f04ee 0x5e4087401d802a 0x2af422884570042 0x123437f89250a82) (w 0xe9415e8299088e 0x210c36e86e1082e 0x1db43f9883b107a 0x7e13b8085039e)) (q (w 0x8644b80111135 0x15ec3e284170089 0x201464e836e8053 0x17642ee83e30fe2) (w 0x34c3778abd0ba6 0x1ff43fa8417057a 0x3c13b8dad0052 0x15ec3e2824b0afe))))) (q (q (q (q (w 0x195428588508053 0x7400f80290fee 0x15ec3e28139002a 0x342bf800f04ee) (w 0x218c0a88850802b 0x86200ec80f0fee 0x144069836f0bb2 0x7e0a887f30496)) (q (w 0x9cc29281211c35 0x9dc2be84ab17fe 0x8cc41f824b001e 0x22041f6857b0f8a) (w 0x21da014c57f0022 0x8cc1f680290136 0x10443e80111102 0x1fe441f83b10496))) (q (q (w 0x1f1424a801f0eee 0x5400e80850af6 0x15fc0078277001a 0xa66d68e88803f) (w 0x202c40887ef022e 0x15fc13b801d0af6 0xad4502832e8083 0x1fd46d6824b082e)) (q (w 0x4b400f88531076 0x15f400a801d0082 0x3c13b857b0f8a 0x1ffa00ac00d0afe) (w 0x1d6c43488450052 0x15f4006801510f2 0x3c13b857b0f8a 0xe6c43c400d8afe)))) (q (q (q (w 0x15f42bd87c50eb6 0x3aac02d40158afe 0x4243cb8893105e 0x1d3439e8085114a) (w 0x21a41b785dd129e 0x1f142be857f10f2 0x4cc44f401f8af6 0x224c0458285105e)) (q (w 0x17ec36c8059102e 0x1ffc0bd836f003e 0x21a44228d9b002a 0x9dc2bd87c50afa) (w 0x56006857f001e 0x21f476d8b1710f5 0x316432184170e9e 0xa8409980fb14da))) (q (q (w 0x3c13b80850afa 0x442bd87c50afe 0x29b4321401f8bf6 0x171c3a78277010a) (w 0x39ca014c52b0bba 0x86c32186d9088e 0x1a1c01480dd06c2 0x14ac2ee85c70e9e)) (q (w 0x3c13b80850afa 0x1f1400a800d0afe 0xa600f85fb0af6 0x7ac3498ba11c15) (w 0x1d3c3a684330db2 0x171c258805b1d3a 0xdbc29585dd0052 0x9dc04280110bf6))))))) (q (q (q (q (q (q (w 0x54006857f001e 0x20c2014c57b0f8a 0x106456887b0f2e 0x8b46b682150485) (w 0xb45fe80691a9a 0xab415280a50202 0x2e84020808108c2 0x15fc13b80850afa)) (q (w 0x1a4c343805b0962 0x18a43a6873d0e9e 0x14ac52f85c70eaa 0xb62bd87c506de) (w 0xfb4020852d0cfd 0x7f426c80810bb2 0xb4302817b0aca 0x15ec3e2857f0afa))) (q (q (w 0x54006800f010a 0x5ec2b2402d8052 0x13641158c5d0c0a 0x1f142ec867f1822) (w 0xd6c0bd813c8083 0x14ac1b78605096e 0x15f41f680410a4a 0x2142bd87c50afe)) (q (w 0x5400683cd001e 0x38a020c02d0052 0x7f4011817b0e9e 0x15f401680411102) (w 0x54006800f0afe 0xb6014857b0f8a 0x22040428a5f17c1 0x1672020c4470f8a)))) (q (q (q (w 0x181425b80550412 0x10444d4045879a 0x52c1f681d28083 0x297c0bf8eab0082) (w 0x15f4014802d008a 0x3400780850afe 0xa62bd87c5002a 0x1140ff8eab02fd)) (q (w 0x3c2bd87c50afa 0x13bc121402d801a 0x297c1f98c61045e 0x1fcc0bd836f168e) (w 0x93c01688230db6 0x3c042857d109a 0x20fc20b876d001a 0x15ec3e2857f0052))) (q (q (w 0x210c36c80cc805b 0x2e842238ee9108e 0x1d3c3a68c591336 0x442fd8b470b9e) (w 0xa441f8417005a 0x3c13b80850afa 0x1f1400a800d0afe 0xa62bd8b230af6)) (q (w 0x7b40ba86930491 0x203c36c8aa6805b 0x209c2ee82b903b2 0x442fd801f10da) (w 0x15fc32a8015001a 0x3c014883d0496 0x37b200fc57b0f8a 0x209c022817f1d56))))) (q (q (q (q (w 0x92c00f8871005a 0x540148773107a 0x2142bd87c5001a 0x362bf800f04ee) (w 0x8141c28baf02fd 0x7e1e8809e802b 0x15fc13b801b003a 0x15f40078869001a)) (q (w 0x2eb41cf8a688053 0x3aac4338e97088e 0x195442882bd0052 0x1f142be886910c6) (w 0x542bf8277010a 0x1062bd800f001a 0x4dc6ef81a1156d 0x13b40ad80fd1c52))) (q (q (w 0x11610286090376 0x28040f484750b9d 0x266c34c874f049a 0x6dc19780930dca) (w 0xfc02280b10296 0x15f41cf858f07a2 0x15fc13b80850f8a 0x15ec007800d002a)) (q (w 0x111c71240459d56 0x1d3c1268a690b9e 0xaf41d18da71336 0x2eb40588a090296) (w 0x2143e2857d008a 0x3400a857f04ee 0x3aac020857b001e 0xcbc084821c808b)))) (q (q (q (w 0x1b3c369897b0e82 0x224c1d1829913e6 0x1d6c42c88a50946 0x15f4755804510f2) (w 0x15fc13b80850f8a 0x15ec007800d002a 0x7c00640458082 0x14611c816c803f)) (q (w 0x77c42f81511009 0x266c3a7805113a6 0x7c0728277065e 0x3c00680150036) (w 0x15fc2bd87c5008a 0x17540ee40518afa 0x21e443e88810a56 0x14c6d6805080a7))) (q (q (w 0x7c0728a930082 0x3c00680150036 0x15fc2bd87c5008a 0x1d3c46740518afa) (w 0x11fc0d481ae80a7 0x19bc5068295028a 0x7dc01b80530da6 0x21f43fc852b0762)) (q (w 0x77c20b877710a6 0x1443ad8201025a 0x1f142be8a9301ca 0x7c020857f04ee) (w 0x3400a80450036 0xa32028c57b001e 0x19bc0a1814502e2 0x4b401b81f70da6)))))) (q (q (q (q (q (w 0x15ec3e2805300ab 0x15e750887680a7 0x86c267886f062e 0x2142d185a709b2) (w 0x15fc1f6885304ee 0x5140b881b080d3 0x1a43a0866f0286 0x15ec02985251c36)) (q (w 0x341028257001e 0xdc0fb87770a7e 0x4b42bf88530ff2 0x141c326887680a7) (w 0x1a62bf800f04ee 0x50a03bc8d311bd 0x1b3c3358b7d139e 0x4b402985c300ee))) (q (q (w 0x1fe440881f7006e 0x7c006820510a6 0x1f142be875b0036 0xec424a857f0af6) (w 0x105c42987f91022 0x1f142be875b0402 0x6c00f80410afe 0x3c0068015008a)) (q (w 0x652029c0510af6 0x12542bd87c500aa 0x2d2c149805680ab 0x19b437f892506da) (w 0x386c03481050286 0xdc24a812d00aa 0x20441f683b103ee 0x21e442987f91102)))) (q (q (q (w 0x9dc042857d0eee 0x6c00f80410afe 0x3c0068015008a 0xde02980510af6) (w 0x15609680931c21 0xdb402bc2931d41 0x201440083ed0222 0x1f1432580550fea)) (q (w 0x1b843878051010a 0x1b7449286e50d32 0x9dc029857d065e 0x10401b8dad0afe) (w 0x54022801b003e 0x1562bd800f001a 0x1bbc1b680571029 0x203440f80f10026))) (q (q (w 0x14404287c500aa 0x1b8438786dd124a 0x9dc029857d065e 0x10401b8dad0afe) (w 0x54022801b003e 0x4e2bd800f001a 0xdb4039829301b5 0x21440f80f116fa)) (q (w 0xcbc36e892500a2 0x36b42bf827700a6 0x6c00f8041006e 0x15f40228e350912) (w 0x15ec007800d002a 0xdb4183826480a3 0x125442f83ed07c2 0x21400988c100a2))))) (q (q (q (q (w 0x1b7449280190dce 0x9dc029857d065e 0x10401b8dad0afe 0x54022801b003e) (w 0x4e2bd800f001a 0x4c40b85f10ffd 0x7c02980371b5a 0x5402080450036)) (q (w 0x9dc2bd87c50afa 0x4e006857f001e 0x4c200ac57d0335 0x12cc2318e49020a) (w 0x226c456881f0102 0x1b7422589770106 0xe8c6d38abd061a 0x9dc042857d057a))) (q (q (w 0x4c006857f001e 0x15ec3e28417002a 0x3bc42598a088033 0xfb436d87f51c92) (w 0x15f400c885f101a 0x66006857b0f8a 0x286a01bc4390161 0x1d40828b7d1252)) (q (w 0xe7c01f87f902ae 0x8fc259859d1c92 0x2204408820f006e 0x15ec2bf857d0032) (w 0x4c0068609001e 0x13b409589688033 0x175404088331062 0xfc387816d08c2)))) (q (w 0x1b844cd882d0526 0x1bbc32f858f07a2 0xaf41d18c2f1b4e 0x2094404841707da) (w 0x15f400c8829106e 0x15fc00780850f8a 0x54009857b001a 0x33)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,477423346976653316),(1,905329640121639065),(2,7140032166950541166286823842578464),(3,9335174023511820042396),(4,9187437925391297478809),(5,22747295633483000631427796039807103813679098044566),(6,16711950528),(7,16711950549),(8,16980582641),(9,138555177050293),(10,2039910),(11,229264885522485),(12,9298280533165309861928),(13,13423149193),(14,529902417262036650794100097106),(15,1121520015696404616),(16,1121521659863236708),(17,127248740709406140953231447),(18,7768479821075371411827148785885237),(19,633897844407917567531686363296),(20,1121520015696527444),(21,4),(22,2576175539736232656344363661959172),(23,636377653938227529931797471385),(24,3579060201953698299929),(25,77380587480732194064212121),(26,569521333927353424921450389604),(28,508948543697199108),(30,11275534473),(31,13423018121),(33,623990696836654924315908603974),(35,33853944816854226757320708),(36,138553297895597),(39,13691617436),(44,628948804444712786571856183464),(45,76775977105067478829572264),(46,841868748213782635218079629394),(47,77380144857966262361792681),(48,1153060608667033781),(49,594281949503743001964382404660),(50,14094456513071877505118),(51,42041886280969409640324259415089127527),(53,14093884498193632993367),(54,616566986015756824024922464425),(55,138553499222109),(56,106663500759188),(60,151738241974293),(61,1026943874570682461),(62,959373384130699413),(63,873797844385112213),(64,1121526615115612389),(65,27985420341),(66,1736821),(69,38219645839416124098475944500787978293),(70,945862965659049165424297771102),(71,628948804444636219330339971240),(74,152837887819799),(75,534854476071662940643379290153),(76,886435798775245869227705221206),(78,4543789653634498269763649038680146),(81,75264524615074624159744136),(82,1062978718367498410),(83,314471832996683501022269333589),(84,579406718878314455673294364725),(87,59487699425111357110273361025476141109),(88,76776087785532471916544086),(89,117659824447540),(90,1026938369697669206),(91,37887054777784629372984966488112382005),(92,42540407648899577765204099463430602905),(93,72544183289048720355262546),(96,1139539913106227261),(100,2039871),(106,7969853728537095381128),(107,15385539390971902132289),(115,623986464710689410995931021415),(116,2776770847472002987373090246116808317588906066),(118,11438062307271121240176),(120,954855488368648232),(122,628948804444739817516207513768),(123,579425457818976429519363784728),(124,77380587629363079415496872),(125,136905305702511),(127,564561109813410781161377669144),(129,41875732781496596981630618445374349399),(134,1245208),(139,1144006670704893992),(141,1144051209583722625),(144,616566986126459810864504283361),(147,2804193353771474157572),(148,38387674854287124984266817),(151,4746653364354816442009974479700006),(154,945862966101816062488135827553),(163,228704928849945),(164,32156849911531383942890506772546369451397944631381),(165,628949711139082009940329488479),(166,76775645045663053291045066),(168,3800421137436624887833),(169,188022998622233),(172,948334610364581552039932911689),(178,1121522215592468649),(180,1387172460663054341),(183,4722938491702924746774),(187,572025879736934501),(190,15385638526245709709394),(191,628949711471168430466410127528),(192,125355802558629),(196,9187564042125930045596),(200,1042414427458313876325893070921),(201,60453375215072732062081096),(203,77379997207428838781845688),(205,1884262),(206,129758144315557),(207,5152356033651359762373089483030652),(209,103371570256202297657557077),(218,93700016026268875944099862),(219,76776087785532471916036120),(223,5152326320067512059392361006891092),(224,38388006945224995593953350),(226,623989487800163852992749183124),(230,5050916746115906569500260863221797),(231,103371053738383026445869120),(236,4722938491703730282518),(237,188421),(238,313095338473008926078493852185105189814313),(239,139654083911805),(241,72544035706064739417169960),(253,463925190397853733),(257,63639386694249442605688002853971861508),(262,213310356422660),(267,314470925933356883129806790729),(271,31608786473561381149676928852361945277752964325380),(272,9372067517708432384168),(273,216059135492100),(275,409),(282,3186692),(285,3284996),(286,4295237656),(288,76170481055981100793766041),(289,5100634116),(291,581636),(296,14020480327867322695777),(297,1139547607875887268),(300,287233222680728990116498522137),(302,1396185707835727876),(303,841866934456118285616611524628),(306,450401749011308548),(308,58490575604183887243813445537062649942),(309,131950053417085),(310,15532581896812766052356),(311,170428463513604),(315,14363033683),(325,1032480683002443303967064236036),(327,38690312137559854132281406),(331,995414279200546964),(334,1747442839941873733),(335,6916616149397709046842848497369112),(341,316951037252314305429921669124),(343,126035239624321692110331908),(347,9298167911833779822632),(348,4685981958109330317353),(354,76776087713466079369166972),(355,572010484829003801),(356,1135030265761734742),(361,72544035543941752653078580),(364,569517102982006556118892789862),(367,11437990237579770593367),(374,616566985240916999089662795929),(383,38388006967746292936794185),(386,1513271052884074568),(390,35062464754049442462212166),(391,9187564042126131470489),(397,140754468577483),(406,38690312209626245337112614),(407,846820507485210177518680334418),(417,106390194929471083827011657),(421,1513271052884082760),(427,1031445823857598628),(430,1144019870548484148),(431,841829755743873562462625898567),(439,1966192),(450,1121520015763841193),(460,72241877984116177035141256),(474,1121515618521759768),(478,39881505357658732152684678414357643329),(479,1720445434923327575),(487,77379554481075717200683161),(491,1135032464785186902),(495,1032512118910730112995267633237),(504,106390158108042179646234701),(506,9371999958216127406176),(513,1139536614638919861),(515,1873567822253924439),(517,66801121486520940615868564),(524,1135028616360984765),(526,9187564039926101622920),(527,500948818359182252274793814245861390483504),(536,106389641527147772022104089),(557,633901773859764867319740244149),(572,126038486647588286246592553),(590,633897842784581568847280406688),(598,132506520756425),(613,38689795655752885721538633),(614,9335174023511820116121),(619,316950432789386484268258631712),(626,9187564043775197585561),(628,128658162294893),(630,9187564022331767832712),(643,1121528814138859684),(648,5152356025791054259347897631572050),(663,8634103164867244302422),(675,75264524561030878875525273),(685,1032474032766629199047190478852),(694,237502297030738),(705,4722938500501367087126),(706,2231322579063163345058536771600422),(713,1144052856703123519),(726,98966247514153),(728,7261696920056801907921662566604884),(741,886437612311612258420926373961),(752,309520072839573508968824971337),(754,1144052858851164289),(755,12618036868861838041113),(757,4686035992510107918361),(759,7708078259142072991507840686792749),(762,9372081028507380973679),(768,38690312092516159733309462),(769,139103590686913),(785,1720445434923302977),(788,3547457),(789,4686036008453630820417),(790,139103993340097),(796,233104250519634),(800,227056936566866),(801,231454983077970),(810,963886877013434452),(812,1026938374865199190),(814,96718751479049958212435993),(815,287230502265566441726429151300),(817,39881505392317424999251759853202014293),(819,112163139592373),(830,235303273775186),(835,3449141),(838,3547445),(841,3449143),(844,3547447),(859,38690312223139243376754770),(863,8412562075508719050920),(868,69827377766453),(873,3449173),(876,1153058407294771353),(877,4685887373722404691993),(881,3514711),(883,3416411),(884,229255959822418),(891,3514721),(903,3481959),(906,3416427),(913,3481969),(916,1121513417821560985),(926,3416445),(941,1035945570563047519),(956,1026938371308290143),(965,1612350796187099177),(970,1396163717401845785),(972,767592345413739787173973622840),(994,2080894),(998,38690312124049605140299801),(1001,106389641527147772961693761),(1009,4722938488406671867926),(1109,846815067319021911687327006790),(1116,4624919292049842893310766252441653),(1118,11438017259177534865495),(1121,1071986469458452675),(1125,38690238400129203314548821),(1128,139104127639708),(1135,1396172513494892585),(1148,1396185709312221209),(1152,3383655),(1159,9445872506202421362892),(1161,8486529212276762550358),(1170,3416405),(1175,3514709),(1176,139101912703165),(1186,139104127590556),(1188,257517220538489256133364318233),(1190,4722929492202600701972),(1195,11363716802699745206292),(1198,188570002571286),(1211,3416373),(1215,42207857174374745554707735771314045013),(1216,1589841045729689694),(1220,7261726628803765668717177940533286),(1229,3449175),(1230,2596462901100410515782318479360068),(1231,1153060607593291957),(1234,12987079853770187407440),(1235,12544348973408136634373),(1241,316951037252296291032754626622),(1246,1720444883154165825),(1253,1540284404780949526),(1257,210015311880286),(1263,911162558709727166457323462729),(1268,14020102025498824900705),(1269,102762974726248130534875156),(1273,102762974726248130534875204),(1277,12617996333166656897049),(1281,316951037768877191486149017662),(1283,210015244632158),(1286,3449191),(1289,9187564034978299257016),(1291,871548477452536443168008872009),(1292,13208364209916567371817),(1293,1387155418031357977),(1294,14093889002892973367383),(1296,1139547610761928924),(1300,316951038064038611314084118588),(1314,114852675792886373922201692),(1317,1139534415548391612),(1320,106390195001530327400898633),(1325,129758144053359),(1330,14020102025498220863580),(1334,128658297356387),(1335,1053965466496483421),(1336,1753174),(1342,14020088499305169035317),(1349,139103322218668),(1353,1080990367829262441),(1360,1396151622773940246),(1363,963886878691065879),(1364,871548476862227120910104010777),(1368,1026937270186041428),(1374,255046176938117856474744537141),(1383,1085498367852232860),(1390,139653010866271),(1396,248),(1397,1878064823200948306),(1400,871548477452536443168008773657),(1402,228707009552478),(1405,454917993022414852),(1407,4722938503800573116498),(1408,14020102025498623123501),(1409,4665508844667796271006966975545426),(1410,188574835138654),(1411,1008922878186037335),(1412,1153060608600146113),(1415,8855473106448706035808),(1417,1572928),(1421,1139547610694721729),(1425,17047224383),(1427,9445872505653202559200),(1432,4868347821979383034426240678101086),(1444,6491133682922640494973756876693549),(1453,8855473082259450224692),(1455,1835104),(1460,1031445275444158659),(1463,107598678054253388684927012),(1473,1085496718383685828),(1482,1540282755446382617),(1483,7261949422343466637974875094573129),(1488,1878064823469400146),(1494,1121528812863496361),(1495,9187564039926101582008),(1504,139103053717676),(1509,15906611389),(1512,11438017276772405805152),(1514,1044961019980849315),(1518,990910679572979865),(1536,129757943210053),(1550,1396185707835727910),(1553,1387155418501259289),(1555,114852638899398226167472220),(1561,846827762958868537010020950038),(1573,93699573304411104028901398),(1574,1080973868778971237),(1580,38387674912839418302316606),(1582,76776087785532471916265524),(1583,38388006981259840396689473),(1601,103366958043230825345597513),(1605,1035951070872600615),(1611,1540287703919812681),(1632,9445872506752512786625),(1636,9298122893429356421191),(1640,138552223965364),(1641,977397681399308482),(1642,1008923978503487577),(1653,76776087785532471916626016),(1656,1053968770869780564),(1659,886437612311621326649788104756),(1661,9371954894725687779380),(1662,5152326321277028228868244218740788),(1672,1144052859925168257),(1677,1008923978503880793),(1678,9298212981914779746415),(1680,138553767395445),(1686,1878069770667597906),(1693,17047347391),(1699,42207857213993058347730278411997265972),(1703,1121502422705283220),(1708,75263934269720269157507208),(1714,6937153604574684619672273482842194),(1726,115461271246285942771671134),(1734,886419475988816397047572480052),(1741,1035933475935141951),(1745,115461271264321232002080862),(1750,900803494331211861),(1753,1121517267789979801),(1754,11438017263578266271816),(1774,77379554359467530467483801),(1782,76171182099814290387951700),(1783,101167217778845),(1784,940902136786913681941151350876),(1794,1035953270701187124),(1796,896341132478321409053808050250),(1803,9371999958215322099796),(1804,9371999958214516793416),(1807,209465556066398),(1813,4868347826211140056044284234530908),(1817,4665518774183152000602024262205492),(1819,995401632870473885),(1828,1121523865665151129),(1840,9371954912317873823828),(1845,11437945212581297979476),(1847,1531277205324603417),(1848,1121528811856863385),(1851,5050894465009030978569448900337857),(1858,9445854480807251943593),(1863,9445854487954077450393),(1867,76776087785532471916527700),(1872,1121528814138859716),(1873,594281343638898659999490498696),(1874,594281343638898659999020548135),(1877,136904567070889),(1878,1085495068914524333),(1895,72544035706055943324147736),(1898,9187491980684071280793),(1912,1121528813467279513),(1916,9298167937128117272665),(1917,6896549164030281332743734305529909),(1921,93700163699300659100418110),(1930,4543794606000335986393295954845832),(1933,846820508370933181112338088030),(1937,136904567333065),(1938,1121513418157105309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1496294 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8447388e8f03c5 0x207c07886db0fde 0x641c288091022 0x15ec3e2857f0afa) (w 0x4c0068609001e 0x274c778826a8033 0x5c36e874d1156 0x203c1c28851057a)) (q (w 0x218c32a8871104e 0x9dc2bd87c50032 0x4c006857f001e 0x3a3c6f64017802a) (w 0x16a00cc2111ce2 0xe5c43382bb083a 0x1a5c37486e3088e 0x2a9c01e87990d22))) (q (q (w 0x209c01481ef0032 0x1f142be88630caa 0x15fc0078277010a 0x4c2bd800d0c12) (w 0x6600b8139002a 0x39dc19c827b0885 0xd6c5d7841d0146 0xa61e68609096e)) (q (w 0x6dc049895d1729 0xa402d814b0162 0x15fc2be803d0b5a 0x34007857b0f8a) (w 0x5c09681390026 0x2e2014c019002a 0x18242bf8d5901aa 0xf3400b81390026)))) (q (q (q (w 0xde00680290422 0x12424e8cd10831 0x39c401b82eb079e 0xa41088e4901e6) (w 0x4c0068609001e 0xd5a014c0170272 0x14ac0ee40378646 0xf609c8a931662)) (q (w 0xf2020c41714e1 0x4e407387c503be 0x141c48080ae807b 0x25241b881050d9e) (w 0x1b6c42988b90762 0x2142bd87c500ea 0x4b409c857f04ee 0x16142928120808b))) (q (q (w 0x2dc15e80a90956 0x1143fc87f51b5a 0xf40968277010a 0x1f1400780190082) (w 0xa409c801b003e 0x15ec0098015002e 0x1fc201ec57d0afe 0x106414882502a2)) (q (w 0x11642985eb0fe9 0x11424a83ed0079 0x6c00f80e70082 0x5c09c80190052) (w 0x15ec3e28013002a 0x4e2bf800f04ee 0x3b546268c2301fd 0x1d6c32a877919ee))))) (q (q (q (q (w 0x3164385868d081e 0x13640be824d0ada 0x292c510899f0436 0x9dc042857b0f8a) (w 0x3ec304857f001e 0x180c3168a6d0022 0x562be800d0026 0x3fc0d184970fe9)) (q (w 0x3cc6ee8026802f 0xdd200cc6090422 0x68c00b8efb00ea 0x1b8c38785b10032) (w 0x38cc33e8639125e 0x63c0c58e2b04a6 0x2a2c11b85b909b2 0x15ec3e2801507c6))) (q (q (w 0x15fc0078277010a 0x18b453680110c12 0x15f400680130c06 0x204408b8b94802b) (w 0x1a340d18a1b0216 0x19f42b680630dc6 0x45a00bc0a114da 0x32462c875b1432)) (q (w 0x3dc04c8e490912 0x2ec00b870f06de 0x541c2808f0c72 0x18b430180fb14da) (w 0x9dc00680130022 0x15fc2be800f010a 0xa3a006c57b0f8a 0x224c2ed815915f6)))) (q (q (q (w 0x7bc0b488df110e 0x3e3a786930d0e 0x204c40b80a71029 0x2d443c400f801e) (w 0x562ed80248027 0x198a00bc447110a 0x221c02e85db0db2 0x1b4c702800f002e)) (q (w 0x2342007c3690e9e 0x3c10280611c6e 0x29b458483e30026 0x3456e87c50afa) (w 0x17f4008857b0afe 0x267c71b8944801f 0x5e2fe820500c2 0xa44232811500e1))) (q (q (w 0xe3c1b682bb0526 0x167406c8303073e 0x6cc25982551a76 0x2b740cb8289093a) (w 0x1b4c2bd857f001a 0x2f2c2be80811336 0x83c10880f68033 0x145c06780cb0032)) (q (w 0x15f44a285150102 0x66008836f0bfa 0x67478d801519ed 0x13418d8037000e) (w 0x6448785b90096 0x3456e87c50afa 0x266c2fe857b0afe 0x441b7874f141a)))))) (q (q (q (q (q (w 0x1e00b844d06d2 0x214a00accc10b6d 0x176c50b82111d1e 0xf8c00388750ff2) (w 0x2b743e2800f002a 0x17f42bd857f001a 0x441b787530dee 0x24c428b85b8800f)) (q (w 0x3e00a84011782 0x359467884b1164d 0x3456e857d001e 0x562fe857b0afe) (w 0x29b458d8ab110d1 0x20a200ac57d002a 0x21d40098e6f002e 0x266c00a8007172a))) (q (q (w 0x31642e7874f0da6 0x3456e87c50afa 0x3e200ac57b0afe 0x2e5200bcb270966) (w 0x2b743a780071336 0x2c6c00b80130af6 0x44064801501f6 0x15f42bf800d0bfa)) (q (w 0x14ac2ed8886800f 0x228422380208033 0x19200dc0110b3e 0x14ac00c8869000e) (w 0x2b743e2857d0036 0x2c6c00b857b0afe 0x44064801501f6 0xdba003c00d0bfa)))) (q (q (q (w 0x15f40038aff0032 0x15ec2bf8add0f8a 0x4400680c9002a 0x167425e8814800f) (w 0xf2c108878b10ae 0x224c78188950b96 0x3a142458d8c802b 0x15dc67e882f078e)) (q (w 0x2142b38659002a 0x4422d401581f6 0x5e2fe800f1636 0x283400b801506dd) (w 0x3ec2e7874f0d26 0x15f40428b1b001e 0x15fc0068add0f8a 0x3242fe80110af6))) (q (q (w 0x8d44ef829c802b 0x176c4ce84db1c12 0x21d443b891310f6 0x1c8c1b783670eee) (w 0x173c3a687510e2a 0x9dc58d800f01f6 0x32400a800706ca 0x2b743e2857d0bfa)) (q (w 0x442bd857f001a 0xf9c5548094800f 0x8ec327820d068e 0x2a840f68b49046a) (w 0x21d441f887d0496 0x1a1c05983670eee 0x1d4c37b874f0d26 0x3e6be87550c52))))) (q (q (q (q (w 0x56323807912ad 0x20ec42181651015 0x211464b844711be 0x563ca8369002a) (w 0x111c41d81651085 0x7b44058845192e 0x209200ac01503de 0x38144178f231906)) (q (w 0x15fc0068add0afa 0x8d400a40178af6 0x266c34986870afa 0x7643b640158c86) (w 0x1f1400b801503b6 0x3408d857f15ba 0x56321899b0af6 0x2d240fd80790395))) (q (q (w 0x1e540f682b90c8e 0x221c4158841046a 0x1a1c1b780150ef6 0xda43aa86290d26) (w 0x35f43a7800f0c86 0x2b743e2857d0236 0x562bd857f001a 0x5e4218f231075)) (q (w 0x366c42084471906 0x190c4cd80150496 0x46c6be874f001e 0x3456e87c50afa) (w 0xf8200ac57b0afe 0x277c121830907ce 0x3c8c2368b4910a6 0x14ac1258c1d03da)))) (q (q (q (w 0x20fc43e80131052 0x543bb887510f2 0x1a4c343800f0c86 0x1c8c3a686e70e9e) (w 0x35f43aa86290ea2 0x2b743e2857d0236 0x1c2bd857f001a 0x974414400f8022)) (q (w 0x1d3c3498777107e 0x1f142be811b1afa 0x15ec2bf800d15ba 0x7b413740158022) (w 0x1a4c7918d470ede 0x3c2b480151906 0x46c6be874f1336 0x1f1456e80070afa))) (q (q (w 0x15fc00680110af6 0x215c2bb8d468033 0x12f47518f148037 0x3c0c09582130076) (w 0x15f42bb8c1d006a 0x341b7857b0f8a 0x3c5200fc3c70afe 0xec25e832d1d4a)) (q (w 0xb4c3f8882d0426 0x6400d83c7003e 0xdbc2b4899b1906 0x35f43a7869311f2) (w 0x3456e857d0236 0x3c00a80110afe 0x662bd87c5000e 0x98404380c101f5))))))) (q (q (q (q (q (q (w 0xf8c01c837f083e 0x21641d387d30686 0x7b41e588931e46 0x1e0c41787ff0aee) (w 0x1d3c34988f90032 0x1d4c37b87510e46 0x46c6be87550c52 0x15ec56e87c50afa)) (q (w 0xdbc003800f002a 0x662bf800d0022 0x325c00bc577002d 0x266c00c88451046) (w 0x15f408d8d7d0e9e 0x15fc0068add0f8a 0x3c00a80110af6 0x280c42a4019800e))) (q (q (w 0x15dc44282471e46 0x643bd88871056 0x1f142be811b06de 0x3c008857b001a) (w 0x320c00b4019800e 0x92c6cd835d1082 0x3c2b480150032 0x46c6be874f1336)) (q (w 0x3456e87c50afa 0x44003857b0afe 0xbc1058032801f 0x54c41d87f3078e) (w 0x15f441f8845192e 0x3c8c03340158afe 0x5e008800d0afe 0x36cc39485b30065)))) (q (q (q (w 0x214a00cc3cb0416 0x10c43fc401b8326 0x1d3c1f184030322 0x197200fc7530dee) (w 0x1fe42de81f50436 0x277c00f8b9709b2 0x5c295801b0922 0x3408d8add0f8a)) (q (w 0x1d443918a0d0af6 0x6407687550c52 0x5400886930afe 0x21e200ac74f1336) (w 0xb7c43a4017917a 0x3c00c8017002a 0x46c6be874f0d26 0x3456e87c50afa))) (q (q (w 0x44003857b0afe 0x111c75581a2801f 0x73c00b8e6b077a 0x35f43a7899b0d26) (w 0x2b743e2857d0236 0x15fc13b857b001a 0xfc413289f2802b 0x219c3bf84cb0742)) (q (w 0x5e042888500f6 0x13345e889b31b69 0x1b4c22380171d56 0x1d4c37b874f0d26) (w 0x9dc56e857d1afa 0x46c591836f0afe 0x542bd87c5001a 0x1f4c10f40178022))))) (q (q (q (q (w 0x21141d083e50252 0x5c3c1888710d2 0x1d34373874f1336 0x15f46be87530dee) (w 0x15fc13b808515ba 0x1f14006811b06de 0x25fa00bc0110af6 0x218c00983e5099a)) (q (w 0x15f400a801710ea 0x15ec2bf800d15ba 0x84c00540158022 0x25fc04888110017) (w 0x92c55082b90ff2 0x21f44148e6f07ca 0x21d443c8863107e 0x312a00bcadd0f8a))) (q (q (w 0x6d41d0883d0496 0x111c04540198722 0x2c02c82d3006a 0x80a005c36f0f8a) (w 0x20943a786d306be 0x3c6c1c783e514a2 0xdbc0058d1b1aca 0x21432187530dee)) (q (w 0x5c00c81db0122 0x1a4c4cd82770da6 0x2b7408d8d7d0e9e 0x3354136400b8f8a) (w 0x5c00c81db0016 0x21413b8643002a 0x1b4c349899b001e 0x1c08d8d7d0e9e)))) (q (q (q (w 0x3456e87c50afa 0x1e008857b0afe 0x3c8c25883df104d 0x1ac17f874d104a) (w 0x1f1462e8b5b1066 0x33ec2be882f1056 0x342bd8007106e 0x269436683048017)) (q (w 0x1b9c37a822707c2 0x54c1d486dd1336 0xd9c1668e710fe2 0x26ca007c53f07d2) (w 0x3c4128011849a 0x20ac4178cfb0016 0x2b743e2857d106e 0x15ec003857f001a))) (q (q (w 0x443e2400f86ce 0x27a2008c3670af6 0x133c79284d9010a 0x1b9c1f082f9159e) (w 0x15fc0068add0e7a 0x101c00ac3e90af6 0x1494008885f1c32 0x15ec00387c50afa)) (q (w 0x346c157401186ce 0x1fd42a3808510a2 0x320c0a9885f0ede 0x17143a7874d1336) (w 0x3456e87c50022 0xd9c2bd80070afe 0x21414588688023 0xb642e285470e9a)))))) (q (q (q (q (q (w 0x3c940c440178f06 0x2994696889310d2 0x541f0889f098a 0x3456e873d0dce) (w 0x22941f4857b0afe 0x66292857d000e 0x5c00c874d00c9 0x229442c83e9074e)) (q (w 0x2b743e2857d0022 0x15ec003857f001a 0x1b4004401186ce 0x221c2f38f1b0ff6) (w 0x15f41fa8b0510aa 0x15fc0068add0f8a 0x151c3fd40098af6 0x1d3c4cd85e71e36))) (q (q (w 0x221c42a80090b8a 0x2b743e2857d0022 0x262bd857f001a 0x10a008c00d16bd) (w 0x3324006806d1d56 0x15f400388a50afe 0x230c669855c802f 0x3a8404085470b3a)) (q (w 0x5444c488050956 0x5c15b8495025a 0x181c10285251a3a 0x217c64186e10e1e) (w 0x1f1400885d7114a 0x3456e857d000e 0x1d3c503857b0afe 0x229442f8c831336)))) (q (q (q (w 0x15f400480110bae 0x15fc0068add0f8a 0x261b3857b000e 0x144436985d704bd) (w 0xa0c12285cf0e9e 0x13c6a78def00e6 0x3aac2568ead0cce 0x15ec2bf8add0f8a)) (q (w 0xe7c73884b70c0e 0x81450983c700de 0x2212008c00d000e 0x175c44387fb04b2) (w 0x15fc56e87c50afa 0x5e00680850af6 0x229440282590041 0x15fc56e857d002e))) (q (q (w 0x39c429f83670af6 0x284c1e38085073e 0x340038009040a 0x34742eb83f4802f) (w 0x353c03f82a51706 0x3ab40088667009e 0x15f400b84ad17aa 0x1c006857b0f8a)) (q (w 0x2425b820506ce 0x34740748aa68023 0xa941228b830fc6 0x353c6f7807f0506) (w 0x2f547568667009e 0x2b743e2857d095a 0x181c1b3857b0afe 0x1bc1cf8e71096e))))) (q (q (q (q (w 0x241028a13078e 0x5e008800d000e 0x66274894d1c2d 0x21943fb8015028d) (w 0xf1c7388367001a 0x4400482051426 0x17c0c084d0802b 0x6400a894d09b2)) (q (w 0x15f46a781d100e6 0xf1c1cf86070af6 0x4400482051426 0x169a00ac0170a4a) (w 0x1f1400a821b1c3e 0x2142bd857f15ba 0x81450983c700de 0x4400680070012))) (q (q (w 0x24c12687e2802b 0x39c42bd87c5100a 0x241028a13073e 0x2a9a00bc011000e) (w 0x160c3a681db055e 0x4400b80150b8a 0x284c1cf83c7010a 0x2b743e280091ce2)) (q (w 0x8142bd857f001a 0xcbc75582208013 0x27ec3e2857d1d9e 0x15ec2bf800d15ba) (w 0x13c427780008023 0x1bc52285a307c2 0x6373873d010a 0x2241e5840b1b65)))) (q (q (q (w 0xdbc00880010e52 0x1d341b3858303b6 0x2b742e2874f1336 0x340048d110afe) (w 0x462bd80070f8a 0x2f7404482970481 0x1ffc7558102802b 0x1f142be80151d9e)) (q (w 0x1c2bd8d11040a 0xc0bf4017801a 0x215200ccd1b19aa 0x54c1d58ceb1e46) (w 0x441cf8019002e 0x17143a7899b0afa 0x24688857f15ba 0x15ec00387c5001a))) (q (q (w 0xf4c00a817e8023 0x54c42f88050006 0x44452888f1906 0x15f42e2874f1336) (w 0xd9c2bf8add0f8a 0x15ec0048d11040a 0x101a001c00d000e 0x14ac3c188870002)) (q (w 0xd9c56e87c506de 0x2400185f51a22 0x15ec0068007001e 0x1f12000c57d0afe) (w 0x34442bf8add160a 0x4600680070af6 0x5c29583cb0ffd 0x44587815306de)))))))) (q (q (q (q (q (q (q (w 0x2400185f50002 0x15ec3e2857d001e 0x28a2000c007001a 0x15cc56e852b044a) (w 0x340038d1100de 0x15ec3e2857f06de 0x30044f940038002 0x12c46d1829f0102)) (q (w 0x224c1d082030db6 0xc3c1888710d2 0x15fc56e87c50afa 0x1bc000857304ae) (w 0x34003857b1a22 0x232c57d81c08007 0x13ac74b8ceb0f06 0xdbc001844d02ee))) (q (q (w 0x15ec3e2857d1a22 0xe166800d000e 0xc73886c90139 0x15ec2bf8add0f8a) (w 0x1bc00083670386 0x6fa001c00d000e 0xf54730801d175a 0xd9c3e280a10db6)) (q (w 0xa7c4d3802a8013 0x3c6c14586dc801f 0x2c1c2b9800f0ef6 0x214411e84d6801f) (w 0x3e583800f10ca 0x175c78d80830db9 0x2b743e28009001e 0x1bc001819b04ae)))) (q (q (q (w 0x1c2bf800d0afa 0x221a001c0010af6 0x343e2857d0d92 0x1a42004c0010af6) (w 0x3c8c0f2888508f2 0x2eb442a82b71916 0xc2be839f0756 0x40f880930012)) (q (w 0x175c00680071a22 0x322a007c57b0f8a 0x1a6444481e500da 0xe4436e86e51742) (w 0x15f468885d7001e 0x15fc0068add0f8a 0x15cc1b380070af6 0x7c404980090006))) (q (q (w 0x1f14049816f0002 0x15ec2bf800d15ba 0x2dbc409400f8002 0x19045d681cd0dfa) (w 0x46226844719d6 0x29403e8163009d 0x22140408b690562 0x1fec04382930022)) (q (w 0x29bc1f4837f06fa 0x1c006857d07c6 0x42b983670af6 0x4600780090006) (w 0xf8450e8309008d 0x1ba43a785a30bde 0x266c39e89770dce 0x215415e83970dba))))) (q (q (q (q (w 0xd9c35b88851e46 0x15ec2bf8add0f8a 0x5e006877b0ae6 0x2eb43488c8b03c9) (w 0x11342238ceb0dd2 0xc003857d002e 0x1f141b386b70022 0x15fc0068add0012)) (q (w 0x1b2400085730af6 0x46000857b0f8a 0x5e2bd86c90f89 0x21544cd82bd072d) (w 0x33ac0468f230e9e 0x5c444881300da 0x1c2be801103de 0x1f141b386b70006))) (q (q (w 0x15fc0068add0012 0x4600085730af6 0xaa00bc0971109 0x432008c01103b6) (w 0xaf400b40198796 0x39c427288550956 0x175c5d687fb1026 0x3c00c80111a22)) (q (w 0x343e280030012 0xe000857b000e 0x174c68884ab0b39 0x2418781348013) (w 0x4d2007c88f0422 0x39c1078bad0012 0x266c44d874f001e 0xe9c15e8c97157a)))) (q (q (q (w 0xd9c0e18add059a 0x226a004c88f114a 0x21c47918d2115d6 0x54c36e89251cde) (w 0x15f445283670386 0x3e0068007111e 0x214037814910e1 0x8c37b8f230962)) (q (w 0x1d3c3a986d31336 0x20147388d11026a 0x15f4004885f001e 0x70c2bd857f15ba) (w 0x1c001888f0002 0x3a844564009801a 0x10c45982930896 0x332410b865f061a))) (q (q (w 0x214037887110be 0xe7c44783cb07a6 0x13b4688819e8023 0xfc07380310256) (w 0x44402800f1992 0xc452888f0012 0x1f142be80010386 0x1c2bf800d15ba)) (q (w 0x260457840018af6 0x1b2444040038a56 0x40068875000e 0x262bd87c50afe) (w 0x136410d86bf09a1 0x4bc2928c270b4e 0x12ac09681dd07ae 0x284c2ce88110912)))))) (q (q (q (q (q (w 0x15f443c8add175a 0x3443a85d70592 0x1c440857b0f8a 0x40048829040a) (w 0x772007c6070afe 0x744408818114b6 0x1364297821b00da 0x21dc61385a7091a)) (q (w 0xf54792818907ae 0x15f443c8add10a6 0x3443a85d70592 0x1c440857b0f8a) (w 0x40048829040a 0x34b2008c00f0afe 0x9dc43180e90026 0x15f40078011078e))) (q (q (w 0x21d42eb82c915ba 0x22042bd87c5001a 0x40048829000e 0x214a007c73d0afe) (w 0x2c40018eab0442 0x15f443c8add10fa 0x3443a85d70592 0x1c440857b0f8a)) (q (w 0x2bd2001c57f0ff2 0x244148003001e 0x3443a85d715ba 0x4440857b0f8a) (w 0x2bd2004c57f000e 0x3443a85d715ba 0x4440857b0f8a 0x20a2007c57f000e)))) (q (q (q (w 0x39c404285730a8e 0x204423c88768023 0xed42728bad0956 0x15f42bf800110f2) (w 0x4e00780090142 0x1ddc4318d1b0515 0x151c0098828802f 0xb247388011002e)) (q (w 0x1f1400688750bae 0x1c00088810af6 0x4600780090afe 0x178421684ef024d) (w 0x12441a485731602 0x3c8c00a88531052 0xb243bb8257076a 0x2c4007873d0422))) (q (q (w 0x14ac2e287530dee 0x24050801106de 0x175c56e857d10f2 0x4440800d10ea) (w 0x15ec00387c50afe 0xec19883988027 0x133c0a683d30962 0x21ec17c885301ea)) (q (w 0x29141f0821709b2 0x21413b886304a2 0x441b780b10026 0x24007873d0dce) (w 0x21e416488810bae 0x1f142be800110ea 0x1c2bf800d15ba 0x35c3a640018af6))))) (q (q (q (q (w 0x2b742f287c50c46 0x441f800d0592 0x15fc00388810af6 0x2240e28db28013) (w 0x241da800f8e52 0x1cf453e88290142 0x17943e286230e9a 0x34164887515ba)) (q (w 0x22042bd8001107e 0xd2a004c57f000e 0x309c27982230d96 0x5cc79183d710ee) (w 0x14fc133826310a6 0x3845548cd50766 0x1fe4134800303ea 0x18a453e88290012))) (q (q (w 0x1d4c3aa873d0dee 0x220412586230e9a 0x1ddc43a82c9107e 0x17942bf8add0f8a) (w 0x342bd80070002 0xea458289ca8007 0x156c3a640098126 0x317c27184f309ea)) (q (w 0x1dec42088850c46 0x2212004c3670012 0x2c0a008c843058e 0x442b7800907d2) (w 0x2b743e2857d1e46 0xd9c00385e50afe 0xc2bd800d0002 0x215412586008013)))) (q (q (q (w 0xefa008c0931082 0xea44e5899b0e9e 0x1f1404980090022 0x15ec00380010bca) (w 0x18aa004c003001a 0x64c79187fd0ade 0xd9c12583e91366 0x15f43f987ff0ff6)) (q (w 0xc2f28add0f8a 0x42bf8007058a 0xb14004800d0af6 0x15ec000857f000e) (w 0xa2c3a64009801a 0x1fdc3fd8761137a 0x1bc66a87cd0fe6 0xb14004808504ee))) (q (q (w 0x17942bf8add0f8a 0x342bd80070002 0x1bc31540098006 0x1c2bf8add010a) (w 0x462bd87c5001a 0xf2c003800d001d 0xaac404400f8012 0x209479182ed105a)) (q (w 0x2c3b4882f192e 0x4400783e914fa 0x1d3c3a6899b0e7a 0x15fc2be824b137a) (w 0x1c00085e50f8a 0x24001800d0af6 0x37c2005c0011626 0x1d3439e808500de))))))) (q (q (q (w 0x1f1400588410c46 0x2b7400380010bca 0x462bd857f001a 0x3c41585730059) (w 0x21041b3824b0022 0x15f4005877b110e 0x4006857b0f8a 0x3c8c011400b8006)) (q (w 0x21344de874f001e 0x17942c989b310be 0xd9c2bd87c50002 0x2294006888f0006) (w 0x3e003800b0afa 0x37c0398591017d 0x144f581490122 0x1bc77c88711866))) (q (q (w 0x1bdc1e9800f010a 0x1d4c42f86d31336 0x26f41b389b30e9e 0x2294447884d0b26) (w 0x179400180090016 0x3456e80070002 0x15f42bf857b0f8a 0x15d2)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h13 h17 h23 h27 h29 h33 h39 h45 h60 h123
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u77 := (R u13 Z580 13)
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u91 := (R u27 Z1322 27)
  have u93 := (R u29 Z1428 29)
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u27 Z1229 27) 29) 57)
  have good : Claims4 f s1496294 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4027,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1412,Z2372,Z3305⟩,⟨⟨Z454,Z4130,Z454,Z454⟩,Z1635,(R Z2620 u59 59),Z3546⟩,⟨(R u65 Z830 65),(R (R Z1900 u69 69) u109 109),Z2784,Z3778⟩,⟨(R u70 Z1089 70),(R (R Z2167 u105 105) u122 122),(R u123 (R u121 Z3036 121) 123),Z3926⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4047,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u29 Z1485 29),(R Z2434 u109 109),Z3331⟩,⟨⟨Z527,Z4154,Z527,Z527⟩,Z1720,Z2677,Z3596⟩,⟨Z886,(R u70 Z1947 70),Z2804,Z3828⟩,⟨(R u71 Z1155 71),Z2224,Z3172,Z3947⟩⟩,⟨⟨⟨Z190,Z4094,Z190,Z190⟩,(R Z1531 u93 93),Z2485,Z3386⟩,⟨Z577,Z1773,Z2700,Z3658⟩,⟨Z974,Z2011,Z2863,Z3876⟩,⟨Z1213,Z2260,Z3219,Z3982⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4112,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1609,(R (R Z2588 u113 113) u122 122),Z3488⟩,⟨Z758,Z1831,Z2757,Z3721⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),Z2061,Z2909,Z3903⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u45 Z2297 45) u61 61),Z3278,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1416,(R Z2378 u109 109),Z3309⟩,⟨⟨Z463,Z4142,Z463,Z463⟩,Z1639,Z2647,Z3568⟩,⟨Z858,(R u6 Z1915 6),Z2788,Z3784⟩,⟨(R u70 Z1097 70),Z2174,(R u123 Z3083 123),Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4053,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1492,Z2456,Z3339⟩,⟨⟨Z551,Z4158,Z551,Z551⟩,Z1727,Z2683,Z3616⟩,⟨Z896,Z1952,Z2808,Z3835⟩,⟨Z1176,Z2230,(R Z3182 u61 61),Z3959⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4098,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u29 Z1538 29),(R u57 Z2493 57),Z3415⟩,⟨(R u70 Z673 70),Z1778,(R Z2721 u61 61),Z3670⟩,⟨Z978,Z2028,Z2884,Z3880⟩,⟨(R Z1292 u25 25),Z2264,(R (R Z3234 u59 59) u61 61),Z3990⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4117,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1613,Z2594,Z3501⟩,⟨Z772,Z1839,Z2762,Z3735⟩,⟨(R u6 Z1060 6),Z2117,(R u57 Z2917 57),Z3907⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),(R u45 Z2332 45),Z3291,Z4011⟩⟩⟩,⟨⟨⟨⟨Z35,Z4038,Z35,Z35⟩,Z1420,(R u45 Z2383 45),Z3318⟩,⟨⟨Z474,Z4146,Z474,Z474⟩,(R (R Z1687 u105 105) u113 113),Z2653,Z3574⟩,⟨(R Z868 u17 17),(R u6 Z1924 6),Z2793,Z3791⟩,⟨(R u70 Z1103 70),(R Z2193 u59 59),(R u123 Z3087 123),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4058,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1518,Z2461,Z3373⟩,⟨⟨Z560,(R Z4162 u60 60),Z560,Z560⟩,Z1736,Z2687,Z3632⟩,⟨Z925,(R u71 Z1994 71),Z2835,Z3841⟩,⟨(R Z1187 u23 23),Z2238,Z3199,Z3969⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),Z4102,(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,(R (R Z1582 u91 91) u93 93),Z2562,Z3432⟩,⟨(R u70 Z679 70),Z1801,(R (R Z2748 u113 113) u125 125),Z3708⟩,⟨Z996,Z2043,Z2891,Z3884⟩,⟨(R (R Z1317 u89 89) u122 122),Z2268,(R Z3261 u125 125),Z3995⟩⟩,⟨⟨⟨(R (R (R Z417 u77 77) u89 89) u105 105),Z4121,(R (R (R Z417 u77 77) u89 89) u105 105),(R (R (R Z417 u77 77) u89 89) u105 105)⟩,Z1625,Z2604,Z3512⟩,⟨Z781,Z1848,Z2768,Z3758⟩,⟨(R u6 Z1069 6),Z2140,(R u57 Z2952 57),Z3916⟩,⟨(R u27 Z1378 27),Z2340,Z3295,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4043,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R u29 (R Z1450 u25 25) 29) u61 61),(R Z2429 u109 109),Z3323⟩,⟨⟨Z504,(R Z4150 u60 60),Z504,Z504⟩,Z1707,Z2660,Z3579⟩,⟨Z878,(R u70 Z1940 70),Z2800,Z3817⟩,⟨(R u71 Z1146 71),(R u123 Z2206 123),Z3097,Z3940⟩⟩,⟨⟨⟨Z163,Z4062,Z163,Z163⟩,Z1523,Z2479,Z3380⟩,⟨⟨Z570,(R Z4166 u60 60),Z570,Z570⟩,Z1745,Z2691,Z3652⟩,⟨Z951,(R u71 Z2002 71),Z2854,Z3868⟩,⟨Z1204,Z2255,(R (R Z3206 u122 122) u125 125),Z3977⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4107,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1590,Z2566,Z3469⟩,⟨(R u71 Z729 71),Z1823,Z2753,Z3715⟩,⟨Z1002,Z2051,Z2904,Z3896⟩,⟨(R Z1321 u122 122),(R u45 (R u13 Z2280 13) 45),Z3268,Z4001⟩⟩,⟨⟨⟨(R (R Z443 u9 9) u14 14),Z4126,(R (R Z443 u9 9) u14 14),(R (R Z443 u9 9) u14 14)⟩,Z1629,(R Z2615 u59 59),Z3522⟩,⟨Z790,Z1852,Z2780,Z3763⟩,⟨(R u6 Z1076 6),Z2154,(R u57 Z2956 57),Z3920⟩,⟨Z1386,Z2367,Z3301,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1413,Z2374,Z3306⟩,⟨⟨Z457,Z4131,Z457,Z457⟩,Z1636,(R u123 Z2638 123),Z3563⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1902 u69 69) u109 109),Z2785,Z3780⟩,⟨(R u70 Z1091 70),(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3037 121) 123),Z3927⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,(R u29 Z1486 29),Z2435,Z3333⟩,⟨⟨Z528,(R Z4155 u60 60),Z528,Z528⟩,Z1721,Z2678,Z3613⟩,⟨Z889,(R u70 Z1949 70),Z2805,Z3829⟩,⟨(R u71 Z1156 71),Z2225,(R Z3179 u61 61),Z3953⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4095,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1532 u93 93),Z2486,Z3388⟩,⟨Z578,Z1774,Z2707,Z3660⟩,⟨Z975,Z2022,Z2880,Z3877⟩,⟨Z1269,Z2261,Z3221,Z3983⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4113,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1610,(R (R Z2589 u113 113) u122 122),Z3491⟩,⟨(R (R Z760 u14 14) u15 15),Z1836,Z2758,Z3722⟩,⟨Z1037,(R u57 Z2067 57),Z2910,Z3904⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2329,Z3279,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4035,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1417,(R Z2379 u109 109),Z3310⟩,⟨⟨Z466,Z4143,Z466,Z466⟩,(R u65 Z1670 65),Z2648,Z3569⟩,⟨Z860,(R u6 Z1918 6),Z2790,Z3786⟩,⟨(R u70 Z1099 70),Z2177,(R u123 Z3084 123),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1494,Z2458,Z3341⟩,⟨⟨Z552,(R Z4159 u60 60),Z552,Z552⟩,Z1730,Z2684,Z3617⟩,⟨Z898,(R u71 Z1988 71),Z2811,Z3837⟩,⟨Z1178,Z2232,(R Z3183 u61 61),Z3963⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4099 u60 60),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u27 Z1541 27),(R u57 Z2499 57),Z3417⟩,⟨(R u70 Z674 70),Z1798,(R Z2722 u61 61),Z3690⟩,⟨Z989,(R Z2034 u39 39),Z2885,Z3881⟩,⟨(R Z1293 u25 25),Z2265,(R Z3235 u61 61),Z3991⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4118,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1615,Z2595,Z3508⟩,⟨Z775,Z1844,Z2764,Z3737⟩,⟨(R u6 Z1063 6),Z2126,(R u57 Z2926 57),Z3908⟩,⟨Z1375,(R u45 Z2334 45),Z3292,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4040,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1421,(R u45 Z2385 45),Z3319⟩,⟨⟨(R u27 Z484 27),Z4147,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1693,Z2654,Z3575⟩,⟨Z873,(R u6 Z1925 6),Z2794,Z3792⟩,⟨(R u71 Z1139 71),(R Z2194 u59 59),(R u123 Z3088 123),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4059,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1519,Z2463,Z3375⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,Z1741,Z2688,Z3641⟩,⟨Z928,(R u71 Z1997 71),Z2836,Z3854⟩,⟨Z1194,Z2241,Z3200,Z3971⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4103,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1583 u91 91) u93 93),Z2563,Z3434⟩,⟨(R u71 Z717 71),Z1803,(R Z2750 u125 125),Z3710⟩,⟨Z998,Z2045,Z2898,Z3885⟩,⟨(R (R Z1318 u89 89) u122 122),Z2269,Z3264,Z3996⟩⟩,⟨⟨⟨Z421,Z4122,Z421,Z421⟩,Z1626,Z2606,Z3515⟩,⟨Z784,Z1849,Z2770,Z3759⟩,⟨(R u6 Z1071 6),Z2141,(R u57 Z2953 57),Z3917⟩,⟨(R u27 Z1380 27),Z2341,Z3296,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4044,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1481,(R Z2430 u109 109),Z3325⟩,⟨⟨Z507,Z4151,Z507,Z507⟩,Z1710,Z2663,Z3589⟩,⟨Z880,(R u70 Z1941 70),Z2801,Z3823⟩,⟨(R u71 Z1148 71),(R u123 Z2216 123),Z3098,Z3941⟩⟩,⟨⟨⟨Z187,Z4090,Z187,Z187⟩,Z1525,Z2482,Z3382⟩,⟨⟨Z574,Z4167,Z574,Z574⟩,Z1746,Z2692,Z3653⟩,⟨Z952,(R u71 Z2003 71),Z2857,Z3873⟩,⟨Z1207,Z2257,(R (R Z3207 u122 122) u125 125),Z3979⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4108,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1595,Z2567,Z3470⟩,⟨(R u71 Z730 71),Z1824,Z2754,Z3716⟩,⟨Z1003,Z2054,Z2905,Z3897⟩,⟨(R u27 Z1328 27),(R u45 (R u13 Z2283 13) 45),Z3272,Z4003⟩⟩,⟨⟨⟨Z450,Z4127,Z450,Z450⟩,Z1630,(R Z2616 u59 59),Z3524⟩,⟨Z791,(R u45 Z1860 45),Z2781,Z3764⟩,⟨(R u6 Z1077 6),Z2161,(R u123 (R u121 Z3026 121) 123),Z3923⟩,⟨Z1387,Z2368,Z3302,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1414,(R Z2376 u109 109),Z3307⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,Z1637,(R u123 Z2640 123),Z3564⟩,⟨Z845,(R u6 Z1909 6),Z2786,Z3782⟩,⟨(R u70 Z1093 70),(R Z2169 u122 122),(R u123 (R u121 Z3039 121) 123),Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4051,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u29 Z1488 29),Z2437,Z3335⟩,⟨⟨Z529,Z4156,Z529,Z529⟩,Z1722,Z2681,Z3614⟩,⟨Z892,(R u70 Z1950 70),Z2806,Z3830⟩,⟨Z1163,Z2227,(R Z3180 u61 61),Z3955⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4096,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1534,Z2487,Z3390⟩,⟨Z579,Z1775,Z2712,Z3665⟩,⟨Z976,Z2023,Z2881,Z3878⟩,⟨(R Z1290 u25 25),Z2262,(R (R Z3232 u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4115,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1611,(R (R Z2591 u113 113) u122 122),Z3495⟩,⟨(R (R Z761 u14 14) u15 15),Z1837,Z2760,Z3724⟩,⟨(R (R Z1051 u69 69) u93 93),(R u57 (R u45 Z2070 45) 57),Z2911,Z3905⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u45 Z2330 45),Z3280,(R Z4009 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4036,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1418,(R Z2380 u109 109),Z3314⟩,⟨⟨Z469,(R Z4144 u60 60),Z469,Z469⟩,(R u65 Z1673 65),Z2650,Z3570⟩,⟨Z863,(R u6 Z1920 6),Z2791,Z3787⟩,⟨(R u70 Z1100 70),Z2179,(R u123 Z3085 123),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4056,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1496,Z2459,Z3351⟩,⟨⟨Z553,Z4160,Z553,Z553⟩,Z1731,Z2685,Z3619⟩,⟨(R u27 Z907 27),(R u71 Z1991 71),Z2817,Z3839⟩,⟨Z1181,Z2234,Z3184,Z3965⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4100,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u29 (R u27 Z1547 27) 29),Z2541,Z3420⟩,⟨(R u70 Z676 70),Z1799,(R Z2724 u61 61),Z3696⟩,⟨Z990,Z2038,Z2888,Z3882⟩,⟨(R Z1294 u25 25),Z2266,(R Z3236 u59 59),Z3992⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4119,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1616,Z2598,Z3509⟩,⟨Z777,Z1846,Z2765,Z3739⟩,⟨(R u6 Z1065 6),Z2138,(R (R (R u57 (R Z2929 u25 25) 57) u59 59) u61 61),Z3913⟩,⟨(R u27 Z1376 27),(R u45 Z2335 45),Z3293,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4041,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1422 u91 91),Z2388,Z3320⟩,⟨⟨(R (R Z496 u9 9) u15 15),Z4148,(R (R Z496 u9 9) u15 15),(R (R Z496 u9 9) u15 15)⟩,Z1704,Z2657,Z3577⟩,⟨Z875,(R u70 Z1935 70),Z2796,Z3803⟩,⟨(R u71 Z1142 71),(R Z2195 u59 59),Z3095,Z3938⟩⟩,⟨⟨⟨Z141,(R Z4060 u60 60),Z141,Z141⟩,Z1520,Z2472,Z3376⟩,⟨⟨Z566,Z4164,Z566,Z566⟩,Z1742,Z2689,Z3642⟩,⟨Z931,(R u71 Z1999 71),Z2844,Z3861⟩,⟨Z1200,Z2252,Z3204,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4105,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1586 u91 91) u93 93),Z2564,Z3437⟩,⟨(R u71 Z720 71),Z1820,(R (R Z2751 u113 113) u125 125),Z3712⟩,⟨Z1000,Z2048,Z2899,Z3886⟩,⟨(R (R Z1319 u89 89) u122 122),Z2271,Z3266,Z3999⟩⟩,⟨⟨⟨Z437,Z4124,Z437,Z437⟩,Z1627,Z2607,Z3519⟩,⟨Z786,Z1850,Z2771,Z3760⟩,⟨(R u6 Z1073 6),Z2142,(R u57 Z2954 57),Z3918⟩,⟨(R u27 Z1381 27),Z2346,Z3297,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4045 u60 60),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u29 Z1482 29),(R Z2431 u109 109),Z3327⟩,⟨⟨(R Z525 u91 91),Z4152,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1715 u33 33),Z2666,Z3591⟩,⟨Z882,(R u70 Z1944 70),Z2802,Z3826⟩,⟨(R u71 Z1152 71),(R Z2218 u105 105),(R Z3104 u122 122),Z3943⟩⟩,⟨⟨⟨Z188,Z4091,Z188,Z188⟩,Z1526,Z2483,Z3384⟩,⟨Z575,Z1754,Z2693,Z3654⟩,⟨Z972,(R u71 Z2004 71),Z2858,Z3874⟩,⟨Z1210,Z2258,(R (R Z3209 u122 122) u125 125),Z3980⟩⟩,⟨⟨⟨Z315,Z4109,Z315,Z315⟩,Z1598,Z2580,Z3472⟩,⟨(R Z735 u77 77),Z1825,Z2755,Z3718⟩,⟨Z1004,Z2059,Z2906,Z3900⟩,⟨(R u27 Z1330 27),(R u45 (R u13 Z2285 13) 45),Z3273,Z4004⟩⟩,⟨⟨⟨Z451,Z4128,Z451,Z451⟩,Z1633,(R Z2618 u59 59),Z3534⟩,⟨(R u65 Z821 65),(R (R (R Z1875 u5 5) u33 33) u39 39),Z2782,Z3775⟩,⟨Z1079,(R (R Z2164 u105 105) u122 122),(R u123 (R u121 Z3027 121) 123),Z3924⟩,⟨Z1389,Z2369,Z3303,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1415,(R Z2377 u109 109),Z3308⟩,⟨⟨Z460,Z4141,Z460,Z460⟩,Z1638,(R Z2643 u113 113),Z3566⟩,⟨Z856,(R u6 Z1912 6),Z2787,Z3783⟩,⟨(R u70 Z1095 70),Z2170,(R u123 (R Z3050 u91 91) 123),Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u29 Z1490 29),Z2450,Z3337⟩,⟨⟨Z531,Z4157,Z531,Z531⟩,Z1724,Z2682,Z3615⟩,⟨Z894,(R u70 Z1951 70),Z2807,Z3833⟩,⟨Z1174,Z2228,(R Z3181 u61 61),Z3957⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),Z4097,(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,(R u29 (R u27 Z1535 27) 29),(R u57 Z2490 57),Z3412⟩,⟨(R u70 Z670 70),Z1777,Z2713,Z3666⟩,⟨Z977,Z2025,Z2883,Z3879⟩,⟨(R Z1291 u25 25),Z2263,(R (R Z3233 u59 59) u61 61),Z3989⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4116,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1612,(R (R Z2592 u113 113) u122 122),Z3498⟩,⟨Z771,Z1838,Z2761,Z3733⟩,⟨Z1057,(R u57 (R u45 Z2076 45) 57),(R u57 Z2916 57),Z3906⟩,⟨(R (R u27 Z1347 27) u59 59),(R u45 Z2331 45),Z3284,(R Z4010 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1419,Z2382,Z3317⟩,⟨⟨Z472,Z4145,Z472,Z472⟩,(R u65 Z1679 65),Z2651,Z3572⟩,⟨(R Z866 u17 17),(R u6 Z1923 6),Z2792,Z3789⟩,⟨(R u70 Z1102 70),(R Z2191 u59 59),(R u123 Z3086 123),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4057,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1499,Z2460,Z3372⟩,⟨⟨Z554,Z4161,Z554,Z554⟩,Z1733,Z2686,Z3620⟩,⟨(R (R Z921 u17 17) u23 23),(R u71 Z1993 71),Z2834,Z3840⟩,⟨(R Z1184 u23 23),Z2236,Z3198,Z3967⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4101,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1569,Z2547,Z3427⟩,⟨(R u70 Z677 70),Z1800,(R (R Z2747 u113 113) u125 125),Z3707⟩,⟨Z994,Z2042,Z2889,Z3883⟩,⟨Z1312,Z2267,(R (R Z3237 u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4120 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1624,Z2601,Z3510⟩,⟨Z778,Z1847,Z2767,Z3756⟩,⟨(R u6 Z1067 6),Z2139,(R u57 Z2951 57),Z3915⟩,⟨(R u27 Z1377 27),(R u45 Z2337 45),Z3294,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4042,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u29 (R u13 Z1431 13) 29),(R u45 Z2394 45),Z3321⟩,⟨⟨Z501,Z4149,Z501,Z501⟩,Z1705,Z2659,Z3578⟩,⟨Z876,(R u70 Z1938 70),Z2797,Z3816⟩,⟨(R u71 Z1144 71),(R Z2196 u59 59),Z3096,Z3939⟩⟩,⟨⟨⟨Z161,Z4061,Z161,Z161⟩,Z1522,Z2476,Z3378⟩,⟨⟨Z567,(R Z4165 u60 60),Z567,Z567⟩,Z1744,Z2690,Z3651⟩,⟨(R Z950 u91 91),(R u71 Z2000 71),Z2853,Z3866⟩,⟨Z1202,Z2253,(R (R Z3205 u122 122) u125 125),Z3975⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4106,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1587,Z2565,Z3439⟩,⟨(R u71 Z721 71),Z1822,(R (R Z2752 u113 113) u125 125),Z3713⟩,⟨Z1001,Z2049,Z2901,Z3895⟩,⟨(R (R Z1320 u89 89) u122 122),Z2272,Z3267,Z4000⟩⟩,⟨⟨⟨(R (R Z442 u9 9) u14 14),Z4125,(R (R Z442 u9 9) u14 14),(R (R Z442 u9 9) u14 14)⟩,Z1628,Z2610,Z3521⟩,⟨Z789,Z1851,Z2776,Z3762⟩,⟨(R u6 Z1074 6),Z2143,(R u57 Z2955 57),Z3919⟩,⟨(R u27 Z1383 27),Z2366,Z3300,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4046,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u29 Z1483 29),(R Z2432 u109 109),Z3328⟩,⟨⟨(R Z526 u91 91),Z4153,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1716 u33 33),Z2675,Z3593⟩,⟨Z884,(R u70 Z1946 70),Z2803,Z3827⟩,⟨(R u71 Z1153 71),Z2223,Z3158,Z3945⟩⟩,⟨⟨⟨Z189,Z4092,Z189,Z189⟩,(R Z1528 u93 93),Z2484,Z3385⟩,⟨Z576,(R (R Z1769 u33 33) u39 39),Z2696,Z3656⟩,⟨Z973,Z2005,Z2859,Z3875⟩,⟨Z1212,Z2259,Z3211,Z3981⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4111,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1608,Z2586,Z3475⟩,⟨Z739,Z1828,Z2756,Z3719⟩,⟨(R u29 Z1013 29),Z2060,Z2907,Z3901⟩,⟨(R u27 (R Z1343 u25 25) 27),(R u45 (R u13 Z2291 13) 45),Z3274,Z4005⟩⟩,⟨⟨⟨Z453,(R Z4129 u60 60),Z453,Z453⟩,Z1634,(R Z2619 u59 59),Z3545⟩,⟨(R u65 Z824 65),Z1884,Z2783,Z3776⟩,⟨(R u70 Z1086 70),(R (R Z2166 u105 105) u122 122),(R u123 (R u121 Z3028 121) 123),Z3925⟩,⟨Z1392,Z2371,Z3304,Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
