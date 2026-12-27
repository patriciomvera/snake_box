import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s1866953 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 138548666662936) (lf 17314136068) (lf 17314136068)) (lf 104465886920854) (lf 123710025162959) (lf 3227907)) (node (node (lf 1237015) (lf 125358553464916) (lf 1237015) (lf 1237015)) (lf 35738221944865) (lf 62129454243881) (lf 3522871)) (node (lf 11208532131) (lf 128656686538946) (lf 69826572574823) (lf 3506535)) (node (lf 12684992683) (lf 103367511432038939215151126) (lf 7986667575) (lf 2031749))) (node (node (node (lf 1613957) (lf 100067638165556) (lf 1613957) (lf 1613957)) (lf 136902151184567) (lf 53332555735073) (lf 3260685)) (node (node (lf 7895918115861830975622) (lf 126458870415456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 46734412161093) (lf 136904835899561) (lf 3227975)) (node (lf 1368103) (lf 15906480325) (lf 140203773485263) (lf 3391859)) (node (lf 16040452263) (lf 53332287348761) (lf 17249050861) (lf 14227767303))) (node (node (node (lf 7379454313395251101828) (lf 117659958689846) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 417835) (lf 1594332549051351139) (lf 3408153)) (node (node (lf 7969714099905612644488) (lf 139653412798566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 127007486189767) (lf 1071986469458493610) (lf 3473749)) (node (lf 26940786663461) (lf 62128917192781) (lf 111225898279994892218925104) (lf 3359103)) (node (lf 434227) (lf 136904298930389) (lf 2105473) (lf 10200743953))) (node (node (node (lf 139273) (lf 131954281152576) (lf 139273) (lf 139273)) (lf 8523358271) (lf 108203214782563847118798886) (lf 3522857)) (node (lf 14966841503) (lf 99135754527527676485877768) (lf 68726792429645) (lf 3408225)) (node (lf 8560118009301034107016) (lf 51132995624981) (lf 1666396739890462770) (lf 12214255621)) (node (lf 34638307680295) (lf 6510321749) (lf 141304358969569) (lf 16912449553)))) (node (node (node (node (lf 1335443) (lf 105564391079976) (lf 1335443) (lf 1335443)) (lf 31339772813337) (lf 140202833862815) (lf 3350935)) (node (node (lf 1252047979033059334) (lf 16644735060) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 96718788228420168508112928) (lf 57731139051561) (lf 3440955)) (node (lf 1351717) (lf 7315497035) (lf 132507192090855) (lf 3457387)) (node (lf 15906250925) (lf 122610110881991) (lf 16712016089) (lf 17046741118))) (node (node (node (lf 319495) (lf 117659824472116) (lf 319495) (lf 319495)) (lf 136902151184565) (lf 106390194929471083827036192) (lf 3211535)) (node (node (lf 18143619768341) (lf 138553498501216) (lf 18143619768341) (lf 18143619768341)) (lf 11953940561512800755716) (lf 8855486620552901755048) (lf 3424585)) (node (lf 127004935774371) (lf 14027448519) (lf 8855513644349823500462) (lf 3539315)) (node (lf 62126769446957) (lf 48933972287513) (lf 14093889002893308969054) (lf 15301640199))) (node (node (node (lf 1207006484530069508) (lf 128655075131446) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 8389140541) (lf 59930430971973) (lf 3211553)) (node (node (lf 7969822190145161560200) (lf 139653681234026) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 127008023109831) (lf 62129722712165) (lf 3408215)) (node (lf 89462576903014139050622984) (lf 123709085573321) (lf 9445818464107210014928) (lf 3473791)) (node (lf 33538661834773) (lf 136904298930329) (lf 70927023743073) (lf 12215001142))) (node (node (node (lf 1187977) (lf 116561655005256) (lf 1187977) (lf 1187977)) (lf 106115691372703) (lf 108203214782563297027211302) (lf 3178801)) (node (lf 1297089473536073744) (lf 114912455614601) (lf 132507057873101) (lf 3514795)) (node (lf 129204361715875) (lf 102762089264516544363790356) (lf 2039989) (lf 13422362629)) (node (lf 65424633159703) (lf 8389369933) (lf 141304224751857) (lf 98966247473176)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 35737953542185) (lf 1008928926440472734) (lf 3514795)) (node (node (lf 100615985504407) (lf 125358687682646) (lf 100615985504407) (lf 100615985504407)) (lf 9445602264933595545760) (lf 136905372803303) (lf 3408193)) (node (lf 55528894341157) (lf 7315628109) (lf 140203907735783) (lf 3309935)) (node (lf 11879702699) (lf 118761685827734) (lf 2072701) (lf 10200743943))) (node (node (node (lf 1368199) (lf 128654940913716) (lf 1368199) (lf 1368199)) (lf 136902151184553) (lf 9445746397716005191888) (lf 3326223)) (node (node (lf 48932092846103) (lf 131956697071716) (lf 48932092846103) (lf 48932092846103)) (lf 1630279) (lf 61030076801099) (lf 3260747)) (node (lf 100617059360931) (lf 14966972619) (lf 62129856913489) (lf 3219847)) (node (lf 132503030849705) (lf 123709622509781) (lf 141304358887647) (lf 16107044871))) (node (node (node (lf 918828892453732484) (lf 139650191573046) (lf 918828892453732484) (lf 918828892453732484)) (lf 35738221977645) (lf 13134550210374361710628) (lf 3309861)) (node (node (lf 12684861589) (lf 16913465468) (lf 12684861589) (lf 12684861589)) (lf 1646665) (lf 59930565189677) (lf 3539287)) (node (lf 89464347826477860678582280) (lf 8265082710607389065360) (lf 9445818464106941382832) (lf 1105925)) (node (lf 11363464596172608782356) (lf 778333) (lf 70926889525313) (lf 14362001425))) (node (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 140200551833775) (lf 127558852591782) (lf 3424565)) (node (lf 123708011454623) (lf 8560226109437932765320) (lf 132507057823917) (lf 3424613)) (node (lf 3288703013) (lf 12544200349672429617172) (lf 1876181) (lf 15033171973)) (node (lf 93696104730988573316399126) (lf 1135030266232471756) (lf 141303956250817) (lf 116558433779736)))) (node (node (node (node (lf 565253) (lf 131952670539816) (lf 565253) (lf 565253)) (lf 11511056563710617518104) (lf 1843297) (lf 3227913)) (node (node (lf 118208171532435) (lf 16644751446) (lf 118208171532435) (lf 118208171532435)) (lf 13624713411) (lf 136904835915945) (lf 3547567)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 140203907735727) (lf 3441009)) (node (lf 11745452199) (lf 53332287348821) (lf 1711438235534327868) (lf 12214919222))) (node (node (node (lf 79791760533807327459983364) (lf 139650057355316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 9150449853405299277976) (lf 9445746396616225063072) (lf 3211543)) (node (node (lf 119307817394327) (lf 128658296356966) (lf 119307817394327) (lf 119307817394327)) (lf 1468229559387742214) (lf 13355938164705535279146) (lf 3342673)) (node (lf 6715398561535624495238) (lf 16040845519) (lf 111225898279995991999184944) (lf 3441021)) (node (lf 7084346957107568115856) (lf 123709622509721) (lf 140754603065566) (lf 16912449543))) (node (node (node (lf 1695903) (lf 123158187999296) (lf 1695903) (lf 1695903)) (lf 139101174472885) (lf 1892455) (lf 3408169)) (node (lf 12819112095) (lf 48933703852103) (lf 62129722662989) (lf 3391835)) (node (lf 6789194545579406164104) (lf 5839167571) (lf 974899) (lf 1089553)) (node (lf 1499191) (lf 778323) (lf 141304359002353) (lf 15704342545))) (node (node (node (lf 1243022086067363844) (lf 138551887888456) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 1581121) (lf 62129454243941) (lf 3359031)) (node (lf 7084274890716363292816) (lf 1663051) (lf 9298240007367613317292) (lf 3359079)) (node (lf 7315234853) (lf 65426915254295) (lf 8523800663) (lf 15704342533)) (node (lf 104465954168998) (lf 6510338135) (lf 3162371) (lf 126454038577176))))) (node (node (node (node (node (lf 1204359) (lf 139648178307096) (lf 1204359) (lf 1204359)) (lf 1515577) (lf 140202833862871) (lf 3252619)) (node (node (lf 47832447000599) (lf 126458065109076) (lf 47832447000599) (lf 47832447000599)) (lf 96718788228421268288241712) (lf 57731273269289) (lf 3178809)) (node (lf 11476967587) (lf 1679437) (lf 69826438324327) (lf 3539303)) (node (lf 15906218155) (lf 103367511405016791359471638) (lf 17249018089) (lf 16912449541))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 101717107875993) (lf 106390194929471084095537232) (lf 3293453)) (node (node (lf 7896026205551489900678) (lf 128657893703776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 55530505183301) (lf 136905372803273) (lf 3342663)) (node (lf 56628540153895) (lf 15906611405) (lf 140203773485231) (lf 3424627)) (node (lf 16040583343) (lf 48934106505241) (lf 2089087) (lf 14362001415))) (node (node (node (lf 368657) (lf 123157516910646) (lf 368657) (lf 368657)) (lf 1414164371881738282) (lf 1876069) (lf 3490073)) (node (node (lf 7969822190145161576596) (lf 131957099724906) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 127008023060679) (lf 129758144315562) (lf 3490133)) (node (lf 57727112241189) (lf 62128917192777) (lf 141303419314385) (lf 3383707)) (node (lf 450611) (lf 123709622493337) (lf 70927023841393) (lf 11274616849))) (node (node (node (lf 270353) (lf 16644571200) (lf 270353) (lf 270353)) (lf 69823350956087) (lf 108202919607636519910162470) (lf 3162411)) (node (lf 1318945) (lf 99135754527527676485861384) (lf 68726792429613) (lf 3440993)) (node (lf 1400875) (lf 46734814781461) (lf 2072825) (lf 12214902838)) (node (lf 34638307680279) (lf 8389402717) (lf 141304358969537) (lf 16912621692)))) (node (node (node (node (lf 1597587) (lf 109962437656616) (lf 1597587) (lf 1597587)) (lf 35737953558569) (lf 140202699579599) (lf 3416479)) (node (node (lf 87421443301523) (lf 138552693194836) (lf 87421443301523) (lf 87421443301523)) (lf 141300197744801) (lf 62129453998121) (lf 3522875)) (node (lf 29140078370853) (lf 5436448837) (lf 140203907735787) (lf 3309933)) (node (lf 12684992677) (lf 122609976533143) (lf 16712016057) (lf 139271))) (node (node (node (lf 581639) (lf 123157382692916) (lf 581639) (lf 581639)) (lf 136901614280873) (lf 106390194929469984315408416) (lf 3244303)) (node (node (lf 13745439023113) (lf 139653010145376) (lf 13745439023113) (lf 13745439023113)) (lf 8412670170696942895236) (lf 1925227) (lf 3457353)) (node (lf 100617059377319) (lf 14966989007) (lf 9372026984762097385646) (lf 3252619)) (node (lf 62126769446953) (lf 53332287234073) (lf 14093889002893308969022) (lf 15435874311))) (node (node (node (lf 1417373) (lf 131953610063926) (lf 1417373) (lf 1417373)) (lf 4094074925) (lf 59930162274341) (lf 3277089)) (node (node (lf 10805813397) (lf 16644964464) (lf 10805813397) (lf 10805813397)) (lf 7896134315035445444742) (lf 68727060930667) (lf 3424599)) (node (lf 89464347826477860678582308) (lf 132506252353743) (lf 9445818464107210014896) (lf 3506559)) (node (lf 29140480991253) (lf 136903761928345) (lf 70927023743041) (lf 12885426193))) (node (node (node (lf 1319057) (lf 117661166649416) (lf 1319057) (lf 1319057)) (lf 140200686117047) (lf 131407143297191) (lf 3211569)) (node (lf 88521357631641) (lf 128107132035209) (lf 132507057873069) (lf 3195235)) (node (lf 95669055742114) (lf 12544200349672429731860) (lf 2072805) (lf 14227767301)) (node (lf 93696104730989123407855654) (lf 68725987057749) (lf 141304224751841) (lf 100065759117336)))) (node (node (node (node (lf 73733) (lf 125355600674856) (lf 73733) (lf 73733)) (lf 35737953542169) (lf 1144037465621446814) (lf 3547567)) (node (node (lf 118208171548823) (lf 126458199326806) (lf 118208171548823) (lf 118208171548823)) (lf 9445602264933327044768) (lf 132506789404873) (lf 3440961)) (node (lf 10773132750418941878276) (lf 14027432139) (lf 132507192058063) (lf 3342703)) (node (lf 11879702695) (lf 999917878962077846) (lf 70926889492573) (lf 11274616839))) (node (node (node (lf 1630343) (lf 131953475846196) (lf 1630343) (lf 1630343)) (lf 136902151184537) (lf 8302034753247350751392) (lf 3178773)) (node (node (lf 84628054252196339615170568) (lf 16644866148) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 56630687899719) (lf 58830516477995) (lf 3342667)) (node (lf 127005338427555) (lf 16040714443) (lf 62129856716849) (lf 3375485)) (node (lf 132504104607919) (lf 136903762043093) (lf 141304358887615) (lf 16107233392))) (node (node (node (lf 18119524358) (lf 109964048269376) (lf 18119524358) (lf 18119524358)) (lf 68723839311925) (lf 13134568224772871192612) (lf 3227943)) (node (node (lf 14832345237) (lf 17047683198) (lf 14832345237) (lf 14832345237)) (lf 44535120453701) (lf 68726792478797) (lf 3178841)) (node (lf 89464347826477860678565896) (lf 8855378520966094717072) (lf 9445818463007429755056) (lf 1089543)) (node (lf 11363446580124630417428) (lf 761939) (lf 70926889394241) (lf 15033171985))) (node (node (node (lf 10067542163) (lf 128656283091016) (lf 10067542163) (lf 10067542163)) (lf 140200551833759) (lf 1071984270166769830) (lf 3473717)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 9298240007368016167116) (lf 3457381)) (node (lf 4094042157) (lf 14832804037) (lf 1876149) (lf 15301640197)) (node (lf 105015777091751) (lf 1135030266232471708) (lf 141303956119745) (lf 117657945423896)))) (node (node (node (node (lf 1122437) (lf 16644374568) (lf 1122437) (lf 1122437)) (lf 136901614297269) (lf 53332690051153) (lf 3178765)) (node (node (lf 118209782145171) (lf 138552827412566) (lf 118209782145171) (lf 118209782145171)) (lf 13624729795) (lf 128108608430249) (lf 3178821)) (node (lf 8412526037914533249156) (lf 14832771277) (lf 140203773485287) (lf 3457393)) (node (lf 12819226795) (lf 48934106603593) (lf 14020102025498287898684) (lf 12885426183))) (node (node (node (lf 110512261243017) (lf 105565330604086) (lf 110512261243017) (lf 110512261243017)) (lf 516157) (lf 6913040483) (lf 3227927)) (node (node (lf 101715094462601) (lf 131956831289446) (lf 101715094462601) (lf 101715094462601)) (lf 118210990497987) (lf 131407546245323) (lf 3375445)) (node (lf 8486285992611741450374) (lf 1712209) (lf 111225344864161882050265136) (lf 3473789)) (node (lf 8855234388183685070992) (lf 136903762043081) (lf 140754603065534) (lf 16912539772))) (node (node (node (lf 1695919) (lf 125357211287616) (lf 1695919) (lf 1695919)) (lf 1135011022027194524) (lf 61029942616103) (lf 3424553)) (node (lf 14966595743) (lf 99135754527527676485877828) (lf 62129722662957) (lf 3440987)) (node (lf 8560118009301034123428) (lf 696403) (lf 811091) (lf 10200743941)) (node (lf 34638441930775) (lf 778315) (lf 141304359002337) (lf 16107044881))) (node (node (node (lf 1243039678253408260) (lf 139651399532616) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 35738356260913) (lf 57731273498697) (lf 3408183)) (node (lf 8264866511433774596240) (lf 7181279307) (lf 1957999) (lf 3408231)) (node (lf 7315365933) (lf 52232641470535) (lf 8523800631) (lf 16107044869)) (node (lf 104465954168982) (lf 8523620447) (lf 3187075) (lf 128653061865496))))) (node (node (node (node (node (lf 1335431) (lf 98967321215016) (lf 1335431) (lf 1335431)) (lf 35737953558581) (lf 123710025162911) (lf 3285391)) (node (node (lf 1252030384833748998) (lf 128657088397396) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 96718788228421268288241696) (lf 62129454227529) (lf 3359035)) (node (lf 11476983971) (lf 5436448843) (lf 1648379043718709350) (lf 3359083)) (node (lf 11879686309) (lf 103367511432038939215052822) (lf 17249018073) (lf 16912523388))) (node (node (node (lf 73735) (lf 109963242962996) (lf 73735) (lf 73735)) (lf 136901614297257) (lf 106390194929471084095537184) (lf 3326221)) (node (node (lf 7896026205551422750854) (lf 131956428636256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 55531042054213) (lf 136905372803241) (lf 3375433)) (node (lf 1324087979945549830) (lf 8707854109071898132676) (lf 140203773452495) (lf 3473779)) (node (lf 1450033) (lf 53332287332425) (lf 70927023726687) (lf 14362402902))) (node (node (node (lf 630801) (lf 125356540198966) (lf 630801) (lf 630801)) (lf 1548349) (lf 59930162520133) (lf 3522841)) (node (node (lf 7969822186296669536392) (lf 16644915306) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 118211393151171) (lf 130857655943338) (lf 3539285)) (node (lf 57727649128487) (lf 12396644407632368042000) (lf 132506789224625) (lf 3408255)) (node (lf 1482805) (lf 136903762026649) (lf 70927023841377) (lf 12080021521))) (node (node (node (lf 401425) (lf 138551351017536) (lf 401425) (lf 401425)) (lf 8523341879) (lf 108203214755541699262988326) (lf 3195179)) (node (lf 53330676293657) (lf 110514274869385) (lf 110016382146554406048989228) (lf 3473761)) (node (lf 7181017131) (lf 48933972254741) (lf 2040037) (lf 12885426181)) (node (lf 30239992635415) (lf 6241820749) (lf 141304358904001) (lf 17046683665)))) (node (node (node (node (lf 1597603) (lf 116559507521576) (lf 1597603) (lf 1597603)) (lf 35737953558553) (lf 140202699579551) (lf 3449251)) (node (node (lf 100615582834835) (lf 139652204838996) (lf 100615582834835) (lf 100615582834835)) (lf 7121298999747529801888) (lf 136904835916005) (lf 3350935)) (node (lf 55528357437477) (lf 6241787981) (lf 132507192090831) (lf 3342701)) (node (lf 15906218149) (lf 122060287959238) (lf 16711884985) (lf 1187847))) (node (node (node (lf 1122439) (lf 125356405981236) (lf 1122439) (lf 1122439)) (lf 136901614280857) (lf 123710025113761) (lf 3260687)) (node (node (lf 31338296188951) (lf 126459138850916) (lf 31338296188951) (lf 31338296188951)) (lf 8412670172895966150788) (lf 61030211084363) (lf 3490121)) (node (lf 127005338443943) (lf 16040730831) (lf 1974385) (lf 3449251)) (node (lf 11215908654132547092496) (lf 12691792317210438467608) (lf 14093889002893308837950) (lf 15436144742))) (node (node (node (lf 1679517) (lf 16644489270) (lf 1679517) (lf 1679517)) (lf 8389107765) (lf 13134568226422340206660) (lf 3178789)) (node (node (lf 12684894365) (lf 138554572243056) (lf 12684894365) (lf 12684894365)) (lf 8486430125394151096454) (lf 68726792478821) (lf 3473751)) (node (lf 89464347790445215167578120) (lf 132506252353741) (lf 8892402629997261095088) (lf 3539327)) (node (lf 93089501971846011145191444) (lf 8265118743802991411352) (lf 70927023611969) (lf 13422362641))) (node (node (node (lf 1450129) (lf 123158724870216) (lf 1450129) (lf 1450129)) (lf 140200686117039) (lf 130857454854342) (lf 3375413)) (node (lf 106113677910169) (lf 8560262142083443769540) (lf 139104127639781) (lf 3375461)) (node (lf 3020251173) (lf 12544182333624451366932) (lf 2072789) (lf 14362001413)) (node (lf 93696104730989123407855638) (lf 68725987057741) (lf 141304224751809) (lf 105563317338136)))) (node (node (node (node (lf 172037) (lf 126455112319016) (lf 172037) (lf 172037)) (lf 31339638497305) (lf 1144037465621381278) (lf 3383707)) (node (node (lf 118209782161559) (lf 128657222615126) (lf 118209782161559) (lf 118209782161559)) (lf 9445602263833815416992) (lf 132506789404841) (lf 3473729)) (node (lf 10773348923201055662084) (lf 13758980293) (lf 132507192058031) (lf 3375473)) (node (lf 12819243183) (lf 122060220711062) (lf 1711438235534458972) (lf 12080021511))) (node (node (node (lf 40134926082057) (lf 16644472884) (lf 40134926082057) (lf 40134926082057)) (lf 136901614182553) (lf 9445746397716005191840) (lf 3227925)) (node (node (lf 84628054252200188107210760) (lf 138553766936676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1468220762355195910) (lf 13355938164705535475786) (lf 3178833)) (node (lf 127005875298467) (lf 14966972615) (lf 62129722695761) (lf 3391869)) (node (lf 106114751766697) (lf 123709622509769) (lf 141304358756543) (lf 2031623))) (node (node (node (lf 1302663) (lf 116561118134336) (lf 1302663) (lf 1302663)) (lf 68723839311917) (lf 13134568226422339960868) (lf 3260711)) (node (node (lf 14832607389) (lf 139654889193596) (lf 14832607389) (lf 14832607389)) (lf 48933166964805) (lf 68726792478765) (lf 3227993)) (node (lf 97318121824393) (lf 8855446076609906966672) (lf 974947) (lf 139269)) (node (lf 11363464594523139899412) (lf 761931) (lf 70926084087873) (lf 15301640209))) (node (node (node (lf 1220629) (lf 131954818023496) (lf 1220629) (lf 1220629)) (lf 864796144030826654) (lf 130857387475110) (lf 3506485)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 9298240007368016167084) (lf 3506533)) (node (lf 7315267629) (lf 1761367) (lf 1745077) (lf 15435874309)) (node (lf 105015777091735) (lf 1135028616360984732) (lf 141303419248833) (lf 123155503644696)))) (node (node (node (node (lf 1220741) (lf 138549740404776) (lf 1220741) (lf 1220741)) (lf 106115288719529) (lf 53332690051105) (lf 3195149)) (node (node (lf 118209782210711) (lf 139652339056726) (lf 118209782210711) (lf 118209782210711)) (lf 111063963566275) (lf 136905372803301) (lf 3342661)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 131407411994831) (lf 3482023)) (node (lf 16040452267) (lf 48934106603545) (lf 1711436585126035516) (lf 12886007872))) (node (node (node (lf 6198790635083801870468) (lf 109963377180726) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 499763) (lf 7181475939) (lf 3277079)) (node (node (lf 101715094446217) (lf 16644882534) (lf 101715094446217) (lf 101715094446217)) (lf 127007083520195) (lf 130857723322570) (lf 3391829)) (node (lf 8486322024707362447494) (lf 53331750395977) (lf 111225898279995991998988336) (lf 3506557)) (node (lf 8855301943827497320592) (lf 119311441666201) (lf 140754602934462) (lf 17046683655))) (node (node (node (lf 927837191354318982) (lf 126456722931776) (lf 927837191354318982) (lf 927837191354318982)) (lf 1564735) (lf 61029808365639) (lf 3457321)) (node (lf 12819095703) (lf 99135754491495030974873608) (lf 68727060930637) (lf 3318163)) (node (lf 8560118005452542083208) (lf 712787) (lf 811059) (lf 11274616837)) (node (lf 31339772698647) (lf 1558297154291384394) (lf 141304359002305) (lf 2031633))) (node (node (node (lf 86321931657363) (lf 117661971955796) (lf 86321931657363) (lf 86321931657363)) (lf 35738356260897) (lf 57731273498665) (lf 3424567)) (node (lf 8265006124671624773776) (lf 181426532745291) (lf 62129856929895) (lf 3424615)) (node (lf 11879686315) (lf 103367511432038939215151174) (lf 7986798679) (lf 16107217008)) (node (lf 101167352037526) (lf 69825498701911) (lf 3195139) (lf 131951596797976))))) (node (node (node (node (node (lf 1597575) (lf 100066832859176) (lf 1597575) (lf 1597575)) (lf 31339772813353) (lf 140202833862863) (lf 3326211)) (node (node (lf 1252047977019793414) (lf 131955623329876) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 96718788228421268288176160) (lf 62129454227497) (lf 3391803)) (node (lf 93469629776035) (lf 5167996997) (lf 1648386740367253606) (lf 3391851)) (node (lf 12685025453) (lf 103367511432038389123694614) (lf 17249018041) (lf 17046683653))) (node (node (node (lf 188423) (lf 116560312827956) (lf 188423) (lf 188423)) (lf 136901614297241) (lf 106390194929471084095471648) (lf 3162383)) (node (node (lf 1253401) (lf 16644833376) (lf 1253401) (lf 1253401)) (lf 55531042086981) (lf 136904835670185) (lf 3408201)) (node (lf 1324114369164140550) (lf 14027448523) (lf 140203773452463) (lf 3506547)) (node (lf 62125695672361) (lf 53332287332377) (lf 69826438225983) (lf 15033171975))) (node (node (node (lf 368645) (lf 126456051843126) (lf 368645) (lf 368645)) (lf 4362575925) (lf 59930162520101) (lf 3178785)) (node (node (lf 7969822190145161576584) (lf 138554169589866) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 127008023044291) (lf 1941613) (lf 3359063)) (node (lf 57728186064937) (lf 12396716473473078755344) (lf 141303419117745) (lf 3441023)) (node (lf 33538661834789) (lf 136904298930377) (lf 70927023841345) (lf 12214255633))) (node (node (node (lf 663569) (lf 139650862661696) (lf 663569) (lf 663569)) (lf 106115691372719) (lf 108203214782563847118569510) (lf 3309867)) (node (lf 1297071879269580816) (lf 119311039013063) (lf 132507057873125) (lf 3490145)) (node (lf 163834346438699) (lf 12544200349672429731908) (lf 2040021) (lf 12885991488)) (node (lf 34638307581975) (lf 8389369941) (lf 141304358772929) (lf 92369177608216)))) (node (node (node (node (lf 873787397950718084) (lf 117659019165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 31339772715033) (lf 1144037465621446862) (lf 3482023)) (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 9445602264933595545776) (lf 128108608659625) (lf 3375425)) (node (lf 55528894308389) (lf 6241755205) (lf 132507192090799) (lf 3285391)) (node (lf 15906349229) (lf 122060287959190) (lf 1153058409375531192) (lf 1105937))) (node (node (node (lf 1237127) (lf 126455917625396) (lf 1237127) (lf 1237127)) (lf 106115288604825) (lf 123709622460577) (lf 3293455)) (node (node (lf 48930482233367) (lf 128658162139236) (lf 48930482233367) (lf 48930482233367)) (lf 8412670172896167501956) (lf 59930565173323) (lf 3244363)) (node (lf 127005875314855) (lf 13893198023) (lf 62129856946257) (lf 3187075)) (node (lf 11216124835161333661712) (lf 12691792317210304249880) (lf 14093884494345342271550) (lf 15704342535))) (node (node (node (lf 1679533) (lf 138550679928886) (lf 1679533) (lf 1679533)) (lf 8389107757) (lf 13134568226422340206628) (lf 3227941)) (node (node (lf 14832378013) (lf 139654083887216) (lf 14832378013) (lf 14832378013)) (lf 8486466157489704943750) (lf 59930565189709) (lf 3490135)) (node (lf 89464347826474012186542088) (lf 132506252353737) (lf 9445818464107209818288) (lf 57349)) (node (lf 11363464596172608782372) (lf 6376104011) (lf 70926889525345) (lf 14227767313))) (node (node (node (lf 1712273) (lf 125357748158536) (lf 1712273) (lf 1712273)) (lf 140200686117023) (lf 130857454854310) (lf 3391797)) (node (lf 123705863954585) (lf 7969930299079227113608) (lf 132507057823949) (lf 3391845)) (node (lf 7315234859) (lf 12544200348022960848916) (lf 2072757) (lf 14362386518)) (node (lf 93696104703966975552176150) (lf 68725718556749) (lf 141303956250849) (lf 109961363914776)))) (node (node (node (node (lf 303109) (lf 128654135607336) (lf 303109) (lf 303109)) (lf 35737953443865) (lf 1144036915261587614) (lf 3211529)) (node (node (lf 100615985488019) (lf 131955757547606) (lf 100615985488019) (lf 100615985488019)) (lf 13356277955) (lf 136904835915977) (lf 3522881)) (node (lf 125906229469349) (lf 15906480331) (lf 140203907735759) (lf 3408241)) (node (lf 16040468655) (lf 1777753) (lf 1711438235534458940) (lf 12214255623))) (node (node (node (lf 79790579942186610048679940) (lf 138550545711156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7084382990303170461848) (lf 9445746397715736690848) (lf 3162391)) (node (node (lf 84628054252200188107194376) (lf 139653278580836) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1468229558448218118) (lf 13355938164705535475754) (lf 3211601)) (node (lf 127005875364007) (lf 16040714439) (lf 111225898279995991999184976) (lf 3416479)) (node (lf 132504104607913) (lf 136904298930391) (lf 140203773386943) (lf 2031751))) (node (node (node (lf 1433759) (lf 117660629778496) (lf 1433759) (lf 1433759)) (lf 68723570810925) (lf 1062977070777794724) (lf 3375401)) (node (lf 10805829783) (lf 57729259987013) (lf 68727060930661) (lf 3359067)) (node (lf 101716705222793) (lf 8855446076609906933904) (lf 974931) (lf 1187845)) (node (lf 11363464596172608667668) (lf 6376022091) (lf 141304359002361) (lf 15435874321))) (node (node (node (lf 46732801155093) (lf 16644636744) (lf 46732801155093) (lf 46732801155093)) (lf 1144019871287591070) (lf 1908841) (lf 3522869)) (node (lf 123708011454617) (lf 8560262142083443753096) (lf 9298226494919463764140) (lf 3539301)) (node (lf 4094009381) (lf 48934106488855) (lf 8523800679) (lf 15436128358)) (node (lf 105015642742935) (lf 1826911) (lf 9482770506746634698944) (lf 125354526933016)))) (node (node (node (node (lf 1351813) (lf 139649252048936) (lf 1351813) (lf 1351813)) (lf 106115288719513) (lf 53332689952801) (lf 3244301)) (node (node (lf 6715326495144419672198) (lf 125359358771296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1613893) (lf 136904835899593) (lf 3211591)) (node (lf 8412526040113757855876) (lf 14832738501) (lf 131407411994799) (lf 3359091)) (node (lf 12819226791) (lf 53332287348809) (lf 14020102025498287898684) (lf 13422362631))) (node (node (node (lf 7379382255801213173892) (lf 116560447045686) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 499755) (lf 7181492323) (lf 3375385)) (node (node (lf 101715631349897) (lf 138553901154406) (lf 101715631349897) (lf 101715631349897)) (lf 118211393167559) (lf 130857723322538) (lf 3424597)) (node (lf 1384489) (lf 62127843418185) (lf 111225898279995991730552880) (lf 3539325)) (node (lf 3691421747) (lf 136903762043033) (lf 140203706269886) (lf 17046757502))) (node (node (node (lf 1187857) (lf 128655746220096) (lf 1187857) (lf 1187857)) (lf 4362592311) (lf 108203214782563847118798918) (lf 3506473)) (node (lf 14966579351) (lf 99135754527523827993837576) (lf 68727060930605) (lf 3375457)) (node (lf 8560118009301034123400) (lf 1744981) (lf 679987) (lf 12080021509)) (node (lf 65424767508503) (lf 1810525) (lf 141304358969585) (lf 2031761))) (node (node (node (lf 7822230220957683957892) (lf 123159530176596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738356162593) (lf 62129454243913) (lf 3506487)) (node (lf 8265006124671624741008) (lf 113263389532354) (lf 69826572574827) (lf 3457383)) (node (lf 11611234469) (lf 103366625961301253300994070) (lf 7986798647) (lf 2031621)) (node (lf 855785096552431766) (lf 8523604055) (lf 3219847) (lf 16644243480))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222444c8399114d 0x236601d815c91af 0x1ce246dc0950721 0x237e2ca88dd8c1a) (w 0x18a2470c62900a5 0x238e02985fd0e62 0x21b2472c57d08bd 0xb0c1c648e7854a)) (q (w 0x23ae129859691d3 0x9942d548ed89ae 0x1d0c33c48ef8af6 0x17e4397861a91e3) (w 0x23d600088f38092 0x23de2fd85f90001 0x187247cc4fd08c1 0x23ee024861d8bfe))) (q (q (w 0x13140c7831700a1 0x444479418f897e 0x185435d48f38002 0x17fc2fe800091fb) (w 0x23f647e86c68bfb 0x7b247fc12303d5 0x183c37949018106 0x238e47180009207)) (q (w 0x20aa37fc71d0dfd 0x2282482c7f500ee 0x171c2cb490789fa 0x177c2dc490984a6) (w 0x24360d1805c9217 0x1ccc487c7430e09 0x244e28484c49223 0x2456293833700b9)))) (q (q (q (w 0x7b2486c3371219 0x19f40e882850152 0x1854306866d0d1e 0x245e0df87410e8e) (w 0x158248cc3b3071d 0x10ec227491b86b6 0x247e1528450923b 0x73a490c7430df1)) (q (w 0x11c2491c1c1049a 0x7f2492c2c3092e 0x96414a49278436 0xf8c3c387830bc6) (w 0x96611484230b5a 0xf6448c83690ed5 0x6400a83f7083a 0x10762b4875e86d3))) (q (q (w 0x1a9c305866f039a 0x180c35082b905be 0x24943b480530c56 0x5c00a80130e9e) (w 0x8fc12087550032 0xdb2494c76d0eea 0x24a43bf492b86b6 0x2bc05680830246)) (q (w 0x14a0a2c1450242 0x24b630189298c56 0x24c6044892f8c76 0x24ce3aa874f06ea) (w 0x49c496c92d0ca5 0x24de3aa874f126b 0x7343af89270efd 0x5c00a866d039b))))) (q (q (q (q (w 0x59c21f85609273 0x14c31485ff0cca 0x15f449c86150e3e 0x24cc3b6835d126e) (w 0x1d543a781450ec2 0x4840568081008e 0x1dfa0a2c23f0482 0x1cac35045ff924a)) (q (w 0x14c15c86298c56 0x17fc3b482df1267 0x54c32f86110d5a 0x6400b80130e9e) (w 0x17fe3b687750eaa 0x122432fc5650ee5 0x1dfc49bc9250ed2 0x2b4041876d0bfe))) (q (q (w 0x24ee3ba8121015e 0x24f6365872d0e8d 0x1d543a7893b1269 0x19bc0e64935828a) (w 0x4c0a986590c16 0x2b40408017002a 0x7363b0823f0482 0x11f43b985650efd)) (q (w 0x51449a8123039a 0x184435641458242 0x9642e08294839b 0x74c3af423f8452) (w 0x6bc1b48343047e 0x914140876501d2 0x19bc35e86e30486 0x182c30686850e82)))) (q (q (q (w 0x1a9435386a90c2a 0x19a435082b905be 0x18ac2fd86030c8e 0x4c3a780530c4e) (w 0x1d5400c8017002a 0x6943b680e3008e 0x17fc3bf89250ed2 0x7a40f381230eea)) (q (w 0x2bc056808103ca 0x11e3b681450242 0x1e0c11085ed0529 0x914140824d0eca) (w 0x1d92074c1a501c6 0x97413f81ff0442 0x1d543a7805283ff 0x22431d86030c56))) (q (q (w 0x11e3a78047047f 0x90c120c6150d09 0x1d7c0e080e91272 0x4843b081ff124e) (w 0x540e081d281d3 0x7fe493875f002e 0x54c32c860b0cde 0x20c3b0877f01d2)) (q (w 0x20400b8013008e 0x11e0a28121015a 0x1dfc09189370ee9 0x1d3c3b689310242) (w 0x194a023c0470eaa 0x97410040e98e56 0x8840fe42598486 0x1d94123825884ff)))))) (q (q (q (q (q (w 0x19b430a868504fe 0x249c3af81ff0382 0x20c3b0877f0242 0x2b40408145008e) (w 0x51621d8450808f 0x19ca0ffc7430e81 0x74c22882599206 0x15a43b9875f0876)) (q (w 0x6400b80150aca 0xb7c158847084ff 0x74c337860b0d4e 0x6400b80150026) (w 0x24943b485690ebe 0x1a9213fc27f0eea 0x1cdc35e428183fe 0x19d21b4c6a70573))) (q (q (w 0x17fe36185fb8dd2 0x1c74360460383a6 0x18ee1b6862b8de6 0x1a9c16f82b10721) (w 0x4c22886ef0c16 0x194e1db8019002e 0x1a9c30586ef08a1 0x5c009834305c6)) (q (w 0x184436146858032 0x1dc2356c36d0d43 0x1dd421d86850ca6 0x12643b487730ef6) (w 0x9fc25384a1094a 0x2b404081e50efe 0x11c3ae8121015e 0x1954092427f8eda)))) (q (q (q (w 0x226044863d0c0a 0x9fe023874f04fe 0xfac3c384030ee1 0x1b0c1fb83710b5e) (w 0x1854308838f0e82 0x1da433686750776 0x1d7c3c1847b03a6 0x15a42b187730ed6)) (q (w 0x5422d85650ace 0x17222dc019002e 0xe3c1648515080a 0x1d441db847108de) (w 0x6dc0af44a18eae 0x3943b286058462 0x12143bd84a10ee2 0xfc3b485650ee6))) (q (q (w 0x4422d8775124a 0x48405387570ea2 0x7a40f3877f08ee 0x2bc056808103ca) (w 0x9fc3b680470eba 0x226023874f0112 0x49213fc6130ced 0x20c3aa874f125a)) (q (w 0xe3a023c0470112 0x4961d880898806 0x16b222dc3f7071d 0x182c37d44a187f6) (w 0x1956478866c8ca7 0x540df81d303d6 0x70c0f54677802e 0x1d5630a86790d0b))))) (q (q (q (q (w 0x1daa33bc6770839 0x1b0c1b689278ace 0x1d7c0e986750c22 0xedc044492d8ad2) (w 0x155c2ac892c9263 0x6400b80150cee 0x16ac280877a925b 0x24aa49ac5c10bde)) (q (w 0x8fa495c019002a 0x2bc056874f125a 0x19b2023c77f008e 0x1234236492d83fe) (w 0x1cd639b8734926f 0x1e1a49cc5110b75 0x3943b882611262 0x249a498c76d0102))) (q (q (w 0x19d430886c31256 0x542b4875f03a6 0x9943c3493b802e 0x25061f58370927f) (w 0x159c2b1876b0f06 0x24ea4a1c019002a 0x24ee05780ad03c6 0x1d844a2c22103f5)) (q (w 0x1dfc49887651276 0x11e023825d0102 0x158433687430e3d 0x1976307865c9263) (w 0x166249dc673029e 0x86c0fd49478492 0x252e1ac836c9293 0x252a4a6c3ff0b59)))) (q (q (q (w 0x1d724a5c019002a 0x252c493494f829e 0x19d430886c312a3 0x15a4491875e92a7) (w 0x158c3c1801712a6 0x12943bd49538efe 0x2bc4a9804692ab 0x100c2de4047815a)) (q (w 0xdb448c876a815b 0x7ac1fb855f0efe 0xedc1c740af8b5a 0x254e0e9841c9233) (w 0x1dfc00b80150386 0x2dc320860b0cde 0x83402380150026 0x15a43bf49578ec2))) (q (q (w 0x91c14249598ebe 0x25761f3836e92b7 0x1d724afc45b0b59 0x1dd425389618246) (w 0x1dc24b1c121124a 0x159c3b583a70112 0x245c2d64965872e 0xe3c3af83f704a6)) (q (w 0x25943c385c70ad2 0x79c3bf85630f06 0x1d84106808103d2 0x7a63b68957072e) (w 0x245e33c87430d1d 0xe4a4b2c50308d1 0x19f434243938586 0x18364af87470c1a))))))) (q (q (q (q (q (q (w 0x1dfa4afc5630f05 0x19dc3bf49678ace 0xe4a4b4c20d0cef 0xea43b887690806) (w 0xe4e4b3876b074e 0x15fc2bd87750f0e 0xe5c3b0876d12d2 0x2044ab81e904be)) (q (w 0x17cc3bf41e98ec2 0x25a61d3877112af 0x18361cb85c10c19 0x25ae3c385e30efd) (w 0x183604080b10c1a 0x19e43a086bd015d 0x18fc32086150c16 0x6400a8013016e))) (q (q (w 0x25b61048958815f 0x190a057c5c1015e 0x2bc4b546438dd2 0x2be02380810c1a) (w 0x1daa306c57b12d5 0x25a64b4896792ce 0x255c3b884a112d5 0x2dc31f86150e82)) (q (w 0x183405781dd12d2 0x11c00a80130b82 0x18364788656815f 0x18fa058c0b10ced) (w 0x5400980b70eaa 0x1bbe39b86ee8cef 0x11c058896d0ced 0xe4e1cb83928163)))) (q (q (q (w 0x1904305866f12a5 0x1dfc3c38393016e 0x15fc0ef857b0eea 0x5c00a80130ab2) (w 0x8c44b043938102 0x258c492858f0eea 0x159c3b583a90ed2 0x19de3bf83970242)) (q (w 0x1d5600b801512a5 0xd0c3bd49258efe 0x182c337892492a7 0x79433b80b70c82) (w 0x2bc1c980b103ba 0x2be02380150026 0x19ba058c5e3127d 0x2c43bf41dd8e6e))) (q (q (w 0x11dc253894e8163 0x1dd20f2c0170026 0x1d74161814f08fa 0x159411883910ee6) (w 0x5c00981e50b1e 0x1da41d4892683cb 0x75a0f2c39703ca 0x1964305866f0476)) (q (w 0x542b4875f03ca 0x1d520f2c765002e 0x2dc320860b0cde 0x1dfc00a801303ca) (w 0x76c0f381e30162 0x1d840f48765015e 0x2be3b680470102 0x8fa058c1dd0d21))))) (q (q (q (q (w 0x2be3a780af03b2 0x1b0c2cc86110e79 0x7960cf805c83c7 0x7f40fd80e1066a) (w 0x1d440f3c38f0722 0x77432041e98eae 0x4c05b81d7047f 0x1b7a1c9c017002a)) (q (w 0x24962d4867783fe 0x16e249fc2c308d9 0x255e205894f8a4a 0x25324b0c39d12cd) (w 0x15e42d6494d8af2 0x8f43aa496387fa 0x259e097846e847b 0x1904305866f0479))) (q (q (w 0x2dc2b4875f0726 0x1daa11ec013002a 0x84c20e43939296 0x19be35d8950883b) (w 0x117a4a8c43b08c9 0x15824b4c5010876 0x4bc1ac87750876 0x159c0fe87730ed6)) (q (w 0x8540e0875d0aca 0x185438f85690ebe 0x8f410185790cde 0x2bc041876112c2) (w 0x1afa337c081008e 0x78c4a5496b91ba 0xfe41be41e387d6 0x25be13581fa92db)))) (q (q (q (w 0x19bc3c3841d0eca 0x2584040823d0406 0x2bc0418761008e 0x2be46e8670808f) (w 0x51600c80170289 0x1662023c0470efd 0x10760eb823d815e 0x198232dc72d0cb5)) (q (w 0x13bc02846618c26 0x19be1f1842289df 0xdb2166c2970599 0x1cdc37049618abe) (w 0x182431849718d7a 0x544a0460980a6 0x1cbc32346318032 0xacc22f46378c6e))) (q (q (w 0x1dd40a287729283 0x25ce23b8491093a 0x12824bac9210dd9 0x1b1a4bbc6150e82) (w 0x23f41be49798e86 0x1b2e39686ca92f7 0x25f62bd82630b59 0x107600b80150839)) (q (w 0x25fe2e083eb049a 0x1d9412983e70839 0x1e0c4bf87710be6 0x17042b385630ed6) (w 0x254e4b9895292ff 0x1dfc2b4897f0ebd 0x94c1f5841c92ff 0x26061fe897c883b)))))) (q (q (q (q (q (w 0x257a4c1c399124d 0x10762b3876b083a 0x1afc26b83eb11bd 0x159c4a187730ed6) (w 0x107246fc9830aca 0x10762b187830ba6 0x2243c385c712f9 0x1e0c20e83f70ee2)) (q (w 0x18543a08563071e 0x1d940df81d30cda 0x5411382330ec2 0x15a43af8081002e) (w 0x1076023875b077e 0x25cc22a84d70ef5 0x19cc30786f312bf 0x6fc3b9878303a6))) (q (q (w 0x1d842b2856308ee 0xefc20e81e90b1e 0x20400c8017002a 0x15a43af80470eb6) (w 0x25ce285890a883b 0x1dac3c1835912b9 0x1b0c00c85670ac6 0x540e986750c22)) (q (w 0xf141c9495d802e 0x6fc4ae4393872e 0xb8a4aec2270ec2 0x183c35386f312a6) (w 0x182e35e86c10c16 0x1b0c30886751245 0x163c2b183930f06 0xe4e023875b002e)))) (q (q (q (w 0x11dc00c801712bd 0x158c3c185650ee6 0x183c33989228d7b 0x158c3c186bd0de6) (w 0x1db44ae8393002e 0x1d6c2b4875f083a 0xe4e3bf897f008e 0x1d5c3a883bf03cd)) (q (w 0x79e023875b0102 0x1cca20ec39903c5 0x23b449a895383fe 0x17bc2f0877b0f0e) (w 0x1dd42be841d0ee2 0x1e0c12e812f04a6 0x7ec0fe87730ed6 0x17042b285670ac6))) (q (q (w 0x78e12981e2926b 0x1d740f389350ed9 0x20410282110ec2 0x254c2ca49358406) (w 0x135c1f585ad12bb 0xe3c3b9876b07ee 0x15942b381df03b6 0x2041df81e70ec2)) (q (w 0x79e10180470eb6 0x1dec0f388df0ed9 0x17c43b887830f0e 0x1d942f985ed0bc6) (w 0x7520f3c5c1126a 0x79c4ac48df849a 0x78a0f3c3930efe 0x93420e41e38ba6))))) (q (q (q (q (w 0xefc3b683c90ee2 0x237a20ec0470eb6 0x237e00b8015037e 0x1e1c46f896f0ec1) (w 0x80c040841d0b8a 0x18c436186110cea 0xf243b881e30eca 0x1d6c1df876d072e)) (q (w 0x1dac3af8783008e 0x163c2b385690ac6 0x182c4a541e38406 0x1dac3b487710eda) (w 0xf141e583c9077e 0x11dc00c8013072e 0x1d84103875c878b 0x1db43b481e9094e))) (q (q (w 0x80c4a18399074a 0x15a43af85670ed6 0x1af4379860f0d82 0x1d742e18954883b) (w 0x77c0ed82070b5a 0x2243b083f70f0e 0x15a43af81e9071e 0x18543a085630f06)) (q (w 0x10743b886bd0dda 0x11c3ad83c50406 0x7f2023c08103c6 0x10ec3b084650242) (w 0x125c3ae8775040e 0xe6c1bc8769094e 0x11c3b6894b06ee 0x185430786f90d82)))) (q (q (q (w 0x1dac3af86ed0de6 0x159c2b486bd0ee6 0x11dc10180810aca 0x1dfc1c981e703c6) (w 0x22613185aa808f 0x76e0b0819302b9 0x11b20efc12108e9 0x1c7435541e38a26)) (q (w 0x154c0cb854883cf 0xdde249846e83d3 0x31a1bcc2c108d9 0x9ac2de439381ee) (w 0x12d41eb8560878b 0x1ccc30a87050e3e 0x11f4405441d8b3a 0x122440a460b88f6))) (q (q (w 0x2062305c60b10e2 0x2da307c8750912 0x22c2308c215006a 0x122445b460f8c1e) (w 0x11e444946ab90f6 0x14542a846f39122 0x122c24288128e0b 0x202c243886e91bf)) (q (w 0xab2307c60f11be 0xf1c44748df863e 0xedc43549358776 0x224249ac93510da) (w 0x78a4a1c89f076e 0x9bc48641e38592 0x11ba4aac5b90b7a 0xab24acc5150266)))))))) (q (q (q (q (q (q (q (w 0x74a14cc299062a 0x156403b810f042a 0x257c12c844e92bf 0x23d24b7c555021e) (w 0x5941ee897f85f6 0x18bc36e87109307 0xd9a282c0530a0a 0xa94317c44d0c56)) (q (w 0x261603b81d08e23 0x11324c3c2b306f9 0xa9422649898c76 0x263603b836a9317) (w 0x186c024498f86b2 0x1d5c02f88e28c37 0x6fc0f6405f8f1a 0x1e360e185608eaf))) (q (q (w 0x23d24c8c3f90701 0x1d0c31f4993854e 0xa9c22646798cf2 0x7b2267c43d099e) (w 0xa8c226499584be 0x17541a18540932f 0x266e1a185369333 0x150246ec8dd0de1)) (q (w 0x7aa4cec3430b9e 0x25ac2ce499f84be 0x26861ac83eb06d6 0x1a5a4d1c50308bd) (w 0x98425046138c26 0x1a5e09a84748943 0xdaa4d2c3e30b29 0x17344c049a786b2)))) (q (q (q (w 0x26a627f85a89303 0x26924d5c35906cd 0xf9c1b349ad8b9e 0x26c61528366935f) (w 0xe024d9c1ab0a71 0x160404186150d8e 0x20c1c046c78d76 0x25ec4d349b58b02)) (q (w 0xdf447e836692f7 0x15f41ac82b3054a 0x1b2439b8720936f 0x1b3c374867e9373) (w 0x25410f80c69377 0x73c12c891e937b 0x1cb437e49bf821e 0x19f6396867c8dfb))) (q (q (w 0x25f44e0c1eb0e8e 0x1c824e1c5cb04c6 0x48c2b084610ca6 0x27161a184228ca7) (w 0x1dc0e949c7874a 0x272e07284249393 0xeec17a49cd874e 0x14a4e7c2c3092e)) (q (w 0x50429c46298c52 0x274e087891c93a3 0x73a4eac1c1039d 0x10fc22f49d7837e) (w 0x89c06349d989fa 0x277639a86e093b7 0x16b24efc4250b32 0x18543a089e184c2))))) (q (q (q (q (w 0x254c2d449e38e66 0x279e4a9859893cb 0x1c563a087430e29 0x1be430a87330b29) (w 0x1be64bc86de8c2b 0x10923a0c24d0b31 0x8f40e749e98df2 0x27ae48884b6847b)) (q (w 0x1b9a4f6c4cb0b29 0x17741e246e78dd2 0x19de33b842493df 0x27c6264843d089d) (w 0x17ee36185fb03a1 0x1c6a361c34305b5 0x94c2cc49f38e3a 0x27de27d84bc93eb))) (q (q (w 0x1a524e2c39f1389 0x1bfc366469593e6 0x27ee1be845f13f3 0x27f62ec85110b71) (w 0x262a146c22f0519 0x1a024ffc43b09ae 0x19f40f646818d32 0x1cb43544a018e72)) (q (w 0x135c30a89688d53 0x27d41028a008c2b 0x1cb43784a03837e 0x165446e844e8de3) (w 0x16e2502c5cf090a 0x1cb435f4a078a36 0x16544b583668d7f 0x282e26b82a51413)))) (q (q (q (w 0x1502506c4790899 0x13342ca4a0f8356 0x284e0df89009423 0x93450ac7390b39) (w 0x28662eb85b8942f 0x27ea1b4c36906cd 0x18ac22849fb8afa 0x1c3c31e4a1b86ce)) (q (w 0x18f602980850c5a 0x28762b089b906f9 0x25d622f89750899 0x189a50fc259039d) (w 0x26e44da46278e5e 0x22e23c6c5810f1a 0x238a4dcc43b087a 0x28863e787a10ed6))) (q (q (w 0x274a511c0dd0729 0x16f250fc10f143e 0x1c92512c273081a 0xa9448d844d1206) (w 0xe941ad89b09237 0x6c428c8550944f 0x28ae1ad83669453 0x15820f2c03103c9)) (q (w 0xe9431747218e42 0x70c4cf462f86b6 0x10ec388499f8416 0x28b62e989f48e23) (w 0x7ea18ec31d06a1 0x26aa134c2690122 0x132c29b4a2f8732 0x28c61a184fd08fe)))))) (q (q (q (q (q (w 0x28ce04183a30705 0x224a51ac1350401 0x214251bc8c10af2 0x227251cc8410af2) (w 0x28e651c857b0b02 0x26ca51dc2611075 0x4bc0fc4a3d890e 0x15dc2808460947f)) (q (w 0x13c27a44618876 0x13c427744f389e6 0x13c639a871689df 0x290629c84f58b2e) (w 0x290e25383bb0b1d 0x2916238812103dd 0x291e01d83cb018d 0x472524c2b108d9))) (q (q (w 0xf2c2c74a4b8206 0x1d40e84a4d894e 0x12430e866a949f 0x1b22528c1ad0c3b) (w 0x26ec1c24a538e6a 0x1604041820903de 0x1c743724a55837e 0x10bc2a9471b8e36)) (q (w 0x295e2658596885f 0x29661ff835d06f9 0x188e02486dd0c45 0x142313c62700a5) (w 0x1c1a36ec4e909d6 0x1cb433847078e6e 0x32252dc1cf0ce3 0x1c743844a5d8076)))) (q (q (q (w 0x1c7616985368e13 0x297e2a5832d0aa5 0x298607282130509 0x1932531c17d0379) (w 0x408a85f90e5e 0x8414c45f98876 0x46600f81188533 0x47208dc01f0235)) (q (w 0x84157411d803e 0xab601082ac855f 0x3f209dc0310275 0x7c08f40fd80d6) (w 0x6f603681bc823f 0x4e2052c02f0149 0xc409e41398062 0x28e01780a2827b))) (q (q (w 0x27a050c02f0141 0xcc486409f805e 0x3ee03580fa921b 0xf201fc02d007d) (w 0x1ac07f403d805a 0x1ae03580f881ff 0x6ea07cc06d0371 0x7403f41b980da)) (q (w 0x1fe0378352803b 0xd420ddc06f06a9 0xb4020435180de 0x10601082aa805b) (w 0xb3a155c0330595 0x1bc1ab42cb8066 0x8601088de859f 0xc72166c0330599))))) (q (q (q (q (w 0x1b4531406f80de 0xc760bf8a4a80db 0xd1a03cc01500f1 0x4c01b434780ce) (w 0xe60098038806f 0xaa21a2c0670689 0xac15b42a98032 0xad601582b4856f)) (q (w 0x212093c029024d 0x5c08a4085804e 0x44e00b8112822b 0x1ea0d6c0650359) (w 0x18c073407b802a 0x6be03281ae81cf 0x2452043c027010d 0x11f44e943538066))) (q (q (w 0x9a610f826886ab 0x11821abc235148d 0x8d4526446188f2 0x245621f896491bf) (w 0x28ca4b2c57712d1 0x173c51849698b02 0x17e600b85f893a7 0x27fa4aac03312a9)) (q (w 0xa447149ff88fe 0x1c4623d87109463 0x270a4bac43b12e9 0x135c50249c38af6) (w 0x26fe24489be940b 0x1852519c43d1235 0x1804000461588f2 0x630380008c03)))) (q (q (q (w 0x122303c6210091 0x1894024461f8c3e 0x14e31680528093 0x1582220c6eb0881) (w 0x1c7c2b046218e4a 0x18b639185608c4b 0x1582375c7270ac1 0x1ba436745618e52)) (q (w 0x191634c86448d9f 0x1b5a345c6990d15 0x1d0c31246998e86 0x1a1e39b86868c4b) (w 0x1c8236bc7370db1 0x1cb431646d98e6e 0x198e39786628c5b 0x1102332c7310cc9))) (q (q (w 0x1cac30c44418e62 0x18d639586348c33 0x1b52327c72b0c9d 0x1cac30046d58e56) (w 0x1ac638786b08c03 0x14a303c70f0c0d 0x1a3400040538e1e 0x12634680488003)) (q (w 0x3a017c02f001d 0x8c007468d8ea2 0xc6018800e8047 0x3a019c033001d) (w 0x1e3c007405580aa 0x1c3e3d6800e8dd3 0x3a38fc7bf001d 0x1eec00747218f6e))))))) (q (q (q (q (q (q (w 0x1c963cc800e8e47 0x3a393c79d001d 0x1ecc00747298f4a 0xe001805c801f) (w 0x172002c00500b9 0x9401b4007800e 0xe60128038806f 0xe201bc061006d)) (q (w 0x6c01f403980c2 0xf600d803c807f 0x1b200dc01b0059 0x7c18e402d8322) (w 0x176008868c803f 0x1ba2011c7530045 0x1ddc387406d8eb2 0xc763c4871e8323))) (q (q (w 0x1c8a346c7810e41 0x1d8c39246e98f0a 0x1c7e3b387268e1f 0x3a390c76f0e51) (w 0x15dc48a400f8efa 0x1c9623c89648e47 0x26da393c5d111d9 0xe644d047298736)) (q (w 0x1cb623e8a1e8e57 0x247230ac5c30c29 0x245c141472f821a 0x82c09181eb0e63) (w 0x46239bc1c304be 0x85c144411982fe 0x15fc39b474381ca 0x12f40c184c48e6f)))) (q (q (q (w 0x97c10582828307 0x84408781ce8ea3 0x1fda3b3c1c10ec7 0x248a3b7c845044e) (w 0x40c08c4777821e 0x12f40c184f88233 0xcc018847489f3 0x1ddc05785968efb)) (q (w 0x12fa3c0c24d09ae 0x26c0fd478982fa 0x21143bb88208f1f 0x20d43c088b28f33) (w 0x135c457479d9036 0x1a400d47a58996 0x1eb624388b280d3 0x2823d9c9071145))) (q (q (w 0x16420740a181be 0x9942d6440f8826 0x133445844138af6 0x11323d2c7a51186) (w 0x232445b87b7887a 0x232426688b68f77 0x104c51d47bb8f76 0x99441d47bf8b5a)) (q (w 0x15dc42348ed84c2 0x228a3dfc7bf0826 0x394213490787c6 0x245e20987ea922b) (w 0xe42051c0df0145 0x11b24b2c033005e 0x60c0b544938926 0x60e02d8331098a))))) (q (q (q (q (w 0x234a4d0c6dd0979 0x11d24dbc84d0826 0x68408341338266 0xf8c4554a1f833a) (w 0x291e1a088f49477 0x292e404848710c1 0x293612f82490505 0x298e195833505e9)) (q (w 0x2996205840d000d 0x2272533c3e3114d 0x223a534c8ab07f2 0x29a4535c3fb07fe) (w 0x1d9e123876694d3 0x9843b3892d0b59 0x14c32580e6925b 0xf84537c42514db))) (q (q (w 0x23dc32380e694e3 0x29d612588f494e7 0x29de3da877f11c5 0x146c4494a798fba) (w 0xfe44144a7b912a 0x1b6253fc82b14fb 0x18043574a818876 0xa9c1b34a8385fa)) (q (w 0x2a1e2b1889a950b 0x2a2615b80010d45 0x1ac43254a8b8056 0x1094358c0e705fa) (w 0x2a2c1be89790dbe 0x10f415282a700ee 0x269c3b383dd0876 0x1b5c36c892b06ce)))) (q (q (q (w 0xd6c0e082b903ba 0x181c3254a8d87c2 0x92c547c0e70c0f 0x1d9c4ea830500ee) (w 0x1a8413f83dd134e 0x18b437585610db6 0x19c087835b0382 0xd9c1528a889523)) (q (w 0x29d2544c43b0056 0x9fc1ee89d5060a 0x2a2435d86c50d32 0xac087835b1522) (w 0x18dc0424a7580ce 0x81c108821501ce 0x108c212804714ea 0x1b24370837d0702))) (q (q (w 0x2161ad83e1151a 0x21431bc5631151 0x1d1253aca69150e 0x18da546c4130db2) (w 0x2a4e5438a918732 0x158c40e4a7594ea 0x1a6a53aca75152b 0x22d254bc2a911ee)) (q (w 0x288453a8a998ac6 0x2a6e21d8a8a94eb 0x11f417e84d10e5d 0x180454586af0c3e) (w 0x1f1447144d18dde 0x29d4357c75f0f2a 0x29d62b188d48e5f 0x224254eca870af2)))))) (q (q (q (q (q (w 0x1cba54fc8b70af2 0x260c25b472f953a 0x1cba25bc699121e 0x2a22397ca790b7a) (w 0x24ac1be863707c2 0x1d1c35f86cb0c5a 0x207a54ec1c106b2 0x2a742d688ab010a)) (q (w 0xa9415384d0953b 0x1b5c1b3837d07ba 0x1d1c3a286bf0d96 0x1e543e285ad07c2) (w 0x20e4402882b0ebe 0x2a465488359153a 0x108c18382d3152d 0x1b9c1b3837d07ba))) (q (q (w 0x1d2c35f86cb0dae 0xe642d687470e8a 0x1ea444f88b707c2 0x2a1c1ac8a910ee6) (w 0x158c4454a9194d2 0x1b62548ca91153b 0x134454d88050382 0xc1c15280670056)) (q (w 0xf841ee83670846 0xdf444486d71256 0x229c459889906ba 0x1d2c35f86cb0dce) (w 0x234c2d687470e8a 0x13465348a9111ae 0x1e4c3ae87c311c5 0x18dc35780851257)))) (q (q (q (w 0x2a5a548ca9d150e 0x2a861b382d30616 0x27f445889c71515 0x2a0a551c773115a) (w 0xc145518a83887e 0x2a8435d869907ba 0xf8421187a90ee6 0xaa4313869a9547)) (q (w 0x1aec1b382d30616 0xdf42118aa30c4a 0x1f543d486c90dc2 0x2a961ac81c107c2) (w 0x12bc54582d70a6d 0x27f428d88b1115e 0x2a0c27d8773115a 0x2a8c55086e513e6))) (q (q (w 0xd9c18387a90ee6 0x271c54b44af87c2 0x1ea43b989fd1162 0x27f454188ac93fb) (w 0x12bc1be89790dbe 0x1b641b383dd060e 0xd6455282b90dae 0x224450c83e10382)) (q (w 0x1dcc3d4889f105a 0x12be5488881116a 0x2a7239bc1ab0e6d 0x206a257c4af1526) (w 0x22644538835010a 0x12bc45988d71112 0x2a1c1fc8636810b 0x227c1fc8890895f))))) (q (q (q (q (w 0x229c1fc889893fb 0x134404284af1507 0x10a2042c72f04ba 0xada214c06700c6) (w 0xb8215bc02b0c52 0x15b446844af8686 0x103c04284d18ace 0x1ea43b988e2810b)) (q (w 0x6ac4cc440f8faa 0x1cbe19b82aa8c53 0x2a460d582110505 0x23d2549c2b313f5) (w 0x1e1c471417382e6 0x1d3254ec7e50f7a 0xf841b54aa38c26 0x2a9e49e85a8954b))) (q (q (w 0x2aa61cc839f10d1 0x2aa443f839b10d9 0x1b6c4c182429557 0x2a2c1be4aad8d12) (w 0x25c64b883669517 0x2abe2b5856511a1 0x5c0e94085810a 0xd0c4394ab1802a)) (q (w 0x89c3fd4ab39186 0x2ade1108858956b 0x7ea093c12702a1 0x6ac1414151812a) (w 0xcf619e84229573 0x108a55dc095071d 0x105216ac2d505a6 0x23d255ec33504d2)))) (q (q (q (w 0x1f9a55fc7d70f56 0xe9c4c64ac180ee 0x2b0e04a80c2931b 0x2b161a183ab0845) (w 0xbf2563c9c70ff9 0x2b260738427060a 0x17f400086490d66 0x238a324c92d087a)) (q (w 0xf72565c7b50fba 0xfec316898d0c92 0x1dfc3da835b07c2 0x15ac2b188b31112) (w 0x1d2c35f86d70dce 0x2b360e087470e8a 0x180e03b86031319 0x1b1413f823b03a1))) (q (q (w 0x70410a8077131a 0x7ea11dc3e106b6 0x8ec3ff8095043e 0x158c44489b710c6) (w 0xfec2d6826104ba 0x159445a49b7959a 0x26341ee8649159b 0x1afc31686d70dce)) (q (w 0x2b3e3a387450e96 0xd6c3c187b90382 0x542568c3fb07c2 0x213c43288010442) (w 0x104c12e82610476 0x23441fd8ad10b5a 0x21449589b71116 0x158c469408589a2))))))))) (q (q (q (q (q (q (q (q (w 0x18dc042c08511aa 0x18de284846c89a3 0x1abc04284d1114d 0x13460878454810b) (w 0x26de00380030061 0x742568c3590701 0x1dc5308ad38162 0x2b5e1dd82f695ab)) (q (w 0x2b66125810b13a9 0x21821b8c2a506e1 0x22ba56dc85f09fe 0x217256ec8b109fe) (w 0xa9422a4adf8a02 0x2b8e1cc89a695c3 0x24be0f6892f010d 0xd9c572c55b123d))) (q (q (w 0x54a573c2a50912 0xe42574c06100ca 0x2bae04a83bd0586 0x2bb631286ed089d) (w 0x2bbe433825f10a1 0x2b52578c3591139 0x20422d4ad5848e 0x19ec3a281ed0b5a)) (q (w 0x116e082816a83db 0x2b9c308842105c5 0x1dc1d38035054a 0x1a8433981e71206) (w 0x228a210c6750c86 0x20ca573c8a509fe 0x20c2579c83109fe 0x15943fb4af5887a)))) (q (q (q (w 0x1dc43d388e295ef 0x1bfc3104af98fa6 0x234c2b288b695f7 0x1d0439c86710eee) (w 0x190c0594afd87d6 0x159c3d04aff8cea 0x42e08581d49603 0xcf2581c5651101)) (q (w 0x1b9c212433d87da 0x1434643ed8e7a 0x10ec23e84508d1b 0x2c162b388d288a3) (w 0x189c583c5650f51 0xc1421380e70c8e 0x1e2c0004305808a 0xbf435980018092))) (q (q (w 0x18b425883050c8f 0xfec1ad85a907ba 0x2b640e8877700ee 0x1a640ff86e71562) (w 0x1ce4399873d0ce2 0x70412683eb0e82 0x1ddc581430584c2 0xf8c3a087390ce2)) (q (w 0x1cca182ca79060a 0x16b23c5c74112ee 0xf8c3c54b0992a6 0x2b2a182c3050f17) (w 0x1ce43388acb9562 0x159c0e083e30e82 0xf8c3a04305860a 0xc1618280849617))))) (q (q (q (q (w 0x1d02586c31111e9 0xc1457c4b0f87a2 0x192c56443059256 0x12c430480530d66) (w 0x7fc37383dd0b52 0x1ccc39e862d0d32 0xd6c1fd87410e72 0x222453387b50fba)) (q (w 0xefc55d40538382 0x1ac2325c3f714d2 0xd9c21284230616 0x2bdc0a888448d63) (w 0x1eac24b879e9593 0x2242324c43b0c92 0x163c35e86491592 0xe5c1cc83a50aca))) (q (q (w 0x18b41ee84b10d62 0x1bc412e81c106b6 0x220a324c3fb0d7e 0xe1c316849708ba) (w 0x25443e835d1552 0xe5c2c781fb0102 0x1e8441f87f114de 0xfec2d486490f9e)) (q (w 0x1b2c34c81ff0dce 0x1d0439c87330e7a 0x9740e0805307c6 0x19262b38a7880a7) (w 0x81c101808500a6 0x2be418282150422 0xf9c4a9874080a7 0x159c325887f0b5a)))) (q (q (q (w 0x1e2c42188a70fea 0x214103821500a6 0x1a0c10c4053860a 0x8661ad898d0c4e) (w 0x86440685671035 0x99413087390d7e 0x1e4c1f1878b0e82 0xc1402988110f86)) (q (w 0x29cc2124053810a 0xe640a8889c8433 0x234c401864b0432 0x81c108821510a2) (w 0x1e1c4558afd0406 0x1d0439e86e70f7a 0x2c1444643059476 0x207c12e83050d07))) (q (q (w 0xe4419b852a8d63 0x25457584a3098a 0xe942c7889d10f6 0x86446483970732) (w 0x192c1ee898305f2 0x234c433880304ce 0x81c108821510a2 0x2bf41ad83050406)) (q (w 0x1f943de87871156 0x1cf437387330d32 0x8660b18a3b0e82 0x1a0a182c0a90849) (w 0x90435882430432 0x207c51d87410e66 0x21412681c100a6 0x924072828480a7)))))) (q (q (q (q (q (w 0x8661898350810b 0x93c2cb816f0485 0x14e02986ae8c97 0x59a341c1c115a9) (w 0xc1c17e46658cca 0x1afc36b836707ba 0xd6c53886e30dc2 0x94257879e85fb)) (q (w 0x4c40fc44af8056 0x1b2c31e83808d63 0x9841238a608d7b 0x39c1a0860694df) (w 0x213a073c4250846 0x42a1a0c2210bda 0x2182085c1c10496 0x91c548424b8942))) (q (q (w 0x181e1dd88e88943 0x276e04a83bf13b5 0x230c17c84ed0985 0x90c4c183dd02c6) (w 0x24b434386d71162 0xf8413082470e8a 0x218412583fb06b6 0x221c3d8877b0fb6)) (q (w 0x1e6c471424b8382 0x1a3a276c7650f96 0x8440d5828312ee 0x92c2768261048e) (w 0x7ea125c5ed0bd2 0x4dc37489b7012e 0x11bc15e82c1026a 0x1f8c3c2849708da)))) (q (q (q (w 0x17b624b893e8bd3 0xdf2347c3a510f1 0x20456846e986b2 0x17a434782fc8f0b) (w 0x140430488bf0d66 0x8ec427834109f6 0x104c2d489a904ba 0x9e43f087b90b5a)) (q (w 0xf841fd85f1119a 0xfec1ad83e1159e 0x8ee3c187b90382 0x21941fd892d1599) (w 0x1924125888b0476 0x29e211dca7900a6 0x1a0a11dc23b152a 0x19c523424b8426))) (q (q (w 0x1dec3ed88e285fb 0x277421143418f62 0x18f41c345e98e82 0x109a15bc413056e) (w 0x752341c06700c6 0x14e2347c015002e 0x1a0a359c1a709be 0x238a3f1c7cf07d6)) (q (w 0x70439c86710d1e 0x25de2f687a2925b 0x271c3d583870f3e 0x1ec4583872506b6) (w 0x24b401580270f42 0x16a427d87e307c6 0x1b2c37e81ff0dce 0x2c2c39c87330e7a))))) (q (q (q (q (w 0x2bc0e84725849a 0x17c41fd87248fc7 0x291e10a89848e4b 0x1e2c130872509d9) (w 0x8ec53c80530c92 0x8ee0d6854080a7 0x16ac47084ff0cc9 0x19260ff8ad90486)) (q (w 0x199626e84df11e9 0x1d02392c0750189 0x14c57c478b87ce 0x122c1a2853c80a7) (w 0x23d435984df034e 0x29c631386b507de 0x59a539c2a111e9 0x742548c6230cce))) (q (q (w 0x1cd43c54a958ce2 0x2b2630c861e9553 0x1d02029c0531539 0x277421543ed87da) (w 0x2b3e4ee8426959b 0x6bc0ba824f0b2d 0x19a4074812715ab 0x1652074c6271252)) (q (w 0xc14568412793ba 0x1afc36586e7134e 0x2bae14f8a2e860b 0x118426b89d11239) (w 0x2b4405489a693a3 0x165a57bc6cb0d7e 0x2c161278afd89be 0x1aba588c2a311e9)))) (q (q (q (w 0x137447a405380a6 0xcf619e88f49627 0xdb258ac3b511d1 0x91c55c4b1780ee) (w 0x2c6610888629573 0x98455c8aa30b59 0x2c6446588631547 0xa9c26c84d09573)) (q (w 0xf741f288f49637 0x2c7621f86d887cb 0xe0a58fc30b11e9 0x26f2590c02b004e) (w 0x23d24dec0f70772 0x2c8e3ee87b50efe 0x2ba6574810f0fa9 0x2c9603380650a7d))) (q (q (w 0xa43d4810f029d 0x240c3104b27804a 0x1f5c3d588e28c43 0x2cae2ff836c9653) (w 0x2a8a4f8c10f13e1 0x2b645394aa38422 0x85435f867106da 0x27c2539c35900ee)) (q (w 0xe6c43c4ad9890e 0x1f843dc88e2965b 0x29e43c1c5630f06 0x26161098984965f) (w 0x2b0a598c6a10dd5 0x1f5447a4ac3843e 0x7045654b338f52 0x2c1426e8b229597))))))) (q (q (q (q (q (q (w 0x93413f873f0b2e 0x1a2e345873e9647 0x2cd6399869907b9 0x23d2565cb231595) (w 0x11043164b2387d2 0x2cde3a087390883 0x42c0ea810f1646 0x2ce6470824d0382)) (q (w 0x2cee3a08b051645 0xe043648b3d8e6a 0x6c04082d1075e 0x2ce403a80c90186) (w 0x26a428089290daa 0x1d121d7c35d0b52 0x10641af83af167a 0x1ed43ef877f0406))) (q (q (w 0x2b2c10a87ff0fba 0x1b561f788f4875f 0x42c0ea810f166e 0x42e470824d0382) (w 0x1b563a08b050da9 0x1b5439c86cb056d 0x1d4064801b05a2 0x16a44d485010216)) (q (w 0x1cd436a401b86b2 0xebc444801b0e8a 0x1ed43ef877f0406 0x2b2c10a87ff0fba) (w 0x9fc39f8b3a8037 0x1ed43bf801b0217 0x8543ff80f70fba 0x14c59788cb1596)))) (q (q (q (w 0x21340a887fe8037 0x2b2c10182151132 0x2a4215bc25d04ca 0x704126868f0fba) (w 0x2c1412184dd0996 0x19c439a86870b2e 0xebe2d687470e8a 0x704465801b056e)) (q (w 0x2b0a00dcb2f049a 0x1f7e3ff82b781ee 0x99436a86bd0e71 0x226444486bd86b2) (w 0x8543ff83b90786 0x1ed43bf83971596 0x6c46583af0fba 0x9340e080531572))) (q (q (w 0x291c3ef401b965e 0xffc44c85711112 0x9340e081d100ea 0x9844318265109a) (w 0x1ed43bf879d0216 0x14f2085c8cb0fba 0x22620a3c537028e 0x1ffc1d7cabb07fe)) (q (w 0x994426810b042a 0x904324410b87ee 0x2c3c39c87330ce2 0x1f743da824d0382) (w 0x2132085c10b1196 0x85410387ff075e 0x1842085c3f70216 0x8fe03b8a47047e))))) (q (q (q (q (w 0x19c43ff8a471111 0x226439c83b90762 0x9340e083ff161e 0x2cbc029801b0216) (w 0x2b541f7861c8037 0x52c3a0859702ea 0x19cc13f865d0e7e 0x42e087824d0eee)) (q (w 0xa440c981870371 0x8543fe80f70526 0x221c45881210216 0x159c2b2847703f2) (w 0x218411085f30b1e 0x97413282611096 0x2c32085c7db0ef6 0x1a1c3a085970c96))) (q (q (w 0x42c2d687450e6a 0x7043d8877b0fb6 0x15943ea410b849a 0x2c1c32f88e30373) (w 0x159c58143af8f02 0x197c0dc8b228787 0x165c58284d7160e 0x184612685718e82)) (q (w 0x24b403380650a81 0xf0c24384d71602 0x187639d89f3049a 0x1e8c0ea80751585) (w 0x1e441c3810f01ee 0x9c3cd8797160e 0x2a8c1ad88e30056 0x1b2c1d7821504ca)))) (q (q (q (w 0x93439c86710d1e 0x42c308861d0382 0x121c26b85408c3b 0x187403380650372) (w 0x42c308873b13e6 0x9343478a908c23 0x6e4338861d8382 0x90c26e84d70996)) (q (w 0x1cd43438597160a 0x18442d687470e8a 0x42e12681c10216 0x98422e82d701d1) (w 0x104c2d4837d06da 0x19744bc86a10b5a 0x19d431287390e8e 0x29cc01a86730cda))) (q (q (w 0x854523807706b2 0x1ff4443889710ea 0x7043d8877b0fb6 0x1dac47a40e9849a) (w 0x2bfc3ad42d78f42 0x5400980471562 0x2c143c582d6808f 0xb5e126859709ba)) (q (w 0x1f043e7823f0f99 0x1af43f9423f80c6 0xf0c523879108bb 0x11c16b87390ce2) (w 0x704126823f0f02 0x1d6c22e87f085af 0x8fc16b82150f22 0x187216bc1c1049a)))))) (q (q (q (q (q (w 0x2c1412184dd0996 0x19c439a86870b2e 0xb5c2d687470e8a 0xedc1e380e9047e) (w 0x42c1cb83c90782 0xd02074c24d0382 0x17cc218410b875e 0x1a3c58f8146847f)) (q (w 0x1bc433889f309a2 0x290439c873b034e 0xf0c24384d70b2e 0x2c042d3824d0382) (w 0xb5e2b387ce834f 0xd04074810b034e 0x2c1c32f86d48217 0x9342cb84d70372))) (q (q (w 0xcfc1d68366834f 0x1acc47d43ad8616 0xd6c1d683450916 0x189c35a86d307fe) (w 0x169c0a388e114e2 0x19c434786bf042a 0x6e433281c1049a 0x27cc1d78419160e)) (q (w 0x1ce4338868f0e76 0xeb60e0824d034e 0x23ec15286b70689 0x2c6c359814709a2) (w 0xeb424384d7164a 0x1bc433889f30d1e 0xebc0d387390e76 0x9340e084190216)))) (q (q (q (w 0x42e07485a70682 0x238a0a3c79111c5 0x69e49382d71602 0x1404470835b0881) (w 0x1ccc0ff85ab09fe 0x7045838b0f0e72 0xe0c4bb43ad834e 0xac01387ab0f3e)) (q (w 0xd941b184fb11c6 0x11540ea85ab054a 0x19c436581ff123a 0x165c39c87330de2) (w 0xeb4087848709ae 0x69e0d3824d0382 0x9fc26b873f0b2d 0x15021b1c68f0cbe))) (q (q (w 0x6e424384d709ea 0xd8c0d3806700ca 0xd04085824d0382 0x2cbc029801b01d2) (w 0x3a60b681668037 0x32200dc01b1255 0x2242085c0f7043e 0xb8c3e641a787fe)) (q (w 0x1d021b1c06700c2 0x142423743658e72 0xebe07b80c8875b 0x11060028007005d) (w 0x16fa22ec43f11f1 0xdaa27ac40b0a4a 0x9341f381d10bfe 0x18464aa838c8b4f))))) (q (q (q (q (w 0x240c39d81730b2d 0x14e419f82d3089a 0x10ec2e184d70a6e 0x5ce015850108f2) (w 0x27fc3e783b10719 0x1f4c3e887190de2 0x2c421d8c479164a 0x11340a2859702ee)) (q (w 0x1c5c3788735123a 0x10ec2e184d70e32 0x8fa30ec02b08f2 0x1dfc1ef8765076e) (w 0x16ac2ca859704f6 0x1bb448181ff0e76 0xd0c0a287710eda 0x14dc29c81730676))) (q (q (w 0x11e42e184d70c3a 0xfdc15985010aee 0x5cc1fd83b082e7 0xac428085c307ee) (w 0x1c7422641738566 0x1d1c3a486f113e6 0x170c26b81730b52 0x14042bb84790876)) (q (w 0x6b4484811282e7 0x23ec311866b0ca2 0x2c9429c8177061e 0x5144e885950b2e) (w 0x1cd44f9891d089a 0x1d143a486f10dfa 0x10ec2e184d70e8e 0xd12089c50108f2)))) (q (q (q (w 0x6b618582b507fa 0x1654186841b0689 0x6b422689030e76 0x189c30486b50d46) (w 0x10ec26b8b250a6e 0x16a40b9802b08f2 0x170c28085770226 0x8fe01588f4835b)) (q (w 0x1f1c3e2821b03f1 0x18b43ee81e1038e 0x17f434f82b506f6 0x4841878177047e) (w 0x51423085950b2e 0x1bf439a891d089a 0x6b438c87170de2 0x10ec26b802b02e6))) (q (q (w 0x16ac12e85a908f2 0x170c28085770226 0xa9458087b482e7 0x106c35c8627068a) (w 0x14dc0bb80490c36 0x1c6448e8597164a 0x6418786ef0e6a 0x25d430a86fb0dfa)) (q (w 0x44c2d4817308be 0x10ec23c85770a02 0x1aa089c5c309ae 0x15740e7417381b6) (w 0x1bc4338844f035b 0x8fe124859683c3 0x27c213dc5d109ae 0x1c5a186c43d0c42)))))))) (q (q (q (q (q (q (q (w 0xec651e837b8dde 0x98c0df8a011211 0x84408781e08837 0x1b6433d446184a6) (w 0x18561a784388a73 0xbd230ec2970595 0x17ec1b64621869e 0x19261ac839d00ee)) (q (w 0x197e1ac839d162d 0xe0c332c6d90d91 0x1a7e25182f68d1f 0x13de026804b09ed) (w 0x261a359c4fd11c9 0x17544e246b78afa 0x1b4e06d80fc8d7b 0xd644da88fd1319))) (q (q (w 0x189439946d58732 0x1d2608889928e3b 0x1dae2dd83390821 0x1e2e152810f1435) (w 0xd6435b86f9138d 0x1e762c089008df3 0x1d643a9801111c5 0x78434982828023)) (q (w 0x1d4e08784870356 0x1ace159843f0d65 0x52a3a8c1ab0ea1 0x2caa3acc65d0356) (w 0xa9448f81d30ab6 0x43c21081d28fbf 0x11c428a813883a7 0x9ac49c442188da)))) (q (q (q (w 0x1b6422283669133 0x111639a85950572 0x1af2472c26303d5 0xfe44e246bd87f2) (w 0x23f61ad836a91f3 0x194e27e843f0ca5 0xc32493c0770b4d 0xacc4b4430d890e)) (q (w 0x249e1ad8926925b 0xeba4bbc62d1429 0x19540e843af8792 0x261e1f785948cab) (w 0x165a4d4c25715f9 0x12243ef49d18fc6 0x128c2c747df821e 0x19e40f74a018be2))) (q (q (w 0x43c50246798166 0x74e03b81d294e3 0xe744c783ff0d8d 0xea41b846c786b6) (w 0xe742fd898e86e3 0x97c50145fb80ee 0x19c439c8a2c94e7 0x94c03b83eb03a2)) (q (w 0x81412f895a9523 0x94c2e3828292b7 0xffc58489f49547 0x2a8a55cc5c707ce) (w 0x73c0f581418282 0x1d34338867d0c26 0x98c0df82050e8e 0x66425f474d84a6))))) (q (q (q (q (w 0x1a4439a89f49587 0x2b2656480369597 0x2b562e983eb0e81 0x9440e781710505) (w 0x26063a3898084a3 0x2bf61ad83e706d5 0x26d257fc3e70b31 0x16ea581c35b073a)) (q (w 0x2c3e2f28b0984d6 0x165c588c7350d21 0x6ac1298a40962f 0x2c8e2f28898963f) (w 0xe0a592c1950379 0xf9c4fa4b2b86b2 0x26461ae8990965f 0x2cde21289dd13e9))) (q (q (w 0xfac548855f1319 0x2cee35f83649673 0x58259ec3ff0701 0x157448f45478a8e) (w 0xd9a3efc10f0fbe 0xd7459e4b3f87c2 0x4ec0d08ac2967b 0x2d0604e82009587)) (q (w 0x1224152863b0fbd 0x2d0e13f87668c77 0x16ea5a2c48708c1 0x12942c74b478a36) (w 0x2d2e1e38a009693 0x23d25a6c0770c75 0x94c2cf4b4f821a 0x2d461fe84228b3f)))) (q (q (q (w 0x8c036805d11c5 0x1764f989988047 0x2472036c17f02d5 0xffc2d4416b89ae) (w 0x1a6e34d82a882ff 0x1420c7c011031d 0x4436e40518022 0x13be00884ee8dbb)) (q (w 0xca3bec0110ef9 0x444b240338022 0xc6008803092cb 0x152017c011005d) (w 0x444d040558022 0x26de00889b69343 0x802008c0110881 0x20c2220c5bd0142))) (q (q (w 0x8140f54b5389fa 0x13ec0ef4b55837e 0x12438684e483bf 0xaf409a80328093) (w 0x1152386c46f08da 0x10e25abc019002e 0x1c3a5acc34f0bea 0x1f240028003000e)) (q (w 0x149c13685ba8e1f 0x16f25adc5dd0f93 0x2d7e2068b5d84de 0x173c2ca84b70e65) (w 0x212442584cb16c3 0xf8c423851b0a22 0x102442088430afa 0x16f427d83f7081a)))))) (q (q (q (q (q (w 0x1d842aa85570b76 0x2d8e13787970f8e 0x11ba4cbc4e1132d 0x173c3c04b65825a) (w 0x262e264898a96cf 0x2902549c3a31525 0xe744c74b698ba2 0x1c4e3048712931f)) (q (w 0xbda5b5c4c90969 0x29230ec2f50c3a 0x1c606480c700e2 0x2402052c25313a1) (w 0x1652480c6d90cf6 0x2db622689030e76 0x2dc61f58b6f854a 0xa9429b837b0899))) (q (q (w 0x1cd44f64b738686 0x2dd64e983eb0e2e 0x262a5bbc3e70b29 0xfac4f6498b890a) (w 0x2dee588828496f3 0x2db2504c4cb1411 0x13342274b6d89ae 0x11fc21f8a9296fb)) (q (w 0x2dfe03b81d69527 0xa861f782a106cd 0x26025c0c3cf0969 0xfec4be49818d96) (w 0x136c30d4b838b9a 0x2ce61098b38970b 0xe647d86170071 0xfac1be8a530b29)))) (q (q (q (w 0x185e2bc83fd06b2 0x1baa5c3c49708d9 0x18340a74b898382 0x14441bb460d83de) (w 0x2e2e1d0899086ef 0x2db25c6c00d0555 0x7ba5c7c2a507d6 0x129c17b4b91837e)) (q (w 0x2e56004801c9727 0x2d525b8c43b16e1 0x9342cb4b9784c6 0x2e6e2e9859e9733) (w 0x7423a8c2490ea1 0x27425cec0770412 0x17142ca49d1849a 0x1ce4182873c973f))) (q (q (w 0xd449d89c8860b 0x19be1fd866e9277 0x94c4ebc20513ad 0x2e8e1f58a2e9743) (w 0x1b125d2c2650d09 0x144db4ba78c8a 0x79602f81e49753 0x88e11382231035)) (q (w 0x2eae40d812f1179 0x213642785631099 0xd4c23580df0401 0x2eb602f85bd0b76) (w 0x9cc0f9835308dd 0xdb414f82f3175a 0x19d431d86a110f2 0xf41ce895f00ee))))) (q (q (q (q (w 0x22fc41b881d1002 0x162c11388b51116 0x86c2c382250b1a 0x155c2b285670ac6) (w 0x80c2c0884d0afa 0x143be463b80be 0x1df602f8003000e 0x26fc32482230ffd)) (q (w 0x80c2ac8555054a 0x91c1f085fa975f 0x9cc5d685db114e 0x218c238846f06a6) (w 0x88c10e849b0ffe 0x80c2ac881b1756 0x15b4444857d117a 0x88e02f856f106a))) (q (q (w 0x232c48187ad13e1 0x2d1c44c8673118a 0x1ffc13585dd12be 0x22242b588b30472) (w 0x4fc2b788350ada 0x27c45a186f68473 0x144446288cb0f5a 0x226645985bb168e)) (q (w 0x20415883f706fd 0x146c10084750b7e 0x27c40a588c50242 0x19b4481865d12f2) (w 0x1eb40d587670ce6 0x176c2ec88d71196 0x22f41ba85571132 0x20d4087856d0afa)))) (q (q (q (w 0x17662b588b30ade 0x2c6c0a984db0071 0x6ac481865d089e 0x1d9c46586730f5a) (w 0x218c2ec81f306ee 0x43c11c80a7043e 0x80c2aa82d10446 0x1dfc2be88bd0fba)) (q (w 0x15b4444856b1166 0x218a01cc56f106a 0x8e410f8153848e 0x54a0f9c56f106a) (w 0x2ebc0f9881b043a 0x222441a803910ee 0x15ac2b6856f1166 0x15f431d88bd11a2))) (q (q (w 0x192201cc581109a 0x2ab20a9c5590426 0xb6c1fc83e10d52 0x229c25e8343118a) (w 0x232c2dc85db0b42 0x12541588335065e 0x14944b3847508ee 0x54c3ff808d0022)) (q (w 0x9ac1388863048e 0x28fc0fe825d04e6 0x15642ab881b1756 0x1ed401c8581109a) (w 0x1dfc2be88bd0fba 0x22cc152856f106a 0x15b4444839b0ad6 0x218a0a9c05f11a2))))))) (q (q (q (q (q (q (w 0x22cc2b788350ece 0x14944db41f38ad6 0x7e42dd821f826a 0x9a45ad826b0bba) (w 0x9fc4af87ff03e6 0x43c244891f0dee 0x1604426855502a6 0x22cc2be88bd0072)) (q (w 0x20d42b688890ad6 0x54e02f88d10ade 0x7e42dd80df043d 0x9ac2ee89ef03f6) (w 0x17620f9c05f16b6 0x20d40fc8bab1632 0x23440f988630ade 0x213401c857d117a))) (q (q (w 0x1d64465421f8b02 0x11b4249867308ee 0xb040878b190ece 0x4840f28bab0a4a) (w 0x9cc431857d117a 0x58c28d84be8447 0x113c12188c5098e 0x19b4481824113e2)) (q (w 0x43c3b387ad0ce6 0x91c45985590aaa 0x259c1a984708473 0x8e440d849b0927) (w 0x9cc11183771196 0x7cc431821f04ba 0x22cc41a815310ee 0x22f4468856b0ade)))) (q (q (q (w 0xe42c0884d0afa 0x1264249415380be 0x11c20f9c05f025e 0x17c292835303ca) (w 0x88e1bc877c843f 0x26fc43c8497043e 0x91c0f9881d0422 0x15642aa827304e2)) (q (w 0x11b419a89b68473 0x16ec2df858301be 0x25bc400437780be 0x244264848706f3) (w 0x14444db88c7119a 0x20741bb85250a36 0x7e451f8137026a 0x222c2b288b503f6))) (q (q (w 0x158c2b488370ace 0x8e4432413580be 0x22fc41b813504d6 0x158c2b488b51116) (w 0xe40a985650ace 0xe62be8581109a 0x1400180070e3d 0xf8c50d413580be)) (q (w 0x101c152839b10b2 0x160c24b85b910a6 0xe42ab855508ee 0x159442d856710aa) (w 0x2e3c42c41538a4a 0x214c2e085e110c2 0xb042dc890b0c1e 0x14940a9846d066a))))) (q (q (q (q (w 0x216c404810f026a 0x159401c855510aa 0x242c43a41358ace 0x21d20a9c3350582) (w 0x54c2368491092e 0x73c33887390e4e 0x15540878211137e 0x20420a9c2530ab2)) (q (w 0x17442038239971e 0x125c40c85b91016 0x155423b84910b06 0x178411c881886ef) (w 0x242c405860f0b82 0x11b419a82c10b72 0x15942aa815306ee 0x124419a846c82a7))) (q (q (w 0x17443c042399216 0x203444383778422 0x2bfa249c5670786 0x174425086910e6a) (w 0x124c0a988131162 0x94c2b2877d0472 0x162c00881fc82a7 0x149410f800303ca)) (q (w 0x125602f827104e6 0x113422782a7169d 0x121c11f87390de2 0x1f1441684d70ba2) (w 0x20cc402875f0f2a 0x15942aa8153104e 0x1df411c85690ace 0x54c09a882282a7)))) (q (q (q (w 0x9ac13881f3092a 0x9742b4803904e6 0x54e505883c826b 0xf8c1cc85cf092e) (w 0x101c19a884308da 0x7ce2c0883f0aae 0xfac1cc82c102a5 0x17842c1884308da)) (q (w 0x212c0f985b90b82 0x211401c85570472 0x159c2c0883f0aca 0x20f410889be83e7) (w 0x126424b8253100e 0x794136846f1076 0x8e62ac85550efa 0x1cac3f580750185))) (q (q (w 0x212c42184d70496 0x17042f085870b0a 0x20ec2dc890b04a6 0x9bc06c80e101ba) (w 0x97401c81f30472 0x159c41f8565108a 0x15a42c081351042 0x84c1ce892683e7)) (q (w 0x201c46f87eb0473 0x19c44c58767107a 0x20ec39387390de2 0x1c3c424884b16c6) (w 0x149c28d85110b66 0x20fc41081f30a4a 0x15642aa8135108a 0x159c2b280390b02)))))) (q (q (q (w 0x1c0c841358ad2 0x7ce02f80050006 0x1fe41cb8213124d 0x89446f84a70b1e) (w 0x262c3b38871102a 0x1c9c39c86f10ce2 0x148428b88b91176 0x220c2ac85550b66)) (q (w 0x21742b288ad0ace 0x7cc2b4882f04d6 0xbda24ac27304e2 0xa7c01d82f30652) (w 0x28bc3fc88710ad7 0xfac1cc824b1416 0x17842c185851142 0x159c441825d0aae))) (q (w 0x1744139827103e6 0x19c43b388150d7e 0x217401c87270e72 0x22b42c0884704d6) (w 0x4d42b4882f0aca 0x56d8afa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224855228514308),(1,927837191354343568),(2,927837191689978000),(3,927848737300267152),(7,1080970574069645424),(8,7600842271575050961040),(13,628946082147734599049342271541),(14,954862087519248530),(15,125356406562981),(16,1026942225304035522),(17,13020446866),(22,131954281685163),(23,106663500767378),(24,106663836401810),(25,109414427410578),(27,145138219417609),(28,140196055015511),(30,92369178460297),(31,109961364504713),(32,1026937276696404162),(35,5608206545964795052037),(36,277331515939669825595971338244),(40,112161730035856),(41,9371954894728305049718),(42,106663500832914),(46,1052283189531942494552164147248),(47,145),(52,13423149193),(53,864779649745649816),(54,95668988584098),(55,1067476271016558792),(56,534854781291855223646099546248),(60,151736094490645),(61,151738241974293),(63,1080978823360118984),(66,792320315380993947398562054169),(67,152837887819799),(68,115457138711701987074252855),(79,819742003801809042),(80,1004420374849577106),(81,1004420376862851223),(82,316950432973709792222810357780),(86,1153061707440644286),(87,3121461),(88,2629941),(115,3925105398290566260357606507000353992164376580),(116,163834346430501),(124,864788446912544936),(125,1008894837821505688),(126,1008911880453079196),(127,1008911880453079192),(133,68010047216058077268836488),(137,572025879736934501),(138,1315106069726691365),(140,98967523492005),(141,1026919682362613922),(142,1026919682631049378),(143,1026919682631073957),(146,1148541614467752086),(147,1589841045595455580),(153,1071983718196175011),(154,9408961000905498353751),(156,819750800968704162),(157,1035923583082487970),(158,1035927981531660455),(160,53171696006920955831858426019924205605),(162,1603338648861581317),(163,83564494454788),(168,968378385838825625),(169,272256136070112826039924467685722342178870),(181,107599010140684363347304484),(185,1004408280825692312),(191,14093889002893308969047),(193,1071985918897414306),(199,8781708628913437245584),(200,1035934577795940454),(211,1026938371308290143),(214,11363640238757300838436),(215,1369155863667154988),(220,16710926353),(221,1080987069898670284),(222,1080969475564880044),(230,3514697),(233,17282012708759935154969760137558171673),(237,8560118008751278293128),(238,3416373),(239,127006881472551),(240,1042378157912797450335838183460),(241,1085495069049020623),(242,113262516822174),(243,3481929),(244,9445818463007429755055),(246,69124237313642921356755179647944548402),(249,1035941175671111782),(255,3383679),(268,1008921229322182856),(271,9408915965461665407134),(273,8781695141206379839646),(284,37782141979267693183123481),(285,61150653975572446457810606652918169640),(286,316950432383391463865967853604),(287,1711438235534458945),(288,3383611),(293,38689205278860139859189785),(296,6491133682920758913564140884082733),(300,2924853),(308,106115154305177),(317,1711436585461653569),(319,3547445),(320,3137865),(326,58337681405927365620793497),(332,125358554308805),(336,102763306749625409194270793),(340,1459221259950293061),(341,963883583378350274),(342,1026937276964839618),(343,1026937276964864197),(346,179226167279687),(347,68010047315142768642433172),(348,3416405),(357,1035945575865442498),(358,1035941177416278213),(359,1080987069898670280),(362,871548476862227120909634297925),(363,16710795281),(382,4169401054355387367428),(386,63307079739869055051735741535160541209),(390,292188005373811998570121150505),(398,1144020968852832382),(414,479138842808155304447481791631352582422532),(416,1966192),(418,1513262256791060552),(419,1513271053890756684),(424,1008921229322191048),(425,9408915964909761839248),(426,13134568225872584024105),(427,9187383865151929393302),(433,12101964889459450740753),(434,1891582220629147701),(436,12138371980050819596356),(440,102762421323924269040869396),(443,4612194980714980483113),(444,41873765100529704321247355587508215849),(445,3023205),(457,68010047216058627024666760),(470,1085496718383702182),(471,75263934175139728844816520),(472,883927877845448800409341141033),(481,16710926420),(482,1153061707239137463),(498,7017946481283562884306951064305668),(502,316950432568012046783952101408),(519,1867876),(521,1720445434923302967),(525,2576175540340879957026273407442966),(526,20771581030851994999189903328359710770),(528,72846340961471986796920994),(532,12987084341976450662417),(535,633898146602654643770208157857),(544,633902377031177381451582865554),(546,69288605738238684148605590989976518706),(552,13134545706772720853028),(557,95669055742119),(558,108203214796076295335501862),(560,1042383295995118298438981558313),(585,75264487464839509222891573),(586,5172631015312544162019590955524198),(592,96718788444595699803660329),(599,99139296414993015154343943),(603,562164749229097570219685738810010436157444),(615,13134563722822712729677),(616,107598382910851808959569961),(630,1572928),(631,1085497817693388944),(632,3121521),(633,1135039063399416036),(634,1148544913002586302),(635,1135037413930598557),(636,76171182144862937824198858),(642,4132570630350539194374),(668,1400684361875603506),(675,636374026533547846395690778760),(688,1945619916787433522),(693,70125667463443969786191941),(694,77682892871218834908782679),(696,114857139918467958317744181),(719,114852675792881974466060341),(723,309511609325692409056575504404),(756,316950432568012046783952322613),(758,1121527164602867913),(764,3800475159739217780742),(765,227807264501303328064137478169),(766,26373832708),(767,2793781),(768,26642268164),(769,1967621538214139726163142689194009),(770,75264524646595421894131848),(771,1121523315708190921),(772,27447656454),(773,1035937876733141093),(774,19608222447092197873896612441937330184),(775,1080989268317634665),(776,77380661294731738014556304),(777,3547457),(778,77380144799410672119652512),(779,2596462903820309097429703720607814),(780,3252489),(781,1747438439814529028),(782,574473699433001613256558190728),(783,1783467236833492996),(784,72846340934460285912662152),(785,1823999633479827460),(786,1860051523867394098),(787,26105479174),(788,911158025053409143213663985705),(789,2924885),(790,1896080320886358066),(791,2190757759251544708891062984843332),(792,12544348973408136634373),(794,3252501),(795,1085496718383702214),(798,243207575561175046),(801,3514649),(802,3547417),(803,477423346976653316),(804,215427259018350419494434127897),(805,114859537995197537136820269),(807,3252517),(809,2393604140022378667342410151247913),(810,11474145060614866092052),(813,3449129),(815,12544177830023884349465),(816,3547433),(817,3186987),(818,1544799549951459378),(823,106390195064596115682426960),(824,3449141),(827,115759370031484460199510048),(828,19607897928538539447156311339269521416),(830,3449143),(832,3547447),(833,12987084341976450695185),(834,11437512784544570728486),(835,3416379),(837,3121467),(838,74961001748459372992938128),(839,292183471200949118516110704662),(842,3023169),(843,1071983718196240547),(844,3383643),(845,1747451636102004805),(847,75264524574546076341141640),(848,3514709),(852,3449161),(853,9371972920119112048681),(854,15827702778744751554580),(855,1474612),(856,855785096552505507),(857,108203030301612311141081161),(859,103366958029716727928602697),(862,106389641527147772961693761),(863,3449173),(865,812122821762973238486863757380),(867,38386789365533939371253785),(869,3449175),(871,3514711),(873,1008928924963709084),(874,240188780772717486579110027289),(875,3416411),(876,1878065922376876082),(878,1085497818096042128),(883,3514721),(884,103367511432038939215175750),(885,1927605518277951538),(887,3416421),(888,3449189),(889,8486529212276762550358),(892,21269940099888834617535075798051627081),(894,3449191),(895,3481959),(898,77380144830941916288123055),(899,3416427),(900,3481963),(902,8781695141206379913362),(903,927841590474686518),(904,267426182052153898518723575881),(905,24629084166),(906,3137905),(909,3023201),(910,1715936335791538226),(912,963876983758012502),(913,13208440772759499882534),(914,7969822186296669437973),(915,14020088508101866037301),(916,31133566520768538924982345),(918,267426182052009765736313929769),(919,1076477972109123778),(920,93998705134288352645152816),(922,3416445),(923,38689795655735291723309097),(928,1711438235534327861),(929,792320314347832161333032591385),(932,250089580155203019693793263620),(934,948300458099591533970263023657),(936,96718788498665283812515881),(937,21269940112269442866162213516999041065),(938,1387245578186276869),(939,93696104730989123407880214),(945,93091014645396300466896937),(947,1387164214929825833),(949,77380661303742785492861086),(951,9187505471133934075928),(955,11363757354887600840745),(958,1071983718733037726),(961,2039932),(962,103368729025237493704482901),(964,1071986469458288813),(965,17282012711237931407257788833354653737),(966,29622150964808873643794457),(967,968378385838825619),(972,762639979686937842687257526313),(974,93694961032856553415655449),(978,1080992568731213933),(982,1117018059497611305),(985,8634112177563251892320),(987,13134568228071808999492),(989,881490083394839401169502928964),(991,115460902140262185182421086),(996,1153061707843117231),(1007,59152755433118023557897128161380212756),(1009,14056689230934203318292),(1062,12214829110),(1132,70125113957521374682841241),(1133,972895730301067417),(1134,3121509),(1135,1153058407294771353),(1136,26306805766),(1137,1073790980),(1138,767561212105432901075004178470),(1139,8265042120479133573189),(1140,1040453574210543817),(1141,14020102025498287677493),(1142,105565331120191),(1143,1720445434923434039),(1144,3383607),(1145,30528181089079712802717700),(1146,342297762009759748),(1147,26105397252),(1148,106390195001530327400898633),(1149,1769956437951381508),(1150,1531274456747122708),(1151,767558491468922935149192429609),(1152,2393566995775759166459895710367769),(1153,3481957),(1154,8264952076524132671509),(1155,1053965466496483421),(1156,14020097521898660306997),(1157,1148554810352320734),(1158,1076469725167599760),(1159,3383659),(1160,3121515),(1161,1085496718316355754),(1162,871548476862227120910104010777),(1163,115459131072657437089316888),(1164,1121520017173307542),(1165,292186494105857024639636152370),(1166,13134568226422474448932),(1167,107598235323386772274618404),(1168,3383655),(1169,1387177408465379364),(1170,13023977846618154975326),(1171,37782178872750892799901721),(1172,26575241222),(1173,1376296),(1174,103366957998188231062380569),(1175,51509978373943148145705045120749010950),(1176,1391677162620862514),(1177,459414445756645382),(1178,1121515610670022728),(1179,1121527164602982598),(1180,1153061708514517182),(1181,17281688130776389392455726580841611289),(1182,3137879),(1183,1071984270166909129),(1184,886400735498763035597200875593),(1185,9187505488726120464470),(1186,1121502422839517334),(1187,1711438235534327873),(1188,1121500773102297238),(1189,1531272257656758277),(1190,1720445434923245630),(1191,1153061707843354831),(1192,108203214755541699464314918),(1193,3137917),(1194,9445881505703416832144),(1195,1153061707843297487),(1196,1085495069048692899),(1197,11806492703664235782176),(1198,1724949034416570460),(1199,93091678890326284491366425),(1200,12544182333623511703572),(1201,14093889002891899494462),(1202,972895730032459922),(1203,1071984270166646953),(1204,103366367679854926216224793),(1205,3121493),(1206,103367511445549738097262662),(1207,294662374184427778040461074457),(1208,13023815695588878073924),(1209,1148554810352296158),(1210,292187098716354298092634816580),(1211,309520677117961823553218641970),(1212,3383639),(1213,2393557093766823631470802915344404),(1214,14093889002891697987639),(1215,3947941025936226435076),(1216,12655038445049581412407),(1217,7017978670445036369236735538806788),(1218,93090424349585941761245209),(1219,14020102025498287841357),(1220,2190757759251544668354817846444052),(1221,107598567391803346950725705),(1222,102762273749971679968665625),(1223,12544200349122673680409),(1224,12618104424505583263766),(1225,30528513202534481903271940),(1226,93696104744499922289967126),(1227,107599010100150317097787465),(1228,911158025053409143213663985712),(1229,911162558709727166457323462729),(1230,911161652015353446086694477872),(1231,11437512786193770946598),(1232,8892402629445491589264),(1233,886403455877018585041170350150),(1234,1711438235534458977),(1235,12544200349672563974164),(1236,14020102025498623123501),(1237,12544200349672563974212),(1238,1711436585461710945),(1239,12544348968460132958276),(1240,102762421323925919114084425),(1241,911162558709727166457323200553),(1242,103366625961301253300871193),(1244,128658296316003),(1245,2810167),(1246,8302003213204337139848),(1248,115759000938956105846243366),(1249,314470925601171353721754763302),(1250,871548477452536443168008888393),(1251,871548477452536443168008872009),(1252,93090424309049696622772249),(1253,871548476862227120910640881689),(1254,871548476862227120910439555097),(1255,9187518998432739565704),(1256,38690238400106110617272340),(1257,111225787599529900138831945),(1258,1387141674337476644),(1259,11363487116369903132708),(1260,108203214796076295335501894),(1261,9187446923243293974664),(1262,3121505),(1263,316950432568012046783952158752),(1264,14093889002893308837953),(1265,14056995514745889734721),(1266,14056995514745889865822),(1267,1724949034416439356),(1268,103670111835338168452448288),(1269,14056914439506498437162),(1270,14020102025498623565916),(1273,3481969),(1274,14020102025497213935669),(1275,129758144315503),(1276,2941271),(1277,2231322579063310946033274303692870),(1278,1026943874704900191),(1279,107599010140683813457141833),(1280,9187564034978299257016),(1281,2596457949943941331643160487960598),(1282,309519165702432890984266801188),(1283,1153061708111864030),(1284,2596457948433337581058570909794372),(1285,2596457948433116220129686395174985),(1286,107598567396308046291157060),(1287,911162558709718157057434591273),(1288,14020102025498220863580),(1289,767558490878627124790486802457),(1290,1891580570220855356),(1291,1891580570220855349),(1292,1148557009912447198),(1293,2109620692289786548737523050905636),(1294,292183471422314553749837234226),(1295,131403384914083),(1296,1736788),(1297,999917328065355935),(1298,1153061706769293471),(1299,12544240887017348177993),(1300,77380661380308926557708457),(1301,1531274456747122756),(1302,14020088499305169035317),(1303,12544222869869724082244),(1304,2617376772),(1305,292186494216551001530043015218),(1306,1040435979809480854),(1307,1144040763551572070),(1308,139652339515511),(1309,1144037459111157853),(1310,911162558709727166457121873961),(1311,1040435979876753577),(1312,316950433158379923533862502448),(1313,9445854480257496055977),(1314,6288121451133017772724770960719894),(1315,93090424327064095132295193),(1316,130857454854215),(1317,8855301938875063902272),(1318,96718788498638894929469488),(1319,11363865418738669363250),(1320,22971951976619962823475204),(1321,3121495),(1322,232759326963731764562383650841),(1323,14020102025498623565884),(1324,12618144968447101689926),(1325,15532428756830967447588),(1326,65289410679062857581273236),(1327,9445818463007429746864),(1328,792320314347832162433349623833),(1329,8560293671679284551816),(1330,9408843898519362584720),(1331,136354475253853),(1332,139653010866271),(1333,123159664648287),(1334,288248519704313862),(1335,96718788507663686974218265),(1336,2535581005434330242943113635471401),(1337,316950433342766275834876960790),(1338,139654687867004),(1339,2031632),(1340,248),(1341,9408915955557671419990),(1342,963869282814124084),(1343,1008923976355536948),(1344,15385116038861423263794),(1345,136354475982943),(1346,102762421323925919114084429),(1347,136903559970902),(1348,6896269359053812223692731648106500),(1349,6936876269129219419158338951774212),(1350,316951037805703120691959095346),(1351,22971951954095916298928132),(1352,309514329408709980778553294873),(1353,2292184664363847668923231025831961),(1354,15532428756830967447572),(1355,3689691127900639641604),(1356,136904499495012),(1357,454917993022414852),(1358,2080894),(1359,1144039664039944292),(1360,56494218289626856498311519445379497988),(1361,792320013149394926903522402352),(1362,12544222867670566584340),(1363,12655042965143963943006),(1364,1878071421746978869),(1365,1008922878186037335),(1367,1876092),(1368,1387139475112869893),(1369,8855491107651666583633),(1370,9187532492737268760600),(1371,9187487456740994973760),(1372,314474553264173008282729300021),(1373,999917878961954969),(1374,76775054691286105737060505),(1375,1035883994488864772),(1376,6198790602642570936341),(1377,8707921675158453280930),(1378,871548477452536443168008773657),(1379,58490899969213635956744268943433736216),(1380,22971214066313621068128260),(1381,11843386224799486844981),(1382,115154907121676045832028192),(1383,115154907121677145612091424),(1384,103367511432038939215175702),(1385,11843079942089057124372),(1386,14020088499304699273269),(1387,75264192528649149941842056),(1388,13134590746069744132137),(1389,8855491103255029473344),(1390,8855491123046238773348),(1391,8486367034861421453376),(1392,107598382910851810100584484),(1393,12544222869869724082196),(1394,107598235323379625314820132),(1395,8855491120847215517792),(1396,89468922835185321613008913),(1397,12544673232581575762005),(1398,292186494105857024639434637348),(1399,1144019870683217983),(1400,1144031961552691283),(1401,8855491096657959706676),(1402,1053941275630002228),(1403,8539186625399775956444618816757785),(1404,1835104),(1405,1616857143989387314),(1406,1531292598688981012),(1407,1711438235534270524),(1408,16710795271),(1409,12617996332616766644249),(1410,1711438235534499885),(1411,16710926343),(1412,1153061708312879287),(1413,1711438235534368821),(1414,4021809067024357310468),(1415,1148550412104114359),(1416,3121473),(1417,37783101318034369781219332),(1418,1040455223880638665),(1419,1445725857519599676),(1422,15385116041060580737074),(1423,2596457948433448333589401955639337),(1424,12618104419557713788935),(1425,1148550411634352311),(1426,1080969476504428716),(1427,89468922835185321613008903),(1428,15435874308),(1429,103367511405016791560798230),(1430,9298059801250782437461),(1431,14020102025496744173621),(1432,1535792350696718386),(1433,1026875695722496004),(1434,1715923141249351754),(1435,2596457943597154687254136420212768),(1436,102763306790157804699557913),(1437,1535797850066878517),(1438,12618144968447101689878),(1439,12544222867670566584388),(1440,968378385771577503),(1442,1042383296179603753574586556457),(1443,1153061708111863998),(1444,9445854494552153850025),(1445,9187564039926101582008),(1446,2048741273108432201379575635451929),(1447,30528181035036517274271748),(1448,871548477969045276132096270416),(1449,8633886936558853742644),(1450,93696104744503220824875046),(1451,1603340847951945733),(1452,72846082657525255842046112),(1454,1153061707239137439),(1455,1153061706769375391),(1456,11419241683493584222290297970195592201876625473540),(1458,1071984270166581417),(1459,37783101282034712505131049),(1460,309519166034519324153791086640),(1461,109411956134739388331212874),(1462,316950433158352898087405191236),(1463,2596457946922069666613736858361929),(1464,2596457946922069675622585716088905),(1465,21269940117223320082509759245936402505),(1466,316950433158366409985731764297),(1467,1711438235534458965),(1468,114852675792884724252024917),(1469,115154906977544363202510880),(1470,107599010113662765448839204),(1471,93090424327065744601022489),(1472,109411845445267746617811037),(1473,1720444883153985591),(1474,117269973957727578126155780),(1475,1121527164602753222),(1476,1927605518277951541),(1477,12618104424505515646998),(1478,963883583378350243),(1479,2596457948433226941132023662288969),(1480,93696104703966975753502742),(1481,75263602201309745218134152),(1482,954862087989067925),(1483,93696437024588977114882086),(1484,1711438235534458933),(1485,114852565035850291229499445),(1486,93090424327065194845323289),(1487,14020097521898660569180),(1488,11363757335096324431908),(1489,12544348973408069525572),(1490,11437553347727542640678),(1491,2793753),(1492,927837191958413456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13141f589831171 0xfdc20383311142 0x90c0b1856d0b72 0x1c9c39982410d32) (w 0x1eac12e85590aae 0x159c44187d70eea 0x21741298565115a 0x7cc2b4882f04d6)) (q (w 0x211c24a827304e2 0x15f401c81350b02 0x205446f88708adb 0x19c45178767054a) (w 0x92c39c87f90d7e 0x22841f585d315aa 0x22ec48585df080e 0x21740f984950ada))) (q (q (w 0x20bc139826b04e2 0x4d44238883115a 0xe42be858104ba 0x4d62b485670aca) (w 0x21c435f8aeb05d9 0xe643938a0b0e72 0x228442e88bb07d6 0x177c2c283350656)) (q (w 0x17042f085e30b06 0xe42ab85bb0b7e 0x22b42b38883026a 0x15f42b4882f0aca) (w 0x15b614f82ec892b 0xe645058a0910e2 0x160c2c288a107d6 0x16f445d85c10bc2)))) (q (q (q (w 0xce419685171172 0x155c24a8521066e 0x159c44181350072 0x12562b2857d115a) (w 0x116a036c10300d9 0x171c4fa41038332 0x168603388e088b7 0x262a2ecc5791679)) (q (w 0x11fc35945db887a 0x18ee21f89a28bbb 0x29ba0c1c3390305 0x84c548465d8b9a) (w 0x1ace2c08a128ce7 0x2daa38fc57b11c9 0x17443a8472b887a 0x1d663ba8abe8ea3))) (q (q (w 0x2123c0c06314d9 0x81420d40858ba6 0x1ffe2bc8ab88837 0x2a4a41ac1c1124d) (w 0x71400d488989fa 0x22661ce8af68037 0x1d222d3c1c10b4d 0x174458f4749802e)) (q (w 0x235e00b8b4e917b 0x1f7a0e9c48903a5 0x12145c747df8912 0x1d4e108875291c3) (w 0x2dca329c57f0ca5 0x10ec5b748e5890a 0x39e21480e6924f 0xfca1f2c35b07c9))))) (q (q (q (q (w 0x18ea1f8c3f1009a 0x11e40b543f38aee 0x18ee10486b282d7 0x1d3220dc57b0835) (w 0x168c00d46b38af6 0x169e1ad85a68037 0x23820e9c21503a5 0x11ec5b8474d8b9e)) (q (w 0x194e240865291c3 0x2a22493c47b124d 0x156c550498b86b2 0x1fe404881f29347) (w 0x7e40fd86730342 0x178c2c388a110ba 0x220c2b4882f0bc2 0x11dc2c749b78ace))) (q (q (w 0x1d241e58227089e 0x1afc4c68a2f0ff2 0x21c42ca87390de2 0x15543a683eb0b9e) (w 0x1eac2c088470aae 0x26fe26b857d0fae 0x205442e84871179 0x6840fc82250442)) (q (w 0x26fc450840903e6 0x220c2b4882f09ae 0x13ec2b288ad0ace 0x160442389b70b7a) (w 0x15642be8039092a 0x1fe4339885c937f 0x22840fd82270442 0x14640f9840901be)))) (q (q (q (w 0x26dc2de89bf1176 0x20bc24a80390ab2 0x211c2b388830ad2 0x20524dfc5810afa) (w 0x1ce40f9812b168a 0x7ec39384d701be 0x161c42e88bb03f2 0x16ec2df85e30bbe)) (q (w 0x20bc42388ad137e 0x16042be8039092a 0x76a01cc5650ad2 0x42408788150076) (w 0x19c40a8884713ae 0x19cc43887390ff2 0x7cc3a6872704a6 0x1034450885d1176))) (q (q (w 0x178c2ef85830b0e 0x15542dd85bf0bc2 0x220c2b4882f0ab2 0x22fc01c88930ace) (w 0x76e2b288ad0ac6 0x275c0f98109143d 0x19c4049808f0322 0x21c439c87f90576)) (q (w 0x1d3439382530ce6 0x22ec1c7838d108e 0x16c44db88a110ba 0x17842f185df0b0a) (w 0x15a441785590aaa 0xe444985671106 0x15944568563117e 0x2d8445d419183b6)))))) (q (q (q (q (q (w 0x148c28c88b90f4a 0xfdc20683eb03e6 0x64405685bd1142 0x1f5c45f81db09f6) (w 0x220c44987750f56 0x15542b385650ac6 0x12da0c8c0390aae 0x15540fc82030eaa)) (q (w 0x19c439985590aae 0x1d8425b41db8e72 0x15fc2ab855503b6 0x2ad40fc41db8e66) (w 0x15a44188849131a 0x1ea423c8462892b 0x76a231c02b0052 0xfac2e784950d06))) (q (q (w 0x1e941fb857f0aae 0x1cf437386bf0a5a 0x155439c86fd08c6 0x89440844958aca) (w 0x227c41581f906aa 0x12de2b285691086 0x125444287cf03b5 0x1bf423184b707c6)) (q (w 0x15542b387390de2 0x14b43d283f70afe 0x1c9c55b41db8aca 0x210c44f882b03f2) (w 0x6843d281db135a 0x15fc2b285690a46 0x16f405685bb09f6 0xbc10041db8a5a)))) (q (q (q (w 0x14001870f0062 0xc602f840d14ca 0x1ff4231c47d12dd 0x7e411282271032) (w 0x22c444388331096 0x15942b481db0f4a 0x1464291857f0ace 0x20720edc5bb0342)) (q (w 0x1324112822706f2 0x231c466847903f2 0x22d44458837109e 0x148c28c81a103b6) (w 0x15942b185690062 0x16f42dd857f0ace 0x148c28c87a483b7 0x1fcc23e800312de))) (q (q (w 0x89c06f880f0882 0x16ec0fc8201044a 0x21042b288910b7a 0x226c2b3887d0afe) (w 0x15a40ed88290ac6 0x142c44b437980be 0x110626684d7112a 0x1fca24ac05f1751)) (q (w 0x894113880f08c6 0x110424a80df03f6 0x226c41483790342 0x76c448884110fa) (w 0x158c2b485bb0b7a 0x76e2bf85670aca 0x7ec04886730fe5 0x21f4414888f10ae))))) (q (q (q (q (w 0x19cc3f543799082 0x210c41f883b08c7 0xe3c04e80931042 0x2741c7437986f2) (w 0x12de1bc889b109e 0x57a341c1a10929 0x20f440387eb0076 0x1d3445e81970ce6)) (q (w 0x1c3c41d847909ae 0x210c425884d107e 0x1a0c0fc88451042 0x15a427d85b1096e) (w 0x15542b385650ac6 0x178c2f0857f0ab2 0x16142c385830bbe 0x42446c44b783b6))) (q (q (w 0x1bc4230816b100e 0x2e6c41e87eb0e72 0x11e426b874d0ce6 0x213441f883b07d6) (w 0x211441088431096 0x15fc2ac855503f2 0x42401d81608eab 0x1bc4230816b100e)) (q (w 0x64c41e87eb0e72 0x135c3a686731736 0x20ec01883eb08f2 0x2104421884b107e) (w 0x15642aa88451042 0x84439648d98afe 0x225c407825309ae 0x1f9a396c89110ae)))) (q (q (q (w 0x1fda4dbc8110ce6 0x1bc43388355148e 0x94c2ac88eb0e72 0x131c56187a4937f) (w 0xd544df83c293df 0x23ac39c86f10aca 0x26fc4db880c937f 0x25ba4dbc5590ace)) (q (w 0x218442d885508f2 0x5444db88090fda 0x15642b385650e5a 0x26de14f82f292df) (w 0xfac01e8b6d104a 0x5441c584790e9a 0x20cc415882d104e 0x4ac4f7896f1052))) (q (q (w 0x7ec06f84950262 0x16142e0855511b2 0x161c3aa84b70b7e 0x17842f185df0b06) (w 0x159c0c8803903b6 0x4c602f85690aca 0x207410b810f0c05 0x544095880107c2)) (q (w 0x20dc42788650062 0x22d444d88a91116 0x12dc2df87550262 0x178c2ef85830b0e) (w 0x6442bf81db0bc2 0x159c2b285630ad2 0xc601c85590aae 0x16fc2c283370719))))))) (q (q (q (q (q (q (w 0x2db2098c40b0b7a 0x1bcc0c8c86b0ada 0x223c44b88e507d6 0x13ec19b832d0882) (w 0x17842ef85830b0a 0x15542de85bf0b82 0x159c43e85651122 0x158c01881311136)) (q (w 0x1d340c841db8072 0x160c2c288970de6 0x16ec1f585c10bbe 0xcd419c832b111e) (w 0x21f444d81db080e 0xe401881311122 0x15542b385650ac6 0x260c26288948063))) (q (q (w 0x90434c824302c6 0x223c1f58ad50e66 0xfdc20385b70662 0x1f443d1876d04ba) (w 0x15ac3f9403984a6 0xfac3398b6d10d6 0x1cb444786f30e9a 0x17842c18585112e)) (q (w 0x15542dc890b0b82 0x215c01c85651122 0x224c2bf884104d6 0x159c43e85691052) (w 0x155c2ac8031026a 0x1fcc33989348073 0xa7c46f84a705da 0x1bc42ed844d10d6)))) (q (q (q (w 0x1cb437987270e72 0x11042d98895112e 0x148428b8337065a 0x22442ac85550072) (w 0x20a42b3887d0aca 0x210413588570ad2 0xc409a88930afe 0x1c00187208073)) (q (w 0x9cc1388039000a 0x4d4449857f1082 0x7f201cc05f0062 0xc4b280110b1a) (w 0x9c40f28005000e 0x210a0c8c05f04e6 0x76e1db83bf08c6 0x374206883b071e))) (q (q (w 0x27fc425432b84de 0x163c52184a5107a 0x56c084816a8883 0x11042ef85831096) (w 0x19c43b38807046a 0x2b543f587390de2 0x76c2b288450ce6 0x15a44108567107e)) (q (w 0x11062f085b883b7 0x20ec0ed88430806 0x1c3c13681a3032a 0x208441f832b03ca) (w 0x15642b385690afe 0x37448641db8322 0xe3c2dc838d0657 0x118e02f83b70806))))) (q (q (q (q (w 0x290c1b383a510e1 0x43c40a8749046a 0x1ce435f867113ae 0x174c33989f50ff2) (w 0x155c23188a107d6 0x1eac2b388830ab2 0x94c2b288ad0fae 0x76c4178191108e)) (q (w 0x12de2b480310072 0x7cc01d819502bd 0x1fe440a887103ca 0x135c3a9874d01ba) (w 0x228445d838f0ce6 0x16d42c185870b0a 0x12dc2e085e10bbe 0x9742ac855504a6))) (q (q (w 0x159c4418569105e 0xc401c81db115a 0x9b40f941958aca 0x76c0ca885d04de) (w 0x22ea0cac0390062 0x228428b88710e9a 0x184423185b90776 0x102c01885550bc6)) (q (w 0x159c4418039032a 0x76e02f8565115a 0x19cc1c683bf0ff1 0x118c2dc88a1066e) (w 0x65420580310ab2 0x220c2b4882f0072 0x76e0ed885d0ace 0xe343a682bf10e1)))) (q (q (q (w 0x177c2c288a11176 0x220c45681db0bc2 0x102c2aa85670aca 0x1fba0edc039032a) (w 0x20f441286731576 0x12f43d241f390a6 0x2aec3fb44b7898e 0x20b442d88450ce6)) (q (w 0x29820f9c1f311c2 0x94c39f87f10c26 0x209c42a87271576 0x7cc4408887107e) (w 0x23ac46e89fe83e7 0x20ac42c88a510da 0x12dc0f9887f113e 0x16141c6832f057e))) (q (q (w 0x17842f185df0b66 0x159c2b285690b82 0x1c420f9c40b04ba 0x21fc44f893507ce) (w 0x15ae1cb85670aca 0x1fbc135867310a5 0x2dd22b6c83d104a 0x22c4457858d8b9e)) (q (w 0x1e941f5856d0e22 0x1c5c39a87268adb 0x221413589d310aa 0x221c41f882710d2) (w 0xeec2b5856d1102 0x1e941c68397077e 0x16e42908517066e 0x76c2bf81f308c6)))))) (q (q (q (q (q (w 0x15a401c81950816 0x15642ab85670aca 0x233201cc031026a 0x16e412585170baa) (w 0x222c1df85851002 0x15a42b188370ace 0x170412541958816 0x2aec19b88010b72)) (q (w 0x159c4458195071a 0x102c2b48563106e 0x22a42f08462832b 0x9ac0c88865032a) (w 0x226c45f857f109e 0xc412e81350072 0x118c05640318ac6 0x19543ce40398bc2))) (q (q (w 0x102c15f838c832b 0x7ce29185ba83b7 0x102c231c5210b71 0x15b613881f28ad7) (w 0x312301c1630989 0x3f407f80cb0076 0x184657d89d881ff 0x195619383130375)) (q (w 0x276422f89f710e5 0x214c2cf87390dfa 0xa945b6470f904a 0x56a390c4790876) (w 0x26740848121034a 0x27cc0b58465101a 0x1cec37886fd08c2 0x21fc42a859f0e72)))) (q (q (q (w 0x11e43878721104e 0xb6a084c4d70876 0x121415287390d52 0x21c42cf83a50686) (w 0x20bc44188a110ba 0x21d2084c4d70212 0x22ec452888711c2 0x10419241098212)) (q (w 0x1060ed8329058a 0x69616782cd0649 0xc92162c1910d61 0x322166c2e505d2) (w 0x27a167c08f003a 0x17c0088965058a 0xf8c1f3887e813f 0x10ec23c845e858b))) (q (q (w 0x228444f88a505cb 0x11f423c881885d3 0x121c29b46b188be 0x26e435888bb102a) (w 0x1fdc59c83c28e1f 0x1c3c390c82d10b6 0x1afc37e89f305d2 0x5642ca87390e76)) (q (w 0x13ec29181970342 0xc42b285690b7e 0xb142c385e30b82 0x227a396c5670f06) (w 0x1c862b285690e42 0x1d4e0e0835b0c49 0x1d564198b53105d 0x1d543a9849310a9))))) (q (q (q (q (w 0x27cc39089b90e1e 0x1cec39986bf0dfa 0x12f40ac85950e72 0x1cb42d98b2503ca) (w 0x178c2e080310ad2 0x159c3c182c50b0e 0x10ec23c8b6c8927 0x1ff2387c883110e)) (q (w 0x20cc45288611672 0x217459c87f88e5b 0x283246cc82f1142 0x1cb446c88e18876) (w 0x1c8438786f10d7e 0xa7c2ca87390d7e 0x474249833b064a 0xb3c04f80090006))) (q (q (w 0x161c2e0856501fa 0x1e0c16283f1071e 0x158c2f1804f0ace 0x27e02f804d0ad2) (w 0x220a07ec43b0d61 0x1c8407e82cf91b2 0x1ce40ac86bf0dfa 0x130c2ca801f0206)) (q (w 0x6f42df84fb0a52 0x27c02b80dd0126 0x1040d282bb059a 0xc42b28569009e) (w 0x161c2f185c10562 0xb142b183f1071e 0x2122020c5670f06 0x644418885f1406)))) (q (q (q (w 0x13ec2df84bd04ba 0x10ec23c845f13b2 0xc42b4872d11b2 0x1e0c16285e30b82) (w 0x27e37e86bf0ace 0x13ec25e87530ea9 0x275a07ec43b01fa 0x211c40a8253021e)) (q (w 0x1ccc07e882f10ba 0x27c55d803b0b2a 0xe3c04086710dfa 0x160c2c382c50212) (w 0xc43c185c10bc6 0x221207ec5690ace 0x117c4ec84fb097a 0x220c443843b08f2))) (q (q (w 0x6ec15682f701fa 0x159408482bf0576 0x161c2c182b10062 0xb142ca87390dfa) (w 0x1e0c2e085e30ace 0x2112020c0410ad2 0x216c3908abb14e6 0xc42b28041105a)) (q (w 0x1ce435f838f0102 0x178c2b382c50b2a 0x1062b487830b82 0x16fc09885230021) (w 0x23c4228a0304ba 0x216c3908abb0126 0x17042b28569105a 0xb141c780810bc6)))))))) (q (q (q (q (q (q (q (w 0x131207ec05f0ace 0x42629185bf0336 0x4602f80030021 0x1fb442a835b1319) (w 0xb140e0837914e6 0xb9441741318d7e 0x13ec17481311066 0xdd406e80930b7e)) (q (w 0x56637e838f0102 0x209c41789ff1049 0xa9440641919066 0x1194090815b1016) (w 0x21d20adc43b089a 0x56c0d2c47b08f2 0xe94361415b86aa 0x21c415fc485054a))) (q (q (w 0x56c44188a11176 0x131400f802d0322 0x564008833703b6 0x10427980fd0212) (w 0x1bc435f86a90dfa 0x158c2b485950e72 0x170415880310aca 0xe3c2c385830bc6)) (q (w 0x1062b38783058a 0x3f426b809f110d 0x20401885670d7e 0x4240088093098e) (w 0xe3c3c185650f4a 0x20cc4fa8860813f 0x20b44fa885a81fb 0x3f40acc4d70213)))) (q (q (q (w 0x66c00840fd8b2a 0x56e2df84bf01ba 0x1fa4106825f0109 0x24c09888231042) (w 0x148c1748011013a 0xc5c0ad84fb0b66 0xcbc14d830105fe 0x2041c682b106ea)) (q (w 0x184c39c86fd071e 0xb142e080fd0e7e 0x12dc19b809e810b 0x3f439c80850082) (w 0x15a42e085e30b0e 0xe3415880310aca 0x1062b38783058a 0x17c2de832b0b71))) (q (q (w 0xe341c78041010b 0x81410888068083 0x3f63cc8806813f 0xd64098c71d0b29) (w 0x646102899482b7 0x108a0edc5690d5d 0x102166c39907f2 0x70c410404191d2)) (q (w 0x128c1e382ec85cb 0xd641cd871085d3 0xacc23d89748603 0x1aec4d74325854a) (w 0x821bcc43d0c4a 0xf434f82f5052e 0x280421882330462 0x17c251834f078e))))) (q (q (q (q (w 0x11342c9836687e3 0x117a249c6ef0572 0x1b2437d86b70b4a 0x10ec159847b0926) (w 0xa941cd857906b2 0xe4e119839288bf 0x10ec35b84930d91 0x12de152839b06b2)) (q (w 0x13ce0ff85050b51 0x792282c9e3047d 0x384237846d066a 0x1061dd80408a53) (w 0xe322c9c13708dd 0x12145b645a5876e 0x108a358c5550b86 0x124429446c385fa))) (q (q (w 0x5f60be80f88e1f 0x1c8606f80e103f5 0x1cb62ca857b13c9 0x1520c0c18104b5) (w 0xe6c505408b8116 0x70c0f8475386b2 0xc9c10c475584ca 0xc9e11a8a5c8433)) (q (w 0x55e02f81570079 0x244a3ccc29b05fd 0x1afc4d548d98206 0x26402a48e58e72) (w 0x26628b85b880ab 0x10da331c6630c35 0x6a4141493581ee 0x149c2df41a984aa)))) (q (q (q (w 0x26e04d820092cb 0x1e624b7c49908dd 0x27e41c24799865e 0xacc1d1857d0bba) (w 0x8c42f88b48870b 0x48c241846492eb 0xc00380229307 0xe7c35b499580be)) (q (w 0x229c2e788ca935f 0x274e2788536937f 0x7f4238832b08dd 0xf2c01e432b80be) (w 0x17c24b82f105da 0x27661f58a1093af 0x1fa11fcb11047d 0x1fe21a84370636))) (q (q (w 0xc6e2dd86830401 0x1a324f7c3f70b79 0x1d8a346c05f000e 0x62c08e47638ab2) (w 0x27de21e8b7c93e3 0x27e61ae83f90d6d 0x22ca501c2c108e5 0x283655788b50ac6)) (q (w 0x1420c7c05f031d 0x17c486405180be 0xfe02f803e921b 0xd4a01ec05f0079) (w 0x17c4aa435380be 0x1b7602f86dc92ab 0x1a277c05f09dd 0x17c001400780be)))))) (q (q (q (q (q (w 0x1602f80048007 0x10d202fc05f1341 0x97c5aa45438a86 0x284e29385ba9343) (w 0x11c20b4c1690009 0x24c2397c46f0e5e 0x259250fc7670876 0xd6c5044a5d84e2)) (q (w 0x2b6412c877694c3 0xa944b882cc94cb 0x174c585497187c2 0x10e40b9843094db) (w 0x29be1d9838c82e7 0x29ce11382250079 0x2c614180b1039d 0x24244fa81751619))) (q (q (w 0x171c34987391546 0x2a2613785ba82eb 0x42492c925084d 0x1cfa548c5250a4e) (w 0xb142cc46458c8a 0x5740c281bc9527 0xd1c171418582be 0xb2400180329543)) (q (w 0x6ac5b44aad858e 0x2742358394955f 0x193c30f4ab5881a 0x15240c480f88c9f) (w 0x1c18e4ab78aa2 0xb1c23a431d8006 0xa1612982849573 0xba55fc2731681)))) (q (q (q (w 0x80404d8a911572 0xb1c019409b957e 0x1dc2d388649587 0x280e2928a028b4f) (w 0x2b5613980970401 0x2962ac84cb0149 0x2632575c49b1405 0xe2c0994af787c2)) (q (w 0x26e09b82010136 0xec2099cb110941 0x113a1d8cad90992 0x26c257dc555021e) (w 0xa6417849b18aae 0x123e247846e85e3 0x42564c0e51591 0xe341c782c90126))) (q (q (w 0x2c3613382929617 0xc72308c43f0c21 0xc762028401000a 0x53a58cc5f51269) (w 0x96a0a7c10f0422 0x22fa12dc04d009e 0x15ec3aa4b1b87ce 0x21042be88468eab)) (q (w 0x16042bf8892963f 0xe9c3f94b1f963e 0x1fd2592c88f10fa 0x21fa59ec399073a) (w 0x2c9459e87f10742 0x17442e78858964b 0x2d062be8a36967b 0x2d0e46785c710c1))))) (q (q (q (q (w 0x22725a2c5cf1155 0x2d26455888d0732 0x22925a2c5c31689 0x2d165a288cf0b8a) (w 0x26e4457843f1159 0x28de2bb8a3696a7 0x2d6e45d82b310e9 0x235444d83fd1151)) (q (w 0x23442e288a696c3 0x2d0451b889c96c7 0x21bc15983f29683 0xfce4578891115a) (w 0x31406380cb0039 0x20c42ee882496d7 0x234a5b7c82f1052 0x15ec4234b6396c6))) (q (q (w 0x66c25f4b718aee 0x13244664b738346 0x170c5a14b75918e 0x1e945ba88b496fb) (w 0x2e3e0d5885a96eb 0xe121c4c3890555 0x15fc46043858106 0x20b25d4cb7110a2)) (q (w 0x21925d5c85b04a6 0x2eb646a88cd0b96 0x165a3ddc7bb11a9 0x172445447a58f4a) (w 0x2ebe5a288d5119a 0x233443285d51151 0x22ac21e874c9763 0x232443d88d5119e)))) (q (q (q (w 0x11725d9c8b7111a 0xe94447445d8246 0x3e001800e976b 0x22924fdc35913f5) (w 0x2cf659e88610ba6 0x21825dbc05b04e9 0x215c429885d0bba 0x1fc41c288869773)) (q (w 0x21f441f88691106 0x132c4674385910a 0xe6c44e4bbb9192 0x17444334bbd90f6) (w 0x20e25a1cb4316fa 0x6c41b4af395e6 0x68c25e4bbf91aa 0x171c2e288589783))) (q (q (w 0x22a42e688649787 0x251c42d4bc39786 0x9341248822978b 0x1a2e3458242978f) (w 0x234446585d110c5 0x24d62f389349793 0x226c45f85dd1199 0x20c25e5c8c710f2)) (q (w 0x2f363a0883313da 0x226a5a1cb431759 0x219a5d6c88b06b2 0x2f3e45588cf0baa) (w 0x17362e485cd10c1 0x173445285cb10b1 0x1a2c3a045cd979e 0x374008468b978e))))))) (q (q (q (q (q (q (w 0x218c2e988a6979f 0x213c31d880097a3 0x23425e9c89b106e 0x140c46148d197a2) (w 0x13fc45c45039176 0x216a281c5030a02 0x23745084bd184be 0x22dc46488d50f76)) (q (w 0x2f56132884e8f77 0x20fa5ebc10f100d 0x7041724bd984ca 0x2d660788b5885cb) (w 0x212a5edc11310c1 0x825eec8450226 0x135c5cc402186e6 0x2f7e3a0883286e7))) (q (q (w 0x211a295c0570a55 0x104c4254be18826 0x21125f0cbe10a02 0x2e3c4094be391de) (w 0x2f9621487d2971f 0x21f443f89af10d1 0x1adc42349af9106 0x2ac43af4be7907a)) (q (w 0x212c5ad896897d3 0x1fe25adc8750ffa 0x21825f5c893136a 0x5a40834adf95be) (w 0x2f865f085a882d3 0x20c2578caf11119 0x6c4194bed8036 0x2fc6130885297df)))) (q (q (q (w 0x2b7e4f08adf0b51 0x1662008c0910021 0x48c4cf4bf3978e 0x278e4f18946933f) (w 0x2fd646683eb1149 0x2aac4358bb510f9 0x2ec659e8bb09557 0x205442e8767105d)) (q (w 0x1acc0444bb5915a 0x1ace4e088ee8113 0x212c40384a11075 0x4de09b81f88943) (w 0x295a4e0c3eb1109 0x2fd44434bf784a6 0x2174131884697eb 0x233427f88d497f3))) (q (q (w 0xc360df830c97f7 0x27ae26589eb14ad 0x6fc4258ad9100d 0x212c36a87fc94af) (w 0x229444b888717ea 0x25f44244bfd9066 0xd6435b4bff90be 0x216c4be88449803)) (q (w 0x209c087880c9807 0xacc1cd89fa980b 0x10ce2a1843293f7 0x21bc44083a90fed) (w 0xe6c1ce87ee8a87 0x22ac2e98866980f 0x2d325e1cbc311aa 0x22143fd8359180e))))) (q (q (q (q (w 0x21cc40b88951062 0x1bf422683f2980f 0x27044514c098de2 0x302e0cc81f89383) (w 0x20025dccbb910bd 0x207445a88a903a6 0x22c20e9c8791116 0x3022606c89f0b9e)) (q (w 0x74c41b4c0996a6 0x1186230873883a7 0x21c441e899f10a5 0x175442f4c0f9016) (w 0x10ec4a04c119146 0x21fc1a188689283 0x2bbe4768aee9827 0x6be3138669035d))) (q (q (w 0x1a32334c3b91631 0x25742d5468d8006 0x21a41f5886c92bb 0x294e5298a2c982b) (w 0xd1a60acc1510f1 0xd1e16f82e10616 0x305e12681c10485 0xd1e30486b9068d)) (q (w 0x2aba304c08d005d 0xd3402846b98492 0x306608789f6955f 0xa9e15384e10899) (w 0x306e015802908c9 0x8be11780f70529 0x265e4cb855b0541 0x1843e882b305c1)))) (q (q (q (w 0x18c2154c1d80ce 0x7044154c1f80ce 0x308e0e088289843 0x263a612c359107d) (w 0x7043124c278d76 0x225c089889a9853 0x30b608988a49857 0xba617c55f1391)) (q (w 0x9c42dd4c31811e 0x220460088909867 0x27044634c35915a 0x30d661a886e9383) (w 0x30763eb8c1d0f99 0x218261bc1c30db1 0x16542cc84d70492 0x3740634bc5978a))) (q (q (w 0x179c5ae4c3981b2 0x20b421d882e96bb 0x20844c687ea9877 0x1e7261ec843107e) (w 0x1645db4c3f84be 0x208c4e487ec976f 0xfac0ad4c4190aa 0x9b4137868c82b7)) (q (w 0x310e0e086108d1b 0x31161cd83a30fe1 0x1652623c5e30789 0xa9443d49d393a6) (w 0x3e002800e9893 0x312e28184fd1191 0x223444e85fb1005 0x14ae02c852a8bf7)))))) (q (q (q (q (q (w 0x31364588501116d 0x21d2627c01b1059 0x225c44388b10602 0xc962be832498a3) (w 0x1faa398c73116a9 0x283a629c207042a 0x2cc41b342fd85fa 0x201451e882298ab)) (q (w 0xec444a4c57905a 0x22444148857101e 0x314662888ba8763 0x20b441483011049) (w 0x204a62cc82f104e 0xa9462a44838906 0x1dc1b84c5b8876 0x317e42987ed18bb))) (q (q (w 0x200a630c96b1671 0x318e43388390ce6 0x1dc54aca9502e9 0x156c5054c658426) (w 0x30b44554c678e9a 0x30b6454889f1142 0x31a610282090fd9 0x47414a818d085d)) (q (w 0x57c0b0810113e2 0x8545a6442f836e 0xac419d82ec93e3 0x70c1068c3e85db) (w 0x9240e08c64969b 0xf24119858e987f 0x8343f44c6b8be6 0x98461f4c6d98d2)))) (q (q (q (w 0x31be11a858e987f 0x31c61e4822d0b1d 0xc9a639c3c918dd 0x8240ca43278796) (w 0x1714446419580ee 0x297c1a84c7590fe 0x17ec41c43518aa6 0x1fc45a6883e8bf7)) (q (w 0x211a52fc87d10aa 0x92c3f74beb97d6 0x2fc44368853104a 0x18c03282888497) (w 0xfac38e874097e3 0x168c51b4c778382 0xc76201831c946f 0x2df21c4c3350711))) (q (q (w 0x9e46364b7d8b46 0xba61a782e898db 0xada4fcc39f13f1 0xd6c57b42b78772) (w 0x267e2bf899e8773 0x2d72625c4591895 0xe6c6004b5d8812 0x6460df81909803)) (q (w 0xb324e8c1c113a1 0x171433742cd87c2 0x265600289948cdf 0x260a020c0390081) (w 0x17440d449838afe 0x27c61d489f08353 0x250222ec57f08b9 0x171c28249418afa))))) (q (q (q (q (w 0xfc62f883f08a0b 0x29204dc5270135 0x4c56440a58ba2 0x278e2e389e28027) (w 0x1be20d7c065035d 0x171430b46f9874a 0x24ee10a893a8c2f 0x1cc2345c1c10d15)) (q (w 0xac4d14731840a 0x25c61ac89709347 0x7b2217c5f5085d 0x10a419e41ed8af6) (w 0x39e1cc80e6867b 0x13145b983170f31 0x79423a877d0336 0x101c2dd80e10853))) (q (q (w 0x1df628d85e10b72 0x255c2dc840d0851 0x312a214c51b168e 0x120422e4ac98a5a) (w 0x250623d894088bb 0x4a04dc2710135 0x17445fb401380c6 0x6560df819497ef)) (q (w 0x1a2a25bc47b096d 0xe644b8468b838a 0x312e1298c6492e3 0x2472632c5d318ed) (w 0x1f9a26dc4db0222 0x91c0e089850ece 0x31e627e8884923b 0x16ea1b0c36103a1)))) (q (q (q (w 0x9b463dc5df0a32 0x8cc1e58a0098fb 0x7ce13681f298ff 0x1be2a8806f0a95) (w 0x320642d89850fed 0x17bc251834f03d1 0x219c4c2880283d3 0x8c421789749907)) (q (w 0x321601e861c885f 0x31ba30ac3c70c29 0x129c2c74c87894a 0x31ea645c2311913) (w 0x18cc03c4c7b84e2 0x26d44dd8b4c80f3 0x260e37d89828c67 0x216a4ddc1c31519))) (q (q (w 0xf240384a8d97b6 0x2f765ee884e97b7 0x1c72615cc2b1121 0x2b342cf4c8d837e) (w 0x25ee1ac897a959b 0x12040d584fd16d1 0x216c40988b5115e 0x2c443a14b69915a)) (q (w 0x2cc6598898c991f 0x3ea648c7e30b31 0x336149828f019a 0x57a07dc1e503f9) (w 0x62c08f428f832e 0x2124264884a8317 0x8143ab4c93908a 0x81410588048eaf))))))))) (q (q (q (q (q (q (q (q (w 0x325e1128a42992b 0x612631c1bf18c5 0x176c4514495892a 0x326644f88a510da) (w 0x326e46f85630bed 0x216c422899f1025 0xbcc18c81ba933f 0x6fc33941bb85ea)) (q (w 0xe941d587f085e7 0x21a41d387ee8633 0x318c41c43198632 0x1fdc179882c98c7) (w 0x318422d42f3908a 0x317e62f885a98c3 0x77436c83610b31 0x98c10281ed0e6a))) (q (q (w 0x27c21b0c1bf04a6 0x22d440e88790abe 0x222c40081d3106e 0x31861f58c6083a7) (w 0x154c2a4819701f1 0x6c4095815e81f3 0x89c07d81508363 0x8244e440fb812a)) (q (w 0xcc01783948aa7 0x2cce3b98b328067 0x1de43d787d911e9 0x327e0d084c4993b) (w 0x3360d982670199 0x99e5ba8b691161 0x2da60df82051921 0x2f764288bdd108d)))) (q (q (q (w 0x1fda546ca8d10b9 0x32863fc87fd0226 0x224a5cec1bf1739 0x30944204c2b9856) (w 0x8cc07b8bda984b 0x328e0c6811c97b7 0x215c429832510b5 0x22b2192c85510ba)) (q (w 0x31cc01f44838906 0x10be2f784a5085e 0x21ba603cc07115d 0x1fb2241c60b0906) (w 0x182e42b883b1606 0x3212652cca11001 0x17cc1e38c8b18d6 0x17bc2528c72990b))) (q (q (w 0xccc197846c994f 0x11c4341846c865f 0x2b9e57388aa8667 0x22da654c4ff1109) (w 0x20e440f880313e2 0x2112655c88d10f6 0xca656c82d037e 0x20da019c007000a)) (q (w 0x2334427881d061a 0x26041be430d916a 0x22a444d8865109e 0x11ba4c0ca3916c2) (w 0x243619981e5121a 0x222c45483991135 0x32be56e88b696c3 0x32c643a84ff10e5))))) (q (q (q (q (w 0x32ce4408cad1901 0x1bc422981cb0c59 0xbd4645803c996b 0x32de63585f3078e) (w 0x221a2d2c2c90b49 0x27c443a4ca99952 0x32e645887fd1032 0x2244422863b0fed)) (q (w 0x6640ce846e9977 0x65c0c9846e833b 0x22dc242887a997b 0xce42364cbf919e) (w 0x30941be4cc1866a 0x98c4274cc39082 0x2d844c04cc590ca 0xabe18f82ae9303))) (q (q (w 0x124f3c9e70b51 0x19f43ab400592b2 0x25663a688448eaf 0x20b2663c4f1141d) (w 0x182c42a4cb39966 0x22543a988728c17 0xcac51f4cc989fe 0x2d92195c12f044a)) (q (w 0x9ac4a24b658a3e 0x22842e9885c928b 0x1254341828e9997 0x12562438b6c851f) (w 0x99a666c6f102d5 0x1f8c2cf42679756 0x1f8e1298b688b3f 0x284a667c2110fcd)))) (q (q (q (w 0x94c2cf4cd184e2 0x1444485459f837e 0x20f42cf882499a7 0x335609684728b3f) (w 0x1d9e3b3825915b1 0x2192146c0ed0519 0x20925aac84f16aa 0x335e41588331332)) (q (w 0x33662e087c911a1 0x22ca66dc5e50f91 0x93445f48b3890a 0x2c440d44cdd905e) (w 0x2f4465d41a9960a 0x10f445a4b05908a 0xc2c2114cbb918e 0x24443d2430f861e))) (q (q (w 0x1d0c42d4911896a 0x227c3fb8813171e 0x135c41947439162 0x1f1457487c299bf) (w 0x280e0978a0299c3 0x338e43f89a7111d 0x223a64ccc9910fd 0x228443f886d1802)) (q (w 0x339e609888699cb 0x227c4158ad91021 0x126c66a4ce99146 0x6fc100884699ab) (w 0x25be096896e8403 0x212a675c37b1331 0x292c42d4ced8b02 0x2244243880e9497)))))) (q (q (q (q (q (w 0x33c61f58bf299df 0x33ce24388d713ed 0xbc25b2c49916c9 0xafc42d42f18caa) (w 0x16040ad465590a6 0x21fc473889e82b7 0x21de459887691cf 0x21123d6c7ad1035)) (q (w 0x97c424481b97a2 0x2bae0978aea9167 0xac0138b2b0f45 0x123e097848e9657) (w 0xca5e8c1050271 0x195443040038006 0x10f429c403390b2 0x215c42f85810f3a))) (q (q (w 0x21a424289d28cab 0x222c443888119ce 0xa6e14d82aa99eb 0x9243a88b110b35) (w 0x33b667688968557 0x242a67bc5191865 0x284c2938bb10e1e 0x261a67cc5c10f92)) (q (w 0x135430f498789ba 0x133c6794cfb89a6 0x1e003800e899f 0x3e27587890a95) (w 0x216c3f681c30ca9 0x174444344eb9076 0x312445b465590aa 0x5c45284789911a)))) (q (q (q (w 0x29465cc882082e3 0x184c0e781410e3d 0x5d439f86710cfa 0x506129826308b6) (w 0x6ac2e88acb0505 0xdc443d471f84a6 0xc7433a8b150d42 0xf9c5b288ab130a)) (q (w 0x23044648c6304a6 0x158c21d843d11aa 0x8c44338565116e 0x223411a880300ee) (w 0x20e41128851037e 0x19cc53a4acb8ad2 0x20e40df88671006 0xb0c1744c49911a))) (q (q (w 0xdbc5d4829f0f12 0x2d0c35086250aca 0x2da433686751596 0x94c1f389850bf6) (w 0x3124455856311aa 0x8c4433820306b6 0x6fc11a880300ee 0x20e4446822510a2)) (q (w 0x24c00145fb8456 0x2d9418e85a5071e 0xf9c3a987bb113a 0x158c63588d51686) (w 0xe45b88cf0932 0x1b8417180130855 0x4e36082b903ce 0x76a171c3e11119))))) (q (q (q (q (w 0xce421b431d838a 0x2ef44c447bb865a 0x22dc578888d0f12 0x2bc6615889c9597) (w 0x472552c35b1549 0x57e0af815d036a 0x10420dac63d15a1 0x40c64f463d81be)) (q (w 0xcae24c832a95a3 0x2a524dbc2b1136d 0x10040f24a9584a6 0x2aec0fe81fb080a) (w 0x21b41d487f496d3 0xf844454bbd8632 0x782624c2c51152 0x786087848709ae))) (q (q (w 0xa2e4ed828b02a1 0x276e03b83a906d9 0xd6c40f8ca71006 0x10ec23d891f021e) (w 0x318e44686bf0de2 0x320c03b83a912c1 0x258633886bf1006 0x43c35581ad123d)) (q (w 0x2584653881f0422 0x22dc13c86710de2 0x91c1688789111a 0x1344001881e835b) (w 0x233c4ff84d71182 0xe5c1688789116e 0xea440183a51156 0x12446354003911a)))) (q (q (q (w 0x6b463188671182 0x22ac1688789116e 0x22341d48803074a 0x32fc00188d492c3) (w 0xb4437889610ac6 0x135c47984548007 0x32fc2b188d5132e 0x1f943de8787119e)) (q (w 0x223445b86bf0de2 0x23ce00182d10f12 0x43c3558ae51955 0x10bc248881f18d6) (w 0x6b463188671182 0x223445b81c50de2 0x6b647982d10f12 0x2cfc355c35b1119))) (q (q (w 0x1afc00181ad1156 0xe1688789111a 0x234a0d6c4d91709 0x16045c540038006) (w 0x197441d44d98106 0x197642188210fd6 0x2b12469cad312b5 0x210a479c84307f6)) (q (w 0x1d5c3a3495b87f6 0x234a3abc97d04c6 0x2da469c1bf048e 0x101448c4961974e) (w 0x166e124859a9233 0x215a382ccbd0e09 0x213a4bec89b0b8e 0x21524cbc83b0b8e))))))) (q (q (q (q (q (q (w 0x215a569c86507ce 0x272e3f9888f1396 0x22d24c4c2a51311 0xdb4572c879054a) (w 0xd6c43e4b3f95fa 0xf9c5154b8586ba 0x1a1629c86849717 0x1ba2282c3ff0a09)) (q (w 0x258e1fe8963127a 0x21fc4738bbd06cd 0xfec33b8b8298c7 0x222c46a80e5074e) (w 0x19de4008865109e 0x226a210c2970841 0x2d32641c88f07c6 0x39421286e30cfa))) (q (q (w 0x136626c87f6993f 0x23762ca88dd09a1 0x32fe2f983c71915 0x10c421b80cf00d5) (w 0x1ae30e805914c6 0x16ba067c39d0c65 0x8fc52645af8e8e 0x21ec20c824a847f)) (q (w 0xccc06f83908497 0xb0c24b838d1982 0xcca526c3bb0c3b 0x28b2679c38b01be) (w 0x21e460a83b912d6 0x10643f7824b0bae 0x214c412835f0b82 0x23c002802e8497)))) (q (q (q (w 0x2b9451540058126 0x22341f588d4805f 0x22a46248676811f 0x128c31046779786) (w 0x270e1ff89c28c43 0x98c10281bf1529 0x18861e38620952b 0x33ea302c4a50c09)) (q (w 0xffc55346018c02 0x1fa553c5790bb2 0x2d41c080e307ee 0x287a05ac6430d9e) (w 0x1b3c1c046438382 0x6260c481bc943f 0x305643784c910e5 0x33ee07283ab0855))) (q (q (w 0x33f62e784d71349 0x15ac5afcb5f1329 0x20f267fc5e303e6 0x21ac3f78869019e) (w 0x21242ed8844819f 0x340e53181ba9a03 0x327a5c9c03b1725 0xa943f74c9f8742)) (q (w 0x16ec19c85bc9a0b 0x31e44434d07976e 0x18b421d899e98f3 0x3204440499f8cfa) (w 0xd644988c409a13 0x71442d8855021e 0x342448e8c049a17 0x24760e28247039e))))) (q (q (q (q (w 0x247442b8d0b1011 0x24765c286250cda 0x20ea684c2731329 0x1f32686c985173a) (w 0x1f043e187dd11be 0x205c11288489a1f 0x211423c88469a23 0x1ce457f4d139096)) (q (w 0x345e2f9858e9a2b 0x101c2314d198452 0x17840f98463932a 0xf8c4e94d1b96ba) (w 0x1e5a4e9c3430b9e 0x347601380291722 0x347e206840b1329 0x2652690c1030989))) (q (q (w 0x280e13882731406 0x17664a6893d0bb1 0x265249ec1c31081 0x102c20682c319aa) (w 0x28a61a78a28929b 0x265266ac4770b25 0x1eb40978aeb15aa 0x2cda3d6c8cb10ee)) (q (w 0xe841fc80e507c6 0x20cc3fe88a5119a 0x33f40844877912e 0x22d4243881c8213) (w 0x1f9c129876295ab 0x14d40728c570fee 0xdf421184250a62 0x19c436589f30dce)))) (q (q (q (w 0x42439c873b0e7a 0x2042084c35d07f2 0x1f9a29ac89f090e 0x422575c7f7090e) (w 0x33bc57583e30742 0x175c43b8ad50a6a 0x16ec52585c10bc2 0x7ec4a48221044e)) (q (w 0x88c3d68273012e 0x3354307870d127e 0x11dc23682b112ce 0x21f44f88890812f) (w 0x4263f9880f10d6 0x51e3ad87c1028d 0x10ec3fd877d0ff1 0x5bc47a4535887a))) (q (q (w 0x90c1ee859d0612 0x5be34486db0e72 0x144e28a85131329 0x2541c88abd071d) (w 0xefc2c74515877e 0x9643ef475b8466 0x43c10381bf1392 0x30ba12cc0770752)) (q (w 0x200c41c8cab042a 0xeb23d6c88d103e 0xd342a448778206 0x21dc260494989d2) (w 0x13c274854d0626 0x12ec23644e98a12 0x15360708a228977 0x1dca43bcce70845)))))) (q (q (q (q (q (w 0x104c6614a2396ae 0x2af62ca88d49497 0x12ee18b87990975 0x1fea56accc10665) (w 0xe3259bc80309fe 0x10045abc39119e6 0x315e1638c2f871a 0xa3e0c28057051d)) (q (w 0x32ae137826d1329 0x269266ac7990981 0x23d2677c3e3166a 0x348e1ad83a90542) (w 0x25ae5bb896b15f9 0x223443f8ce70cdd 0x339455289ae8cdf 0x1b2c35f8b851556))) (q (q (w 0x154e0df8552935f 0x250a552c6e71589 0xd0c67d4ac58e22 0x1c6c21145d58baa) (w 0x284c20689948e37 0x1fb24abc9570b7a 0x215c411883b0daa 0x339e280817e99cb)) (q (w 0x33ee43a8a271161 0x18b448f81cb06dd 0x21c20e5c6f10d7e 0x21d443c886f0226) (w 0x23242648aca9a4b 0x21fa565c8cf116e 0xb2c0dd487790ee 0xd5c00580ff00b2)))) (q (q (q (w 0xf2c01d84a716d6 0xb2e3c0842a81ff 0xbfa5b5c25316fd 0xbfe25f84c5062e) (w 0x165218bc1c30d09 0x143c4ca4685966a 0x34397450d8a1a 0x2dfe06f89948e5f)) (q (w 0x12fa693c4091329 0x101c6934d298206 0x34ae07084109a4f 0x2a9a37cc3f90df1) (w 0x28944ca4aa78106 0x2652512c56b0ada 0x34143f84d2d880e 0xf145ae8d2c9a0b))) (q (q (w 0x2c360d98b0c9a5b 0xa52066c0570199 0x265214ac0f70bea 0x176c4134d2f84de) (w 0x122c66b4d31904a 0x335e0d5852d104a 0x181c699c33916ad 0x34d61dd84970586)) (q (w 0x34de0d081930a95 0xb94338899f1769 0x15f40e0891c933f 0x12d248ec82d1122) (w 0x2bd44164d3987b6 0x197632e885095eb 0x217c3fd89851109 0x34ee57a8cb3087a))))) (q (q (q (q (w 0x2152039c0730045 0x34f63f6882313e2 0x22b269fc1c11009 0x704685491d923a) (w 0x342e411880910ae 0x20f2084c1091051 0x201c41f87eb13e2 0x190c42a4d419042)) (q (w 0x22044068883104e 0x214c32188709a87 0x351643788251016 0x215c40786431125) (w 0x23026a3c8911052 0x22dc433881f0c86 0x1dd45944d499072 0x352e5a986d89653))) (q (q (w 0x22026a6c35d1081 0x27c43fc4d4f86b6 0x238a6a8c82f102a 0x354e3e687690f3e) (w 0x209218bc25f062d 0xd7c1528d050772 0x284004813a9aab 0x21c2004c1fb03f2)) (q (w 0x276a050c8ad1aa2 0x25ca09dc7e7054a 0xcd434b49db87ee 0x3842088d070306) (w 0x60e5a3851b140e 0x1a5e433857910ad 0x215442c8bc319e1 0x2bdc4174cf190ca)))) (q (q (q (w 0x20c257bc7f91142 0x208a6a8c7fb0772 0x2212634cc6d18d2 0x176c3f74c6d9aa2) (w 0xf841dc8cfb0fee 0x20cc698882c9aa3 0x1fb42d388229a63 0x31b445145a790aa)) (q (w 0x222c1dc88a898db 0x21e26abc801106e 0x219440088a90baa 0x26343f645d5919a) (w 0x2bfa6acc85510b2 0x102c04c4d5b93ba 0x220c41a882e9abb 0x246c3fb4d5f8ff2))) (q (q (w 0x85c4024d618fde 0x84c4044d639046 0x1fa26b1cd63042a 0x333e6b187ed199e) (w 0x1fa652cca51005 0x2a344324d6381b2 0x20cc1d48834951b 0x1fa6b2c8750ffa)) (q (w 0x359e02c80f1080a 0x26341b38d050fed 0x15dc5c44d698632 0x23726b5c8bb0876) (w 0x172c05848dd89ae 0x502058c1bf04c6 0x172e0df81418422 0x19f42b28ae9125d)))))))) (q (q (q (q (q (q (q (w 0x1a4c01481430cb6 0x94c55180b10e62 0x15ec10381bf06ea 0x2372058c2630356) (w 0x213a0a1c48b054a 0x15ec41e884b12b2 0x67c09e47318aaa 0x13246758ad8827b)) (q (w 0x1d5a264c48b0356 0xb1c23647578af6 0x15ec6a0884491bb 0x18a443d492f8aae) (w 0x18a643388ab103e 0xf364ba842f0799 0x21024accd35127d 0x20ea551c84307f2))) (q (q (w 0x31a43f588210426 0x474027835095d3 0x1cbc0af411d9946 0x130c3cc82f082bf) (w 0x64c0de8189009e 0xb60b0815d005a 0xee435f873917bd 0x23345d78bf5038a)) (q (w 0x221c20c87fd0ac6 0x23344ec84f282bb 0x163c2b187310b82 0x1ec422c84990656) (w 0x159445882350fb6 0x1ce46b583fb077e 0x33ec35d86bf0d42 0xf8446785651162)))) (q (q (q (w 0x26ea0c4c88706b6 0x212c5d488bb0876 0xec2e0828b12b2 0x6242538c9b1486) (w 0x159445883fb06b6 0x221c4678419046a 0x64e3508b888313 0x18ba0aec18902b9)) (q (w 0x6261f082a50912 0x15e445d8a4d112d 0x1c320dec8cb0aee 0x7ec04680911522) (w 0x263a046c497044e 0x2343fe895f0bfe 0x225c67683e7026a 0x256446688b1110e))) (q (q (w 0x158c2b2856703b6 0x23646584971032 0x125c195895919d9 0x1d8a046c08d1196) (w 0x2be1298a2d015e 0x236465808d0061 0x23604681bd119d 0x28d20dec0e11219)) (q (w 0x232a145cac30716 0x159446542f18ace 0x155c1958cb886a3 0x15ec42585771176) (w 0x23441982f1110e 0x15a41a888cb119e 0x38407d42f19196 0xefc46d82c91576))))) (q (q (q (q (w 0xd443c7828a86a3 0x89c1df8abb11b6 0x225c42582f10517 0x15dc2bc857b1176) (w 0x296a178c8cb119e 0x2fba0bac17504a6 0x125c2c7435185e2 0x34b403844c38796)) (q (w 0x12643e48b5d00d2 0x8cc63580f7092e 0x43c57645ff8792 0x43c0ba462f837e) (w 0x18b20bac20b037e 0x1c3639c820b8382 0x16ec13483390d05 0x178c13581f90b7a))) (q (q (w 0x6bc0a542698466 0x52e23e81230cb2 0x15fc21f8b1d1305 0xce604a8b68835f) (w 0x88a397c17b151d 0x2f4a3b1c9950a3a 0x15e444d478f97aa 0x213a3e4c8d5177e)) (q (w 0xfac4c648cb8af6 0x23e04788aa91b7 0x1fd2455cb1b1105 0x98c42b495f87f6) (w 0x349a4c1c3ff1082 0x17842de85bb0a46 0x28d60d5823e93b3 0x118e2b6827308c5)))) (q (q (q (w 0xe0435b80830fdd 0xe0658f8beb17ce 0x22f640888bd10b1 0x296e4cd89b310a5) (w 0x2a3e3998241182d 0x34ba548c4f11339 0x7cc2dc85bd0a42 0x2ef443f41f38bc6)) (q (w 0xd6c42a4ac38632 0x2c6e66288d495db 0x287a5b4c5c30681 0x19fc041839d07fe) (w 0x222c5e988011136 0x2b1a50fcb85109e 0x257e3f787f512be 0x2b1e45483f91135))) (q (q (w 0x203250fcbd5143d 0x2bfc4004bbd87ce 0x9cc0f24bbf8fe2 0x2e005801c97a7) (w 0x12f200ec07d0045 0x15e40bf40238a36 0x5fe1cc861680fb 0x2d8a26dc47909b5)) (q (w 0x15fc47f461799b2 0x2d8e1098b6a91ff 0x26ea5b5c57719cd 0x17440d449bb8af6) (w 0x185e67c86168353 0x234a006c00d0841 0x84438f4421840a 0x234e2e98acc8e3f)))))) (q (q (q (q (q (w 0x99a359c57b0d65 0x2dc45f042678b22 0x258e1cc8962959b 0x262a1c0c3750701) (w 0x168c4c0498b9296 0x2dc62e18cc89303 0x342a488c4ab1221 0x333c48e4bdf999e)) (q (w 0x2f8660d88f4923b 0x2f9e45483431199 0x16ea5f7c96106d5 0x16744454bf58bae) (w 0x31a635d873306d6 0x22fc441874d1141 0xd9a64dc8ad10e2 0x30ba169c2d305b2))) (q (q (w 0x6f450342d9876a 0x16f21dacb47176e 0xa9432f4bb79a4e 0x145c5bf81fa998b) (w 0x2c3c10e826b078a 0x38420a421d99ee 0x5441c88abb066a 0x105611383bf012a)) (q (w 0x9ac61981a103f1 0x2dfe2f082211a5a 0x2fca230c46111d5 0xc1467e4cc98ad2) (w 0xc161fc83e70b9e 0x27a61fc89e913f1 0x100c092808514dd 0x118c4ec41258bc2)))) (q (q (q (w 0x118e1f086f88807 0xdb61b68ba70165 0x319a37cc48b141d 0xcc46954a6f874a) (w 0x319e1108d16974f 0x10a45a3826b0305 0x1c14289822299b3 0x88a2fac34f0bea)) (q (w 0x179466d85111512 0xb6616182d88bcb 0x24fc1618d3311d1 0xeb4007810291d3) (w 0x44422a41038a12 0x22120d6c61b035a 0x9a428a445596ee 0x13345994515937a))) (q (q (w 0x138c64e461b89aa 0x12544c61b115e 0x2b52002c2c70592 0x2b561c8838d0126) (w 0x1dcc3d48601115d 0x1dc5f74cdb8faa 0xf8c529837c99cf 0x7dc23a4a5386ba)) (q (w 0x33ae2c381fa83ef 0x22ba52cc57914b1 0x134e54484e109a6 0x15fc0df89311739) (w 0x31f46ae8b5e9513 0x33de65f842e96bf 0x1341a6831f02e5 0x5ce5bd8598809b))))) (q (q (q (q (w 0x2092035c15700d5 0x21bc405885308c2 0x17bc1e0858e82af 0x33bc2588130869b) (w 0x1f2230c3e306ba 0x2a3c3a0407d8e2a 0xd462d183508e2b 0x313a4b3c49912cd)) (q (w 0x2bea547c5a3153e 0x1ce440786f1090e 0x135c00d8b990af2 0x1f241a88a8f03b6) (w 0x2d3c4fb47c98b46 0xe5c2698ac4951f 0x9342b48828958b 0x28ac35f87390b3a))) (q (q (w 0x15942698943054a 0x21ac1cb841907ce 0xedc1e0887d078e 0x284e5098bb6969f) (w 0x48c18b4b7b8bc2 0xf9c2b28ac48247 0x21f45bd88930f06 0x2e141e3841910d6)) (q (w 0xc5e4ec83b70782 0x1bac36789ef0701 0xb92375c57d08b2 0x2e141cb86eb0ad2) (w 0x8e43f346eb887e 0x201440e8d3f101a 0x86c11082250b4e 0x30a4613421b8406)))) (q (q (q (w 0x20343f38bbd03b6 0x2eda562c563103a 0x86c56284a50362 0xf045c283970bc2) (w 0xf1c1e4803f076e 0x24720d8c563062e 0x76c5bf8bdf0c86 0x2e141e485690aca)) (q (w 0x4fc22c83b70782 0x134c1f383008437 0x1bac10d81b0923b 0xedc1e083c9078e) (w 0xc5c2be843f0bc2 0x220c11c87f88363 0x178449c421b917e 0x20542b283cc8dd7))) (q (q (w 0x20d410d821510ba 0x158c45f81c50382 0x16721e6c7f91106 0x22b426982a511ca) (w 0x6c41e681da91cb 0xf241e083b7072e 0x6c63758317078e 0x159445784d30601)) (q (w 0x21cc442830187ce 0x1bac0d888c71172 0x27641e383c10ac6 0x13542ce41b1862e) (w 0xae439a8d23049e 0xfdc4fd424f87ce 0xf365fa85bd09f6 0x23345ba83e718a1))))))) (q (q (q (q (q (q (w 0x1594458847b079a 0xedc2f08459087e 0x221c4ec88c3062e 0xf361e388750782) (w 0x1334515862b0f6d 0x284c45d44cd854a 0x6c62f081b1079a 0x1a3c34082b11489)) (q (w 0x21221e6c5810ac2 0x135643987fb125a 0x20d2266c3e70999 0x20c440b8561842a) (w 0x1fba315c8850ff6 0x1a3e4128869106a 0x1f9a375c8350fed 0x24b6402880d106a))) (q (q (w 0x314c3f4820f1041 0x11fc2b288ac841f 0x93c37d49fb890a 0x22146218826849f) (w 0x27ec15986110602 0x189463443018afa 0x10fc26583e700ee 0xc0443988690fde)) (q (w 0x15f42c881c1049a 0x1fa412788248603 0x2dbc3af87c5104e 0x93e18087951062) (w 0x22ac66e856511c9 0x2dec12788711106 0x6c43c185910ad2 0x2e141e383c9072e)))) (q (q (q (w 0xc5c4ec83b70782 0x93e2e889ec8363 0x2172180cb5b112d 0x164445c88ab049e) (w 0x10ec0e18664849f 0x2c7c45d884b0602 0xf045c28c368603 0x113218bc6c9076e)) (q (w 0xacc4a082db0a5e 0xc5c41f883d054a 0x1b3437781e70dfe 0xf041e383970d92) (w 0x113621d83b7163e 0x27fc172856f109d 0x184621d86ef0db2 0x2504055852f1311))) (q (q (w 0x1a9c37d82db05be 0xa9415983830c22 0x10ec41f883d0fd6 0x250427d85b88157) (w 0x20c51881f085b7 0x307416d87690fde 0x97433d86a70df6 0x70c1c083f70362)) (q (w 0xc040d2844d0156 0xf241e38b85163e 0x17841cb83b70782 0x113405581c30db2) (w 0x2c7c1cb81a50876 0xf1c1e08b850602 0x20ba055c3b70792 0x28ac32f88ab0ade))))) (q (q (q (q (w 0x20ba0d2c8830572 0x69433d863b0ad2 0x220c3fc8847054a 0xf241cb80ab10e2) (w 0x6c412e83c1078e 0x25cc1fb83808157 0x6945a986c903e3 0x22ac15281c318aa)) (q (w 0x21c444187f9108e 0x6962b18b1f170a 0x70c0d78969006d 0x133442740378566) (w 0xd1c30c8037107e 0xacc23d8c1d1252 0x76a01bcb1f1642 0xdc3f7883d0c76))) (q (q (w 0xe041fb897309aa 0x2e1433d86a70d92 0x20f201bc5630a5a 0x7c46a541af986e) (w 0x2c7c5c281c3062e 0x2ac0d280370876 0xf241e381b104ba 0x10641cb83b70782)) (q (w 0x213c1528b8a83e3 0xae40d781f1107e 0x158c0d2843b006e 0xf241cb84190156) (w 0x9741e08b85078e 0xde1db8b1f0362 0x1a045a68d1b10b5 0x25a436486d11a96)))) (q (q (q (w 0x21143fb82b30386 0xf2401b886f115a 0x2c7c1e08b85078e 0x15a44114037876e) (w 0x65612381948157 0x6961f385d1128d 0x22c201bc565006d 0x31e20d7c8af0bba)) (q (w 0x6be0d78941123a 0x6bc3b487cd11c5 0x6be5c2857d1642 0x21c444188ab11c9) (w 0x2ee45e58249035e 0x22ea0d7c6c90df6 0x76a0f8c8bf049e 0x15f46a5824f8382))) (q (q (w 0x2640d7873503e2 0xf1c1cb8b850aca 0x100c13583b70782 0x9cc4ca8d270bc2) (w 0x158c0d8803704e2 0xf540b283e4806f 0x1a84121836b07a2 0x19b433a82410d32)) (q (w 0x308c03b8247130a 0x1e8c3b687d11052 0x215c20188950ad2 0x21f41e487f304d6) (w 0x2e140d8825d006e 0x17841cb83b70782 0xa943568b8882cb 0x15944a141af8876)))))) (q (q (q (q (w 0x15a44148077035e 0x1fcc4498165163e 0x106401b886b10fa 0x2e141e383c9072e) (w 0x34ea01bc3b70782 0xccc13784eb048e 0xe0c1fb82b1129e 0x2bd40ee86cf136a)) (q (w 0x1e741e6867b0cfe 0x9745c285810106 0x1604480416585ca 0xf9c2b1880083e3) (w 0x1fdc682858118aa 0xe5c3f587f30fe2 0xf045c283c70792 0xa941bc4247876e))) (q (q (w 0x2124422884d026a 0x2e14420883f107a 0xedc5a7889a85b7 0x7c2180c0370efa) (w 0x32ec40083178412 0x59610481648667 0x5943fb8535048d 0x76c2c482db0602)) (q (w 0x178417285650ac6 0xf241e083b7072e 0xdc3be81b1078e 0x349c4a7899482cb) (w 0x17840b2827104e6 0xde2b480370362 0x353c1ae81251121 0x13f44bf8910824b)))) (w 0x1f5445784d316a6 0x6a42e887730f52 0x59645682051162 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224855228514308),(1,127248814487366436819378229),(2,72846340961481333786484887),(3,1080977171944816752),(4,4665506394781947418004091710013592),(5,954870335467126933),(6,72846340961471437913637032),(7,9445818464107142906029),(8,927842140230459543),(9,31149681034881157798855969353146558827252186185768),(13,8855193830495250989109),(14,873787398689071253),(15,125356406562981),(16,125359158239426),(17,1148547663124029642),(22,2676409327800817280953352744661702391434084488),(23,841875397453310394282336256085),(24,140204444532855),(25,6653224630133641641791019134009408),(27,140204444491993),(28,140204444491991),(30,11275534473),(31,13423018121),(32,9408961005855381840073),(35,5608206545964795052037),(36,277331515939669825595971338244),(38,633898146196754205558101770392),(40,13691617436),(41,9371954894728305049718),(42,968380583385489559),(46,1052283189531942494552164147248),(47,1085498367852232860),(52,13423149193),(53,2854811205668291348842601099749053239341228184),(54,11678343333),(55,633898146676441619514552549552),(56,534854781291855223646099546248),(57,106663500759188),(60,213308745646101),(61,151738241974293),(62,1661898639767617623),(63,633897843965326329546490314912),(66,1153061707239186583),(67,152837887819799),(68,2596462903820678090845326535991337),(69,873787398823288983),(70,131954885189744),(71,9372081019710080008285),(75,77077876509571710681800809),(76,1153061708514443471),(77,9408879931715770310831),(79,819747495520706613),(80,4665518769950730896199523098075218),(81,1004420376862851223),(82,309520979533924685499102306324),(85,136902083084340),(86,1153061707440644286),(87,309520979091157806577810317353),(88,338956963052104333044098819553894689218584),(90,2629953931993507204886793457483414802054129615366902693896),(102,633898146159757123073441390744),(103,4340960602211120752134383926313025),(115,3925105398290566260357606470201452433378574340),(116,163834346430501),(124,633898146602654634422681567400),(125,9187446935889221238937),(126,762639979686937866331388051510),(127,22747295633483000631427796039807103813679098044566),(129,9445818462457674129579),(132,4624919292049842947362762303127634),(133,68010047216058077268836488),(137,572025879736934501),(138,1315106069726691365),(140,98967523492005),(141,1026919682362613922),(142,42540184500304883250670642547895083170),(143,1026919682631073957),(145,292184982727135990931844948009),(146,9408960999258512457811),(147,1589841045595455580),(152,316950433342838351573340012594),(153,115154907193718794717929513),(154,1148554806995902551),(155,1040435979876753583),(156,819750800968704162),(157,6896435259037675602424282713858088),(158,1035932929870856359),(160,172884213449413511115654800775025931632644),(161,2596457948433116220128036322189353),(162,1603338648861581317),(163,1245208),(165,566248469837720864434213097439896512266246),(167,732891939054790169103742320648),(168,968378385838825625),(169,272256136070112826039924467685722342178870),(171,37887054837214215657994512787810615368),(172,7707880208080629640403524678164572),(173,2596457946921848287664406050299954),(174,5152348606010570638744984432156725),(175,315820422585928471962648985248386061222024),(178,326709956828496380994541894944200765923381),(180,8670897547437199876254),(181,13134644792563942072356),(183,571695147521385066424735960900815107964932),(184,22971951976617763598893060),(185,316950432383413985163109400608),(186,172884213631955199664213819403245969260548),(190,864788446912536744),(191,38388006945224995593953350),(192,1135011022027186332),(193,77380661353286780111732928),(194,594281343638898662748470952072),(196,32644723813303972547600425),(197,1026924630970269861),(199,1071985916615409820),(200,11437512786193771044886),(201,1535792350696718389),(202,26297272815878779504599065),(206,127558852403371),(210,1711436585461522497),(211,1026938371308290143),(212,4612194960923569881133),(214,64474778613193204506896103978760798212),(215,2393579379407613853439817616367636),(218,56826890376897711427547095607728537606),(220,16710926353),(221,594281344819634416248291901576),(222,1044962122109927615),(229,573055114117418892271234705294311100547125),(230,3514697),(233,5111731788485803298965440754286716),(237,2039860),(238,3416373),(239,127006881472551),(240,1042383296179572205836602613801),(241,1085495069049020623),(242,113262516822174),(243,3481929),(244,9187564045975026213039),(246,8438017250200551923401242037379122),(248,242662544862056434120058617881),(249,1148554809949536449),(251,8781690619464139595927),(255,3383679),(256,69520245138269195536343091),(261,1896080320886358069),(263,819754098428944425),(268,123159329726664),(269,5111736736616968930949909994446898),(270,9445881516148374560937),(271,9408915965461665407134),(273,8781695141206379839646),(279,77379554359467530467483801),(284,37782141979267693183123481),(285,61150653975572446457810606652918169640),(286,316950432383391463865967853604),(287,38690238400111058620964912),(288,3383611),(293,5213195822731418759518608868155464),(295,2039859),(296,6491133682920758913564140884082733),(300,30528513220554930210021401),(301,138552223965364),(307,4868357730336433667644877976871012),(308,1148554807130644633),(317,1711436585461653569),(319,3547445),(320,3137865),(322,792320315380849830560816078880),(325,1121523315238166681),(326,58337681405927365620785305),(327,4868370110340477774517897425895560),(330,72846082535912671599263897),(332,125358554308805),(333,963883583579685063),(336,102763306749625409194270793),(339,107599010100150317097853005),(340,1459221259950293061),(341,316950433158370907535897452585),(342,1026937276964839618),(343,1026942225304060101),(346,179226167279687),(347,8302003213204337139860),(348,3416405),(351,99136086627477145067790406),(354,123159530414173),(357,7139725122455290769504878641479686),(358,12987084341975980875856),(359,6896588785367307401765100371026022),(361,102762089251004096147169351),(362,871548476862227120909634297925),(363,16710795281),(364,1044962122244219081),(369,1144030862041161821),(370,12215287859),(372,9187564039926101622980),(374,8560262138234816569415),(376,139654083829872),(377,4624840054214150990941692652855361),(382,500916914047733688568828554186770880708612),(383,1071985917756457130),(386,2535593388461611236051994324672537),(390,41875550210085397077882080171066744914),(391,106390194929471083827011653),(395,242662544862056433570168586265),(396,954873082366664793),(397,77380661222659848177696918),(398,2039989),(402,4665518774183152000608621466320960),(403,9187383865151929393300),(405,136904701305001),(407,127558852665547),(409,343043510399948440844798163762866058338354),(412,8302007728898659770521),(414,58488628272479895562436742142499012612),(416,1966192),(418,1513262256791060552),(422,9187564043776003055800),(424,8855247895681079173232),(425,1148549312122773662),(426,13134568225872584024105),(427,9187383865151929393302),(432,294039690618540455867117987448919563886645),(433,12101964889459450740753),(434,1891582220629147701),(436,12138371980050819596356),(438,1785062519713513823463338049437704),(440,102762421323924269040869396),(441,14020102025498623516725),(443,4612194980714980483113),(445,3023205),(450,39881586526911834102938031823738617940),(452,1004422027338637506),(457,75263934278727468076679304),(470,1085496718383702182),(471,75263934175139728844816520),(472,38884543795994793758361817992869560406),(474,77380661353287330337128630),(476,1531277205324603417),(481,16710926420),(482,1153061707239137463),(502,316950432568012046783952101408),(504,616566985757479887895273218241),(505,7261682063567330876760837795414116),(513,9445881520549239988407),(519,1867876),(521,1720445434923302967),(522,9372067508911399690393),(525,38388006945207401260163094),(526,20771581030851994999189903328359710770),(528,4722659247085551091732),(532,1153061708111864023),(535,616566985757479875799370072233),(537,72846377827951733141864608),(544,1148554810150887646),(546,69288605738238684148605590989976518706),(552,13134545706772720853028),(554,114856586894449765803458666),(557,14020097521897586565173),(558,13208377722364716572713),(559,319426918142550820120454406217),(560,21270183525946511373086615620702363698),(561,38689795655752885721538633),(577,1035953272043929705),(583,1071983720276615337),(585,69288626020644056559934385332880556100),(586,316950433158339385638852788265),(592,6490965342422546231215212957450293),(599,99139296414993015154343943),(603,319426312867975262515101343817),(605,1067482319874220235),(609,9445854489053589078169),(612,279806791370849825647346753577),(615,59153181393436004284570718672458481670),(616,107598382910851808959569961),(617,128658162294893),(620,103371569976950531444891703),(621,13134590743870720876589),(628,8892389116999288594608),(630,1572928),(631,132507057823900),(632,3121521),(633,68623991745297986775186636273010999302),(634,1148544913002586302),(635,1135037413930598557),(636,76171182144862937824198858),(641,1080992568865448047),(642,4686036009554081931329),(646,132507192090782),(649,132507192058014),(650,9187446928742395617416),(660,1071984270166974655),(661,1144046262788341919),(666,77078208492374803065102360),(668,1400684361875603506),(673,8412670170693922226265),(675,636374026533547846395690778760),(678,118210789105823),(681,11363577185613537116185),(688,4612082381927397793817),(693,1153061708111732943),(694,1153061708111470767),(696,114857139918467958317744181),(710,37783101309059611555962953),(713,1071984270166646959),(717,14020102025498287898689),(719,272256137124805556697082755264750826225684),(720,26307338246),(722,9187519003931237343439),(723,623985859952631689701602361400),(727,15495837043947268194366),(741,21104029962086610243610200223252529156),(742,1144046261781397633),(746,7140032174809002039936242764709980),(748,4722938488406671867926),(749,13134590746069744394313),(750,13208377722364716834889),(754,9408924972660920230081),(756,316950432568012046783952322613),(758,1121527164602867913),(762,72846340961486831479169182),(764,3800475159739217780742),(765,9372067502312316543102),(766,26373832708),(767,633902378322634137288939413657),(768,4612176969611717165060),(769,130857655943211),(770,9187564022331767832712),(771,1121523315708190921),(772,873798943896707223),(773,846815672224833769138912215104),(774,19608222447092197873896612441937330184),(775,1080989268317634665),(777,3547457),(778,77380440019376194557911200),(779,9408974511706595516545),(781,1026889441832951884),(782,1121523315305537737),(783,1783467236833492996),(784,9187564039926101622920),(785,1823999633479827460),(786,1860051523867394098),(787,26105479174),(788,61149640092803048653000300306948259944),(789,579420018095582098843159576664),(790,1896080320886358066),(791,2393591759715180745846248884838441),(792,12544348973408136634373),(793,28413003779759010407178265),(794,3252501),(795,1085496718383702214),(797,11437373172956055117849),(798,1008928926440472727),(801,35667112162819391525134377),(802,3121433),(803,477423346976653316),(804,215427259018350419494434127897),(805,114859537995197537136820269),(807,1319596475214331908),(809,34156102471260893316792361),(810,8855392024063361654868),(813,3449129),(814,792358400197195041106006573110),(816,3547433),(817,1346618072978554884),(820,72846082666531905810735257),(823,7140037126569159235504934123929684),(824,3449141),(825,37782510914149167374155801),(827,628949710548705114994974589052),(828,19607897928538539447156311339269521416),(830,3449143),(832,3547447),(833,131405465313438),(834,38690238400127003955707978),(835,3416379),(837,58033162270985605148483626),(838,1148554258247327935),(839,524947029589494450420145782840),(842,3023169),(843,1144031965982154816),(844,3383643),(845,1747451636102004805),(847,75264524574546076341141640),(848,3514709),(852,3449161),(853,139652204838995),(855,1474612),(856,314474553301183598818365087812),(857,316951037510393065033488023590),(859,103366958029716727928602697),(860,37783101322573159686742057),(862,106389641527147772961693761),(863,3449173),(865,58488628242769334619605638189766721540),(867,38386789365533939371253785),(869,3449175),(871,3514711),(873,1008928924963709084),(874,240188780772717486579110027289),(875,3416411),(876,1878065922376876082),(878,132507057873052),(883,3514721),(884,103367511432038939215175750),(885,564546601707415188036980768821),(887,3416421),(888,3449189),(889,8486529212276762550358),(892,911162558709718143862825295913),(894,3449191),(895,3481959),(898,9445818460808339390639),(899,3416427),(900,3481963),(902,1715936335791538229),(903,9187564047074940674239),(904,267426182052153898518723575881),(905,24629084166),(906,4722929483404762587178),(909,111528129662833258088038480),(910,1715936335791538226),(911,37783101241484724075405353),(912,122607896027295),(913,13208440772759499882534),(914,7969822186296669437973),(915,14020088508101866037301),(916,31133566520768538924982345),(917,13355951676603929239626),(918,316951038064011588616808267831),(919,269893900516243557037973307396),(920,5111761500255229164754964839145557),(922,3416445),(923,38689795655735291723309097),(928,1711438235534327861),(929,53173988174269876161392266952647147580),(932,30528513202539431114964998),(934,37783101282035265012670537),(936,11806479219254303842345),(937,316950433158339382339982499913),(938,1396185707164516374),(939,38690312124036958608859158),(940,126450682921004),(941,9445854489604284489881),(945,8671014676764122529950),(947,4169446101348187021353),(949,77380661303742785492861086),(951,9187505471133934075928),(955,11363757354887600840745),(958,1148554809949610209),(960,35186586877958),(961,2039932),(962,103368729025237493704482901),(964,9371972926721148043333),(965,17282012711237931407257788833354653737),(966,29622150964808873643794457),(967,767598994579597709721581117564),(972,13691871431),(978,114856808354512817903083580),(982,51180430134323326993165604908805636132),(985,8634112177563251892320),(987,13134568228071808999492),(989,9445809449759787311264),(991,115460902140262185182421086),(996,5111783786803746922256256704970879),(1007,7220787909387434624548686228955156),(1009,38690238328053464515911700),(1023,38388006850642804872822837),(1037,1026926280371372095),(1050,4612082381927599218713),(1062,12214829110),(1083,58490900147502392856233338413056196692),(1092,279806791444623298841025257497),(1100,1042381179858371087883290550297),(1109,1135033564162474077),(1113,1053942375476895807),(1118,37222278520607181863238341085889298485),(1125,1135007170179334263),(1128,1135043460573167745),(1129,2535568624824790168057856701931552),(1131,3726584599003481112582),(1132,8892389116447586353319),(1133,102763306790157805840408601),(1134,1071984270166909123),(1135,1153058407294771353),(1136,13134590746619634556996),(1137,1073790980),(1139,8412724220489741631557),(1140,1044962121640239305),(1141,14020102025498287677493),(1142,105565331120191),(1143,1720445434923434039),(1144,3383607),(1145,58490575524936380994030515096048287769),(1146,342297762009759748),(1147,26105397252),(1148,106390195001530327400898633),(1149,1769956437951381508),(1150,1531274456747122708),(1151,93695551328666912121307177),(1153,3481957),(1154,8264952076524132671509),(1155,1053965466496483421),(1156,14020097521898660306997),(1157,1148554810352320734),(1158,1044962120968954014),(1159,3383659),(1160,39881464579887541815661323123895648316),(1161,1085496718316355754),(1162,871548476862227120910104010777),(1163,115459131072657437089316888),(1164,1121520016703086742),(1165,292186494105857024639636152370),(1167,107598235323386772274618404),(1168,3383655),(1169,1387177408465379364),(1170,2596462901704762700083696373465120),(1171,316950432973880953750279594057),(1173,1376296),(1174,524940984517674519505242882088),(1175,4624914336662244264211121638989943),(1176,1391677162620862514),(1177,459414445756645382),(1178,77077323035183657678020761),(1179,1121527164602982598),(1180,1153061708514517182),(1181,2109581070651304026778566543048729),(1182,117659958689843),(1183,1071984270166909129),(1184,13208364209366677250121),(1186,1148554807130644630),(1187,1711438235534327873),(1188,77380144857965714686615757),(1189,1531272257656758277),(1190,77077802691065819533222057),(1191,1153061707843354831),(1192,108203214755541699464314918),(1193,3137917),(1194,1153061707239186625),(1195,1153061707843297470),(1196,1121523866067984585),(1197,1008906380612722742),(1198,316951038064047618514278383678),(1199,58490900147498764307887081591356956696),(1200,103064173001323283021463560),(1201,316951037805698613244242477118),(1202,1148544913472209071),(1203,1121527164602605737),(1205,4722929492202600701972),(1206,103367511445549738097262662),(1207,1121527164602540201),(1208,38689352906868021235679305),(1209,1148554810352296158),(1210,1121528812863496361),(1211,309520677117961823553218641970),(1212,3383639),(1213,292182262422707962826025648148),(1214,9298122889031645651030),(1216,41875225656878484937596668850163302470),(1217,7896071254740224958527),(1218,93090424349585941761245209),(1219,14020102025498623385677),(1220,2190757759251544668354817846485012),(1221,841829755743873562462625898567),(1222,102762273749971679968665625),(1223,12544200349122673680409),(1224,12618104424505583263766),(1225,30528513202534481903271940),(1226,13825851550),(1227,9298023804342285361206),(1228,911158025053409143213663985712),(1229,911162558709727166457323462729),(1230,911161652015353446086694477872),(1231,8539463964471280610920513317814354),(1232,11437512786193771044902),(1233,6896266883173733652932181782749188),(1234,1711438235534458977),(1235,12544200349672563974164),(1236,14020102025498623123501),(1237,12544200349672563974212),(1238,1711436585461710945),(1239,1042415034578023264546399698964),(1240,102763085447247168528883785),(1241,911162558709727166457323200553),(1243,8560262138230789955653),(1244,128658296316003),(1245,4722938493904699932727),(1246,8302003213204337139848),(1247,1117024664016658557),(1248,9298212978621948969053),(1249,314470925342916936689821040678),(1250,871548477452536443168008888393),(1251,871548477452536443168008872009),(1252,93090424309049696622772249),(1253,58490575604183887243813445537062649942),(1254,871548476862227120910439555097),(1255,9187518998432739565704),(1256,4722929492200452956180),(1257,37783101322573159687004233),(1258,1387141674337476644),(1259,75264155603631956639121576),(1260,1148554809949561022),(1261,1148554810352296031),(1262,3121505),(1263,316950432568012046783952158752),(1264,14093889002893308837953),(1265,4686036009553142448193),(1266,14056995514745889865822),(1267,316951038064047618513338859580),(1268,316943783475995156925146275872),(1269,316950433158379922983704035370),(1270,14020102025498623565916),(1271,140754602672223),(1272,30528513261097222461005849),(1273,3481969),(1274,14020102025497213935669),(1275,13134644789265474297892),(1276,1540287703919812681),(1278,1026943874704900191),(1279,107599010140683813457141833),(1280,9187564034978299257016),(1281,77077581330124838779936937),(1282,309519165702432890984266801188),(1283,1153061708111864030),(1284,2596457948433337581058570909794372),(1285,2596457948433116220129686395174985),(1286,1015908),(1287,911162558709718157057434591273),(1288,14020102025498220863580),(1290,1891580570220855356),(1291,1891580570220855349),(1292,1148557009912447198),(1293,2109620692289786548737523050905636),(1294,292183471422314553749837234226),(1295,5111697122536818954742045019701366),(1296,1736788),(1297,1603406818918072325),(1298,1153061708111732919),(1299,12544240887017348177993),(1300,633902378027490735708341395625),(1301,1531274456747122756),(1302,14020088499305169035317),(1303,12544222869869724082244),(1304,2617376772),(1305,292186494216551001530043015218),(1306,316950433158370892691886497833),(1307,126458199531639),(1308,139652339515511),(1309,1144037459111157853),(1310,911162558709727166457121873961),(1311,1040435979876753577),(1312,316950433158379923533862502448),(1313,9445854480257496055977),(1315,93090424327064095132295193),(1316,130857454854215),(1317,520008285492974374094565240839365081104454),(1318,136904701567177),(1319,11363865418738669363250),(1320,114854668288950911934234678),(1321,2535593383625649662643498148962357),(1322,232759326963731764562383650841),(1323,881485850235739139876984365107),(1324,1540300897455366214),(1325,61148544763434525368933223915984789545),(1326,1148544913472151727),(1327,93699647181465995061690452),(1328,316950433158366403937813831748),(1329,8560293671679284551816),(1330,37783101309058509292609577),(1331,136354475253853),(1332,139653010866271),(1333,123159664648287),(1334,1711436584387616821),(1335,316950433158339385089097113673),(1336,2535581005434330242943113635471401),(1337,136901614297225),(1338,139654687867004),(1339,2031632),(1340,248),(1341,9408915955557671419990),(1342,963869282814124084),(1343,1008923976355536948),(1344,15385116038861423263794),(1345,136354475982943),(1346,102762421323925919114084429),(1347,136903559970902),(1348,255045269911684715733108301849),(1349,6936876269129219419158338951774212),(1350,76171182108830290097987648),(1351,59153181378579817007988365777912774660),(1352,943348093036773333234071707696),(1353,14020534418892613722172),(1354,2576175524320657438197634274738180),(1355,3689691127900639641604),(1356,136904499495012),(1357,454917993022414852),(1358,2080894),(1359,1144039664039944292),(1360,55834228730646468823265333871926345736),(1361,1008923976489754678),(1362,1062191243502485005502473904153),(1363,38690312196107199178006553),(1364,1878071421746978869),(1365,1008923978503880793),(1366,8523364145386782736542),(1367,1085491219281576092),(1368,1387139475112869893),(1369,8855491107651666583633),(1370,77077839584549566758051999),(1371,633898146676441610717519790248),(1372,1071983719337189542),(1373,999917878961954969),(1374,114857324944356699347451996),(1375,1148536114761744543),(1376,6198790602642570936341),(1377,1008922878186553433),(1379,1135030265761988703),(1380,1144042955796766823),(1381,345766766378195438952734397630611098189844),(1382,115461271246280445213532254),(1383,115154907121677145612091424),(1384,1058456974851932327),(1385,1135023667215573056),(1386,8560329700476840362137),(1387,75264192528649149941842056),(1388,13134590746069744132137),(1389,8855491103255029473344),(1390,8855491123046238773348),(1391,945858734049574443185530126430),(1392,107598382910851810100584484),(1393,12544222869869724082196),(1394,9298185943824139460677),(1395,9372026982012914884704),(1396,864791196094103609),(1397,8412471985919421653016),(1398,116561118126144),(1399,139650863120447),(1400,76776087785532471916544086),(1401,9372026982009962094644),(1403,841868748213638504633485402194),(1404,1835104),(1405,107598788757237480561221673),(1406,1531292598688981012),(1407,1711438235534270524),(1408,16710795271),(1409,12617996332616766644249),(1410,767591741024725059042317991989),(1411,16710926343),(1412,1153061708312879287),(1413,8523395679932774727833),(1414,77380144655275690619691168),(1415,1148550412104114359),(1416,3121473),(1417,37783101318034369781219332),(1418,1040455223880638665),(1419,1445725857519599676),(1420,72846082666532455566549145),(1421,9372081002115880681535),(1422,15385116041060580737074),(1423,126458199982199),(1424,12618104419557713788935),(1425,1148550411634352311),(1426,1008923978503487577),(1427,89468922835185321613008903),(1428,1884262),(1429,12618536781614682906631),(1430,9298059801250782437461),(1431,14020102025496744173621),(1432,2393566998798442753975027784630297),(1433,125351037075500),(1434,1715923141249351754),(1435,9371999915327724838936),(1436,102763306790157804699557913),(1437,1535797850066878517),(1438,1080987068757188733),(1439,841875397453310374490657144852),(1440,139653413519479),(1441,1144052859924906113),(1442,1144046261780881533),(1443,1153061708111863998),(1444,9371954913422955495513),(1445,9187564039926101582008),(1448,871548477969045276132096270416),(1449,128658297356387),(1450,6288170956946972177938456861122598),(1451,8560329700476840427718),(1452,72846082657525255842046111),(1454,140202833617055),(1455,9445881520549642559681),(1456,9298167937128117272665),(1457,93091900179186579851739161),(1458,1121525515335098537),(1459,37783101282034712505131049),(1460,131950053417085),(1461,14093889002892973367383),(1462,316950433158352898087405191236),(1464,38884259807578374461026941875876757589),(1465,129758144225455),(1466,1135039063198040173),(1467,1711438235534458965),(1468,114852675792884724252024917),(1469,1148554809681125566),(1470,1080969472343269501),(1471,1148554809278210231),(1472,109411845445267746617811037),(1473,1720444883153985591),(1474,14363033683),(1475,1121527164602753222),(1476,1927605518277951541),(1478,963883583378350243),(1479,8412580081106571526193),(1480,93696104703966975753502742),(1481,75263602201309745218134169),(1482,954862087989067925),(1483,93696437024588977114882086),(1485,114852565035850291229499445),(1486,11363577188362450542617),(1487,14020097521898660569180),(1488,11363757335096324431908),(1489,12544348973408069525572),(1490,11437553347727542640678),(1491,1008928926440448191),(1492,139653413257335),(1493,8412580087704446599229),(1494,1135024768069632083),(1495,1144052859925168257),(1496,1135039062526656641),(1497,5152356033651507399389272109285502),(1498,93095774639526633083830374),(1501,9372026982006338330733),(1502,954855488368648232),(1503,114857250977249613687783448),(1504,1062978718233256111),(1505,1144052858851164289),(1506,114856808327471428929560668),(1507,105565196886077),(1508,1135043461646909569),(1510,114856808354486429624016988),(1511,113262516879511),(1512,819750801170038951),(1513,1148531167496429735),(1514,1135007170179334207),(1515,6715371503096636547109),(1516,954863185084186687),(1517,616562149537548458132774264968),(1518,76776087785532471916281910),(1520,7261394823392441142172082740789252),(1521,115460828308220207189311588),(1522,12987516704583108460561),(1523,9298240000213807407177),(1524,1387207645035118597),(1525,6937153601551189208745129422815314),(1526,594281947659014529408404734058),(1527,1866199586675567090989660689825800),(1528,11806492703664571351057),(1529,14020390286112351821916),(1530,1148557009912447166),(1531,14020088508102268690485),(1532,8486367065098930667583),(1533,9372081028500267327595),(1534,41875550200191549350810656906073210974),(1535,945856919258847435643568341086),(1536,12618036868861838139465),(1537,945855105870118013699806232670),(1538,7822230227551531991077),(1539,38884543796000839125383719275503370296),(1540,69955369931549787041542263820008620100),(1541,855785096552505515),(1542,8855464099249585627236),(1543,767592344971126032294111789128),(1544,8634085138374375383146),(1545,8265096218101628436561),(1546,8634103157169857601608),(1547,1414199006632255530),(1548,107599010113662765448470569),(1549,13208400238713586335751),(1551,12987084341976316444689),(1552,123157382692915),(1554,963886880704323638),(1556,1860051523867394101),(1557,76171182108830291574382678),(1558,76776087785532471916626016),(1559,8560329705424709935302),(1560,968380583385440407),(1561,1153061708312797359),(1562,6937153605783610439286903060283480),(1564,7969853728537095381128),(1565,1035953270701187124),(1566,6896573926458951659654898766200886),(1567,2576175530365655471155003118370820),(1568,6247507102536452345763377940152356),(1570,954846689859657801),(1571,1148554809076883639),(1572,138553499222109),(1573,172884213307436646005713292124200135344132),(1574,9372026978706796634212),(1576,4868347826211140056044284234530908),(1577,819738698890780713),(1578,292183471348527576355487383602),(1579,8560329705424709935299),(1580,4665518774183152000602024262205492),(1581,2393579379407761440904856046477362),(1582,102762421323924269041098777),(1583,6896583826352857292600909240991797),(1584,38388006895678801146454041),(1585,6896583833607150296257400872337490),(1586,309520676749022434631109582901),(1587,9187523507530461880503),(1589,1121523865665151129),(1590,102767328752392852764557418),(1591,9445854489604351402137),(1592,9445854489604955480217),(1593,9445854489604955381913),(1594,9371954912317873823828),(1595,316950433342793315026840731701),(1596,8855491114249071943764),(1597,1148554810351870127),(1598,1148554810351952047),(1599,1121528811856863385),(1600,6247546716616676226088411494522930),(1601,1135030265761734742),(1602,5050894465009030978569448900337857),(1603,9445854494552153727129),(1604,9445854480807251869865),(1605,9445854480807251943593),(1606,14056950462804281188405),(1607,943348999140648554870725746713),(1608,316950432383391463865967853588),(1609,8855491123049929744438),(1610,810740296265965623),(1611,9445854480257496047785),(1612,881485852154470803849300476000),(1613,5111736741455329036013125508055138),(1614,128649974612012),(1615,316941969976585269987894550553),(1616,72544035706055943324147736),(1617,1067478468093321378),(1618,76776087785532471916036120),(1619,1121528813467279513),(1620,8855491114250145751124),(1621,140201558548671),(1622,1026920782679015475),(1623,9372026982013183320164),(1624,8855491107653075984456),(1625,6247546722662781433034856553283644),(1626,8539186629631348411522394054107157),(1627,75264192573685146215563457),(1628,4868342865986804806501641170337845),(1629,1135035764259651683),(1630,127558852419759),(1631,1121520015763841193),(1632,127558852796623),(1633,6937113986865469013642232283578422),(1634,102762421301406270904246297),(1635,943348999731138044204811821097),(1636,14020646997888181706844),(1637,8486511185784699068518),(1638,15532721522146183782436),(1639,864790095777169465),(1640,1153061707843035311),(1641,1148554810352263390),(1642,8781713157804114108586),(1643,7464481391734346883939873338064937),(1644,9445881512852390150327),(1645,1053967665519763556),(1646,1135033562014990397),(1647,8855247872040303894580),(1648,89468923177520469366997009),(1649,841866934456118285616611524628),(1650,35560743560554982290906414365668974656),(1651,1866199586675567091001206031720456),(1652,881484038544362414430305001568),(1653,1157562006184059030),(1654,1080981570527879280),(1655,38690238400128653357367370),(1656,940911205944602473903192178752),(1657,8560329704325131124887),(1658,343044507321123569497897139252221639884884),(1659,75264524628598617181421737),(1661,841871770675851543798077947989),(1662,1711436585461653601),(1663,1148554809949479105),(1664,881484038544173226406745546806),(1665,594281344819665946943241633928),(1666,7822320290747986255896),(1667,1153061706232496310),(1668,1148531167496429742),(1670,762629099354133433325755711513),(1671,1152961089709998097),(1672,9187532492732100952104),(1673,8855473108651420229686),(1674,1891582220629090364),(1676,9187523507530461880501),(1678,11437801045707048001543),(1679,140202699579566),(1680,1071985917487841447),(1682,76171182108830290634858568),(1683,140202833862830),(1684,1071986469458247847),(1688,881485851933037804174460149812),(1691,9445818463007429484711),(1692,13355938164705535475807),(1694,4300346259356509863667746342436905),(1696,4300366067002634659007246870659126),(1697,4665518773577951130953172346634322),(1698,4665518769951173672109284822499400),(1699,4665518774182414040760486934003794),(1700,5152301560661451641107523209969746),(1702,117659958665270),(1704,59157542425974132920246357520013762613),(1705,1638472),(1706,841859679646551787600786137157),(1707,102767992835179506308415612),(1708,6896573926459320468402597370789941),(1709,1589841045595267132),(1710,1153061708514386127),(1711,569516497781226984204978028600),(1712,37887054738160271951242673962518724632),(1713,5192891137763953291644848660013215),(1714,594271671789475745816107458616),(1715,633897843965299307398567567519),(1716,56496814735195585735497526205970268213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ac0b384dd0cc5 0x18b434487390486 0x15fc10281a90ba2 0x1ce458988ea82cf) (w 0x17e40e741b18ba2 0x4940b381b10ce2 0x22b439b81650956 0x32b43b987a90faa)) (q (w 0x20b442282050352 0x59645885d10ad2 0x126401c8c731609 0x8fc39c8b8f0cfa) (w 0x5943be84d30f4a 0x17845d585d11036 0x20b442d8845040a 0x59650688b10ad2))) (q (q (w 0x48c5a989db02dd 0x1ea43ea88ad133e 0x21141028cad0ee6 0x22d45d5882d10b6) (w 0x48e409881b0ac6 0x124449c81bd19a5 0x8e43fb8c870246 0x341c44883e70b02)) (q (w 0x178401c83c3024a 0x32b442d882d006e 0x158c45a88450ad2 0x99c54c412382ca) (w 0x178409184030ad2 0x5941128c8882cb 0x31ec458888910de 0xfdc6938891115a)))) (q (q (q (w 0x4942de80ad16f6 0x48c20188af006e 0x7e2056c7f70bc2 0x2b420482270d06) (w 0x16ec09185e10b7a 0x101c2de40ad8bc2 0x4c2056c5e1015a 0x22d45ba80310ba2)) (q (w 0x2d4c21883df0ac6 0x149419681251162 0x100c42d80370a2e 0x15a441681c10bc2) (w 0x9c413989951a4e 0x2fda0b2c123015a 0x16e2099c5d10266 0x2b41388d2702ca))) (q (q (w 0x262056c5e10246 0x9bc4ca8d270bc2 0x349c220412384da 0x22420b2c0ad04da) (w 0xe345a987f7062e 0xcdc292812501ee 0x26540f981650f76 0x9bc1728d27108a)) (q (w 0x178412e826d04d6 0x2b42b4882d006e 0x204c122822e82cb 0x2c0c22e859d0fee) (w 0x1b2437d87331162 0x1b643128c7d032e 0xfdc69388ad16a6 0x224458f83e719b6))))) (q (q (q (q (w 0x16f45bd8cad108a 0xe41e18a0d024a 0x2b42b485e116fe 0x16ec0b289d9115e) (w 0x2d2056c5e102ca 0x21cc33a80350746 0x18bc65d843d0eee 0x217a05ac08316ea)) (q (w 0x32ec21e8bdb06ee 0x2d431783410a6a 0x76401b85e106ba 0x1df409f806916ea) (w 0x299444a40b5815a 0x16ea092c89b112e 0x125c05a41658bc2 0x101c29484770922))) (q (q (w 0xdd42f085b90812 0x76c0b285630b02 0x81c2ff8822816b 0xdd405a8c95041e) (w 0x2d609f81d90bc2 0x4920d4c20703b5 0x158c01c85b90e1e 0x59405a81a903b6)) (q (w 0x2d63be80ad0bc2 0x205c40785811465 0x12645ba880d1016 0x14a423b8491092e) (w 0x158c01c85bb0b72 0x1df405685e10ace 0x4d451940b5816a 0x20fc41e88491926)))) (q (q (q (w 0x11dc24884971082 0x16e4693852919a2 0x17842b380390b76 0x214a092c77d015a) (w 0x2d409241659a7a 0x30cc69340b5849e 0x190c45d41258b72 0x2364308819011a)) (q (w 0x5ba092c5e10249 0xa941cd89ab0d7e 0x21c444188ab1126 0x6a63d587750fae) (w 0x21546538727110d 0x1adc6008c451a86 0x6c621d8b890d9e 0x33c3938ca70681))) (q (q (w 0x1fca067cc0f10a6 0x1c9c5448341190e 0x215c420887d1a8e 0x1ce433d80cf0362) (w 0x6a421d862d0db2 0x2e1405680370bc2 0x237c3f940cf849a 0x1c9c51483408353)) (q (w 0x178425388df0c16 0x131c5e084d28363 0xf9c1ee859d05f2 0x1ce436781b11a86) (w 0x2b43168b890db6 0x6c6136824d170a 0x5bc10d88df133d 0x1f5c455889310ba)))))) (q (q (q (q (q (w 0x6c421d87ab0eea 0xfdc693826d019e 0x16e45c2824d04ba 0xe43c180310b76) (w 0x4942b3856303b6 0x178405680b5049e 0x6ac2e8823e816b 0x2d2067c80f112e)) (q (w 0x68c5e740b58ad2 0x5be2f085bc824b 0x2344cf84d71429 0x1dc29a408d978e) (w 0x19f431681d114be 0xe45c280ad0ce2 0x135c1a041b18382 0x6c439c859d039f))) (q (q (w 0xf7c04688df15d2 0x1e0c06c8bc7086a 0x1df42858275163e 0x2b401b85e10806) (w 0x15a405a816f0346 0x76c01c8567170a 0xd241a78006811b 0x10d4218872701b2)) (q (w 0x1ccc2ce83df15a6 0x2d4c2698bc70c4a 0xdc2f087830062 0x2d40b781a3015a) (w 0x159c5c285630ad2 0x2340ed81c10072 0x10f446f8816800f 0x19c431681b10eee)))) (q (q (q (w 0x2b42f0859d0e72 0x6c60e08039170a 0x231c19988df0619 0x158c2b4884d1136) (w 0x2f1c0d8421b83b6 0x2e142b485e10436 0x76c0e080390ace 0x6a20d8c56316ea)) (q (w 0x226c05280cf00ee 0x29ec42b884110fa 0xf7c0d88ced026a 0x3641398203086a) (w 0x125c5ba89950b1e 0x1c22c85110a4a 0xe401b85e1011a 0x2d40b781a304ba))) (q (q (w 0x1e0ed85630ace 0xf41fa831f05dd 0x1eec218893501ea 0x25540d189950692) (w 0x159c2b185bd16ba 0x1c2f080371916 0x6fc4244007816a 0x236378862d14ae)) (q (w 0x11f431783e7107d 0x1ce42ce88ab177a 0x2e145ba824d011a 0x76c5bf87830062) (w 0x178464585670ac6 0x146401c80ad006e 0x349c291852716a6 0x1952046c0b5000e))))) (q (q (q (q (w 0x2962cb859d07ce 0x2e145ba824d0e1a 0x158c0ed87830062 0x2d4c28c80390ace) (w 0x1c69385230a4e 0x2102003c08d016a 0x6fc100883d1282 0x2f1c1ef8976811b)) (q (w 0x364139843505ca 0x48c4ca8b5309a6 0xdc2f0851712e6 0x358a067c0b50346) (w 0x70409840f580b2 0x9344bb41238ba2 0x48c19283c505ca 0x134c21883df18a2))) (q (q (w 0x2654290832d16a6 0x16f40d180cf01ea 0x2d427d80370bc2 0xc43c181db000e) (w 0x33e01c8567170a 0x48e39983e70b39 0x48c490808d0c49 0x2dfc07b80a3070a)) (q (w 0x76c00384fb015a 0xe42b38b850062 0x68428c85b707ee 0x349c29184d316a6) (w 0x82a046c783016a 0xe12051c039170a 0x234149823307ce 0x1ce42ce80a516fe)))) (q (q (q (w 0x2d4c269824d0146 0x16dc2918519032e 0xc406783f71a4e 0x17842b381db0f06) (w 0xe60038039016a 0x2dec69380f51329 0xe428885270a4a 0x1c05a80370bc2)) (q (w 0x1d42003c5650ad2 0x214440f827b1622 0x233c46a8867116e 0xe62e188b0806f) (w 0x207a046cb8f1481 0x219c45b88cf06ee 0xddc40a40a391aa 0x31406586d2814b))) (q (q (w 0x1afc4c5837c815b 0x166422287390d92 0xfe42eb8865049a 0x21640c1839907c2) (w 0x15541ba8863000e 0x217442a855d0ab6 0x2d621e885f0876 0x155c526856702c9)) (q (w 0x20ec19588090516 0x7142d186970af6 0x2d0c0038b3c818b 0x5c42a040cb8b22) (w 0x33e1a1873b13e6 0x265207ac0cb1791 0x13fc39541238802 0xecc1db82c482cb))))))) (q (q (q (q (q (q (w 0x1b9c47e866e82df 0x5c639c873d0d7e 0x13120c1c24d1739 0x2fe40ba41978662) (w 0x1eac3eb8775108e 0x15a4579417590ba 0x28ec502810f0343 0x126440f88d515ce)) (q (w 0x32bc21e849710f6 0x233c56488c1091a 0x1d456541a39192 0x9fc3d689bd0216) (w 0x28c56c810f0dee 0x159c2b481db0b12 0x32bc034843d0346 0x12642468497103e))) (q (q (w 0x233c4648ac91182 0x13f446341a388ee 0x76a0d4c8bf119a 0x33f439c86f11832) (w 0x22b440a80070f66 0x129c23b84fd1182 0x127c24b81a90a06 0x1bc41aa81da8363)) (q (w 0x1c3d98cfd0e72 0x232445788b9102e 0x6a428184a70362 0xd0424f8b75092e) (w 0x21c427e88728363 0x1c2b38c9a8403 0x82e2818b531182 0x1ecc3a6856718f1)))) (q (q (q (w 0x13f456488af000e 0x2d4c10081a90416 0x281415180ce8353 0x173c1f18cfd16da) (w 0x6c40d48340819f 0x2b2446041a98aca 0x26643cf82fc8403 0x21bc4fb810d0356)) (q (w 0x1bc44f98a231332 0x6ac4d687390e76 0x6242ba8854821b 0x43442d8853087a) (w 0x6242ba888a821b 0x43445a8cbb10f2 0x2032086cbb116ea 0x204c21e874d0aea))) (q (q (w 0x436086881d1016 0x82e39c86f1151d 0x10f424a8a110546 0xfa4105827a8437) (w 0x1dc43e984770436 0x2044246889f0f4e 0x22a443688590932 0x6c424c8477021a)) (q (w 0x4365d881a9091a 0x55c105ca9113d9 0x21e426488368437 0x6ac10d822f916a) (w 0x208c21e8a708437 0x86c42d886510a6 0x8e61f188648437 0x86c11c83e3045d))))) (q (q (q (q (w 0x1d342b3880c8437 0x20744058813087a 0xddc415422f8436 0x22a4408889f10b2) (w 0x11dc1a0810d045e 0x12345ba84990362 0x331a086cbb10352 0x217c4518cfd0686)) (q (w 0x231c4578873102e 0x11dc5d8810d1186 0x12345ba84990362 0xddc0ed410d8352) (w 0x205c42f88c30473 0x90e0038caf118e 0x90c27f81a3006d 0x123408680070932))) (q (q (w 0x68201bc3410352 0xeba086c8cf15b2 0xea403a88030466 0x1e241f3836706de) (w 0x1a842b3888d0d56 0x21ec657810d0dea 0x43c2ba8af2821b 0x28ec5d98ae7140a)) (q (w 0x233c40f887b021a 0xdc0d8849900d2 0x6a42468caf087a 0x43427f8340821b) (w 0x168c3898506821b 0x68622c87db0f62 0x12bc47c8c1f1265 0x1cf435486e705c2)))) (q (q (q (w 0xd0c1f189ed0e72 0x29920d1c0350b9e 0x227c0ed8243842a 0x116423b81a3048f) (w 0x20aa127c007091a 0x91a121c89f0486 0x123412780070756 0x15a441341a18342)) (q (w 0x624502810f0ace 0x1b9c165424787c6 0x26b4440873d074a 0xf8c12387a90ace) (w 0x91e13c85cf0686 0x1674127c24d03b5 0x312464c89030e76 0x6841a082470ace))) (q (q (w 0x6a42468b750362 0x68601b810d000e 0x1ce43788ad903b5 0x21d4436886f19fa) (w 0x6a424681b10342 0x16e20d0c10d000e 0x303444f8cef07ee 0x6842ad843d0962)) (q (w 0x6a42468b7509f6 0xdc08685e3000e 0x204421e80ce8343 0x1f0c40c880b1026) (w 0x43400381a10eba 0x2dd424c81b108ee 0xdc13c81a9091a 0x33e2b3888a806f)))))) (q (q (q (q (q (w 0x2fec00388a90312 0x22d465d881d10f2 0x2dd424c81b1006e 0x232201bc1a9091a) (w 0x173c2e188a3000e 0xfec552873c821b 0x50a0c4c3e3173e 0x15a4654883107ce)) (q (w 0x22bc40b88730ace 0x68646488c3021a 0x241c4518a6f1109 0x4340d080070ace) (w 0x230c46388af10e6 0x123424c81b1006e 0x7c201bc5630352 0x6861ae8209037e))) (q (q (w 0xd7421e85810c5d 0x21ac60a883d104a 0x21d4439880b10de 0x6c61f08cfa8353) (w 0x21720f8cc791105 0x91e430885f09fa 0x134a133c5671951 0x1dc4b582758aca)) (q (w 0x32a41d3856915e6 0x4342d18b370ace 0x9ee27f8563118e 0x8c46888a9515b5) (w 0x231c3ec87790f5e 0xa8e27f88170ac6 0x1ebc54a832b1091 0xb2e03b87d90ef2)))) (q (q (q (w 0x163c65783b716e1 0x2b6c2f98cbf0aca 0xdc40b82a30596 0x228c2b188c70a06) (w 0x2cdc03b84ff04f6 0xa8e2b38ca90b46 0xf1c1db8565180d 0xa8c10a813f0ace)) (q (w 0x228c2d18b3715e6 0x154a165c4ff04f6 0x165408787390ce2 0x8845ba8caf1092) (w 0x17cc165858f0aca 0x158c463810d006e 0x13fc13d88a3166e 0x2bcc15185671952))) (q (q (w 0x159456e427b8b46 0xa8c13d8adb06ee 0x2bcc27f8563118e 0x158c46383e70b46) (w 0x15a42b38ca909fe 0x228c65f8bfe84f7 0xffc0bf81ff16e2 0x1154158873307ce)) (q (w 0x15945ba8caf08da 0xdc27d88950656 0x231c08685030b46 0xa8e1af84ff0ac6) (w 0x15453789191145 0x32bc4ca83e70252 0x25bc65882c908de 0xefc2f68ad50aca))))) (q (q (q (q (w 0xdc27d82a311ba 0x231c08685030b46 0xa8e13d84ff0ac6 0x27042b28a6f195d) (w 0x2c456d8c6b15ce 0x17b457988491962 0xdc27d85690516 0x231c08685030b46)) (q (w 0xd7c13d80a70ac6 0x2c627f82a3102e 0x15e40ed81c517d9 0xa8c08680b1112a) (w 0x99c27f8563118e 0xfe464f40b18682 0x99e2f18b08821b 0x16fc13dc3f7084d))) (q (q (w 0xa14144825d0a66 0x184c27d825301ca 0x84c39e873f0dce 0xa26418885f13ea) (w 0xa8e4fa8bf7120d 0x3192165c3e30f65 0x15940ed803116a6 0x159c0f8835b048e)) (q (w 0xd0410080070f66 0x2d4c31642478162 0xb942b280310e72 0x91c2b48267179a) (w 0x13ec2b381f106b6 0x1c3d985cf0596 0x1e0c1a080b10402 0x228c483828883e3)))) (q (q (q (w 0x231a100c7fb1822 0x1c2b482010ac6 0x8061a080b11192 0x231c48388b30e3d) (w 0x8b440b88310ac6 0x1c100828b046a 0xd0405888c910be 0x122c02e420183e2)) (q (w 0x294441e81ab0e76 0x335a02ec25f100e 0x6ac09982830d2a 0x2f1c02e892b0996) (w 0x7c42f6828b0406 0x2ec4116823509f6 0x8041a084cb000e 0x210c51a881080bb))) (q (q (w 0x80c1a084cb00ba 0x8d40f8828b0402 0x283202ec0071762 0x21e441b881d0992) (w 0x8041a0805d1152 0x7c42f68235045a 0x86a02ec00709f6 0x2024265848b0aca)) (q (w 0x174432885910a6 0x8041a080071762 0x7c42f68235045a 0x1594051405d89f6) (w 0x8d4058805d1072 0x262202ec563045a 0x28c0ed413380ee 0x158c2fd80a38aca)))))))) (q (q (q (q (q (q (q (w 0xaaa10dc5670162 0x16546ab422d8996 0x1bd448186a10e76 0x340c30342479892) (w 0x33a411782c30776 0x13ec01e8237012e 0x8040f88341006e 0x159c2b48b75048e)) (q (w 0x158c10d80071762 0x2534303409780ba 0x304c07288d2845f 0x2b0c44587f110aa) (w 0x1ce42ca85d4846f 0x2ec415c86bf0dc2 0x8dc1ad8d688507 0x8bc69882831932))) (q (q (w 0x13ec5ba8247012e 0x17410081f10682 0x158c2b38c491762 0x15942b4821b000e) (w 0x31b46a8823680bb 0x25e12382831932 0x158c2c285b91765 0x237405883b70712)) (q (w 0x17b401b846d0ace 0x2432100c1f109f6 0xb241c785bf01ba 0x2dd404b421b88da) (w 0x2b406340979892 0x33cc0968069012e 0xd04003821b1a3e 0xb242f6846f0ace)))) (q (q (q (w 0x158c2b484fb08da 0x163c2e081f103b6 0x17602e80370402 0x2354001873917ed) (w 0x174464886710f6 0x13ec2f6856303b6 0x7c42b383410162 0xe244aa40038aca)) (q (w 0x2ecc2f1858f08da 0x159427d88dd0162 0x7c42b380030ac6 0xedc2c7405d806e) (w 0x13ec49f805d0be6 0x17600181f1006e 0x214441c8259103d 0x32bc43d8803111a))) (q (q (w 0x159405880070ace 0x88452682310452 0x7c4001805d0466 0x2b60d18242812f) (w 0x1fd43fb8b670fd1 0x24b4347862b015a 0xd04561856303a6 0x183c114820308b2)) (q (w 0x8cc52685650462 0x25c0f8800300ba 0xcd450c40038ace 0x16ec29485b880bb) (w 0x2ecc056c5e3012f 0xdc27d85630aca 0x4b62b381f10162 0x27cc1ee84ad0c51))))) (q (q (q (q (w 0x23e437086e50dae 0x2e1444e8a6905c6 0xd0443d881f0916 0x4b42e688c90006) (w 0x1ba20d1cae70162 0x24dc24782b11472 0x25c437188b70d96 0x68c53482e311f2)) (q (w 0x17340f884fb111a 0xe7c1a08343025a 0x21ec5738003113a 0x1a6a0d1c5670162) (w 0x74e2988627099e 0xbec37886e7059a 0x2de434287390e7a 0x21e450483f90996))) (q (q (w 0x1f34434886b1016 0x82a100c8730f3e 0x12b437c420b8996 0x1b9436b89f307ba) (w 0x226c56386bd0dc2 0xd0c0d5848b0416 0x2de44ee86bc8417 0x82c406880f103a)) (q (w 0x1594457420b9892 0x82c44288c71416 0x8066248aab0402 0xfe44e289dd13d9) (w 0x217c42b885310ca 0x239a100cc490402 0x228c43f8a090aca 0x2ec462482011152)))) (q (q (q (w 0xcac5558b850682 0x7c4001812d0ace 0x6843fa42018ac6 0x68644788431056) (w 0x175c0708d070821 0x2a2a105ca1917ea 0x16044d287390d96 0x25c4067422987f2)) (q (w 0x282c44840cf916a 0x8be435889b10fa 0x23e43b482291079 0x1cf437886e71932) (w 0x8de22c85950e72 0x22a443c8be7019d 0x31245ba822f046e 0x159c2b28b851556))) (q (q (w 0x68c100820b1762 0x7c41a084fb025a 0x2b1c50e40cf8006 0x32ec2c081bf0562) (w 0x21342368b8516c2 0x159c2b1856503b6 0x28640de8bf4825b 0x1b2415c89aa8347)) (q (w 0xc09642018dd2 0x4b627d803703e2 0x2072105c0b114e9 0x76c1958a0d0ece) (w 0x99c2b188c710ca 0xd0427d812d0416 0x1c842df412d83e2 0x164c111858704e6)))))) (q (q (q (q (q (w 0xdc27d820b812e 0x2c405180cf03e2 0x28e09682790b22 0x8de5c28b490451) (w 0x2114457858108c1 0x8a2121c9fd195a 0x159412142298732 0xd0409685d10006)) (q (w 0x15a409683410472 0x15945ba42398146 0x4b42c882390487 0x27c265823e8473) (w 0x8e441588a31086 0x17440d580a30ad2 0x118204fc12d0682 0x16042b48805037e))) (q (q (w 0x28e1fc84cb0ba2 0x2044051820b100d 0x13ec04f8817103e 0x7c41a080b1006e) (w 0x202204fc12d019e 0x28e27d881f015a 0xd743b2822910a9 0x173c0e184608453)) (q (w 0x20ea11cc3f90b02 0x217a11fc851015a 0x8fc11c88c9015a 0x7c4058803709f6) (w 0x8e61a0812d013e 0x29a4166830f03a5 0x28243f287bd05a2 0x1cf437886e70b9e)))) (q (q (q (w 0x2af44468b490e72 0x159c5c2820b011e 0x23e2e7859109f6 0x23c464826710bd) (w 0x27c05184fb0472 0x7c400180cf025a 0x23e01b80b10682 0x2162051c5910485)) (q (w 0x28c0478ae7015a 0x7c401b84fb013e 0x89451f408f825a 0xcec17b409f9406) (w 0xb341e5803b053e 0x20fc61e83991356 0x160468e88e283a7 0x8145f887390cfa))) (q (q (w 0xa8c39f861304a6 0x6fc1028be90b9e 0x1afc33886e703a6 0x71415187390e7a) (w 0xb145c2809f0b9e 0x20ea0e9c1db0ace 0xb4422c80a30452 0xd040968af90b9e)) (q (w 0x23c04f84fb015a 0x74c01b81f1019e 0x4b400183410ace 0x7c4067808f15f2) (w 0x159c11b40a3806e 0x173c168800308b2 0x2eec3c3834115f2 0x4b4047832b10a2))))) (q (q (q (q (w 0x28c05881f1019e 0x94c12f8172811f 0xf8c2e780a39052 0x15a4106888f01ca) (w 0x1c92096c8570fe6 0x1f8c09482bd0116 0x76c0c2846d0446 0xf2c11a803b12de)) (q (w 0x7c401b84fb025a 0xf8c1a085cf019e 0xc0478857111e 0x4b4155880e825b) (w 0x173c44a84cb10ae 0x23c44783e30682 0x82c420412d8006 0xdc27d80ad025a))) (q (q (w 0x2c444e80cf03e2 0x23c543808f0006 0x1c54e408f8006 0x4ca047c0b1011e) (w 0x254c2d540cf8752 0x15ec2e1826317ee 0x15942b382ac825b 0xbdc14b804d0267)) (q (w 0x128c1e3803d0c42 0x16ba026c34f0bde 0x5ce27d8aef133e 0x74e027832301f1) (w 0x15c55b81731a91 0x2ea41fb8b85082e 0x2654568816882e7 0x5cc15d840500e6)))) (q (q (q (w 0x12c07c811f09ee 0x158c003879907ea 0x2f42b3822718e2 0xba421b83350176) (w 0x2fc21c81d30aca 0xf1c2c7804d0d3e 0x2f625185ef069e 0xfd402584f701f1)) (q (w 0x2f43828ab70a12 0x2fc21c856503a6 0x163c1a785630d3e 0x1341e384a30bde) (w 0x1eec55b40bd8ace 0xe4421b817300b6 0xa5c31080bb017e 0x1c2b28021001a))) (q (q (w 0x1341138c71069e 0xf1c25185ef0b1e 0xab2006c0bd0ace 0x265414b81e909de) (w 0x3bc0798a630c42 0x3430a8431017e 0x128c2f7858f069e 0x2f42b3804d078e)) (q (w 0x13c19080f8801b 0x17bc1a780bd001a 0xa5c099400d8946 0x1361e382f705ea) (w 0x14fa025c04b07e9 0xbac034407d80fa 0x3540688439075e 0xa4412d818700a2))))))) (q (q (q (q (q (q (w 0x31ac11980f70526 0xbdc0108b5880a3 0x32dc01e85f5057a 0x341a78c7f0aca) (w 0x2462010c497078e 0x131c2ce40bb8126 0x2fe1268c90817b 0x35667e8ccd0e71)) (q (w 0xa7c21182ed0dd1 0x2a9a07cca2f0732 0x222c44d8801073a 0xf1c68c4133909e) (w 0x222c67e888082d3 0x1d1c35f836b19c6 0x31245c287450e6a 0x61e1fd8c2c82e7))) (q (q (w 0x22420e9c3ff15e1 0x69c3fb88451606 0x16a44c185aa834f 0x215c1ff860a83e3) (w 0x8a61e580f88417 0x4609b801103f5 0x12a09bc6510229 0x111c08a404b809e)) (q (w 0x8e619587c6846f 0x1f0452381830f86 0x9340e0849118d6 0x1f6c22d87cb03ba) (w 0x1d0400387e50b86 0x6e20c1c73507ce 0x1d642bb86d90876 0x70400387e50306)))) (q (q (q (w 0x60e1ad80450086 0x31fc3e68a270371 0x174c1a087c10f96 0x60c3e985cf11b6) (w 0xf9c3a082b906b6 0x6e20c1c7dd0e6a 0x1c3e9423f8226 0x173c2e182438fca)) (q (w 0x96e2b387dc848f 0x60e0c1825f8f9e 0xd043118727026d 0x7440ea8211002e) (w 0xd445fb80e8802f 0x4542e381c5027e 0x84c0d2807a81d3 0xd0439380e913aa))) (q (q (w 0x187c32886670c6a 0x93400b80150c46 0x171c325818303ba 0x24241888c170382) (w 0x1cd422d868704c2 0x8442b28812802f 0x3a66538c4880f7 0x1ec07485651901)) (q (w 0x9342c881c106be 0x116c1e1827903ba 0x9d203dc0170e6a 0x188c38584e50956) (w 0x60c0ee807b1562 0xc440e085c70c96 0x116c34382611212 0x1ee00b852d0e6a))))) (q (q (q (q (w 0x15242f785671891 0x18dc2608cd50626 0x3a62c884910a12 0x220c1e985771501) (w 0x134c55480e90ace 0x58c00b807b0886 0x98422d84c7182e 0x1cd40e085c71212)) (q (w 0xadc3f840178d0e 0x81c10a8075107e 0x301440689d503aa 0x1d0463a83b712ea) (w 0x7141ad888707a6 0x77439a824d0382 0x1b64576807b970a 0x70408985770876))) (q (q (w 0x23d2074c0170b46 0x4de27084e30306 0x1eac45581a58b3a 0x9342c880e90eea) (w 0x81c52740e98e6a 0x329c0348813075e 0x2e743fb823318fe 0x1d41cd8afc83ab)) (q (w 0xf2428a810b1122 0x204c0348a470fee 0x8845a5886f085e 0xae40e281d5108a) (w 0x227c42d810b83ba 0x75612681c10aca 0x2bfc2e185c50682 0xf0c00b8735049a)))) (q (q (q (w 0x170c2b840e981d2 0x93463584910682 0x2bfc085803884c3 0x69201cc7351102) (w 0x221c3bd87b107ce 0xdca085c735049a 0x25243cc41a58b86 0x142431b8103098a)) (q (w 0x15e436c843d0c56 0x163c1cb83b70212 0x42c5a58491085e 0x159401c81a500f6) (w 0x17cc12681c1038a 0x1cd407485a304c2 0x1ddc5608c0480f7 0x7040e88923038a))) (q (q (w 0x159401c4103849a 0x1ec10182310206 0x1cd412681c104c2 0x75201cc0e903ba) (w 0x2d143d38771026e 0x16743a085c518ea 0x9342c880391892 0xe600b85a30e6a)) (q (w 0x5c3b2879b026d 0x1d0420c80cb03aa 0x2b4c67888550b3a 0x9342c881c50072) (w 0xe600b85a30e6a 0x214c42b8cc50fd9 0x1ee1e383b70792 0x32e1f585c50e81)))))) (q (q (q (q (q (w 0x1f9a01cc5670071 0x71410788070412 0x22842e788ba81d3 0x218453688a48207) (w 0x225c2e7888e8217 0x69666081bc826f 0x10440b183310981 0x16ec12e80e1182e)) (q (w 0x7460e78c0c81c3 0x97460b8163097d 0x17040e8850b0b76 0x16743a084c709a6) (w 0x9342c880071892 0x2a742b286870e6a 0x3842dc40398072 0x5e4327823681c3))) (q (q (w 0x216c536889e82f3 0xe2085c10b09ae 0x299c2cc41d18ace 0x7560e88735049a) (w 0x7443468d5d01c1 0x142c2dd86870a16 0x164446889bf0b82 0x7541f1859d098e)) (q (w 0x38639a824d03a2 0x60c07086011189 0xf8c2ce877f0f6a 0x229c39a824d03a2) (w 0xf9c44040e183a2 0x16e41368d26841f 0x2e3409c42378b76 0x11b41a5834f197a)))) (q (q (q (w 0x9862a4854b08de 0x99e0e8818314ed 0x8da13ac43b1121 0x12211bc5e70a36) (w 0x40408e42898612 0x1294302856902c2 0x47611885f1036e 0x1f7214bca591135)) (q (w 0x8dc3e942ab891a 0xac40ef42378fca 0x1c5c16e814d0a76 0x1bdc37781cd0cc2) (w 0x135c15284d10dea 0x1f6c3e687e10f9e 0x125c2b18567021e 0x18403381db0922))) (q (q (w 0x1f740efc47700ca 0x11402182ab1666 0xab62b187dc8557 0x1f7215bc1d10e2d) (w 0xadc29d42bb8aca 0x121c3ee846f09f6 0xaac032806709ae 0x11ca15bc2ad0fc2)) (q (w 0xadc3ed850919aa 0x47c080804f031a 0x46415d8b330236 0xaac09f80450086) (w 0xaac1d641018f8a 0x1f0463f87cc8233 0x85424487cb0fba 0x1840a4814d0422))))) (q (q (q (q (w 0x196208dc10f00ca 0x464090811b0306 0x4663e282ad0fc2 0x18dc25e83150f31) (w 0x4643ea84e708ae 0x40608082ab0a12 0x1f1408cc1830e2d 0x3d208dc2ad0fc2)) (q (w 0x15042e185cf046e 0x2ccc26b84870236 0x10c08087db0576 0x1f84032804500ce) (w 0x15a43ee4101855a 0x1f742b481008237 0xff40b787d08203 0x1f4c3f28be5183e))) (q (q (w 0x159430d411f872e 0x2c5c5f84149808a 0x174c2e38242829b 0x94c108814d02df) (w 0x2dc0c18640831b 0x1f343e780770752 0x31ac01085670f82 0x60e248806100c6)) (q (w 0x1f9411bc511012d 0x17040c187d30b8a 0x90e12387db0922 0x2c8c3e985c50fc9) (w 0x163c3e387c10792 0x90c1018207042a 0x170412387db0922 0x49c60f4243827e)))) (q (q (q (w 0xb5c093c39907d6 0x31ac0ef81b88557 0xa2c3e882ab0fa6 0x81c10a87c70f82) (w 0x77e0c687cb0486 0x1c643788ad90371 0x60c3ed808f0a7a 0x90c09f806500ce)) (q (w 0x5240ef818d0f96 0x10c0228101193a 0x1f2c12182aa8307 0x11464e8149031a) (w 0x60c3e981010086 0x14f2155c7d10f8a 0x19c3ed808f0232 0x6343e5824300ca))) (q (q (w 0x19142ca41198202 0x2b0c03b83eb016e 0x159c52687c10f9e 0x46424885f10eb6) (w 0x77c0c187d30556 0x5240c687cb0486 0x11464e806100c6 0x40408d87c50086)) (q (w 0x4062b187e0816f 0x338205bc7dd016e 0x196c2b28b3308fa 0x8441298bf10d26) (w 0x2dc3ac813f038a 0x76c0b78043008a 0xdbc03a83ae8233 0xe9411986a10fa6))))))))) (q (q (q (q (q (q (q (q (w 0x1e2c03487c10dea 0xb4415289f1123e 0x10ec23e810f027e 0x10c02280b70eb2) (w 0x154c11087c68237 0x19641cb81dd1402 0x85403b8ce117de 0x46c3e68c7f0f82)) (q (w 0x43c23e835b07ce 0x15a42b38b330f9e 0x4643e5856503b6 0x1d6409f806100c6) (w 0x4660218045016e 0x135c0b5837b0a81 0x12040328067021e 0x10c02280b70eb2))) (q (q (w 0x4643ed82470372 0x1f6280807c816f 0x2de08080b703b5 0x339a08cc5690f89) (w 0x1f3c1ad83e1074e 0x1f7208dc06100c6 0x2b3c2cc40b7816e 0x18c03383fb07c6)) (q (w 0x1f1c104811a8293 0xb4404f85671a1e 0x1f143f280070fa6 0x2dc3e184990ad2) (w 0x174c080411b8fba 0x91c3ed416b8fba 0x158c05687e10a22 0x1f0c24c816b0f96)))) (q (q (q (w 0x1f7400387d3016e 0x1f6c5308c9c82d7 0xe5c3e687cf054a 0x1f8462485110a36) (w 0x163c08d85671666 0x178c2b28563015a 0x126402280430462 0x1f7400380b70f86)) (q (w 0x26b208dc7e502d6 0x132c29e87170e6a 0x10c27d851b193a 0x1f4c032804500ce) (w 0x60e0b587dd000e 0x10ac37087351991 0x5ac0318067074a 0xf8c12d87cf0236))) (q (q (w 0x1f743f280070fa6 0x49c26b81b88237 0x46c3e6893f0fa2 0x12640c1825b0f9e) (w 0x1f4c0b580b70f86 0x1f6c3ee87e5000e 0x49e2ef82368237 0x2dc3e184990236)) (q (w 0x1f7408087e50fba 0x1f1412981488237 0xab43f087dd0ad2 0x29bc3e6416b8236) (w 0x25d459987db11d2 0xfac02280430aca 0x5ac3e585670f9e 0x1f7405b87c30932))))) (q (q (q (q (w 0x2cca0b5c2ad0fc2 0x10c2b281db18ba 0x1afc0c1c7dd008a 0xeec37187c10f9a) (w 0xfac0b5811f077e 0x1f7420c85670f9e 0x46c15687e10b46 0xea44b08182823f)) (q (w 0x18403180770412 0x94c102814c80c3 0x31ac3ed87cb09ae 0x1f7405b87c3194e) (w 0x1f0403087cc829b 0x1594599814d05b2 0xab43f080450086 0x15a43e2832b0f8e))) (q (q (w 0x1f0c24c811f0fa6 0x1f841f387dd016e 0x1863ee82d7055a 0x81414280170d21) (w 0x1f843ee806304c6 0x296200bc11b055a 0x1b8c27d86cb1492 0x1f4c1cc82cd124a)) (q (w 0xffc36387c118d6 0x1264031806707ce 0x15e405b87c30fba 0x1f2c15687e10236) (w 0x1f3c03087d1002e 0x1f7411c87dd0ace 0x1f7408c80b70f86 0x1f4c2e28100802f)))) (q (q (q (w 0x18600b811b0fba 0x1f2c3ed856519ed 0xab43f0816f048e 0x1f0c00b856900c2) (w 0x1f1200bc7dd016e 0x1f544bd811700ee 0x117c15983e707fe 0x1f3c3e88b4102c2)) (q (w 0x1f943e087cd007e 0x31cc65f834d076e 0x11400b8759000e 0x129411885c10086) (w 0x1f6c4ba8397036e 0x1f0c0b787cb048e 0x343a030c7dd016e 0x1f3c3e384b70daa))) (q (q (w 0x1f442b3821d07f2 0x2d7c1f187c51666 0x17143f285690aca 0x1f2c3ed80610fa6) (w 0x2dc3e1816f048e 0x11400b87590fba 0x1f7408085c10086 0x5c11f875880c3)) (q (w 0x4063ee8043008a 0xeec2b2803f0239 0x12944ba85f10eb6 0x1f0c3ee81010fb6) (w 0x40615687e1016e 0x2ccc08bc1130fb5 0x4041db856512ea 0x2dc3e182ad0fc2)))))) (q (q (q (q (q (w 0x10c02280170eb2 0xda41b141018fba 0xa941f0835b074a 0x1f3423d85670f9e) (w 0x178c3e98b331486 0x4043f280070aca 0x1f7405b87c30462 0x10c02280170eb2)) (q (w 0xe940098a268203 0x18405b806707c2 0x11400b875908f6 0x1f82009c2a50086) (w 0x12942b187db0226 0x1c1db87e50b1e 0x2ccc3e780130fa6 0x290c2b285670f9a))) (q (q (w 0x5c3ac80b70f86 0x1f2c3ee8043008a 0x44c59940138202 0x1f943f087db0aca) (w 0x1d6400385eb0bde 0x1f740218045002e 0x9ec02041198026 0x1cf43f286e70bbe)) (q (w 0x1f841298a2d0292 0x18c033856303b6 0x4c08087cb00c2 0x1f7408c87d307c2) (w 0x251c3f040138f9e 0x307c37085630e6a 0xf8400987cd074a 0x1f2c03087dd0f9e)))) (q (q (q (w 0x159c08c87d30202 0x1dc21040138fba 0x1f043e385670f9e 0x8ac11a82250f8a) (w 0x18c08087cb0026 0x1843ee80b70f86 0x3fe3c280fe8027 0x1d64032806700f9)) (q (w 0x1840218045002e 0x1963ed80130fa2 0x15a42f185df01fd 0x1b8c3e68d0f0d96) (w 0xfe41cc82cd13d2 0x18c03380070fa6 0x4c3e8857d00c2 0x8d402180450eb2))) (q (q (w 0x5c1f380b70f86 0x1f3c15687e10fba 0x1ba203ec7c104b6 0xf2c01d8ba3136e) (w 0x1f3435f86cb094e 0xe6416689e90dc6 0x2dc3e1806300ce 0x1143ac857d00c2)) (q (w 0xab43f083e70086 0x1f43f283ff0f9e 0x1f7400b87c104b6 0x1f6a07fc0130fa2) (w 0x3fc3e98ca7047e 0x1f0c3e0807d0fca 0x5c3ac87dd016e 0xab43f08043008a))))) (q (q (q (q (w 0x98c68c87ca80fb 0x20c36385d90f8a 0x1f7400387e500c2 0x1f400987d1073a) (w 0x2ccc2f7811681ff 0x1f1c11285650b1e 0x1d6405b87c301fe 0x1f840218045002e)) (q (w 0x1f7400387e5055a 0x11dc252806481ff 0x1963ee80b70f86 0x1f9403280ff05ad) (w 0x97a032c7dd000e 0xab43f0806507ce 0x1dc2b987c480cb 0xacc394897b0faa))) (q (q (w 0xf1c3e787cd07ce 0xffc03283970782 0x15f43ee80070fca 0x5c3ac80130fa2) (w 0xab43f08043008a 0xee40ed401780fa 0x1b8c35f85670f9e 0x1f4c1fc83e3084e)) (q (w 0x1f740318067002e 0x1f8400987d100c2 0x2a12009c07d055a 0x5e42a9401787de) (w 0x1b1426e862504fe 0x2ebc57e896b0d76 0x15ec2d187711152 0x4c43f835b114a)))) (q (q (q (w 0xb601d802c8087 0x86a022cd1f1615 0x146c68f84290b0a 0x18e1d08a5480c3) (w 0x176236805d0345 0x2c92031c3f900c5 0x15a43f48a530ace 0x1fac40083f90b02)) (q (w 0x1743f687f30fea 0x11b41588b6500c2 0x126428d80ad12ce 0x15a40514065800e) (w 0xf8c08680e5041a 0x19424c8b6500c2 0x2e440ea867a80cf 0x20c2c085691056))) (q (q (w 0x1841068067111e 0x146c237812116ca 0x19e03280070932 0x216442b80630155) (w 0x11b4158800700ce 0x2b423780610242 0x19424c851b16ca 0x2694263802280c7)) (q (w 0x1cd436b83dd05f2 0x3941d084250dc2 0x20ec421884107c6 0x1840318d4d1546) (w 0x146c056896716ca 0x8e03280070932 0x213c1ae83a10c65 0x226c4548865158e))))))) (q (q (q (q (q (q (w 0x18400380650046 0x1745b280ad12ce 0xed2011c4990a36 0x146c4b380ad0b82) (w 0x177c04b40638932 0x21dc597803280cb 0x1b2c39a81e70dc6 0x2112033c6c90d9a)) (q (w 0x160441f807d82a6 0x19e033837c8107 0x222c2c08ae50401 0x312444d8ac7109e) (w 0x33f443740a39556 0x239c39a86e3138a 0xdf410086c90d96 0x27f44d080b4816f))) (q (q (w 0x20c31680671546 0x74411787390cf6 0x312455580a3178a 0x19e0e08b85000e) (w 0xb400f8ca3097d 0x15940ed856900ce 0x159c11a80650682 0x18402e80630046)) (q (w 0x11bc15881210252 0x146c056896708da 0x7e5b28499000e 0x12fc5c9806d0a8d) (w 0x17dc02f86dd0532 0x22c1ab80eb01de 0x159400f846f0252 0x1d8c46f85670ac6)))) (q (q (q (w 0x8d41e5849916ca 0x11ac14740238076 0xaf416080230a12 0x8e11a84990076) (w 0x24c2c789190bed 0x2602016c563077e 0x5642ca405d975a 0x2b4c393820e80c3)) (q (w 0x2cb4445406380c2 0x1cd403182971136 0x7c43a387450d96 0xd044ca802d1472) (w 0x13ec284851d1686 0x15a40ed8565153a 0x19615885630ace 0x270a016c02d1559))) (q (q (w 0x213c44d81bf040a 0x76c2b2806310ca 0x19e2b185670ad2 0xa9424286270359) (w 0x20f4036c39b0542 0x2104612883f108a 0x22e00987970ec2 0x216c429835900d9)) (q (w 0x1e6c3b2885710aa 0x1b6009808b172e 0x19f40368b1b16a9 0x19c39c86f10d7e) (w 0x2d0c1a0802d1472 0x159c0ed8565153a 0x7440ed402d8ac6 0x2e5c5518cc280db))))) (q (q (q (q (w 0x76c036867b0d92 0xfac100406d8ace 0x214c42c82a507fa 0x1b442b885510b6) (w 0x2a7451c8aab00ba 0x1762b185670aca 0x55402f84e90f31 0x36c03980c7003a)) (q (w 0x2ab41df8093071e 0xb4653805d11ba 0x19423781210252 0x2d9424c82350046) (w 0x8e158832b003e 0x1cc03a81c1017d 0x159c624867703b6 0x24645e1856915d2))) (q (q (w 0xeb4094856300aa 0x2654195801f0932 0x1dc4af402d96ca 0x1cf40b886e70cde) (w 0x2d0c624867700c2 0x159454e805d9586 0xd0424c895903b6 0x7c2b185690ace)) (q (w 0x161c0c2405f8656 0x15406b812900fe 0x17c20283b71232 0x25644ca803f005a) (w 0x2d9424c82c70592 0x7443a2402d8046 0x2d0c51c813303e2 0x1d8462587ea80ab)))) (q (q (q (w 0x297c5d28d1d1076 0x17e00981d10cf6 0x200444581951135 0x70402f8865109e) (w 0x17e0908a3915de 0x2a7402a84fb08de 0x17c1d6405595d2 0x8c574802d00aa)) (q (w 0x15a40ed8a9d0932 0x158c00f85670656 0x1d1439a80668047 0x2d0c54e8a3903e2) (w 0x7c2b186370682 0x13ec23881210656 0xb624c802308da 0x2d5c1db83bf00b9))) (q (q (w 0xd0428e802d12b2 0x1264011863708da 0x15a40ed8565153a 0x158c00f85670656) (w 0xb610486b28047 0x2efc5498bd5109e 0x23cc41e40558382 0x19f437387550fd6)) (q (w 0x312402a87390e7a 0x76c0ae88a480bb 0x155c61e405f8ace 0x7fc1fb88ef0b52) (w 0x1ce439983950d7e 0x312402e80550102 0x213c016880080ab 0x70402a824d17aa)))))) (q (q (q (q (q (w 0x16a42cc88ca805b 0x1aec35f81ff0e72 0x2ebc016805e80ab 0x13ec28e8b57076e) (w 0x18dc238846d0242 0xcac2b481db153a 0x25642b1801f0ace 0x35a4631402d8932)) (q (w 0x33d202ecc4906b6 0x159444583c309ae 0x10a030c5670ac6 0x1dc4ad83fb037e) (w 0x19e03e884e80cb 0x11c68e81770d85 0x8245ce85530086 0x194033857b037e))) (q (q (w 0x9fc370895f00ee 0x1aec36282b911e2 0x3124561835b00ba 0xf0c26b81888087) (w 0x1fc4445887f10d2 0x4fc5d7805f0086 0x158c2b381db0aca 0xedc2f9807e8087)) (q (w 0x10e02180f1080a 0x2572023c42f0239 0x227c2bd826509ae 0xafa032c8431152) (w 0x11c021406d8502 0xfc01682c9132a 0x159400f8a9d16ca 0x2564011832b0ad2)))) (q (q (q (w 0x6040c7402d8932 0x4a40aa801d051a 0x279a00ec4fb08de 0xdbc4738ae50e62) (w 0x1b42d4404380aa 0x9343988a0d10f2 0x1841ad804300ca 0xfdc0de8075003a)) (q (w 0x3b41c780c70186 0xb2462489950126 0x17c56a82b1058e 0x31ac1df85c10be2) (w 0x12644ac802d0eb6 0x76c2b28a9d16ca 0x7c2b3832b0ad2 0x7601182310ac6))) (q (q (w 0x166412b80e7045d 0x29c1a0801911ce 0x21dc02e8a2b005e 0x1d2c35f87350dce) (w 0x31242d487470e8a 0x2ebc5558b8514d2 0x23bc55185a8805b 0x76c2b2802c805f)) (q (w 0xb62b185671472 0x222c44d89631151 0x1b2c66181d104ca 0x76c54e87470e8a) (w 0x7c1958a390ac6 0x10e2b3801d1556 0x16b40ed81d117a9 0x13ec23682b10086))))) (q (q (q (q (w 0x12640118279005a 0x2a74195801d1472 0x1562b1801f175e 0x10c02a86c91495) (w 0x2ebc2b38aab1472 0x13ec23682b10ac6 0x8c13c801d005a 0x126400f8a9d0656)) (q (w 0xb600e801f14d2 0x1b1c3fb8a0b0fdd 0x8ba021c3e700ce 0x2e141a0804307ce) (w 0x20fc5ec863a8087 0x10c33d87f110fa 0x159454e8a1f04ce 0x158c2b3856903b6))) (q (q (w 0x7c195801d1472 0x17cc2c7839718d6 0x12640118231005a 0x2a745b48a1e8087) (w 0x28e42b385690ac6 0x31ac00f832b003a 0x10c0118499005a 0x1bc1948550805b)) (q (w 0x17c431b81b7085e 0x159424c802d0a12 0x1542016c0230ad2 0x17c431b81b705ce) (w 0x8c424c85091402 0x11ba021c02d0046 0x1e3a02ac4991a52 0x1d1c3a2867d03a2)))) (q (q (q (w 0x99c5b0402f805e 0x3b4193807502e6 0x16a43a2802f0682 0x2ebc51c8a9d14d2) (w 0x1e6427c402f997e 0x15425d8d2080bf 0x11b4237805f009e 0x1d8c021802f09f6)) (q (w 0xcac011801d005a 0x158c0ed85690ace 0x7c5b284990aca 0x8e0e08b30803b) (w 0x233441980e91ac9 0x43c48f8b00805b 0x128c252879f0f26 0xbe3d4843b08ee))) (q (q (w 0x135c021c5630f71 0x1ec43d4879306aa 0xe6c595402f805e 0xe7c257404f86ea) (w 0xffc1c340558f3e 0x1ef4032c35d00c3 0x192036c7a7000e 0x140423387010d9e)) (q (w 0x9c0158007153a 0x1ec423b857d0052 0x2c82032c7b5093a 0x24844bc84650ab6) (w 0x1e9c1cf80550d4a 0x127c3d8879f00ca 0x15f4014802b093a 0x16a202ac7b508ee)))))))) (q (w 0xfe41c340658b92 0x1c04367802706ba 0x15f402a87a912a2 0x1b4015802908ee) (w 0x1c0436787b5004e 0x15f402a87a912a2 0x156015802908ee 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224855228514308),(1,1121528264315822191),(2,72846340961481333786484887),(3,17114800353),(4,4665506394781947418004091710013592),(5,954870335467126933),(6,9187564039926101573800),(7,9445818464107142906029),(8,8523323608043005337753),(9,17),(11,102763306808173853818896461),(13,8855193830495250989109),(14,136904970133673),(15,1148554809949610153),(16,9187564043226247143592),(17,292183471533013031491092258841),(22,5111761491792084335681250020687957),(23,881488572200671417823882813447),(24,140204444532855),(25,6653224630133641641791019134009408),(27,1121528264315969647),(28,1878137948039258165),(30,11275534473),(31,13423018121),(32,9408961005855381840073),(33,16711122951),(34,9408879927867479539865),(35,616566985757367281959522607240),(36,277331515939669825595971338244),(37,138553297895597),(38,75264192573685146416914568),(39,12618104419007823683591),(40,42540407648899577765204099463430602905),(41,9371954894728305049718),(42,128100017561607),(46,6896643255938404590052581799796789),(47,76171182144862937824198855),(48,103367843581518106952515606),(49,63143441531568362250811093385428738101),(50,115457101777678694230007902),(51,343042512911118410867888932210295769284662),(52,13423149193),(53,2854811205668291348842601099749053239341228184),(56,534854781291855223646099546248),(60,213308745646101),(61,6896635827391216168516505720848437),(63,633897843965326329546490314912),(65,2542573545314031604073283631115704677960441938),(66,1153061707239186583),(67,152837887819799),(68,2596462903820678090845326535991337),(70,310369423511556480506186344493891415998524),(71,136905305702511),(75,1153061708313198823),(76,1153061708514443471),(77,9408879931715770310831),(79,77078208523943437877567657),(80,4665518769950730896199523098075218),(82,569503197567893722146087116853),(85,136902083084340),(86,9408961004756541432001),(87,309520979091157806577810317353),(88,1121528264315101295),(91,1397803569336599788816355606038922842534148401849529155654),(93,1121520016703086745),(94,1711498158918041660),(98,616563962114323868619467391029),(101,14020097521897922273333),(102,633898146159757123073441390744),(103,2190757759251544654842369092788249),(106,4612194981816908390436),(112,1878141247379447861),(115,3925105398290566260357606470201452433378574340),(122,1135039060378656893),(124,32156849911531383942890506772620156427692782837845),(125,9187446935889221238937),(126,762639979686937866331388051510),(129,8855473106448840368230),(132,4624919292049842947362762303127634),(133,940906973818790096163409076277),(137,572025879736934501),(138,1315106069726691365),(145,1013432526134689950),(146,131405465510039),(147,1148554810352271591),(150,314474553079809162431691153461),(152,316950433342838351573340012594),(154,1148554806995902551),(155,8855446079353518006358),(156,819750800968704162),(157,6896435259037675602424282713858088),(158,1035932929870856359),(160,172884213449413511115654800775025931632644),(161,2596457948433116220128036322189353),(162,1603338648861581317),(163,1245208),(165,566248469837720864434213097439896512266246),(167,732891939054790169103742320648),(168,968378385838825625),(171,37887054837214215657994512787810615368),(173,2596457946921848287664406050299954),(175,315820422585928471962648985248386061222024),(178,13356014728647979868234),(179,93546427826571144408896362869977702002309668293181444),(180,9187523507529455247541),(186,4665429632825780611999814027485225),(190,864788446912536744),(191,38388006945224995593953350),(194,594281343638898662748470952072),(195,628949711139082009941000577119),(196,316951038064025099415891550233),(197,1026924630970269861),(200,11437512786193771044886),(201,1535792350696718389),(203,1071985918897414314),(206,127558852403371),(208,554661821846625320148319076414),(210,127558852796607),(211,846819903538944344145236099157),(212,39881586521960073502993587063382409288),(215,2393579379407613853439817616367636),(216,102767550131329534155038805),(218,56826890376897711427547095607728537606),(221,594281344819634416248291901576),(229,573055114117418892271234705294311100547125),(230,3514697),(231,131949784834149),(233,628949711139082009940329488479),(237,2039860),(240,1042383296179572205836602613801),(241,1085495069049020623),(242,113262516822174),(243,3481929),(244,9187564045975026213039),(246,8438017250200551923401242037379122),(248,945850874629749362497694908526),(249,1148554809949536449),(251,8781690619464139595927),(255,3383679),(261,846815672224833769138912485440),(263,1026937271662444637),(268,123159329726664),(270,9445881516148374560937),(271,9408915965461665407134),(273,8781695141206379839646),(276,263428914475288239119565708766676630331392070230138965),(278,316950433158366403936270082089),(279,343042513195146443482587690925379065397330),(283,1153061708514525415),(285,61150653975572446457810606652918169640),(286,316950432383391463865967853604),(288,3383611),(293,5213195822731418759518608868155464),(295,16711131197),(296,6491133682920758913564140884082733),(300,30528513220554930210021401),(304,42540184515162581869021976614397198504),(307,27985420341),(308,1148554807130644633),(314,1026938369697669206),(319,3547445),(321,6916925669168833665272823000432732),(324,277331515939669825046215524356),(325,1121523315238166681),(330,72846082535912671599263897),(333,963883583579685063),(337,940905160282054339231297839157),(339,107599010100150317097853005),(340,1459221259950293061),(343,1026942225304060101),(346,179226167279687),(348,3416405),(354,123159530414173),(358,12987084341975980875856),(359,6896588785367307401765100371026022),(361,102762089251004096147169351),(362,871548476862227120909634297925),(370,12215287859),(376,139654083829872),(377,4624840054214150990941692652855361),(383,1071985917756457130),(386,2535593388461611236051994324672537),(391,106390194929471083827011653),(396,954873082366664793),(397,77380661222659848177696918),(398,2039989),(405,136904701305001),(407,127558852665547),(412,8302007728898659770521),(414,58488628272479895562436742142499012612),(416,1966192),(418,1513262256791060552),(424,8855247895681079173232),(425,1148549312122773662),(426,13134568225872584024105),(427,9187383865151929393302),(432,294039690618540455867117987448919563886645),(434,1891582220629147701),(438,1785062519713513823463338049437704),(440,102762421323924269040869396),(443,4612194980714980483113),(457,75263934278727468076679304),(470,1085496718383702182),(471,75263934175139728844816520),(472,38884543795994793758361817992869560406),(476,1531277205324603417),(502,316950432568012046783952101408),(504,616566985757479887895273218241),(505,7261682063567330876760837795414116),(519,1867876),(521,1720445434923302967),(522,9372067508911399690393),(525,38388006945207401260163094),(526,20771581030851994999189903328359710770),(532,1153061708111864023),(535,616566985757479875799370072233),(537,72846377827951733141864608),(552,13134545706772720853028),(557,14020097521897586565173),(558,13208377722364716572713),(559,319426918142550820120454406217),(561,38689795655752885721538633),(577,1035953272043929705),(585,69288626020644056559934385332880556100),(592,6490965342422546231215212957450293),(605,1067482319874220235),(609,9445854489053589078169),(616,107598382910851808959569961),(617,128658162294893),(620,103371569976950531444891703),(621,13134590743870720876589),(630,1572928),(632,3121521),(633,68623991745297986775186636273010999302),(634,1148544913002586302),(642,4686036009554081931329),(646,132507192090782),(649,132507192058014),(661,1144046262788341919),(668,1400684361875603506),(673,8412670170693922226265),(678,118210789105823),(681,11363577185613537116185),(688,4612082381927397793817),(693,1153061708111732943),(694,1153061708111470767),(710,37783101309059611555962953),(717,14020102025498287898689),(719,272256137124805556697082755264750826225684),(720,26307338246),(722,9187519003931237343439),(723,623985859952631689701602361400),(741,21104029962086610243610200223252529156),(749,13134590746069744394313),(750,13208377722364716834889),(754,9408924972660920230081),(756,316950432568012046783952322613),(758,1121527164602867913),(764,3800475159739217780742),(766,26373832708),(769,130857655943211),(772,873798943896707223),(774,19608222447092197873896612441937330184),(775,1080989268317634665),(777,3547457),(779,9408974511706595516545),(782,1121523315305537737),(786,1860051523867394098),(787,26105479174),(790,1896080320886358066),(792,12544348973408136634373),(798,1008928926440472727),(801,35667112162819391525134377),(803,477423346976653316),(804,215427259018350419494434127897),(809,34156102471260893316792361),(813,3449129),(814,792358400197195041106006573110),(816,3547433),(820,72846082666531905810735257),(824,3449141),(825,37782510914149167374155801),(828,19607897928538539447156311339269521416),(830,3449143),(832,3547447),(833,131405465313438),(837,58033162270985605148483626),(839,524947029589494450420145782840),(844,3383643),(848,3514709),(855,1474612),(856,314474553301183598818365087812),(860,37783101322573159686742057),(863,3449173),(869,3449175),(871,3514711),(874,240188780772717486579110027289),(875,3416411),(876,1878065922376876082),(878,132507057873052),(883,3514721),(884,103367511432038939215175750),(885,564546601707415188036980768821),(887,3416421),(888,3449189),(889,8486529212276762550358),(894,3449191),(895,3481959),(898,9445818460808339390639),(899,3416427),(900,3481963),(904,267426182052153898518723575881),(906,4722929483404762587178),(909,111528129662833258088038480),(910,1715936335791538226),(911,37783101241484724075405353),(912,122607896027295),(913,13208440772759499882534),(915,14020088508101866037301),(917,13355951676603929239626),(918,316951038064011588616808267831),(919,269893900516243557037973307396),(920,5111761500255229164754964839145557),(922,3416445),(923,38689795655735291723309097),(928,1711438235534327861),(929,53173988174269876161392266952647147580),(932,30528513202539431114964998),(937,316950433158339382339982499913),(939,38690312124036958608859158),(941,9445854489604284489881),(949,77380661303742785492861086),(951,9187505471133934075928),(955,11363757354887600840745),(960,35186586877958),(961,2039932),(966,29622150964808873643794457),(972,13691871431),(978,114856808354512817903083580),(987,13134568228071808999492),(991,115460902140262185182421086),(996,5111783786803746922256256704970879),(1007,7220787909387434624548686228955156),(1023,38388006850642804872822837),(1050,4612082381927599218713),(1100,1042381179858371087883290550297),(1118,37222278520607181863238341085889298485),(1131,3726584599003481112582),(1132,8892389116447586353319),(1133,102763306790157805840408601),(1134,1071984270166909123),(1135,1153058407294771353),(1136,13134590746619634556996),(1137,1073790980),(1140,1044962121640239305),(1142,105565331120191),(1146,342297762009759748),(1147,26105397252),(1149,1769956437951381508),(1151,93695551328666912121307177),(1153,3481957),(1154,8264952076524132671509),(1156,14020097521898660306997),(1157,1148554810352320734),(1158,1044962120968954014),(1159,3383659),(1160,39881464579887541815661323123895648316),(1161,1085496718316355754),(1162,871548476862227120910104010777),(1163,115459131072657437089316888),(1165,292186494105857024639636152370),(1167,107598235323386772274618404),(1171,316950432973880953750279594057),(1174,524940984517674519505242882088),(1175,4624914336662244264211121638989943),(1176,1391677162620862514),(1180,1153061708514517182),(1181,2109581070651304026778566543048729),(1182,117659958689843),(1186,1148554807130644630),(1188,77380144857965714686615757),(1189,1531272257656758277),(1191,1153061707843354831),(1192,108203214755541699464314918),(1195,1153061707843297470),(1196,1121523866067984585),(1202,1148544913472209071),(1205,4722929492202600701972),(1206,103367511445549738097262662),(1207,1121527164602540201),(1209,1148554810352296158),(1210,1121528812863496361),(1212,3383639),(1214,9298122889031645651030),(1218,93090424349585941761245209),(1219,14020102025498623385677),(1221,841829755743873562462625898567),(1222,102762273749971679968665625),(1223,12544200349122673680409),(1224,12618104424505583263766),(1225,30528513202534481903271940),(1226,13825851550),(1227,9298023804342285361206),(1229,911162558709727166457323462729),(1230,911161652015353446086694477872),(1233,6896266883173733652932181782749188),(1234,1711438235534458977),(1235,12544200349672563974164),(1236,14020102025498623123501),(1238,1711436585461710945),(1239,1042415034578023264546399698964),(1240,102763085447247168528883785),(1241,911162558709727166457323200553),(1244,128658296316003),(1245,4722938493904699932727),(1250,871548477452536443168008888393),(1251,871548477452536443168008872009),(1252,93090424309049696622772249),(1253,58490575604183887243813445537062649942),(1254,871548476862227120910439555097),(1255,9187518998432739565704),(1256,4722929492200452956180),(1257,37783101322573159687004233),(1259,75264155603631956639121576),(1263,316950432568012046783952158752),(1264,14093889002893308837953),(1265,4686036009553142448193),(1266,14056995514745889865822),(1269,316950433158379922983704035370),(1270,14020102025498623565916),(1271,140754602672223),(1272,30528513261097222461005849),(1273,3481969),(1276,1540287703919812681),(1278,1026943874704900191),(1279,107599010140683813457141833),(1283,1153061708111864030),(1287,911162558709718157057434591273),(1288,14020102025498220863580),(1291,1891580570220855349),(1293,2109620692289786548737523050905636),(1296,1736788),(1298,1153061708111732919),(1299,12544240887017348177993),(1302,14020088499305169035317),(1304,2617376772),(1307,126458199531639),(1308,139652339515511),(1310,911162558709727166457121873961),(1312,316950433158379923533862502448),(1313,9445854480257496055977),(1318,136904701567177),(1321,2535593383625649662643498148962357),(1325,61148544763434525368933223915984789545),(1326,1148544913472151727),(1329,8560293671679284551816),(1332,139653010866271),(1333,123159664648287),(1335,316950433158339385089097113673),(1337,136901614297225),(1340,248),(1342,963869282814124084),(1343,1008923976355536948),(1345,136354475982943),(1350,76171182108830290097987648),(1355,3689691127900639641604),(1357,454917993022414852),(1358,2080894),(1359,1144039664039944292),(1360,55834228730646468823265333871926345736),(1361,1008923976489754678),(1365,1008923978503880793),(1367,1085491219281576092),(1368,1387139475112869893),(1369,8855491107651666583633),(1370,77077839584549566758051999),(1372,1071983719337189542),(1373,999917878961954969),(1375,1148536114761744543),(1382,115461271246280445213532254),(1385,1135023667215573056),(1386,8560329700476840362137),(1387,75264192528649149941842056),(1391,945858734049574443185530126430),(1392,107598382910851810100584484),(1393,12544222869869724082196),(1396,864791196094103609),(1397,8412471985919421653016),(1398,116561118126144),(1399,139650863120447),(1403,841868748213638504633485402194),(1404,1835104),(1405,107598788757237480561221673),(1406,1531292598688981012),(1407,1711438235534270524),(1408,16710795271),(1411,16710926343),(1414,77380144655275690619691168),(1415,1148550412104114359),(1418,1040455223880638665),(1420,72846082666532455566549145),(1422,15385116041060580737074),(1423,126458199982199),(1426,1008923978503487577),(1427,89468922835185321613008903),(1428,1884262),(1431,14020102025496744173621),(1433,125351037075500),(1434,1715923141249351754),(1436,102763306790157804699557913),(1437,1535797850066878517),(1439,841875397453310374490657144852),(1440,139653413519479),(1441,1144052859924906113),(1443,1153061708111863998),(1448,871548477969045276132096270416),(1449,128658297356387),(1457,93091900179186579851739161),(1460,131950053417085),(1461,14093889002892973367383),(1462,316950433158352898087405191236),(1465,129758144225455),(1467,1711438235534458965),(1470,1080969472343269501),(1472,109411845445267746617811037),(1473,1720444883153985591),(1474,14363033683),(1475,1121527164602753222),(1479,8412580081106571526193),(1482,954862087989067925),(1485,114852565035850291229499445),(1487,14020097521898660569180),(1488,11363757335096324431908),(1489,12544348973408069525572),(1491,1008928926440448191),(1492,139653413257335),(1493,8412580087704446599229),(1496,1135039062526656641),(1498,93095774639526633083830374),(1505,1144052858851164289),(1506,114856808327471428929560668),(1507,105565196886077),(1512,819750801170038951),(1513,1148531167496429735),(1515,6715371503096636547109),(1517,616562149537548458132774264968),(1518,76776087785532471916281910),(1520,7261394823392441142172082740789252),(1521,115460828308220207189311588),(1525,6937153601551189208745129422815314),(1529,14020390286112351821916),(1534,41875550200191549350810656906073210974),(1537,945855105870118013699806232670),(1540,69955369931549787041542263820008620100),(1541,855785096552505515),(1542,8855464099249585627236),(1547,1414199006632255530),(1549,13208400238713586335751),(1552,123157382692915),(1554,963886880704323638),(1556,1860051523867394101),(1557,76171182108830291574382678),(1559,8560329705424709935302),(1560,968380583385440407),(1561,1153061708312797359),(1562,6937153605783610439286903060283480),(1564,7969853728537095381128),(1565,1035953270701187124),(1566,6896573926458951659654898766200886),(1567,2576175530365655471155003118370820),(1568,6247507102536452345763377940152356),(1571,1148554809076883639),(1574,9372026978706796634212),(1577,819738698890780713),(1578,292183471348527576355487383602),(1579,8560329705424709935299),(1580,4665518774183152000602024262205492),(1581,2393579379407761440904856046477362),(1583,6896583826352857292600909240991797),(1584,38388006895678801146454041),(1586,309520676749022434631109582901),(1587,9187523507530461880503),(1589,1121523865665151129),(1590,102767328752392852764557418),(1591,9445854489604351402137),(1595,316950433342793315026840731701),(1597,1148554810351870127),(1599,1121528811856863385),(1600,6247546716616676226088411494522930),(1601,1135030265761734742),(1602,5050894465009030978569448900337857),(1603,9445854494552153727129),(1605,9445854480807251943593),(1606,14056950462804281188405),(1607,943348999140648554870725746713),(1611,9445854480257496047785),(1616,72544035706055943324147736),(1618,76776087785532471916036120),(1619,1121528813467279513),(1621,140201558548671),(1622,1026920782679015475),(1625,6247546722662781433034856553283644),(1626,8539186629631348411522394054107157),(1627,75264192573685146215563457),(1628,4868342865986804806501641170337845),(1631,1121520015763841193),(1632,127558852796623),(1637,8486511185784699068518),(1639,864790095777169465),(1641,1148554810352263390),(1644,9445881512852390150327),(1646,1135033562014990397),(1647,8855247872040303894580),(1650,35560743560554982290906414365668974656),(1653,1157562006184059030),(1655,38690238400128653357367370),(1662,1711436585461653601),(1663,1148554809949479105),(1664,881484038544173226406745546806),(1666,7822320290747986255896),(1668,1148531167496429742),(1670,762629099354133433325755711513),(1673,8855473108651420229686),(1674,1891582220629090364),(1678,11437801045707048001543),(1679,140202699579566),(1682,76171182108830290634858568),(1691,9445818463007429484711),(1692,13355938164705535475807),(1694,4300346259356509863667746342436905),(1696,4300366067002634659007246870659126),(1698,4665518769951173672109284822499400),(1705,1638472),(1706,841859679646551787600786137157),(1708,6896573926459320468402597370789941),(1709,1589841045595267132),(1711,569516497781226984204978028600),(1712,37887054738160271951242673962518724632),(1715,633897843965299307398567567519),(1716,56496814735195585735497526205970268213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1866953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9a032c50100c9 0xffc1fc8a9d000e 0xf740bd828880db 0x17141f189a50b32) (w 0x2544583406f8026 0x1b41c386cd0dfe 0xa4013802b0f6a 0x2c1a039c35d0afa)) (q (w 0x1ac2a8407d8876 0xd3c6538c8b0b1e 0x11f43cf8793078e 0x17bc2b287a908f6) (w 0x116427d85010f62 0x156039805506ea 0x1bfc02a807d08d1 0x9c1ff83870d9a))) (q (q (w 0xac014835d0afa 0x1cd43a7806e80ab 0xa439186c90dae 0x1e9c03285630f72) (w 0x1d1c36686ff00aa 0xac1ff83870d96 0x1962be835d004e 0x269427184e10c8d)) (q (w 0x17141f183dd00ca 0x1543d385630f72 0x1b2436b87350e9e 0xe1c36686ff0e46) (w 0xd742be802707fe 0x1563da802b0052 0x1e42032c5650f69 0x1ee43ca87a111b6)))) (q (q (q (w 0x158c2b4856711be 0x11ec23e879f0f26 0x1e9c03980650f52 0xae402a87bd000e) (w 0x1ed403683870d92 0xd742be80270056 0x1be2b4879480d7 0x1ee43cd83e3145a)) (q (w 0x1cd403585d70bc6 0x1c1c387a70d92 0x1543de87b500da 0x9c015857d06ba) (w 0x1bf4018895080ab 0x1ec423c8cfd0e72 0x1c2ef87b90f4e 0x1164014802b0bae))) (q (q (w 0x1e5a035c5650f52 0x31841b08791082a 0x1e9c2b385850f42 0x17c42f787b90f36) (w 0x1543d185c10ac6 0x15dc2b287a90876 0x1ce037806b0f7a 0x1cc3d881130085)) (q (w 0x15943d4806b0f7a 0x76c3da40438f6a 0x80c1128d1c80d7 0x27fc25287b080e7) (w 0x158c1cb87b90b1e 0x1e843cf82a505be 0xac03985671486 0x10c02a87a3004a))))) (q (q (q (q (w 0x73437d86ef0f6a 0x1ea438186810e02 0x1ce0358c1b00ca 0x8543cd875b0f21) (w 0x1e4c0178b27029e 0x1943d4806b00e6 0x1bec38186ef0cc2 0x1e8c01480251836)) (q (w 0xbe3da804300aa 0x16ec2dc8b731a3d 0x1ed403e802e80d7 0x1ce03e87b4805f) (w 0x2ba468e81bf0a71 0x290c11581db0f2e 0x325c46f83bb1916 0x11ec23e879f0f26))) (q (q (w 0xd6c03980650f52 0x1e8c01785670f42 0xbe3da804300aa 0xbc2bb80310f79) (w 0x1ba017c4590f6a 0x10e2b287a906ee 0x15a43cb841b0f29 0xbc3d580270656)) (q (w 0x154021879280ab 0x1ec43dc879b09ae 0x17bc2f585f30f7a 0x10e2b287a9000e) (w 0x267427d85ed0f3d 0x269439d89f31366 0x170401787ab0356 0x1ee426b80430f4e)))) (q (q (q (w 0x1562b287a9090e 0x10c3d385c10311 0x1ee42b287a909ae 0x81c59340658f3e) (w 0x1ce432d85690f2a 0x10c3d385c1134a 0x15943d4848709ae 0xbc3d5828b0f2e)) (q (w 0x1ef430e80650f22 0x1eac02a879b0bc6 0x2c0202ac7b9005e 0x15943d485c114de) (w 0x1ee402187a707c6 0x194474879e80cb 0x1eac02a87930932 0x273c3cf4055805e))) (q (q (w 0x24540a7833b0912 0xcac3c8803d0f26 0x1e5c32d86e70516 0x116c3ab87390e7a) (w 0x9401383e307f6 0x1ea401787ab0052 0x10c3d385c10aca 0x15a43de879b0f2a)) (q (w 0x1543d885df0be2 0x10e2b185850f72 0x1e8202ac49918dd 0x159c3778555123e) (w 0x2c9c08786590c1a 0x1543c982070912 0x15a43cb8795037e 0x94013828b077e)))))) (q (q (q (q (q (w 0x1e7c2b287a90052 0xbc3d58043149a 0xea403b87de80ab 0x196437785670f42) (w 0x1e5410a8b2700cb 0x122402a87910ad2 0x29343cf85650f52 0x1ce3c9802f0f56)) (q (w 0xedc24289d30f4d 0x1ec43dc84d30006 0x11c2b1801d0b1e 0x1cc2b484990462) (w 0xfc3cf85650f52 0x1eac0218a4d00aa 0x155c1b64003805e 0xea415280770cf2))) (q (q (w 0x1e5c57487a1037e 0x15a419587950ace 0x1ea40148025004e 0x1eac526879f0aca) (w 0xc02a8791005e 0x1e54032814e8087 0x1ea42448029004a 0x1eac526879f0aca)) (q (w 0x10c3c98217005e 0xc3cd80550f22 0x1dc03740038ad2 0x9401382a506da) (w 0x1e8c3d0839b06b2 0x57a021cb070006 0x1e4c3cb8499025e 0x84c10a82090f36)))) (q (q (q (w 0xbc3d585690f2a 0xb44053803f0006 0x10e2b280430406 0x25e4023c06d06fd) (w 0x158c3dc8ba30d76 0xe6c1ac80270056 0x1ea415280030f46 0x1ec202ac7a10aca)) (q (w 0x12242428793194e 0x13c36681e705be 0x1e9c00387bd0af2 0x15943d482a500aa) (w 0x1e841cd80430f22 0xc3d180250056 0x11245cd40438ace 0x1ee40a783eb1746))) (q (q (w 0x1ea419585630f26 0x1eac01480250aca 0x1aec00187a3005e 0x159c3d086570e66) (w 0x1ea2027c7a703b6 0x159448487b109ae 0xcac3dc8795001a 0x1c2b187bd0ad2)) (q (w 0x1eac021879f009e 0x13e13c8733005e 0x1e8c01383ff0ead 0x1ef43dc81db0b8e) (w 0x1e5c00180070ac6 0x9c4c84055809e 0x1941cc8b0080cb 0x8140f7867f0d9e))))) (q (q (q (q (w 0x1e9c2b48795037e 0x13c3cb858100aa 0xc3d18029004e 0x1094185872e8053) (w 0x5fc46d8b510b32 0x1ee41f58ba30b8a 0x1b7c399874f0056 0xe643de83fd0052)) (q (w 0x1aec00187a306b2 0x159c2b180130f42 0x130a027c06f0f4e 0xee43c880558466) (w 0x178c3ca85670f42 0x1e7c3d3804f0ad2 0x1aec01787ab0086 0x2ca027c0290f36))) (q (q (w 0x1e446298077073a 0x1e4c3ca8c670f42 0x5a41e3856718d6 0xa43cd804f197e) (w 0x1e8c01280270c7e 0x10c3cf84970006 0x182012c02f0f56 0x9c01587a106b2)) (q (w 0x1ef42bc802512f2 0x159c00187a3000e 0xd641cc80468053 0xa43d385670f42) (w 0xc3d1802512f2 0x2b52001c0270056 0x9624d82c3077a 0x238c001c0030f69)))) (q (q (q (w 0xfe443f40278026 0xae21d89ba8053 0x20bc40a8175117d 0x204c0a088b4805f) (w 0x2114656877310b6 0x10e0098003105a 0x202c42985cb1079 0xc41288790ed2)) (q (w 0x31fc00640478026 0xfe442b404f994e 0x4c518406190b2 0x1b600185f880cb) (w 0x189a037c01311f5 0x23da039c0130006 0xc2fe407d8006 0x24e00187808117))) (q (q (w 0x28e009800311e9 0x1d22059c0030b41 0x235a05ac0030026 0xcf205fc0030026) (w 0x4c27940d78006 0x4c61f40e98006 0xc54b40eb8006 0x3c60098be081db)) (q (w 0x3fe00180131325 0x40600180130369 0x59a001c0030295 0x4c024410d8026) (w 0x20642e1881c8027 0x205408988128093 0xbe01788ac822f 0x224a08cc4dd0145))))))) (q (q (q (q (q (q (w 0x23fc036411b84ea 0x1a8c26d800080db 0x47e0df8bd6823b 0x1fa094c4d30b29) (w 0x342203fc38d0592 0x1364422412f84e2 0xd0c38d899a8267 0x5261fc88968283)) (q (w 0x52e5a180071761 0x1ce1a280730d69 0x21b20a6c3f91125 0x14ac13b414f87f2) (w 0x54c290812e82a7 0x6000869c82a7 0x8b20aac08f03e1 0x226c40788951906))) (q (q (w 0x26520acc84110ae 0x54c2de415d961a 0x12f20afc56d0b72 0x57a0b0c5bb174e) (w 0x13ec2dd415f92e6 0x5a6647859682cf 0x5a412a806f0165 0x104406d80c680df)) (q (w 0x225a059ca630c7a 0x36e44d889119fa 0x5a652d899b1015 0x253a0b5c4970445) (w 0x9b413789950b82 0x145c485416f87ee 0x7cc45185dd0682 0x237c2b481a082e3)))) (q (q (q (w 0x1704452845d1022 0x24144d34173887e 0xa41628b250ad2 0x53c0b98c7f0ace) (w 0x189437d86bb02e2 0x5bc450843f163a 0x7cc1fc88a306ba 0x9b4137899504ba)) (q (w 0x9ac55181c30b02 0xfdc2de8a8307ee 0x145c655416f8b82 0x5bc09b85bd0b72) (w 0x4de53485c107ee 0x16445e18cd301e9 0x134c27d841c82df 0x15942dc82c51842))) (q (q (w 0x228c1fb85670ad2 0x5bc665857d087e 0x25cc44788a30492 0x18407a8bc30ba6) (w 0xfdc2e08a83026e 0x159444841378b22 0x5be0a484d707f2 0x229426b8565113d)) (q (w 0xfe444a416f82de 0x1b408641719146 0x81411e825107b2 0x29f4338867d0c26) (w 0x166c2b487390e7e 0x320c12e8aa3127a 0x16441fb85bd02be 0x184124816f026e))))) (q (q (q (q (w 0xfe4449876d0292 0x1b6534817115f2 0x5c40368a0714d1 0xf6c488406d87ee) (w 0x92409b89fd087a 0x23c0b780610aca 0x203a036c06d0956 0x2282086c81107f2)) (q (w 0x4bc2de414d829a 0xc409840998132 0x2e1416284d316a6 0x12ac2b3856519a6) (w 0x15a409b82e502df 0xfdc0368a690132 0x76c0e0816e8133 0x5c44b98a6882df))) (q (q (w 0x1b61fb806d0132 0x27ac17d816d0145 0x132c0478555096a 0x1cec384825302e2) (w 0x6fc1028ab11742 0x1ce4338832b1546 0x18409b8a7f0546 0x7c03685df0682)) (q (w 0x1f4326409994d2 0x15944fe4115822a 0xf3c20e843d02e7 0x1b453485df011e) (w 0x5b408a417582e2 0x2640ba872b0972 0x8145d081bf1562 0x1ce439d86710e12)))) (q (q (q (w 0x29fc26582530546 0x4fc03081370682 0x7c0b885df011e 0x1b4534832b1546) (w 0x51401340998ad2 0x11e439387390de2 0x1842b4834114fe 0x5340368a690bbe)) (q (w 0x28a013c1730132 0x159c162409984aa 0x5160a488a4822b 0x1cd43838b810b29) (w 0x27f451e843d0e2e 0x23c0b884cb0aca 0x9c0868061026e 0x1b453485df028a))) (q (q (w 0xddc2ba8a7e8293 0x177c0a289fd00c2 0x29a4013810d00da 0xa43a9807282db) (w 0x1cec4f98a0f02da 0x121c09b81150b2a 0x27f426b8027021a 0x1b453485df028a)) (q (w 0x2e1a014c3f900c2 0x53c470814d00be 0x1644181833f0616 0x121c50781490de2) (w 0x1cec4f98a3d09f6 0x135c03081150b2a 0x29a42ef814513fa 0x4dc013810d00da)))))) (q (q (q (q (q (w 0x92414340298052 0x974014888f083e 0x28f450784fb0b7e 0x1cec39f89f30c26) (w 0x135c24381150b2a 0x6ac09b83f713fa 0x43403685df028a 0x15945348061004e)) (q (w 0xa626e8594804f 0x177c0a284df0145 0x166c02fc06d14d2 0x177c0a287710052) (w 0x9c39c806d14d2 0x462014c061026e 0xfe43b6859509be 0x177c0a281370052))) (q (q (w 0x9c39c806d14d2 0x1dc41f4805e8053 0x165a02fc02907c6 0x18409b805f0132) (w 0x1dc41f480270e72 0x29a2013c02907c6 0x9e01383f703e6 0x4dc013816f02e1)) (q (w 0xa65358a9d07ee 0x27b439d87091a71 0x10f42b38137058a 0x514265808f13fa) (w 0x1594014802702e2 0xa607086c8804f 0x99c38b81691179 0x201435c882280bf)))) (q (q (q (w 0x124411b405f80be 0x6645e840618bbe 0xb0415e82ff00db 0x1ce28d846f08da) (w 0x592010ccbf0041 0x266487862507ae 0x121421e835b019d 0x21143f5883d107e)) (q (w 0x33e42588491042 0x3582086c13b1015 0x4563f887f70876 0x466550807d0d69) (w 0x4de1b780b516c5 0x20b2039c01f00e5 0x8a4420413b860a 0x28e42098c25187a))) (q (q (w 0x129c2e283eb004e 0x1d1437086c9038a 0x1ce435f835f0072 0x2be40ed8a9d0196) (w 0x2a745268acc828b 0x1efc012865c8293 0x2a74209814912ea 0x1d140a283fb0776)) (q (w 0x17141af80390d22 0x76c0e28af9153a 0x17142b48052828b 0x51457c8149953a) (w 0x53624b89591472 0x81c08786d90005 0x95c41d8809037e 0x522001c43b04a6))))) (q (q (q (q (w 0x2be40a2814d1752 0x2084516883a828b 0x1dcc4e380128293 0x278c429401390de) (w 0xf741848013144e 0x1d1c35f835b07f6 0x5ec3a586e70dae 0x4a42558599173e)) (q (w 0x2a742e287450e6a 0x15a40a4414d87d6 0x1cd40a6857b0293 0x53654e83eb0e8a) (w 0x3a442986bb144d 0x5241fd857b1706 0x17141f58cfd1422 0x214a0a4c459153a))) (q (q (w 0x35a0a7c83d1706 0x2ea42d6827d0eca 0x2e7c2cc814902f6 0x1afc3708739084a) (w 0x53c1d28a270572 0x17141f583fb1806 0x51457c814d153a 0x23c4f2812881af)) (q (w 0x6c44e38d528293 0x1ce439e86bf0dce 0x2a741fd85c507d6 0x33f44c38b32829b) (w 0xfac2cc8b9f02f6 0x3a435d414f8b8a 0x12ac0a6814f0362 0x16441f587310292)))) (q (q (q (w 0x116454e83fb0b8a 0x4e408284c08293 0xeb42a48d370432 0x4a4263801d0a12) (w 0x17c424885c5173e 0x20f45138844820b 0x1afc0ff84130273 0x52408287390e66)) (q (w 0x35c0a285c507d6 0x35e57c8a9d07f6 0x2a741fd85c50825 0xac438410595f2) (w 0x12ac0bd8013144e 0x4a42cc83dd0612 0x1cd436b86e7173e 0x1d1c3a2874b0d7e))) (q (q (w 0xd6c2e283eb020a 0x4e57c8a9d07f6 0xae27084e30145 0x20f44228847124e) (w 0xfac06b80130ec2 0x51457c8a9d0b8a 0x135c57d40138aca 0x209403b87ee81af)) (q (w 0x51601c8744820b 0x32c0ed414986be 0x130c435414d953a 0x15e420a82271682) (w 0xe644ef414f953a 0x278420a80931856 0x14c19581871942 0x15a42b281490b8a)))))))) (q (q (q (q (q (q (q (w 0x26341268a9d0b22 0x4c0a687390d7e 0x24e57c83eb03b6 0x2a745a0832b0f91) (w 0x35a20a4c5650ad2 0x52420a8ca5149a 0xd7c2c8898d0126 0x159454e85c507d6)) (q (w 0x53439c86bf03b6 0x24e1ad8af90026 0xfec074843b081d 0x18941958b530956) (w 0x15942b48a9d00a6 0x1fe2029c1db0382 0x2a742bb8a37082a 0x53c55589b081d3))) (q (q (w 0x2bc06285f118fe 0x159420a8a9f101e 0x14c074832b0af2 0xd7c049852d0e66) (w 0x1afc2e2835b131a 0x76c54e80cb0e72 0x2be0098af907d6 0x2bc6b489590fe5)) (q (w 0x14c2bc80e90922 0x1ccc35f835b131a 0xfac1af80cb0e72 0x4c57c8a9d0b8a) (w 0x76c2b280930a5a 0x7f42058bd28027 0xefc04a8abb02a2 0xc6a029c013044e)))) (q (q (q (w 0x102c206812f19d6 0xa0c02e4093871e 0x347c1c58c7b0376 0x28942de84d30816) (w 0x162c1108a7303ea 0xfac1af85910b0e 0x4c04981db15f2 0x1ce435f805c815f)) (q (w 0x17042c18aff0376 0x1a0c01e824d1866 0x4bc63d81f90256 0x16442058d1f0716) (w 0x24c04e81db06be 0xca04ec0af0026 0x1afc0f38739145a 0x177c020805d0d82))) (q (q (w 0x311c1c682b1010a 0xd7c2c88093013a 0x76c0098af907d6 0x35a45a981928067) (w 0xcc2c283bb144a 0xfac1af81db0062 0x1594009835b15f2 0x29bc429403380a6)) (q (w 0x1061f5886110b6 0x16645168cdf1755 0x14e2c880f5134a 0x135c00b806f0855) (w 0x20b41d380e50356 0xfac3f488050ebe 0x1d0c0f087e6802f 0xd0400b82531672))))) (q (q (q (q (w 0x1cfc35f86e70c26 0xfac02987390e7a 0x164407a835b15f2 0x43c06a4017999e) (w 0x216c42e88231012 0x5e57c801710c2 0x218442d80d510b9 0x10ec665859880bb)) (q (w 0x1aec35f86250e72 0x289c6438d4480df 0x2aac61a806f1ad2 0xd6c57c83eb06be) (w 0x2f1c2b285df004e 0x4c07086c90382 0x169c321876e80df 0x2c9449688351abe))) (q (q (w 0x163c1018227044a 0x76c018806f0946 0x7641ad835f0b22 0x177c2b485650066) (w 0x242de406f8026 0x88410e8269019a 0x4c2ef806f04d6 0x1c843b540098066)) (q (w 0x8842f1806f8b7a 0x54c0cb408584d6 0x1a2c5a9816302be 0x974097827118ee) (w 0x3d41ad8af907d6 0x242c88033010a 0x4c01881db0aca 0x89c11280168127)))) (q (q (q (w 0x4c01980850012 0x1ba00bc5650ad2 0x5c01980130126 0x1bcc26d80f08127) (w 0xc3c08d88931122 0x1b9c31883671322 0x1bc435f86cb0dfa 0xfac57f87390e7a)) (q (w 0x71c098409d86b6 0x217402e84d70876 0x164407a82531756 0xa9c08e82b480bb) (w 0x1db444886f312a2 0xe941cc811b1126 0x7e40408121013a 0x1ce437e86f103f6))) (q (q (w 0x180c5a9408195fe 0x9742d98c77182e 0x1a641ee82f90102 0x17457f87330482) (w 0xc41a080170126 0xfac2b4856503b6 0x3d4013835b15f2 0x16440098033010a)) (q (w 0x2a6c4d140098012 0xe64374894b059a 0x268c16640178236 0x2061cc86e91296) (w 0xd9c18789c701d9 0x1cf435f86e70c62 0xfac2e78aff0e72 0xc4009409386b6)))))) (q (q (q (q (q (w 0x25cc2858160813b 0x177c2ce84c709a6 0x33f41a0824f015f 0x110c51386bf0e72) (w 0xcc0098af907d6 0x173c6ad89c6818b 0x1cd405740cb87d6 0xd042b28c350d92)) (q (w 0xd7c062824f0196 0x9c0098af907d6 0x241e583970066 0x142c5878852818b) (w 0x16742cc84d30ba6 0x70403e8078819b 0x33439c89af0c5a 0xd042b2886f0876))) (q (q (w 0xd6c57c83eb06be 0x29c04e80270026 0x3143b4803310e2 0x40203cc0090796) (w 0x173c57f87390d96 0x9c0ec8af900f2 0x21ac053809d072e 0xcc00483cb018a)) (q (w 0xa4405c894480f3 0x924429826b0bc6 0xf2c0628079048a 0x260048013044e) (w 0x18b4167843b1901 0x1e61af86bf0ce2 0x1ce42ce80af0215 0x76c5e381c100f2)))) (q (q (q (w 0x2be41f585690aca 0x24042809d06b6 0x275a004c0130066 0xce1588497013e) (w 0x1b2c44c86e90fde 0xd6c35f8367053e 0x1f9c05f844e80f3 0x135c24b809f15d6)) (q (w 0xdfa03ec7f70fde 0x39405488530066 0xd0c03c855500fa 0xa7c36586f10012) (w 0x1a641ee8367060e 0x1ce435f836b0e66 0xcec212801306b6 0x2c9401389cb0846))) (q (q (w 0xfac39e86e706be 0x1841a0403395f2 0x159400480130066 0x2aa019c013010a) (w 0x1afc01985d31ab2 0xd6c57c83eb0e72 0xce1af8013010a 0x2142c880610295)) (q (w 0x24042803317e6 0xc7457c83eb0026 0x1e62b28bc48067 0x4bc16481f70729) (w 0x265455a8abe80fb 0x16fa042c5250a4e 0x24019808500fa 0x26c68f407d8026))))) (q (q (q (q (w 0x24009803300fa 0x1f62df80128067 0x202c38f85691049 0x9ac12e816b10a6) (w 0x9c1f589c704e6 0xd0457c80090516 0x170401980130bbe 0x26e2698168810b)) (q (w 0x1e439e86e70109 0xfac2e085df0656 0x9ac0048a5d15f2 0x4bc4a7801300fa) (w 0x1e6004801300fa 0x1e4292812f0021 0x2401982270026 0x16c42db806e80f3))) (q (q (w 0x1ba03ec28b044e 0x24019828b044e 0x3304008406f8026 0x89c004806f0b06) (w 0x17a008c0790066 0x124401b834101ea 0x15a404b832b08ee 0x159426984c30b22)) (q (w 0x9ac2da8cd9044e 0xcc03c807d0022 0x26a004c0130012 0x13c42e78477091a) (w 0x1264246808f0252 0x8bc2c080b68023 0xd7c555859100ce 0x56403a8ae28067)))) (q (q (q (w 0x36406e80c306ae 0x11b423782c103ca 0x29342f185b30b0e 0xf2c093834100e6) (w 0x4d407c4037892e 0x130c46f82330762 0x1afc36586e7006e 0x26b42e787390e7a)) (q (w 0x9c04784d30682 0xf2c5268073024e 0x2be41f58591092e 0x15942b480090026) (w 0x173c0a08156806f 0xd0430784d304de 0x334c50384fb043e 0x15942b481a5012e))) (q (q (w 0x1c407183ec80bf 0x16241a08c390b9e 0x1a402f84910b16 0x240098af907d6) (w 0xd7c555802703b6 0x12cc559405f806e 0x1a2c2f4815b19de 0x9bc2e78067045e)) (q (w 0x334c10f834105ca 0x7c0d2809709a6 0xfac2c8805f0932 0x24009835b15f2) (w 0x76c2b2856904ba 0xdc1af8aab004e 0x11b4158803280bf 0x177c2d985830682))))))) (q (q (q (q (q (q (w 0xfac013805f0b82 0x24009835b15f2 0xd0202fc0370aca 0x18455c82ff0022) (w 0x185c0cf819b121a 0x16c02b852704da 0xdc02f83bf008a 0x4c57c83eb0b22)) (q (w 0x32c26981568023 0x23741fb82ff049a 0x25940ce83410c1e 0x178c2c1852712de) (w 0x13d402280610b82 0x4c57c83bf12ae 0x76c2b285690022 0x1b9c4c58080806f))) (q (q (w 0x1ce439e86bf0d96 0x146c269812902b6 0xac404181bf08da 0x1644019822f00ce) (w 0xd7c555835b07d6 0x1162ef89388067 0x59c26981410351 0x11dc24c8583168e)) (q (w 0x1141a085cf0066 0x76c01b80271556 0xfac1af85690aca 0x44004801315f2) (w 0x11621e815a806f 0x201c41d8a3d1089 0x27cc37380f90b02 0x1cec39e86bf0d96)))) (q (q (q (w 0x134c1d881290e72 0x23c2b483eb0aca 0xd042e7800900e6 0xdc24b83cb024e) (w 0x15e0138af90026 0x6ea02ac5e300a9 0x2594292818508d6 0x8d401d80b30b7e)) (q (w 0xf2c093801100ae 0x4c01b8055092e 0xdc24b83cb11d2 0x6c44f981688023) (w 0x183c09482830e76 0x164407a83eb09a6 0x32e453782f2806f 0x15940ed824b0082))) (q (q (w 0xd6c57c83eb0ad2 0x44526806101ea 0xee2c880130012 0x10a42b2808f006d) (w 0x29340308af90076 0x1a3a01bc0130022 0x274c3f788250412 0x23c016860f019e)) (q (w 0xd7c18c80090b22 0x29342b484d315f2 0x4401b806119fe 0x11b2016c5650026) (w 0xbca01bc02d0932 0xa0c02083671aaa 0xc641f5859101ea 0x178c4ab403b86be))))) (q (q (q (q (w 0x26542a685690076 0xdc28885250a4e 0x44004835b15f2 0x293400f856509a6) (w 0x255a01bc013005a 0xea020c5e304de 0x11ac02081850456 0x2be4288852706a6)) (q (w 0x134c24c800906b6 0x293401f801f0aca 0xdc0088013005a 0x1842b4803a806f) (w 0x134c5268037015a 0xb424c801f0aca 0x24009835b15f2 0xcc0ed402d8022))) (q (q (w 0x49c5fe85cf0aca 0x2be41af85910ad2 0xb401380110012 0x1fda01bc0130932) (w 0xee40df87f3008a 0x1ce435f8c3d18da 0x17945fe85cf135a 0xfac1af859103b6)) (q (w 0x44004835b15f2 0xdc24c802d004e 0xde009801f09a6 0x27343f480b51741) (w 0x19c43738367187a 0x4a439c873d0d7e 0xdc67285d305e6 0x241ad8af907d6)))) (q (q (q (w 0xd7c0168b25004e 0x15a4009801f0022 0x29bc3fb401f8aca 0xde2e783eb0fde) (w 0x20c01b86d50275 0x2ff408485cf00ce 0xfac2c88491092e 0x9c004835b15f2)) (q (w 0x441af802d164a 0xde2b48565003e 0x2ff40ed85cf0065 0x2be41af8591024e) (w 0x9c00880090026 0xdc2b48565005a 0xee2c0896c8067 0xec3f983b91051))) (q (q (w 0xa7c19d89d70562 0x1b9c1b38c3d0846 0x1ce439e86bf0d96 0x2be41f585cf135a) (w 0xb4592802706b6 0x15a400f801106be 0x24009807309a6 0x2ff200fc565006e)) (q (w 0x1644019801f024e 0xb401380090026 0xdc2b4801106be 0x2c7c21d80228023) (w 0xd6c0088b2517d6 0x9c1af800907d6 0x2be41dc86bb12f2 0x4cc448401f828e)))))) (q (q (q (q (q (w 0x25e40048565003e 0x51c57c83b90d76 0x4461d878c803f 0x2084414835f164a) (w 0xd6c0a38009003e 0x24a00fc565004e 0xfac37080e704ae 0xaa2011c5cf0732)) (q (w 0xd9c4d489870002 0xfac01182b90e6a 0x62e7839906b6 0x46c0df871d1459) (w 0x8e58f88411052 0x2e8c16a801718c9 0x1cf435f86cb0dce 0xfac5168a530e72))) (q (q (w 0x4458f802706b6 0x2be41cc85d30012 0x2be41f5802303b6 0x1594004801106b6) (w 0x354c63f84ec802f 0x12f466e80bc8047 0x26e41ee850b05f2 0x1afc62a86990e72)) (q (w 0x6fc51382a50d76 0xfac2c88847115a 0xa44fc402d86b6 0xe640ed8023005a) (w 0x2c7c013801315f2 0xd042b280090022 0x21aa011c017003e 0x189463f86bb144e)))) (q (q (q (w 0x20a408d8857037e 0x5c01188411122 0xd6c57c83eb0682 0x7c0048011163e) (w 0x46c64640178aca 0x2c7c420882901b6 0x1dcc23180008047 0xfac5168cfd115a)) (q (w 0x2a6c04040018b9e 0x271463b83990dd2 0x1afc36586e70c62 0xfac00087390e7a) (w 0x1abc1cc85cf06b6 0x159400b852d0046 0x9c58f801f014e 0x241ad8af90b22))) (q (q (w 0xe9462d40018022 0x134c285806a802f 0x9342ce85df098e 0x2be41f5862d0e72) (w 0x2cd200fc01306b6 0x131c262859d05f2 0x1ac2dd819b178e 0x25cc28583f71a3e)) (q (w 0x8e2ef8b5319fe 0x8c0e08031003d 0x4c1ad8af907d6 0x7e35780010022) (w 0x2172011c0110139 0x2bdc67f88df014a 0x21c409886bf16a6 0x33f453784d70e72))))) (q (q (q (q (w 0x22b445d8103037e 0xd6c57c83eb108e 0x8c00880090026 0x9e00086af003e) (w 0x135c06a811f0261 0xfac1a0843b0b9e 0xa6004835b15f2 0x33fc02e873710b5)) (q (w 0x30344588653115e 0xa44228cad1026 0x4c1ad8af907d6 0x7c01180110012) (w 0xa601380010d5e 0x31da016c2f310b5 0x237c0a5802d0876 0x2be42c883bb1916))) (q (q (w 0x7c011800906b6 0xa401380010d5e 0x18b40df81388053 0x5a019c35b0d7e) (w 0x33f44258875037e 0xfac21d80330e72 0x4941c7401786b6 0xefc1fb89ef0b72)) (q (w 0x15ac5d5802d0196 0x22c42c688af19fe 0x9c014801710de 0x240098af90046) (w 0x5e00f86af0002 0x22c31c80870321 0x14c33987390cfa 0x2114656885b0afe)))) (q (q (q (w 0x8e1f588ad0ee6 0x2be41f581cf0261 0x2d45b6402786b6 0x6fc689884b01aa) (w 0x8c1f5843b004e 0x7c00b85c10bc6 0x4400083750d5e 0x2ca457c80130012)) (q (w 0x4400980310022 0xdba000c5690aca 0x7b2004c019002a 0x460df8263040a) (w 0x163c64b82210019 0x4e1e384a30bde 0x32cc3f58077026d 0x1cd435f86710022))) (q (q (w 0x171c22d82530e72 0x5e1f3835b06be 0x19b41b780b51881 0x10ec03b86250d76) (w 0x20ec42d87ed037e 0xd6c54e801710ba 0x13c1af856907ce 0x128c2c7820303b6)) (q (w 0x1c0098ba9078e 0x4e00085ef149a 0x1344ca832103d1 0x32dc19a8c84802f) (w 0x128c1a7802107e2 0x203c1bb8856803f 0x28e40aa40219122 0x8e54e832b003a))))))))) (q (q (q (q (q (q (q (w 0x2a72013c10f0aa5 0x32fc5b480298f92 0x40038569153a 0x19243b6402d8b22) (w 0x70407582130032 0x2d040e98ade8033 0xe401487450046 0x15a40168a9d16fa)) (q (w 0x16441af8001000e 0x135c2bc85048063 0x20b441988231052 0x15a454e802d0062) (w 0x245a016c001000e 0x9419583f71a1a 0x7040038a9d162a 0x8d419c8bdc804b))) (q (q (w 0x2a344c28ca10022 0x1ce43388735004a 0x2df457f873303fe 0xf1c2b48bc7153a) (w 0x40168591000e 0x2ed2012c1db0382 0x9400d8577149a 0x2bfc39c867103b6)) (q (w 0x15a454e8b7d178e 0x96000802d000e 0x1bc4456848701ad 0xd4439c8577022e) (w 0x2da41268aff0036 0x9465f8a4d03b6 0x1c54e8569005a 0x5c56b40258002)))) (q (q (q (w 0x7c01e8401080a 0xd3c0278cbf07e2 0x9400980178946 0x1fca009c35f0002) (w 0x4c10587ff0032 0x5c006822511da 0x76c01c824d0d92 0x13c2f784a30b1e)) (q (w 0x1c54e835f004a 0x3432006c001078e 0x15ec41d87eb04a6 0x159400640138ab2) (w 0xa9424487b6801b 0x150c2b08812802f 0x1d040ed40198fee 0x15941af820f003f))) (q (q (w 0x1afc57e40258e72 0x1fdc2a18077004a 0x76c2b2800d06be 0x122401584d0804b) (w 0x241af87ef1a0a 0x75c12b80fe805b 0xb403b821506de 0x19c4004810d021e)) (q (w 0xd94018c6f10d7e 0x34012835b07ce 0x54015402583b6 0x1fec00e87f8802b) (w 0x1fe2015c43d0876 0x15ec2bb87eb0656 0x2ddc39c802b196a 0x41403b82a5002a))))) (q (q (q (q (w 0x340008007153a 0x56012835b03b6 0x1fb426b842f0ff9 0x1afc39c8b2f16ee) (w 0x340008d0506de 0x941f3835b03b6 0xae00a835f0aca 0x10ec50d81c718b5)) (q (w 0x22ec1d4803388f6 0xca01bc2f110ea 0x214c42e83a90aee 0x1c54e8037085e) (w 0x214c21788748067 0x16645978033054a 0xd6c0ed800d0002 0x134c00e84d707ce))) (q (q (w 0x2d8c42940338aca 0xdbc43a844b085e 0x1ce435f867106e2 0x3400084d70066) (w 0x15941f3835b03b6 0x84c112859e8067 0x10bc25288530b1e 0xf9c0ed800d0bde)) (q (w 0x44b583a9072e 0x6fc04c40378aca 0x20f4396843d0af6 0x7419580b110e6) (w 0xea401b88751a4a 0xcc5bb896b0e66 0x1c54e80150056 0x76c00685910002)))) (q (q (q (w 0x562b2802507ce 0x150c03b8b3b06d5 0xd6c1f380150fee 0x76c2b2800d06be) (w 0x7e1f3801e802b 0x2dac448833917c5 0x313400f873303fe 0x2a74269801d115a)) (q (w 0x159411a83c9000e 0x540008ca70682 0xb4c0328466803f 0x15dc626847f0a6e) (w 0x1afc3b983e706b6 0x1cec4f987390dfa 0x4b442d402596ee 0x2c4457884518d6))) (q (q (w 0x22b400e832b0932 0x2a74437801f004a 0x15940ed800d000e 0x540008ca70682) (w 0x3404008885e803f 0x4b442940258bb6 0x8c0128873107a 0xcac24c80b118d6)) (q (w 0xf240ed800d003a 0x7fc39c86f10e6a 0x7c26b8b770e66 0x159400a8ca70682) (w 0x8e0008007153a 0x19ac19f80110475 0xce404580a3108e 0x72c570811b0222)))))) (q (q (q (q (q (w 0xa9424287530d62 0x27cc00480231a4a 0x1cec39a86f10d7e 0x44c26b8b770e72) (w 0xd041ad83e7003e 0x2a7409f8ca7046a 0x15940068591000e 0x400a83c903b6)) (q (w 0x2dac0a880208013 0x22b40ff825d108a 0x1ccc38f82630ede 0xf9c0318a8d0286) (w 0x12a408b8d2518d6 0xd7c0008007153a 0x76c2b2800d0b22 0x541a08009014e))) (q (q (w 0x89c19c87c88023 0x15940038a9d0b22 0x5400480010792 0x1c2c88028803f) (w 0x8600480010aca 0x8e2f983c900a1 0x8c09281e508e9 0x1fc06384010716)) (q (w 0xf242f980f71ace 0x1bc4012402380d2 0x290439c8735171e 0x147c26987a502ae) (w 0x232014c60f09f6 0x76c54e80b1004a 0x7c00a83410792 0x2430781570042)))) (q (q (q (w 0x1bc439a8565001a 0x400385970e72 0x6c2bd84a0804b 0x165c39f861315de) (w 0x4400f80210046 0x340ed80150012 0x40038a9d0b22 0x131c25f84d28037)) (q (w 0x1c54e80290036 0x7c1a083c90aca 0x2400880210046 0x1644000800d002a) (w 0x22200dc1db049a 0x216c42284fb0af6 0x134c26b84bf1026 0x10042d2402b898e))) (q (q (w 0x2bbc1f387148067 0x1644011801b02c6 0x3400481db000e 0x440198995003e) (w 0x400a80210176 0xa417f80248037 0x315c0ce824d0056 0x265400d82330b16)) (q (w 0x7c01080bb0066 0x1c54e83410022 0xf240ed8565001a 0x460048001002a) (w 0x131c060807513a1 0x1c1469b838f085a 0x26542378203000a 0x78c289858f185e))))) (q (q (q (q (w 0x1a41e481db0922 0x442f7800d0012 0x1600080150176 0xa9400181cb1a29) (w 0xbc02380430876 0xf9c1ad84830b22 0x3ec5d483930007 0x1c54e838f0802)) (q (w 0x1a41e481db0aca 0x44296800d0012 0x1400080150176 0x41c0058c308037) (w 0x62c068813d0336 0x2540d982950526 0x1004334400b81ee 0xebc00589950696))) (q (q (w 0x2545d480030466 0x2a7405d80050036 0x76c2b2835f000e 0x340048069002a) (w 0x400885ef0a5a 0xa745ca8608800b 0xcc419a82af01a6 0xd2c5ed8b190872)) (q (w 0x31c1d785ef00b2 0x6e1e480f70466 0x3dc2f7815d17b5 0x151458c401f8466) (w 0x7c61c80df0526 0x3dc11980c70036 0x6e2f783c918d6 0x7e0778091018d)))) (q (q (q (w 0x10dc02580d3155d 0xfca010c0c90866 0x1ce437e8c09054a 0x120c269812902ae) (w 0x2dcc60584be8047 0x84079850f0dba 0x9600f8417132a 0xa625f817d0a9d)) (q (w 0x3cc06480d30871 0x16c1a580290dba 0x7c01180250a1a 0xf9c00182270b1e) (w 0x16440038a9d1682 0x17bc29683c903b6 0x1a400880050036 0x342b280150012))) (q (q (w 0x7c2001c35f0002 0x76c54e84fb028a 0x159400480690036 0x89c51c835f001a) (w 0xf2400184910b1e 0x1400a80110bde 0x3f200fc001000e 0x19f457782e503d6)) (q (w 0x9342cb87390ce2 0x98423784c70242 0x80c1138a39003e 0x6c00184910b1e) (w 0x1a400885ef000a 0x76c00a83c90012 0xd7c00080070aca 0xea44294003801a))))))) (q (q (q (q (q (q (w 0x15a400140058fda 0x1dc1d481ae8007 0x2a745b480028013 0x25f2008c001000e) (w 0x21742c7845f076e 0x10bc252885310b6 0x170400685910022 0x1c54e80030b8e)) (q (w 0x316a008c5690002 0x216c002885d037e 0x2ea441d882310a6 0x4411282350462) (w 0x171c006835b07ce 0x40038a9d0006 0x244a008c01d0ad2 0xeb403684bf0976))) (q (q (w 0x24ea00ac4910a12 0x89c69e87ed0abe 0x43c2448121002a 0x216c4048491075a) (w 0xd7c5be882310a6 0x2a7400185c7001a 0x560088001000e 0x11b403687991225)) (q (w 0x142424883ad1292 0x4400185c10002 0x12200ec0150442 0x21d4458884b04b2) (w 0x88400e88330ffa 0x342c880150466 0x1c54e80030b86 0xa6a00ac0110002)))) (q (q (q (w 0x3c1db88d9065e 0x12441d6846d0b1e 0x170400680010a12 0x22007c0150006) (w 0x30a4376400986b6 0x243f3810f08a2 0x2621d835b054a 0x43c0e089311391)) (q (w 0x243f7880b042a 0x15dc00c835b0876 0x3c1af835b0142 0x4400185c30682) (w 0x40038a9d001a 0x138435381188013 0xea401a87110926 0x30ec3f48805054a))) (q (q (w 0x243af8825105a 0xd6c24184190142 0x441a0800f07ce 0x2a7400680030b86) (w 0x48a004c001000e 0x8406f801b0016 0xebc63580f7018e 0x2e1e480690466)) (q (w 0x6fc4cb82270671 0x215c48f86ed0c4a 0x117c21d810f0aee 0x214c42d880910ba) (w 0x241e481db0016 0xd04007848306b6 0x1704006859106be 0x2a7400185c70b86))))) (q (q (q (q (w 0x15a40088001000e 0xd5408640098aca 0x1bb435d8b3f0a86 0xd7c08a862500ee) (w 0x15dc007c1c106b6 0x120c1a0800b0142 0x17041af8007153a 0x465a9835b0ad2)) (q (w 0x4400ac42f0681 0x12642c740118ad2 0x1aec59f40198462 0x1fdc65680770c4a) (w 0x27c4439401b8a86 0x7621e87fb102e 0xd7c00e85430dd5 0x342b2835b0012))) (q (q (w 0xd6c1af801a803b 0x434013802c8037 0x189437686bb0cda 0x7400d8d41037e) (w 0x31ac6338203125e 0x641a084910b1e 0x17042c8835f0022 0x1c54e80030b86)) (q (w 0xedc004856509a6 0xd6c000800d0ad2 0x69a008c1db07ce 0x285c1ad86cb0062) (w 0x12440ed8c6b18ce 0x15941a0800909a6 0x2a7400680030b86 0xf9c0088001000e)))) (q (q (q (w 0x2c00780a08033 0x2d4c5a0848318b2 0xd041ad83e70032 0x342c8835f0ad2) (w 0x2a7400185c30b82 0x15942698001000e 0x1fda005c0110012 0x1ce435f8031131e)) (q (w 0xd6c084824d0b3a 0x1594269800d06be 0x2c1e480110012 0xf9c0ed85690002) (w 0x2c2b480148017 0x2a7400185c3001a 0x2e2b28001000e 0x4c2ce81c718a9))) (q (q (w 0x9fc39c832b08a6 0x1b1435f885d1206 0x1462f87110d82 0x329c5768ad31046) (w 0x134c2c8835f0ad2 0x2442f843d16fa 0x214c2b2885b054a 0xc2e3800d0016)) (q (w 0x160008007153a 0x246c1b781c90b39 0x163c1018776801f 0x9fc5be85c10922) (w 0x1bd4350807b0dee 0x214c2698809002e 0x216c004885f001a 0x159400285691046)))))) (q (q (w 0x1c54e80030b8e 0x3a008c00b0002 0x21745768ad30aee 0x240c350873b0022) (w 0x5c24488230dea 0xa9400288090ad2 0x214c42d885f087a 0x242b284d30016)) (q (w 0x2a7400680030b8e 0x16441af8001000e 0x29e43c185671442 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h13 h17 h23 h29 h33 h39 h45 h60 h122 h123
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u93 := (R u29 Z1428 29)
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4030,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,(R (R Z1374 u89 89) u123 123),Z2413,Z3321⟩,⟨⟨Z474,Z4116,Z474,Z474⟩,Z1601,Z2654,Z3579⟩,⟨(R u65 Z821 65),(R (R Z1904 u69 69) u109 109),Z2811,Z3791⟩,⟨(R u70 Z1091 70),Z2193,(R u57 Z3015 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4048,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1408,Z2450,Z3376⟩,⟨⟨Z522,Z4141,Z522,Z522⟩,Z1704,Z2688,Z3645⟩,⟨Z898,(R u70 Z1950 70),Z2846,Z3835⟩,⟨(R u71 Z1155 71),Z2230,(R u122 Z3195 122),Z3957⟩⟩,⟨⟨⟨Z190,Z4067,Z190,Z190⟩,(R u29 (R u13 Z1445 13) 29),(R (R Z2511 u17 17) u33 33),Z3433⟩,⟨⟨Z575,Z4157,Z575,Z575⟩,Z1778,(R Z2750 u125 125),Z3712⟩,⟨Z952,Z2025,Z2885,Z3880⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2261,Z3264,Z3979⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4098,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u29 Z1538 29),Z2616,Z3515⟩,⟨(R u71 Z732 71),Z1824,Z2770,Z3759⟩,⟨Z1003,Z2124,(R (R (R u57 Z2929 57) u58 58) u61 61),Z3909⟩,⟨Z1333,(R u45 Z2330 45),Z3296,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1378,Z2418,Z3328⟩,⟨⟨(R (R Z500 u9 9) u15 15),(R Z4120 u60 60),(R (R Z500 u9 9) u15 15),(R (R Z500 u9 9) u15 15)⟩,Z1613,Z2663,Z3593⟩,⟨Z845,(R u6 Z1915 6),Z2833,Z3806⟩,⟨(R u70 Z1099 70),Z2201,(R u122 Z3092 122),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4053,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1414,Z2460,Z3384⟩,⟨⟨Z528,Z4145,Z528,Z528⟩,(R Z1716 u33 33),Z2696,Z3654⟩,⟨Z928,(R u71 Z1991 71),Z2855,Z3841⟩,⟨Z1178,Z2238,(R Z3232 u61 61),Z3965⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),Z4072,(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,(R u29 Z1485 29),Z2553,Z3470⟩,⟨⟨Z579,Z4161,Z579,Z579⟩,Z1789,Z2754,Z3718⟩,⟨Z972,Z2042,Z2906,Z3884⟩,⟨Z1275,Z2268,Z3272,Z3986⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4102,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1566,Z2620,Z3545⟩,⟨(R (R Z763 u14 14) u15 15),Z1832,Z2782,Z3763⟩,⟨Z1043,Z2139,(R u122 (R u121 Z2976 121) 122),Z3915⟩,⟨Z1342,(R u45 Z2337 45),Z3301,Z4016⟩⟩⟩,⟨⟨⟨⟨Z35,Z4040,Z35,Z35⟩,Z1386,(R Z2430 u109 109),Z3337⟩,⟨⟨Z506,Z4125,Z506,Z506⟩,Z1636,Z2678,Z3615⟩,⟨Z863,(R u6 Z1925 6),Z2837,Z3824⟩,⟨(R u71 Z1139 71),(R (R Z2220 u105 105) u123 123),Z3158,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4058,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1419,Z2482,Z3390⟩,⟨⟨Z537,Z4149,Z537,Z537⟩,Z1746,Z2712,Z3666⟩,⟨Z935,(R u71 Z1999 71),Z2865,Z3868⟩,⟨Z1196,Z2250,Z3245,Z3971⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4076,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1492,(R Z2565 u58 58),Z3495⟩,⟨⟨(R u70 Z676 70),(R Z4165 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1799,Z2760,Z3724⟩,⟨Z976,Z2059,Z2910,Z3896⟩,⟨(R Z1292 u58 58),(R u45 (R u13 Z2280 13) 45),Z3279,Z3995⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4107,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1578,(R (R Z2644 u113 113) u123 123),Z3566⟩,⟨Z775,Z1848,Z2792,Z3778⟩,⟨(R u6 Z1069 6),(R Z2143 u58 58),(R u122 (R u121 Z2980 121) 122),Z3923⟩,⟨Z1348,(R Z2376 u109 109),Z3308,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4044,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1400 u60 60),Z2435,Z3353⟩,⟨⟨Z513,(R Z4129 u60 60),Z513,Z513⟩,(R u65 Z1673 65),Z2682,Z3620⟩,⟨Z892,(R u70 Z1944 70),Z2841,Z3828⟩,⟨(R u71 Z1148 71),Z2224,(R (R Z3181 u58 58) u61 61),Z3950⟩⟩,⟨⟨⟨Z163,Z4062,Z163,Z163⟩,Z1427,Z2487,Z3424⟩,⟨⟨Z560,Z4153,Z560,Z560⟩,(R (R Z1772 u33 33) u39 39),(R Z2724 u61 61),Z3696⟩,⟨Z945,(R u71 Z2004 71),Z2881,Z3876⟩,⟨Z1210,Z2256,(R (R Z3258 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4094,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1520,Z2594,Z3509⟩,⟨(R u71 Z720 71),Z1804,Z2765,Z3735⟩,⟨Z998,(R u57 Z2067 57),(R u57 Z2922 57),Z3901⟩,⟨Z1322,(R u45 (R u13 Z2289 13) 45),Z3292,Z4005⟩⟩,⟨⟨⟨(R (R Z442 u9 9) u14 14),Z4111,(R (R Z442 u9 9) u14 14),(R (R Z442 u9 9) u14 14)⟩,Z1587,Z2648,Z3572⟩,⟨Z786,Z1852,Z2805,Z3784⟩,⟨(R u6 Z1076 6),Z2180,(R u57 Z3011 57),Z3929⟩,⟨(R (R Z1370 u89 89) u123 123),(R u45 Z2383 45),Z3317,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1375,Z2414,Z3322⟩,⟨⟨Z484,Z4117,Z484,Z484⟩,Z1609,Z2657,Z3581⟩,⟨(R u65 Z824 65),Z1905,Z2817,Z3792⟩,⟨(R u70 Z1093 70),Z2194,(R u122 Z3089 122),Z3935⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,Z1409,Z2456,Z3378⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,Z1705,Z2690,Z3651⟩,⟨Z907,(R u70 Z1951 70),Z2847,Z3837⟩,⟨(R u71 Z1156 71),Z2232,Z3211,Z3959⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4069,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R u29 Z1450 29) u61 61),Z2541,Z3437⟩,⟨⟨Z576,Z4158,Z576,Z576⟩,Z1780,(R (R Z2751 u113 113) u125 125),Z3713⟩,⟨Z955,Z2028,Z2902,Z3881⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2262,Z3266,Z3981⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4099 u60 60),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1541,Z2617,Z3517⟩,⟨Z739,Z1825,Z2771,Z3760⟩,⟨Z1004,Z2126,(R u122 (R u121 Z2973 121) 122),Z3910⟩,⟨Z1334,(R u45 Z2332 45),Z3297,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1380,Z2425,Z3331⟩,⟨⟨Z501,Z4121,Z501,Z501⟩,Z1623,Z2666,Z3596⟩,⟨Z856,(R u6 Z1918 6),Z2834,Z3816⟩,⟨(R u70 Z1100 70),Z2214,(R u122 Z3093 122),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1416,Z2461,Z3385⟩,⟨⟨Z529,Z4146,Z529,Z529⟩,Z1743,Z2700,Z3656⟩,⟨Z929,(R u71 Z1993 71),Z2857,Z3854⟩,⟨Z1181,Z2241,(R Z3233 u61 61),Z3967⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4073,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u29 Z1486 29),Z2560,Z3472⟩,⟨⟨(R u70 Z670 70),(R Z4162 u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1794,Z2755,Z3719⟩,⟨Z973,Z2045,Z2907,Z3885⟩,⟨Z1277,Z2269,Z3273,Z3989⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4103,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1567,Z2639,Z3546⟩,⟨Z766,Z1844,Z2783,Z3767⟩,⟨(R (R Z1051 u69 69) u93 93),(R Z2140 u58 58),(R u122 (R u121 Z2977 121) 122),Z3917⟩,⟨Z1344,Z2341,Z3302,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4041,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1387,(R Z2431 u109 109),Z3339⟩,⟨⟨Z507,Z4126,Z507,Z507⟩,Z1638,Z2679,Z3616⟩,⟨(R Z866 u17 17),(R u70 Z1935 70),Z2838,Z3825⟩,⟨(R u71 Z1142 71),(R Z2221 u123 123),Z3172,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4059,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1420,Z2483,Z3412⟩,⟨⟨Z551,(R Z4150 u60 60),Z551,Z551⟩,Z1754,Z2719,Z3670⟩,⟨Z937,(R u71 Z2000 71),Z2869,Z3873⟩,⟨Z1198,Z2252,Z3246,Z3972⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),Z4090,(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,Z1494,(R Z2566 u58 58),Z3501⟩,⟨⟨(R u70 Z677 70),(R Z4166 u60 60),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1800,Z2761,Z3725⟩,⟨Z977,Z2060,Z2911,Z3897⟩,⟨(R Z1293 u58 58),(R u45 (R u13 Z2283 13) 45),Z3280,Z3999⟩⟩,⟨⟨⟨(R (R (R Z417 u77 77) u89 89) u105 105),Z4108,(R (R (R Z417 u77 77) u89 89) u105 105),(R (R (R Z417 u77 77) u89 89) u105 105)⟩,Z1579,(R Z2645 u123 123),Z3568⟩,⟨Z778,Z1849,Z2800,Z3780⟩,⟨(R u6 Z1071 6),(R u122 Z2160 122),(R u122 (R u121 Z2981 121) 122),Z3925⟩,⟨Z1353,(R Z2378 u109 109),Z3309,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4045 u60 60),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1405,Z2437,Z3372⟩,⟨⟨Z516,Z4130,Z516,Z516⟩,(R u65 Z1679 65),Z2683,Z3632⟩,⟨Z895,(R u70 Z1946 70),Z2843,Z3829⟩,⟨(R u71 Z1150 71),Z2225,(R Z3182 u61 61),Z3953⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,(R u29 (R u13 Z1431 13) 29),(R u57 Z2490 57),Z3425⟩,⟨⟨Z561,Z4154,Z561,Z561⟩,Z1774,Z2729,Z3707⟩,⟨Z947,Z2011,Z2882,Z3877⟩,⟨Z1212,Z2257,(R (R Z3259 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4095,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1532 u93 93),Z2601,Z3510⟩,⟨(R u71 Z721 71),Z1820,Z2766,Z3737⟩,⟨Z999,(R u57 (R u45 Z2070 45) 57),(R u57 Z2926 57),Z3903⟩,⟨Z1328,(R u45 (R u13 Z2291 13) 45),Z3293,Z4007⟩⟩,⟨⟨⟨(R (R Z443 u9 9) u14 14),Z4112,(R (R Z443 u9 9) u14 14),(R (R Z443 u9 9) u14 14)⟩,Z1589,Z2650,Z3574⟩,⟨Z787,(R u45 Z1860 45),Z2806,Z3786⟩,⟨(R u6 Z1077 6),Z2181,(R u57 Z3012 57),Z3931⟩,⟨(R (R Z1371 u89 89) u123 123),(R u45 Z2385 45),Z3318,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1376,Z2415,Z3324⟩,⟨⟨(R (R Z495 u9 9) u15 15),Z4118,(R (R Z495 u9 9) u15 15),(R (R Z495 u9 9) u15 15)⟩,Z1610,Z2659,Z3589⟩,⟨(R u65 Z830 65),(R u6 Z1909 6),(R (R Z2829 u23 23) u39 39),Z3801⟩,⟨(R u70 Z1095 70),Z2195,(R u122 Z3090 122),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4051,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1410,Z2458,Z3380⟩,⟨⟨Z526,Z4143,Z526,Z526⟩,Z1707,Z2691,Z3652⟩,⟨(R (R Z919 u17 17) u23 23),Z1952,Z2849,Z3839⟩,⟨Z1163,Z2234,Z3219,Z3960⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4070,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1481,Z2547,Z3439⟩,⟨⟨Z577,(R Z4159 u60 60),Z577,Z577⟩,Z1783,(R (R Z2752 u113 113) u125 125),Z3715⟩,⟨Z958,(R Z2033 u39 39),Z2904,Z3882⟩,⟨Z1269,Z2265,Z3267,Z3983⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4100,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u29 Z1547 29),Z2618,Z3519⟩,⟨Z758,Z1829,Z2776,Z3761⟩,⟨(R u29 Z1013 29),Z2132,(R u122 (R u121 Z2974 121) 122),Z3913⟩,⟨Z1336,(R u45 Z2334 45),Z3299,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4037,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1381,Z2427,Z3333⟩,⟨⟨Z503,Z4122,Z503,Z503⟩,Z1634,Z2675,Z3613⟩,⟨Z858,(R u6 Z1920 6),Z2835,Z3817⟩,⟨(R u70 Z1102 70),(R (R Z2217 u105 105) u123 123),(R u122 Z3094 122),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4056,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1417,Z2470,Z3386⟩,⟨⟨Z533,Z4147,Z533,Z533⟩,Z1744,Z2703,Z3658⟩,⟨Z931,(R u71 Z1994 71),Z2859,Z3861⟩,⟨(R Z1184 u23 23),(R Z2248 u60 60),(R Z3234 u61 61),Z3968⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4074 u60 60),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u29 Z1488 29),(R Z2562 u58 58),Z3488⟩,⟨⟨(R u70 Z673 70),Z4163,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1795,Z2758,Z3721⟩,⟨Z974,Z2051,Z2908,Z3886⟩,⟨Z1290,Z2271,Z3274,Z3991⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4105,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1569,(R (R Z2641 u113 113) u123 123),Z3563⟩,⟨Z771,Z1846,Z2784,Z3775⟩,⟨(R u6 Z1063 6),(R Z2141 u58 58),(R u122 (R u121 Z2978 121) 122),Z3919⟩,⟨Z1345,Z2343,Z3303,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4042,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1389,(R Z2432 u109 109),Z3341⟩,⟨⟨Z510,Z4127,Z510,Z510⟩,Z1639,Z2680,Z3617⟩,⟨(R Z868 u17 17),(R u70 Z1938 70),Z2839,Z3826⟩,⟨(R u71 Z1144 71),(R (R Z2222 u105 105) u123 123),(R (R Z3179 u58 58) u61 61),Z3947⟩⟩,⟨⟨⟨Z161,(R Z4060 u60 60),Z161,Z161⟩,Z1421,Z2484,Z3415⟩,⟨⟨Z552,Z4151,Z552,Z552⟩,(R (R Z1768 u33 33) u39 39),(R Z2721 u61 61),Z3689⟩,⟨Z939,(R u71 Z2002 71),Z2871,Z3874⟩,⟨Z1200,Z2254,Z3247,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4091,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1496,(R Z2567 u58 58),Z3503⟩,⟨⟨(R u70 Z679 70),Z4167,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1801,Z2762,Z3727⟩,⟨Z983,Z2061,(R u57 Z2920 57),Z3899⟩,⟨(R Z1294 u58 58),(R u45 (R u13 Z2285 13) 45),Z3284,Z4001⟩⟩,⟨⟨⟨Z421,Z4109,Z421,Z421⟩,(R Z1581 u93 93),(R (R Z2646 u113 113) u123 123),Z3569⟩,⟨Z781,Z1850,Z2801,Z3782⟩,⟨(R u6 Z1073 6),Z2170,(R u122 (R u121 Z2982 121) 122),Z3927⟩,⟨Z1354,(R Z2380 u109 109),Z3310,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4046,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1406,Z2439,Z3373⟩,⟨⟨Z519,Z4131,Z519,Z519⟩,(R (R Z1687 u105 105) u113 113),Z2684,Z3641⟩,⟨Z896,(R u70 Z1947 70),Z2844,Z3830⟩,⟨(R u71 Z1152 71),Z2227,(R (R Z3183 u58 58) u61 61),Z3954⟩⟩,⟨⟨⟨Z188,Z4065,Z188,Z188⟩,(R u29 (R u13 Z1434 13) 29),(R u57 Z2493 57),Z3427⟩,⟨⟨Z567,(R Z4155 u60 60),Z567,Z567⟩,Z1775,(R (R Z2747 u113 113) u125 125),Z3708⟩,⟨Z949,Z2022,Z2883,Z3878⟩,⟨Z1213,Z2258,(R (R Z3260 u123 123) u125 125),Z3977⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4096,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1534,Z2606,Z3512⟩,⟨(R u71 Z729 71),Z1822,Z2767,Z3756⟩,⟨Z1001,(R u57 (R u45 Z2076 45) 57),(R u57 Z2927 57),Z3905⟩,⟨Z1330,(R (R u45 Z2297 45) u61 61),Z3294,(R Z4009 u60 60)⟩⟩,⟨⟨⟨Z448,Z4113,Z448,Z448⟩,Z1590,Z2651,Z3575⟩,⟨Z789,(R (R (R Z1875 u5 5) u33 33) u39 39),Z2807,Z3787⟩,⟨(R u70 Z1086 70),Z2191,(R u57 Z3013 57),Z3932⟩,⟨(R (R Z1372 u89 89) u123 123),Z2388,Z3319,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4033,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1377,Z2416,Z3327⟩,⟨⟨(R (R Z496 u9 9) u15 15),Z4119,(R (R Z496 u9 9) u15 15),(R (R Z496 u9 9) u15 15)⟩,Z1611,Z2660,Z3591⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1912 6),(R (R Z2831 u23 23) u39 39),Z3803⟩,⟨(R u70 Z1097 70),Z2196,(R u122 Z3091 122),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1411,Z2459,Z3382⟩,⟨⟨Z527,(R Z4144 u60 60),Z527,Z527⟩,Z1710,Z2693,Z3653⟩,⟨(R (R Z924 u17 17) u23 23),(R u71 Z1988 71),Z2850,Z3840⟩,⟨Z1176,Z2236,Z3231,Z3963⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4071,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u29 Z1482 29),Z2548,Z3469⟩,⟨⟨Z578,Z4160,Z578,Z578⟩,Z1786,Z2753,Z3716⟩,⟨Z969,(R Z2035 u39 39),Z2905,Z3883⟩,⟨Z1274,Z2266,Z3268,Z3985⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4101,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1565,Z2619,Z3524⟩,⟨(R (R Z760 u14 14) u15 15),Z1830,Z2780,Z3762⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),(R Z2138 u58 58),(R u122 (R u121 Z2975 121) 122),Z3914⟩,⟨Z1339,(R u45 Z2335 45),Z3300,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4038,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1383,(R Z2429 u109 109),Z3335⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,Z1635,Z2677,Z3614⟩,⟨Z860,(R u6 Z1923 6),Z2836,Z3823⟩,⟨(R u70 Z1103 70),(R (R Z2219 u105 105) u123 123),(R Z3103 u123 123),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4057,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1418,Z2479,Z3388⟩,⟨⟨Z534,Z4148,Z534,Z534⟩,Z1745,Z2706,Z3665⟩,⟨Z933,(R u71 Z1997 71),Z2862,Z3866⟩,⟨(R Z1187 u23 23),(R Z2249 u60 60),(R Z3237 u61 61),Z3969⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4075,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u29 Z1490 29),(R Z2563 u58 58),Z3491⟩,⟨⟨(R u70 Z674 70),Z4164,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1798,Z2759,Z3722⟩,⟨Z975,Z2054,Z2909,Z3895⟩,⟨(R Z1291 u58 58),(R u45 Z2278 45),Z3278,Z3993⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4106,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1570,(R (R Z2642 u113 113) u123 123),Z3564⟩,⟨Z772,Z1847,Z2791,Z3776⟩,⟨(R u6 Z1067 6),(R Z2142 u58 58),(R u122 (R u121 Z2979 121) 122),Z3920⟩,⟨Z1346,Z2346,Z3307,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4043,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1392,(R Z2434 u109 109),Z3352⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,(R u65 Z1670 65),Z2681,Z3619⟩,⟨Z886,(R u70 Z1941 70),Z2840,Z3827⟩,⟨(R u71 Z1146 71),Z2223,(R (R Z3180 u58 58) u61 61),Z3949⟩⟩,⟨⟨⟨Z162,Z4061,Z162,Z162⟩,Z1422,Z2486,Z3422⟩,⟨⟨Z553,Z4152,Z553,Z553⟩,(R (R Z1769 u33 33) u39 39),(R Z2722 u61 61),Z3690⟩,⟨Z942,(R u71 Z2003 71),Z2880,Z3875⟩,⟨Z1207,Z2255,Z3257,(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4092,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1499,(R Z2590 u113 113),Z3508⟩,⟨(R u71 Z717 71),Z1802,Z2764,Z3733⟩,⟨Z994,Z2062,(R u57 Z2921 57),Z3900⟩,⟨(R Z1295 u58 58),(R u45 Z2287 45),Z3291,Z4003⟩⟩,⟨⟨⟨Z437,(R Z4110 u60 60),Z437,Z437⟩,(R Z1584 u93 93),Z2647,Z3570⟩,⟨Z784,Z1851,Z2804,Z3783⟩,⟨(R u6 Z1074 6),Z2179,(R u57 Z3010 57),Z3928⟩,⟨Z1365,Z2382,Z3314,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4047,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1407,Z2444,Z3375⟩,⟨⟨Z521,Z4140,Z521,Z521⟩,Z1693,Z2687,Z3644⟩,⟨Z897,(R u70 Z1949 70),Z2845,Z3833⟩,⟨(R u71 Z1153 71),Z2228,(R Z3184 u58 58),Z3955⟩⟩,⟨⟨⟨Z189,Z4066,Z189,Z189⟩,(R u29 (R u13 Z1436 13) 29),(R u57 Z2499 57),Z3432⟩,⟨⟨Z570,Z4156,Z570,Z570⟩,Z1777,(R (R Z2748 u113 113) u125 125),Z3710⟩,⟨Z951,Z2023,Z2884,Z3879⟩,⟨(R u57 Z1220 57),Z2259,(R (R Z3263 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨Z315,Z4097,Z315,Z315⟩,(R u29 Z1535 29),Z2615,Z3514⟩,⟨(R u71 Z730 71),Z1823,Z2768,Z3758⟩,⟨Z1002,Z2117,(R u57 Z2928 57),Z3907⟩,⟨Z1332,Z2329,Z3295,(R Z4010 u60 60)⟩⟩,⟨⟨⟨Z472,Z4115,Z472,Z472⟩,Z1595,Z2653,Z3578⟩,⟨Z790,(R (R Z1900 u69 69) u109 109),Z2808,Z3789⟩,⟨(R u70 Z1089 70),Z2192,(R u57 Z3014 57),(R Z3933 u60 60)⟩,⟨(R Z1373 u123 123),(R u45 Z2394 45),Z3320,(R Z4029 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
