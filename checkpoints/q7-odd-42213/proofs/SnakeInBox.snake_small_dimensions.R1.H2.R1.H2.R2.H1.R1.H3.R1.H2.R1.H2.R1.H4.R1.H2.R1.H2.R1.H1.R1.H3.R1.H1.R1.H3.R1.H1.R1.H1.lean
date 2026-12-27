import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s118094 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12885426211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992653) (lf 14564384921) (lf 8389615707)) (node (node (lf 927828394321764486) (lf 1925187) (lf 927828394321764486) (lf 927828394321764486)) (lf 16845873339) (lf 999920078052524192) (lf 3318163)) (node (lf 1677910037) (lf 56630687948871) (lf 1080992019110461640) (lf 3375445)) (node (lf 18143888220177) (lf 14027448521) (lf 811059) (lf 105562780467216))) (node (node (node (lf 10000375941) (lf 17046986878) (lf 10000375941) (lf 10000375941)) (lf 7583703057) (lf 68725718605909) (lf 114852675792886373586534460)) (node (node (lf 10403094675) (lf 139651399532616) (lf 10403094675) (lf 10403094675)) (lf 106115557138605) (lf 125909316706469) (lf 3490073)) (node (lf 972865490711117960) (lf 99135754527527676485877828) (lf 139104396091621) (lf 3514795)) (node (lf 3557138469) (lf 14698602707) (lf 8121131093) (lf 105563317338136))) (node (node (node (lf 7305658333200028598407) (lf 105565330604086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 93091568025196665124454420) (lf 69825364418591) (lf 115457138711701987074490430)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (lf 69823216607263) (lf 131407277777063) (lf 3522857)) (node (lf 33537319477261) (lf 1925325) (lf 140203907735727) (lf 3482023)) (node (lf 127005875364007) (lf 9003002018649834406036) (lf 2023543) (lf 98966515908636))) (node (node (node (lf 24740957921293) (lf 109964048269376) (lf 24740957921293) (lf 24740957921293)) (lf 16510279830) (lf 17248805081) (lf 17249067261)) (node (node (lf 118207768879251) (lf 17046683755) (lf 118207768879251) (lf 118207768879251)) (lf 1613893) (lf 8121032805) (lf 3211577)) (node (lf 34636696870927) (lf 15906480269) (lf 111225898279994892218925104) (lf 3391869)) (node (lf 1433773) (lf 9076798002144061571270) (lf 17114783927) (lf 105563719991326)))) (node (node (node (node (lf 1204359) (lf 14228414548) (lf 1204359) (lf 1204359)) (lf 11879702671) (lf 136903762026649) (lf 17114833147)) (node (node (lf 82209907429036952849072136) (lf 16644595832) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 68723570860085) (lf 1153042465383121056) (lf 3547567)) (node (lf 84122774184073) (lf 127007083520135) (lf 1925227) (lf 3490133)) (node (lf 12953329823) (lf 16174948557) (lf 2056437) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 16980353243) (lf 9445872513900345000124)) (node (node (lf 1220629) (lf 15772319828) (lf 1220629) (lf 1220629)) (lf 139101174472877) (lf 130307497435301) (lf 3522845)) (node (lf 32437673615379) (lf 99135754527527676485861384) (lf 9298240007368016167084) (lf 3424613)) (node (lf 88255274414894044026257412) (lf 48933972369429) (lf 7852564565) (lf 116558433779736))) (node (node (node (lf 1677860873) (lf 116560447045686) (lf 1677860873) (lf 1677860873)) (lf 134153036538020) (lf 14967038159) (lf 1153061709118619870)) (node (node (lf 117110136316053) (lf 138553766936676) (lf 117110136316053) (lf 117110136316053)) (lf 141300197728417) (lf 9076870068535266394278) (lf 3309867)) (node (lf 85837127663780156267462668) (lf 1925339) (lf 8855513644349823500462) (lf 3506547)) (node (lf 1035923583015338118) (lf 1761367) (lf 8523800679) (lf 109961632350236))) (node (node (node (lf 112709673787525) (lf 126456722931776) (lf 112709673787525) (lf 112709673787525)) (lf 450585) (lf 17248805025) (lf 17249050873)) (node (node (lf 100615582834823) (lf 139654083887216) (lf 100615582834823) (lf 100615582834823)) (lf 117111747322053) (lf 8121032777) (lf 3440961)) (node (lf 86441664369572614550765582) (lf 14027448519) (lf 9445818464107209818288) (lf 3539325)) (node (lf 1925295) (lf 9076798002144061472918) (lf 2039929) (lf 117658348077086)))) (node (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452239) (lf 136903761928345) (lf 9372081034554964132026)) (node (node (lf 7674566190327676371080) (lf 116561655005256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661785629) (lf 15504023779) (lf 3408145)) (node (lf 119307280507017) (lf 8486466154191170060422) (lf 1941613) (lf 3424599)) (node (lf 10805780625) (lf 16174948497) (lf 2023651) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 125356405981236) (lf 10134560903) (lf 10134560903)) (lf 1080961229026328720) (lf 14832803997) (lf 2089087)) (node (node (lf 46731190509573) (lf 139652204838996) (lf 46731190509573) (lf 46731190509573)) (lf 139100905971869) (lf 9003074083391570215076) (lf 3473695)) (node (lf 837756402579759250) (lf 8560262142083443769540) (lf 1957999) (lf 3408231)) (node (lf 810742502000967812) (lf 102762089264516544363790356) (lf 16712114405) (lf 10201423896))) (node (node (node (lf 110511187370119) (lf 12214689846) (lf 110511187370119) (lf 110511187370119)) (lf 1098981675319459988) (lf 14966972575) (lf 2105473)) (node (node (lf 7822122132367603810436) (lf 136354877866086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 140750441808032) (lf 1908841) (lf 3375413)) (node (lf 121508719730837) (lf 5167947789) (lf 70926084202605) (lf 3424633)) (node (lf 401445) (lf 103367511432038939215151126) (lf 7986798647) (lf 126454307012636))) (node (node (node (lf 17043571204103) (lf 136352327729216) (lf 17043571204103) (lf 17043571204103)) (lf 991285) (lf 17248788689) (lf 17249018097)) (node (lf 118209782145171) (lf 117111478853765) (lf 136905372803303) (lf 3408201)) (node (lf 999887088878043278) (lf 13893165199) (lf 958563) (lf 3441023)) (node (lf 7315267629) (lf 48934106603545) (lf 136905641238745) (lf 131951999451166)))) (node (node (node (node (lf 9463472261) (lf 16643981347) (lf 9463472261) (lf 9463472261)) (lf 3288702993) (lf 14967087323) (lf 114852675792889672658419804)) (node (node (lf 7674638256168252833928) (lf 15772221512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115557187741) (lf 107598678076773038304280612) (lf 3375385)) (node (lf 720660063086346376) (lf 40136939708425) (lf 68727060930637) (lf 3359067)) (node (lf 1351843) (lf 6107619411) (lf 1126035163149254866) (lf 10200834072))) (node (node (node (lf 11208351879) (lf 131953475846196) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 9298154428528259072156) (lf 70927023595583)) (node (node (lf 117108257235091) (lf 131955757547606) (lf 117108257235091) (lf 117108257235091)) (lf 69823216705591) (lf 108203214755541699262988326) (lf 3408169)) (node (lf 1286173) (lf 8560262142083443753096) (lf 69826572574799) (lf 3375473)) (node (lf 6912598055) (lf 102762974726248130400518164) (lf 16980549813) (lf 138548666662936))) (node (node (node (lf 684626317392527492) (lf 138550679928886) (lf 684626317392527492) (lf 684626317392527492)) (lf 93696104730988573316399126) (lf 14967087313) (lf 70927023808625)) (node (node (lf 47830836371463) (lf 16108052592) (lf 47830836371463) (lf 47830836371463)) (lf 1614019) (lf 8121032807) (lf 3424567)) (node (lf 52229017165847) (lf 15906513101) (lf 111225898279995991999184976) (lf 3539321)) (node (lf 860209) (lf 122610110881943) (lf 16712130775) (lf 138548935098396))) (node (node (node (lf 113810124972175) (lf 14228676692) (lf 113810124972175) (lf 113810124972175)) (lf 11511308769138041061400) (lf 14564335777) (lf 3195139)) (node (lf 7895918115861830975622) (lf 8412670172895966150788) (lf 132506789388489) (lf 3195211)) (node (lf 18144022470673) (lf 1712209) (lf 1007715) (lf 83572547584016)) (node (lf 12685025453) (lf 48933972287513) (lf 1153058410315186392) (lf 12080021539))))) (node (node (node (node (node (lf 1106053) (lf 12886237248) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 14564368585) (lf 8389615675)) (node (node (lf 927837191354310790) (lf 1925315) (lf 927837191354310790) (lf 927837191354310790)) (lf 137451571470490) (lf 1153043565163249824) (lf 3350935)) (node (lf 5972893705) (lf 56630687883271) (lf 1117020816129425608) (lf 3391829)) (node (lf 35736342732817) (lf 16174948559) (lf 679987) (lf 109960827043856))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (lf 106114751783057) (lf 68725718556749) (lf 139104127525053)) (node (node (lf 14161191059) (lf 117661971955796) (lf 14161191059) (lf 14161191059)) (lf 106115557138589) (lf 130307766132933) (lf 3522841)) (node (lf 17044376608787) (lf 99135754491495030974873608) (lf 132507057823949) (lf 3309923)) (node (lf 6778363941) (lf 14430134419) (lf 8389566565) (lf 10201096216))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 103915996881045) (lf 14967070935) (lf 115457101795695841518534718)) (node (node (lf 117108525703317) (lf 15772450916) (lf 117108525703317) (lf 117108525703317)) (lf 1581121) (lf 128108608413863) (lf 3162411)) (node (lf 85835946946058649289785356) (lf 1794255) (lf 132507191861423) (lf 3539313)) (node (lf 127005875298439) (lf 9002984002601856041108) (lf 8523817079) (lf 100066027552796))) (node (node (node (lf 42333143965709) (lf 116561118134336) (lf 42333143965709) (lf 42333143965709)) (lf 135252212498582) (lf 14967054497) (lf 17249067257)) (node (node (lf 87421443301511) (lf 17047576702) (lf 87421443301511) (lf 87421443301511)) (lf 55531042054213) (lf 7047258185) (lf 3440955)) (node (lf 52231030431771) (lf 8707854109071898083468) (lf 132507192074417) (lf 3416479)) (node (lf 1417379) (lf 8191327264458147414166) (lf 16577781975) (lf 13087522846)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 16040468655) (lf 16711885001) (lf 16980598971)) (node (node (lf 82209907429036952849055752) (lf 16913031292) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 68723570860061) (lf 1859683) (lf 3383707)) (node (lf 119307280507029) (lf 8486466157489772093634) (lf 1958123) (lf 3539285)) (node (lf 106113677893785) (lf 14027432081) (lf 2007267) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 109963242962996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132504104607917) (lf 14832853149) (lf 9445872513899808129212)) (node (node (lf 46731190509587) (lf 131955623329876) (lf 46731190509587) (lf 46731190509587)) (lf 139101174472861) (lf 9003074085041039229124) (lf 3359007)) (node (lf 87421711769747) (lf 128107668906183) (lf 8855504637150434525356) (lf 3457381)) (node (lf 99517413499013) (lf 48933972254741) (lf 7852564533) (lf 117657945423896))) (node (node (node (lf 4899086345) (lf 117659958689846) (lf 4899086345) (lf 4899086345)) (lf 134153036538004) (lf 17114587351) (lf 1153061709118554334)) (node (node (lf 99516339626117) (lf 139653278580836) (lf 99516339626117) (lf 99516339626117)) (lf 106115489988768) (lf 8781695141208057757862) (lf 3326251)) (node (lf 85837127663781805736230924) (lf 1053962173398220994) (lf 9372026984762365821102) (lf 3252619)) (node (lf 319525) (lf 52232775721031) (lf 8523800663) (lf 116558702215196))) (node (node (node (lf 774704907479523460) (lf 12885778496) (lf 774704907479523460) (lf 774704907479523460)) (lf 991287) (lf 14832836817) (lf 141304224751809)) (node (node (lf 118207768879239) (lf 138555109113976) (lf 118207768879239) (lf 118207768879239)) (lf 125907840344261) (lf 132506789404901) (lf 3522881)) (node (lf 86441664369572064459407374) (lf 14966989007) (lf 9445818464106941382832) (lf 3359103)) (node (lf 1532067) (lf 1777753) (lf 113643749955258445950943320) (lf 125354929586206)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 1071953480082833550) (lf 9150562459341049888920) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 117661166649416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570810909) (lf 8634112179769926238370) (lf 3440913)) (node (lf 88520954912905) (lf 8486466157489704943750) (lf 68727060930661) (lf 3473751)) (node (lf 12953329817) (lf 1728595) (lf 2023635) (lf 139647641436176))) (node (node (node (lf 11208302727) (lf 126455917625396) (lf 11208302727) (lf 11208302727)) (lf 3959857203) (lf 16980353229) (lf 70927023825007)) (node (node (lf 46732801187861) (lf 125358687682646) (lf 46732801187861) (lf 46732801187861)) (lf 9298023808194401632412) (lf 1892455) (lf 3522847)) (node (lf 981871590655615122) (lf 7969930299079227113608) (lf 69826572574823) (lf 3424615)) (node (lf 1026915284114751620) (lf 102762974726248130400632852) (lf 16712114389) (lf 15771828248))) (node (node (node (lf 84122371432581) (lf 15772074038) (lf 84122371432581) (lf 84122371432581)) (lf 1499191) (lf 17114587295) (lf 70927023841401)) (node (node (lf 7822230220957683957892) (lf 138553901154406) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1153027620096835744) (lf 7047274597) (lf 3473717)) (node (lf 8117414157133615939732) (lf 7315496973) (lf 62129856946257) (lf 3449251)) (node (lf 303113) (lf 103367511405016791359471638) (lf 7986667575) (lf 15771861020))) (node (node (node (lf 25840603766799) (lf 138551351017536) (lf 25840603766799) (lf 25840603766799)) (lf 532505) (lf 14832771233) (lf 17249018049)) (node (lf 100615985488007) (lf 125907571875973) (lf 132506789404873) (lf 3424585)) (node (lf 999887088878010510) (lf 16040845519) (lf 958547) (lf 3473791)) (node (lf 3020201997) (lf 66526426882121) (lf 1153058410315284712) (lf 136350046027806)))) (node (node (node (node (lf 10000343173) (lf 16644333688) (lf 10000343173) (lf 10000343173)) (lf 7583703085) (lf 16846135515) (lf 114852675792889672658419772)) (node (node (lf 1204243) (lf 131954818023496) (lf 1204243) (lf 1204243)) (lf 139101174472891) (lf 107598678058756990325784612) (lf 3408153)) (node (lf 972865490711134356) (lf 48933703852103) (lf 68727060930605) (lf 3391835)) (node (lf 1368227) (lf 14430150867) (lf 2007157) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 136351522422836) (lf 11208417415) (lf 11208417415)) (lf 3557187605) (lf 1826911) (lf 115457138711704186634747998)) (node (node (lf 99516339626131) (lf 136353804124246) (lf 99516339626131) (lf 99516339626131)) (lf 69823216705567) (lf 108203214782563847118569510) (lf 3424553)) (node (lf 51129505521691) (lf 12175328519692063703106) (lf 69826438291535) (lf 3408241)) (node (lf 6912663591) (lf 119311307415701) (lf 16443547861) (lf 139648178307096))) (node (node (node (lf 900799099506311300) (lf 139650191573046) (lf 900799099506311300) (lf 900799099506311300)) (lf 135801968320663) (lf 17248805085) (lf 70927023743041)) (node (node (lf 47832447049751) (lf 16643981419) (lf 47832447049751) (lf 47832447049751)) (lf 1630403) (lf 7047274569) (lf 3473719)) (node (lf 34636831121423) (lf 14832738501) (lf 111225898279995991999184944) (lf 3187075)) (node (lf 860169) (lf 119311441649815) (lf 16712130743) (lf 139648446742556))) (node (node (node (lf 113811198713999) (lf 14362894422) (lf 113811198713999) (lf 113811198713999)) (lf 1531963) (lf 17248755873) (lf 3227907)) (node (lf 7896026205551489900690) (lf 1630279) (lf 136904835899593) (lf 3244363)) (node (lf 35736342749213) (lf 62127843434569) (lf 1007699) (lf 85771570872336)) (node (lf 15906250925) (lf 14564384981) (lf 1153058410180968664) (lf 12080930868))))) (node (node (node (node (node (lf 1204357) (lf 1335363) (lf 1204357) (lf 1204357)) (lf 91277957943850287122137102) (lf 16711885013) (lf 8523833435)) (node (node (lf 82208726765350394861289480) (lf 16107724912) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1548349) (lf 1153043565163184288) (lf 3449251)) (node (lf 84628054144109948558278664) (lf 127007486189767) (lf 1117024664621465800) (lf 3424597)) (node (lf 106113677910169) (lf 14027448465) (lf 111830139851395718072385586) (lf 116557896908816))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 132504104607919) (lf 68725718556701) (lf 9445872513900345131228)) (node (node (lf 14161207443) (lf 125358553464916) (lf 14161207443) (lf 14161207443)) (lf 139101174472885) (lf 130307766132901) (lf 3375389)) (node (lf 32437673631771) (lf 99135754527523827993837576) (lf 139104396091565) (lf 3375461)) (node (lf 6778429477) (lf 8043744303020015894674) (lf 8389566549) (lf 13087473688))) (node (node (node (lf 4899020807) (lf 13087719478) (lf 4899020807) (lf 4899020807)) (lf 134702859460757) (lf 17114587355) (lf 9445881521099734106334)) (node (node (lf 99516071190661) (lf 131956697071716) (lf 99516071190661) (lf 99516071190661)) (lf 96718788228421268288176160) (lf 131407143297191) (lf 3195179)) (node (lf 85837127663781805736280084) (lf 1925327) (lf 140203773452495) (lf 3359091)) (node (lf 819750800901554310) (lf 9003002017000365523092) (lf 8121147495) (lf 105563585773596))) (node (node (node (lf 9887797121270329483268) (lf 117660629778496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 450613) (lf 17248805073) (lf 17249067249)) (node (node (lf 100615985504407) (lf 136355548954736) (lf 100615985504407) (lf 100615985504407)) (lf 55531042086981) (lf 8121098345) (lf 3375425)) (node (lf 52231030431767) (lf 1695823) (lf 9445818464107210014928) (lf 3441021)) (node (lf 1532077) (lf 9076798002144061571222) (lf 16577781943) (lf 109961766567966)))) (node (node (node (node (lf 1597575) (lf 15302156388) (lf 1597575) (lf 1597575)) (lf 11745419407) (lf 14564270233) (lf 17114816731)) (node (node (lf 114910844559497) (lf 17046683715) (lf 114910844559497) (lf 114910844559497)) (lf 68723839311925) (lf 6913040483) (lf 3178765)) (node (lf 88520954929289) (lf 7896134315035445444742) (lf 1925347) (lf 3359063)) (node (lf 10805813401) (lf 16174948553) (lf 2007251) (lf 131951059927056))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 132504104607889) (lf 14832804045) (lf 9335178535360133824700)) (node (node (lf 46731190542357) (lf 136353669906516) (lf 46731190542357) (lf 46731190542357)) (lf 103915996946589) (lf 9003074085041039229092) (lf 3408159)) (node (lf 102815008792731) (lf 128107132035269) (lf 9298240007368015970476) (lf 3506533)) (node (lf 125906229502117) (lf 51132995510293) (lf 7852433461) (lf 125354526933016))) (node (node (node (lf 4899151881) (lf 125356540198966) (lf 4899151881) (lf 4899151881)) (lf 134152566636692) (lf 14967038111) (lf 1153061708850118878)) (node (node (lf 117110136348821) (lf 15772467302) (lf 117110136348821) (lf 117110136348821)) (lf 140750441906352) (lf 9076843046387410583718) (lf 3391789)) (node (lf 86322065875085) (lf 1679437) (lf 9372022478413690945710) (lf 3375481)) (node (lf 401447) (lf 103367511432038939215151174) (lf 8523800631) (lf 117658213859356))) (node (node (node (lf 918828892453707908) (lf 15772155968) (lf 918828892453707908) (lf 918828892453707908)) (lf 532533) (lf 17248788697) (lf 17249050865)) (node (node (lf 118209782161559) (lf 139654620758136) (lf 118209782161559) (lf 118209782161559)) (lf 112713432342661) (lf 136904835916005) (lf 3547567)) (node (lf 720663361889681550) (lf 14966972615) (lf 9445818463007429755056) (lf 3383707)) (node (lf 1053944579064430754) (lf 48934106603593) (lf 136905775456473) (lf 126454441230366)))) (node (node (node (node (lf 1409392645) (lf 16107044899) (lf 1409392645) (lf 1409392645)) (lf 1450033) (lf 1794139) (lf 70926889492573)) (node (node (lf 7674638256168252850316) (lf 125357748158536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570745373) (lf 1876069) (lf 3522833)) (node (lf 119307817394325) (lf 1646665) (lf 62129722662989) (lf 3490135)) (node (lf 12953329809) (lf 5839167571) (lf 2056419) (lf 85772107743256))) (node (node (node (lf 13355786375) (lf 12080472116) (lf 13355786375) (lf 13355786375)) (lf 3959873587) (lf 14832738461) (lf 70927023726687)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (lf 9298010295745849426076) (lf 108203214782563847118798918) (lf 3178789)) (node (lf 981886983952629915) (lf 8560262138234951729288) (lf 62129856897103) (lf 3457383)) (node (lf 1026919682161262724) (lf 102762974708232082422267924) (lf 16712114357) (lf 131951596797976))) (node (node (node (lf 110511187370117) (lf 131953610063926) (lf 110511187370117) (lf 110511187370117)) (lf 3691405351) (lf 9371950412022486253726) (lf 70927023841393)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 581699) (lf 66528037642343) (lf 3506485)) (node (lf 8117414157133615890572) (lf 14027432133) (lf 70926084202577) (lf 3473785)) (node (lf 860197) (lf 103367511432038939215052822) (lf 17114800375) (lf 131951865233436))) (node (node (node (lf 87420906365063) (lf 139650862661696) (lf 87420906365063) (lf 87420906365063)) (lf 991297) (lf 17248788641) (lf 17248952513)) (node (lf 118209782210711) (lf 125908377247941) (lf 136904835915977) (lf 3457353)) (node (lf 1318945) (lf 14966972559) (lf 1007735) (lf 3506559)) (node (lf 90673421238059478307602444) (lf 48934106505241) (lf 1153058410315284696) (lf 138549069316126)))) (node (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (lf 4362477585) (lf 9224371956933029675162) (lf 114852675792889672658288700)) (node (node (lf 82814444134824463330082835) (lf 136352864600136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103916399665309) (lf 107598678076773038304034852) (lf 3424537)) (node (lf 972861642219094152) (lf 48933703852101) (lf 68726792429645) (lf 3440987)) (node (lf 1859747) (lf 14698586323) (lf 8389599349) (lf 98966247473176))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (lf 4094074917) (lf 69825364451415) (lf 115457138711704186634747966)) (node (node (lf 117110136283283) (lf 138552827412566) (lf 117110136283283) (lf 117110136283283)) (lf 69823216672815) (lf 128108608643239) (lf 3457321)) (node (lf 51129237069845) (lf 1695949) (lf 69826438291503) (lf 3441009)) (node (lf 6912532487) (lf 9003002018649834406084) (lf 16443547829) (lf 86871887822876))) (node (node (node (lf 900803497552822404) (lf 12885450816) (lf 900803497552822404) (lf 900803497552822404)) (lf 12282282134) (lf 14967087265) (lf 70926889590897)) (node (node (lf 87421443301523) (lf 16644923512) (lf 87421443301523) (lf 87421443301523)) (lf 1728707) (lf 62129454227529) (lf 3506487)) (node (lf 52231030448159) (lf 13758931085) (lf 111225344864161882050265136) (lf 3219847)) (node (lf 10920940892388130586632) (lf 118211661586583) (lf 17114783975) (lf 98966650126366))) (node (node (node (lf 96217938911367) (lf 15302418532) (lf 96217938911367) (lf 96217938911367)) (lf 94905178124558541550665754) (lf 17248690337) (lf 3252619)) (node (lf 7896026205551422750854) (lf 56630687899719) (lf 136905372803273) (lf 3293515)) (node (lf 18144022437905) (lf 62127843418185) (lf 1007667) (lf 98965710602256)) (node (lf 12684992677) (lf 14564384969) (lf 2056315) (lf 12214255651))))) (node (node (node (node (node (lf 1597573) (lf 13423108168) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 14564368537) (lf 8523833403)) (node (node (lf 82209907429028706310520840) (lf 16643981379) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 33539064504349) (lf 1153043564894748832) (lf 3482023)) (node (lf 88520954929301) (lf 127008023060679) (lf 1117024664621449416) (lf 3473749)) (node (lf 10805829785) (lf 14027432137) (lf 2023669) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 132503030849681) (lf 14832853205) (lf 9445872513900345131196)) (node (node (lf 945840594210685075) (lf 126458065109076) (lf 945840594210685075) (lf 945840594210685075)) (lf 106115557073053) (lf 128108474179749) (lf 3440925)) (node (lf 50029859676187) (lf 99135754527527676485877768) (lf 139104127590605) (lf 3391845)) (node (lf 6778298373) (lf 1744981) (lf 8389566517) (lf 109961363914776))) (node (node (node (lf 4899020805) (lf 109963377180726) (lf 4899020805) (lf 4899020805)) (lf 103366241058964) (lf 14967070879) (lf 1153061709118619886)) (node (node (lf 117108257235077) (lf 136354743648356) (lf 117108257235077) (lf 117108257235077)) (lf 141300197728433) (lf 9076870068535266394310) (lf 3244331)) (node (lf 85837127663781805736280076) (lf 1794243) (lf 140203773452463) (lf 3473779)) (node (lf 1035927981531652258) (lf 9003002018649834291348) (lf 8121147479) (lf 13087506460))) (node (node (node (lf 86321394720901) (lf 125357211287616) (lf 86321394720901) (lf 86321394720901)) (lf 532535) (lf 14966988961) (lf 17249067201)) (node (node (lf 118208171548823) (lf 138554572243056) (lf 118208171548823) (lf 118208171548823)) (lf 55531042021381) (lf 7584161865) (lf 3408193)) (node (lf 86441664369572614550798358) (lf 6376005711) (lf 9445818464107210014896) (lf 3473789)) (node (lf 1532079) (lf 9076770979996205891734) (lf 16577650871) (lf 116558836432926)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 16711884953) (lf 17114816699)) (node (node (lf 6493974569610265067656) (lf 17047249022) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723839311901) (lf 106993846205060452603936802) (lf 3375377)) (node (lf 119307817394327) (lf 8486430125394151096454) (lf 2056427) (lf 3408215)) (node (lf 12953329821) (lf 14027399313) (lf 2056439) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 117659824472116) (lf 9597689991) (lf 9597689991)) (lf 1080969475564880044) (lf 16980353237) (lf 9445872510601273245884)) (node (node (lf 46732801155093) (lf 138552693194836) (lf 46732801155093) (lf 46732801155093)) (lf 139100905971885) (lf 9003056068993060733092) (lf 3440927)) (node (lf 120409073885339) (lf 128106595131529) (lf 9298226494919463764140) (lf 3359079)) (node (lf 125906229436549) (lf 102762974726248130400632900) (lf 16980582645) (lf 126454038577176))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 1098981675319459988) (lf 17114587343) (lf 1148555360443678942)) (node (node (lf 117110136283269) (lf 131956831289446) (lf 117110136283269) (lf 117110136283269)) (lf 140750441906336) (lf 9076870067985174806694) (lf 3408175)) (node (lf 103914386186381) (lf 7315529805) (lf 1974385) (lf 3408249)) (node (lf 319497) (lf 103366625961301253300994070) (lf 7986798679) (lf 125354795368476))) (node (node (node (lf 1171471) (lf 131954281152576) (lf 1171471) (lf 1171471)) (lf 434201) (lf 14832836769) (lf 17249050817)) (node (node (lf 100615985488019) (lf 139654889193596) (lf 100615985488019) (lf 100615985488019)) (lf 125908377215173) (lf 128108608659657) (lf 3375433)) (node (lf 999887088878043286) (lf 16040714439) (lf 974965) (lf 3408255)) (node (lf 3288702989) (lf 66526426882133) (lf 141303956283625) (lf 15771877406)))) (node (node (node (node (lf 4630618117) (lf 16107462768) (lf 4630618117) (lf 4630618117)) (lf 7583703087) (lf 104576584825608357357961242) (lf 70926889492541)) (node (node (lf 7674638256168252850312) (lf 126457259802696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106115557187765) (lf 107598678076773038304280644) (lf 3522835)) (node (lf 119307280490633) (lf 44535120453701) (lf 62129722662957) (lf 3539287)) (node (lf 1335331) (lf 6107603027) (lf 2056403) (lf 86871619387416))) (node (node (node (lf 10134610055) (lf 15772057652) (lf 10134610055) (lf 10134610055)) (lf 3691405331) (lf 16980353181) (lf 70927023726655)) (node (node (lf 99516071190675) (lf 15772336214) (lf 99516071190675) (lf 99516071190675)) (lf 69823350956063) (lf 108203214782563847118798886) (lf 3375401)) (node (lf 981886983818403986) (lf 8560262142083443769480) (lf 62129856897071) (lf 3506535)) (node (lf 1368103) (lf 102762974726246480931749908) (lf 16980549845) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 136351656640566) (lf 110511187435657) (lf 110511187435657)) (lf 3691405335) (lf 14967087321) (lf 70927023841345)) (node (node (lf 47830836387863) (lf 16107044971) (lf 47830836387863) (lf 47830836387863)) (lf 811075) (lf 7584161895) (lf 3522869)) (node (lf 1302559) (lf 14832771277) (lf 70926084186193) (lf 3506553)) (node (lf 401417) (lf 103367511432038389123694614) (lf 16712130791) (lf 136349911810076))) (node (node (node (lf 96217938927759) (lf 13423370312) (lf 96217938927759) (lf 96217938927759)) (lf 991257) (lf 17248755921) (lf 9482770506747171700928)) (node (lf 118209782145159) (lf 8412634141899923931268) (lf 136905372803301) (lf 3490121)) (node (lf 18144022470681) (lf 8781650092566125265038) (lf 974931) (lf 3539327)) (node (lf 11879686309) (lf 66526426865737) (lf 1121531563521933528) (lf 139648580960286)))) (node (node (node (node (lf 13221568645) (lf 17046683683) (lf 13221568645) (lf 13221568645)) (lf 7583834161) (lf 1810525) (lf 114852565098911132447113276)) (node (node (lf 10134659219) (lf 138551887888456) (lf 10134659219) (lf 10134659219)) (lf 139100906021045) (lf 128108474425509) (lf 3473689)) (node (lf 972865490711134344) (lf 44535120437257) (lf 68726792429613) (lf 3318163)) (node (lf 1351717) (lf 14295916691) (lf 8121131109) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 4094074901) (lf 69825364418639) (lf 115457138711704186634616894)) (node (node (lf 86321931657349) (lf 139652339056726) (lf 86321931657349) (lf 86321931657349)) (lf 69823216672799) (lf 131407277777095) (lf 3506473)) (node (lf 18143888187405) (lf 1679555) (lf 140203907735783) (lf 3457393)) (node (lf 100617059360903) (lf 8117540287063797563540) (lf 16443416757) (lf 10940022812))) (node (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (lf 16510279846) (lf 14967054545) (lf 70926889525313)) (node (node (lf 100615582834835) (lf 16913358972) (lf 100615582834835) (lf 100615582834835)) (lf 1859779) (lf 7584161893) (lf 3522871)) (node (lf 34636696870935) (lf 15906611405) (lf 111225898279995991730552880) (lf 3375485)) (node (lf 10994736881380318609442) (lf 122609976533143) (lf 17114783959) (lf 100066161770526))) (node (node (node (lf 113811198828687) (lf 15436636262) (lf 113811198828687) (lf 113811198828687)) (lf 12685107355) (lf 1153043565163249872) (lf 3293443)) (node (lf 1253401) (lf 47833655336967) (lf 1117024664621465828) (lf 3342667)) (node (lf 35736342749201) (lf 62127843385361) (lf 811091) (lf 100065222246416)) (node (lf 15906218149) (lf 16711885015) (lf 8523849851) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c602780530021 0x32c0d582ad048d 0x23d62ff863e91e7 0xf4247bc5cd057e) (w 0x15ec1d748f9872a 0x1a1c3b287070c32 0x1274394872b0d0a 0x137628982e309ba)) (q (w 0x166c2d6824b1075 0x14402a801091f7 0x23fe333848891fb 0x240639d87630e4d) (w 0x137c1108561093a 0x15dc1e74903834a 0x162431543cf87aa 0xa8c12543d58c5e))) (q (q (w 0x18be3b6870c8c57 0xc941e789058dde 0x1d82483c2fd09b6 0x9c17b49098ec6) (w 0x243631786989217 0xd2a487c21d0f1d 0xd2a488c451088e 0xefa222c44f088a)) (q (w 0xeca1dfc3c70b1a 0x421e3c39507da 0x1daa489c0b7018a 0x18fc48ac75f0eda) (w 0x17fc2e584410c3a 0x3740718010922f 0xfb406d83d281c7 0xfa248cc3950ba6)))) (q (q (q (w 0x92a1f1c3e30b26 0x242439d491b8b0e 0x24762ac86191213 0x20942d7866b0c49) (w 0x189a48fc83b107a 0x22bc2d782a50cd6 0x23aa335c8ad10c6 0x1892490c5b50b72)) (q (w 0x248e47588710cde 0x19a42fa858f0c49 0x249e0c3811e924b 0x22720c2c185023d) (w 0x1e9a494c40f081a 0x24ae49487b70816 0x24b63b5876d0e99 0x1c02497c0c90781))) (q (q (w 0x24ce38689318eda 0x21c249ac3cd0762 0x12d249bc7f30312 0xe5449a49398ae2) (w 0x24ee3b186e6926b 0x175445084fd11d1 0x17e249ec5f50bf6 0x18a22fdc5fb0b0e)) (q (w 0x24cc1da493f8c12 0x16cc2eb85f69283 0x2184431887109ea 0x61c3f9494390d2) (w 0x10342038890928b 0x135626a855e928f 0x2526200840d1125 0x1cd44a5c7410e25))))) (q (q (q (q (w 0x253e2f08260929b 0x1eda4a8c7630e05 0x254e3d387ad09f6 0x1b424aac94f0f75) (w 0x25543cf468b8d16 0x21d44a7884092af 0x256e3a9870492b3 0x22824aec40d10c1)) (q (w 0x1824313495f881a 0x258e3b686e492c3 0x1d7a49fc661127d 0x13f42fd49658eda) (w 0x1f0406487ca92cf 0x2244064882a8f97 0x25ae3b6873892d3 0x16bc41e496d8e5e))) (q (q (w 0x324424496f8b6a 0x32445649719046 0xa1c0ef49739076 0x16dc41642878522) (w 0x20fc06488b08523 0xa462dc82908b6f 0x22aa4bac7630e75 0x1bf24bbc8390192)) (q (w 0xcec4bcc6c90e3e 0x17642fa497b83be 0x25fe44e889312fb 0x20aa4c0c5db0be9) (w 0x424c1c89d0b6a 0x15f41204985817a 0xec42b983b8930f 0x77c34186ca8763)))) (q (q (q (w 0x16e431446838dfe 0x30c41646cb8562 0xcda061c7cb0182 0x421aac33506aa) (w 0x1c1a37fc81b1112 0x262639587cb8e82 0x1daa4c5c2b10495 0x160c1db496392c6)) (q (w 0x64c412498d8482 0x26461c0834a931f 0xd2a4c9c9510e9d 0x1db43974995884e) (w 0x77a4ccc725132f 0x1112340c6810d92 0x107c244499b886a 0x61c2298486933b))) (q (q (w 0x25ae4b5876a933f 0x1532343c6870ea9 0x7e40f6454d86de 0x10641ad834a9343) (w 0x111430686489347 0x26961c083870696 0x12d24d3c9930bd5 0x114c0b949a98e5e)) (q (w 0x38400849ab8312 0x30409049ad81d6 0x179c131418b8316 0x1ffa4d7c19b0ffe) (w 0x262a4d8c9ad01da 0x37c008498b8b72 0x223c42d89b381d2 0x26de3a98764936b)))))) (q (q (q (q (q (w 0xce24c2c0cf1309 0x15840ee83790086 0xf0c4d183c09373 0x26ee48a861a9347) (w 0x424dec2070595 0x46c4dfc0bf016a 0x24ee49d87609383 0x4824e1c7630d71)) (q (w 0x37c4d988fd017e 0x46c05a88fc938b 0x1c5a4e2c9c5023e 0x271e36f83d70d12) (w 0x1da24e4c2ef095d 0x424e5c61d0d12 0x1d4c38849cd813e 0xb040ef49cf8ee2))) (q (q (w 0x1d2c33d42bb8576 0x274e00086c713a3 0x7b24eac6110b31 0x1bea4ebc29f055e) (w 0xcec4e8c00113a2 0x276e0d5824c93b3 0x277638187630de1 0x424efc28f0589)) (q (w 0x278612580cb0176 0xa34147879d0f2a 0x1c8438a428d850a 0x262a36ec6dd13c7) (w 0x32c4c549e58176 0x279e130879e9317 0x27a60d284e30935 0x27ae43382e310c1)))) (q (q (q (w 0x1e024f6c5d30799 0x144c42a49ef812e 0xe544f649f1909a 0x15ac0fd856493db) (w 0x7b24f9c5650a5e 0x24ec30d49f58c1e 0x27e605687c093ef 0xec44adc95b0ec9)) (q (w 0x12bc28882e10c32 0x24fdc5a5095a 0xb3233ec67d0cf6 0xd6429749fd840e) (w 0x226a1acc5670ad6 0x20c24ffc8950a26 0x211a500c82b05c6 0x1b02501c84d05c6))) (q (q (w 0x138c24b4a058d12 0xec4057882b1062 0x1d9434287050e52 0x77a342c5a50c32) (w 0x256c1d949d393a6 0x7b2504c619140f 0xa740f64a0b852e 0x21b43e2829d855a)) (q (w 0xebc2bd861c855b 0x2836012824a8af7 0x92a02ec01d00b9 0x2bc4fc4a0f83fa) (w 0x27764ee83b4815f 0x1a6a4fcc2bf0fc1 0xa744f0495192a2 0x27d628789f493c3))))) (q (q (q (q (w 0x2782508c9510765 0x21024f0c19b0382 0x2092509c26904e6 0x21b43e2826f13c2) (w 0x262c0084a1584e6 0x1a24385498b93ca 0x1c2e30486468d13 0xce24f2c0d70fbd)) (q (w 0x1d6c35a4a1786f2 0x286615f89168d6b 0x93c50dc0290021 0x26141e083bf073e) (w 0x272e4e586ea849f 0x1f7250ec12b02a5 0x99c3ef4a1f82e6 0x288e3b686ee9443))) (q (q (w 0x21920d8c01d0361 0x9b44314a2584da 0x1c84396849c944f 0x28ae02980909453) (w 0x102620485b30bed 0x1862516c76d0d6d 0x28aa517c3bf083e 0x183c3274a3180ce)) (q (w 0x104620889c49467 0xf4a51ac0d507a5 0x1b741e94a378e1e 0x1d9a36ec5d304b2) (w 0x16d42fb4a398e82 0x5c406e81369477 0xa845054a3d82e6 0x290605283a4947f)))) (q (q (q (w 0x1e7441683f1105d 0x29162da85f29487 0xefa51dc40f1475 0x256c1d74a4785c2) (w 0x292e1cd83c29493 0x18fa526c76d0e49 0x98231fc441056e 0x160424c4a4f81ca)) (q (w 0x294e4ad861c94a3 0xa4c0598425078e 0x36c36e4a558b4e 0x8f430d4a57857e) (w 0x169c3938761093a 0x3b40c689c0847b 0x20e10680829383 0x282e12589db1415))) (q (q (w 0x92c04f80250021 0x66c0e08a3f0492 0x6ca52cc03f05b6 0xb4c0658a5b83ee) (w 0x63c151824b0492 0x21644f8855c94bb 0x92c19982a506f2 0x6cc0128029003a)) (q (w 0x186a52fc8550ffe 0x17fc4f885a30caa 0x213414282a510b2 0x7dc1664a6190aa) (w 0x29841248a5f14c7 0x299642d87650e7a 0x92c0128a630365 0x29844848a5e94c7))))))) (q (q (q (q (q (q (w 0x216c3ff8a6303fa 0x27c42d1849894bf 0x297c12482a510b2 0x1ca439984b70396) (w 0x12342998a650ea6 0x1754426885510b6 0x134427d84fd0b82 0x16d433985fb0bea)) (q (w 0x9bc4118a13109e 0x97a52fc40b04d2 0x29a652f8a678bb6 0x1cdc24d81cb0971) (w 0x16a437b87210e5a 0x28044188325091a 0x972535c82b09b6 0x29042cc4a6d81aa))) (q (q (w 0x143c1a4850d1106 0x3c00580f88a1b 0xbf422083ce8017 0x32c159400f87ea) (w 0x157a520c249049a 0x215439e85330caa 0x216437983830ea6 0x109c21783270696)) (q (w 0x121c2418379085a 0x10ec4248189080a 0x3c1e783950fbe 0x19cc429884507a6) (w 0x29be17e83f50b9e 0xb441678223147d 0x1dfc539c19514e3 0x29d642987ff06fe)))) (q (q (q (w 0x63c08280ad0f85 0x10941e34a7782ea 0xa8c1674a79815a 0x29dc53dca790f86) (w 0x17ec202884914fb 0x15c4246884d09ee 0x29fe1fa80d50ce6 0x35433985a514f9)) (q (w 0xdda53ec84707ea 0x3ec01b834b1222 0x27c4c2842d084e 0x17d42c983c3077a) (w 0x14c453e8849080a 0x29d442a8a7f096a 0x214c3ff884501fe 0x173c1e486730b6a))) (q (q (w 0xde4170884705fa 0x17d42c983bc94fb 0x92253fc405085e 0x17d42c78627094a) (w 0xb3a540c5b50bf6 0xa9453f884914ee 0xc9c1708a7d10b2 0x1bbc3808737064a)) (q (w 0x1c543b687210d32 0x19cc2da8a6f0e1a 0x211c17e83f501aa 0x29f615282ce94df) (w 0x29f442c85a514f5 0x1db434c870114ee 0x21241ca83d30e1a 0x216c2ea85f5080a))))) (q (q (q (q (w 0x173c1fa82fd14de 0x35433985b5108e 0x25f61ff897c94df 0x29da53dc1ad0491) (w 0x29e24f2c18913ca 0x27943e186a30d12 0x1a262d283f5031e 0x1d8c3788a75064d)) (q (w 0xa8c3e18a790e06 0x280c27b8855059e 0x16942f982fd07ea 0x17d420288490d12) (w 0x16d4339897d1096 0x4041e946a3908e 0x1d043838713076a 0x169435183250dea))) (q (q (w 0x211c17e83f50b9e 0x17d42028849072a 0x16d4339897d1096 0x1a644f282ce8203) (w 0x212c1fa870d0eda 0x211c2da867312fa 0x62416746a3854a 0xf4c06b89e58fbe)) (q (w 0x40442c82a50d46 0x17d42028849072a 0x212c17e83f50b9e 0x211c2da867312fa) (w 0x1a8e48681048203 0x11bc167490d801e 0x9245318a8114eb 0x19cc3ff82a50c52)))) (q (q (q (w 0xdfc1934a778b6a 0x1dfc42a86f11507 0x1c0c11182250ec6 0x1f0c53c8a8585a2) (w 0x1a2416782a3147e 0xfd442987ff0b4a 0x19cc4be884b05fa 0x268a543c8470b6a)) (q (w 0x11442238137017a 0xb44104817302da 0x1a640548104817b 0x1c34170876d0786) (w 0x5dc220800f120e 0x11461fa804d01ae 0x11443ef81890179 0xa8c51f82970f86))) (q (q (w 0x2f642987ff108a 0x3343e1845113c9 0x212420280bd0496 0x216c53b8859150e) (w 0x4042c785930baa 0x1344be884b14de 0x211c2da867309b6 0x299c4118a13109e)) (q (w 0x2f6134826f14d2 0xd2c09b807f02e1 0xf14216842708ae 0xa40f382a30786) (w 0x26141268a0b0496 0x239203fc0110312 0x19543c782d1045a 0x41430e81810ca2)))))) (q (q (q (q (q (w 0x1d8c3a9869b0eca 0x10941d987030e0a 0xa9447585a50bfe 0x246a4f2c0ad050a) (w 0x29a62c38249004a 0x88c537c077012d 0x12444e878f071e 0x1f5c4f28043009a)) (q (w 0xfc453482a3147e 0x23b403f88ad072a 0x161c2c985e10022 0x97c06a80ef01e6) (w 0x206c46e818904ba 0x1c3c1e849e59112 0x1c0c47687630882 0x2b412f83b30bc2))) (q (q (w 0x23ac3eb85a5084a 0xe5406b82a50546 0x14cc31d4a8987e2 0x1dc447588e50bfe) (w 0x1d4c328866f0cea 0xf440c78711059e 0x23b404f844101a2 0x97c2f0891b14d2)) (q (w 0xeca545c5cf04ba 0x2a245454a8d884a 0x3fc1d3839507e2 0x27943f980d70b9e) (w 0xe342b44a8b90e2 0xcca548c8e5151f 0x19d45474a93871e 0x2a3e298853311ca)))) (q (q (q (w 0x2a56092812712f5 0x2a5e3b687390ab5 0xcda54cc96b0abd 0x114444e82ef09fe) (w 0x11d423e847b077a 0x234416682cb0cea 0x10b421389909537 0x100c17783bd0666)) (q (w 0x1341fa890c9323 0x7dc0d98991113a 0x164c2f088ed1536 0x5dc12e825f0062) (w 0x3344c280cf0fae 0x2374124824b0152 0x35c46888891036 0x9a442b89e50fe6))) (q (q (w 0x9dc137883b0b7e 0x8241058376921b 0x115c237834b05a2 0xf14216842708da) (w 0x41419380a906f2 0xb843b686990dde 0x3c22889070e1a 0x13426d83f505fa)) (q (w 0x115e220817701ae 0xbbc01889850785 0x241e20185bf1322 0xccc19a838d09fd) (w 0x195454c863a953b 0xe3447285331533 0xaea54fc5ff06f2 0x1844bcc33b12f2))))) (q (q (q (q (w 0x584042406380c6 0x1a4435380630286 0x1c9c39487630ea6 0x190c18081cb0936) (w 0x1cbc3b584b5096e 0x134c24684410b9e 0x1b1c091867c810b 0x190c30a82bb028a)) (q (w 0x1ccc3a987710c76 0x72c0d181a7096e 0x1a94392849b092e 0x12420a80850eda) (w 0x24c2a1878f0696 0x19d41128569151e 0x14bc036833709fe 0xdc54e82e105d2))) (q (q (w 0x2614067802d0062 0x206c46e88db0152 0x20ec40c88871112 0x17fc3eb817704de) (w 0x2a7c2d1848d0806 0x23ac22088c709a6 0x21613b88d10b9e 0x9341e182f10365)) (q (w 0x22742018907010a 0x164c2f088ed08ae 0xa843eb825d04be 0xa1415282a3147e) (w 0x2a2c45685bf121a 0x206c46e89e50fe6 0x20ec46888711112 0x9dc05e885704de)))) (q (q (q (w 0xff454e408584d2 0x50e4a881048127 0x21445d85e704bd 0x9a413b80bd10ae) (w 0x2f63a98770810b 0x5861c0838d0a95 0x215c0d3c5e504bd 0x16cc20285f485d3)) (q (w 0x13c433885f285e3 0x1244266454b8bae 0x3ea30ac5d709da 0x175c07f809f04be) (w 0x209207dc1570792 0x97c411467d849a 0x9a4137824d0d8f 0x16d4363490d8bae))) (q (q (w 0x9a4137890d0d8f 0xc07c490d8bae 0x16d45074951800a 0x254400581b50366) (w 0x185407d890d0017 0x3ee07f83c902ae 0x6d63b1869b0209 0x97a486c25f0fbd)) (q (w 0x1bc41944a8f8bae 0x1dfc381837f0ec6 0x88c2d4804d14f2 0x211c50188590f86) (w 0xa941518a3f1092 0xb3c1f584050816 0x62426f85f505a2 0x214c42688550ce6)))))))) (q (q (q (q (q (q (q (w 0x2a3c3ff88231426 0x18542eb826904de 0x3ec4868aa18a96 0x9bc36382690bae) (w 0x208a07dc5d704d2 0x2a84486c5b504c6 0x9bc13485d701f6 0x2a8e2eb82629543)) (q (w 0x5f40a1c1430769 0x8a4123877f0152 0x24fc42c417d83ee 0x50a114c68908de) (w 0x1f0a0a1c177015a 0x16a4026814314ba 0x21244238a03072a 0x17d41f584050816))) (q (q (w 0x21343ef867301ae 0x2a8c3ff88231426 0x9bc07d890d1542 0x3ee30a85d704d2) (w 0x16d430ac67312f9 0x24364118a131096 0x186c550c9b70e51 0x67c1428aa3893a)) (q (w 0x168c412867d0496 0x27ac5258862954b 0x9a4547890c954f 0x21417480fb04de) (w 0x1a12042c26904ee 0xba60a184250afe 0xb3c0fc829903d9 0x1f040c7868585a2)))) (q (q (q (w 0x195402683f905d2 0x20e44c18a010a26 0x66c0e084f109ea 0x20dc2d9882d0b36) (w 0x19cc2d885b51062 0xad2174c96f0bfe 0x81c4fe82d1031e 0xba40e481e103ce)) (q (w 0x3d422587dd107e 0x17e41f080d50076 0x20bc33983ff07ce 0x16342d785b5104a) (w 0x20ba174c5db0336 0x41230ac8250c2a 0x5dc05687410d3e 0xa8c0ee87cd0d7a))) (q (q (w 0x27c126824b033e 0x35407f87e901f2 0xb3c1038a3e951f 0xec547818905a2) (w 0xfac45b819b036e 0x101445185f309a2 0x17d42058893009a 0x984339897d0bb6)) (q (w 0x176c1304a8f8bb6 0x283650682489553 0x21a41bc85330abd 0x2aae26884f50666) (w 0x218402683f90209 0x1d8c34d873b1556 0x5dc212861d0ec2 0x9c43187c50b4a))))) (q (q (q (q (w 0x2a44c280cb0036 0x2182556c5ff10be 0x1cec0ee8aab009a 0x186c3b087630d72) (w 0x7443385a30a26 0x19f40cf81af0052 0x1f845068285155a 0xec07a80f10022)) (q (w 0x21bc2ff8aa901aa 0x19c4268887310ea 0x17dc32886690cc6 0x217c43283ff12fa) (w 0x176c1748615151e 0x66c0db827704de 0xfec52542e9810a 0x1c9c24d82e3115a))) (q (q (w 0x1340ee86b90ec6 0x168c24684d3113a 0xa400e88c70126 0x234407886ff035e) (w 0x23ac0df81c104c2 0x92c0cf82a5147e 0x23740cd81b7049a 0x1ad43614a4b8bce)) (q (w 0xb8c0ef81a98352 0x7741d8812503e6 0x1afc381814b028a 0x1d4c39087630d4e) (w 0x41434e86a10d36 0x5dc02684db07f2 0xe8422183e08d6b 0xccc1c083870696)))) (q (q (q (w 0x1ad444e83a187fa 0x234406a80f50fe6 0x80c0e0842504c2 0xa141528a3f11d6) (w 0x9c45682490fae 0x33c01280cb0036 0x236c0cd81b70026 0x179c40c888911ba)) (q (w 0x292e41d8a4b0152 0x982555c03b04c1 0x3c437f4aad8bce 0x2ac65568aaf8076) (w 0x2abc1304a4b9496 0x1f5c0c781549567 0xed41d780ad083e 0x1c1c393849b0afe))) (q (q (w 0x1af435c87410ec6 0x138c1fc82e303ba 0x8c1d0889d009a 0x91c0cf8029003a) (w 0x2a5255ac88911ba 0x52c0a281f30a76 0x1cc435481dd096e 0x1da43b186ed0d72)) (q (w 0x15a4288861f0ec2 0x24c27f80430cea 0x2a7c1a682ed0662 0x23b41a585ff0b92) (w 0x10ec22584430892 0x1ad44c183fd07c2 0x123426987f302ee 0x98446880d501ea)))))) (q (q (q (q (q (w 0x81c0e080ad084a 0x28fc3eb8203041e 0x66c0db82850546 0x221c44488dd11b6) (w 0x166c2c685e71032 0x22b42de88c71242 0x292c55880130b7e 0x13042b640939076)) (q (w 0x35408246b58ad2 0x8b43c7818104c2 0x27f40e486b50303 0x144428988e50cea) (w 0x112c32446b58336 0x6041664ab78bce 0x2adc476865511ca 0x125c2bc86190ca2))) (q (q (w 0x1cb419483790d6a 0x1c8434d86f10eca 0x1c1438487630ea6 0xfe417183b10e06) (w 0x109444e804d09c6 0x6c01387d70742 0x24c55a80a90196 0x231c4568ab10006)) (q (w 0x166c49085bd0b7e 0x22ec2f38a4b0b12 0x237444488711076 0x6dc13b826f05d2) (w 0x10945044093810a 0x17fc174c0ad0303 0x239447687d70a26 0x194433a8667031e)))) (q (q (q (w 0x7dc46382cd0596 0x23ec49085bd0366 0x3e404f824b048e 0x1f5a35ac0ff12a2) (w 0x144c141812d05d2 0x16f40d588c703da 0x237412582470b12 0x144c50442e98b4a)) (q (w 0x1f5c2de8425118e 0x2a401280cb0492 0x23b42d285ff05d2 0x19d433388eb11ca) (w 0x26f437f86510cde 0x1ad40c480ef059e 0x23b2174c03b0336 0x1944333861d0bfe))) (q (q (w 0x24dc22088ec8d6b 0x10ec35a82d10c9a 0x1d4c387876511f2 0x173c38187050ec6) (w 0x2b421288d10766 0x83c10381c10b4a 0xa8c51f88eb0fae 0xfc41748285054a)) (q (w 0x23741e4819b072a 0xba613080d510e2 0x193422784631345 0x264444e845711da) (w 0x3e402c81b3073e 0x62449b819512a2 0x23741e480ff0592 0xb260fe88711112))))) (q (q (q (q (w 0xa447dc39f0dfd 0x118422d83bf0782 0x2ac622b889c9497 0xe7c07789070fe6) (w 0x9340fe86ff0366 0xa8c3eb88dd147e 0x16fc44489850496 0x5c41ce8136873f)) (q (w 0xe7c002895100fe 0xb4433388ed1496 0x8340e088d10592 0xa5c3eb820f040e) (w 0x93412582a3147e 0xba445685bf130a 0x66c07f82610076 0x21c444488dd0792))) (q (q (w 0x1fcc2018ab08593 0x14014807f0786 0xa8c3eb824d11ba 0xe7644489850496) (w 0x109c44e84030781 0x23743f9813508ae 0xe7e3eb81e71112 0x6241688a4b02e5)) (q (w 0xe7437f80a7073e 0x834125824d0546 0x66c0e48985040e 0xef21cec8d11112) (w 0x116c48881b305ea 0xb2c0b981f708c2 0x1c3217ac189059e 0x3c0ee839f945a)))) (q (q (q (w 0x264444e804d09b6 0x35c54d81f70366 0x3343eb82f50fe6 0x28fc124824b033e) (w 0xc0198039037e 0x23740cd81b7073a 0xd2a525c8d11112 0x4bc04883850716)) (q (w 0x8c40f68283029a 0xb3c165867503ee 0x92412580d1031e 0xcc01c81bf147e) (w 0x4be0cd80090006 0x109447c89330765 0x1f5c06b84410b4a 0x19bc0c7893711d6))) (q (q (w 0x92c4fe89bd0152 0x5361f8839510e2 0x24dc06b844111f1 0x1c3c3b286b505a2) (w 0x1c0c38287630ea6 0x169405684250766 0xa9415188eb0fae 0x724103814d050a)) (q (w 0x22b41ca83f1025e 0x17842f288ed1496 0x163c2c985c104b6 0x21c441d82c90b0e) (w 0x9bc07f88dd1112 0x24c042819b04ee 0x1340248782870b 0x2b422087bc9497))))))) (q (q (q (q (q (q (w 0x229a54dc5cb11f2 0x2a6c3f38891001e 0x29e62d28a78801f 0x228447787db1162) (w 0x1a7c3898105001e 0x77435e87410e0e 0x27c126819f1496 0x118c06a80f90c9a)) (q (w 0xa8c0ba8189032a 0x27f41688261054a 0x3fc10782070382 0x291426883c9036e) (w 0x17d4205840507d6 0x3e2ed86730b6a 0x220c2cc80a30749 0x93451f850f0692))) (q (q (w 0x28e2da85db0492 0xe9615288df147d 0x344287c09f04c1 0xe9434fca0d0496) (w 0x17d420280ff14f2 0x19cc2da8a5d0bb6 0xed4054824a9497 0x16a41718a3f1537)) (q (w 0x1c1c52587cf0fa6 0x1340ee86bd0e82 0x29741f584d1036e 0x12f4051819f09da) (w 0x10140078a450392 0x176c33985b50bea 0x28e1ca819b0792 0x226434fca3f0d3d)))) (q (q (q (w 0x297420580ff0146 0x3c52281c909da 0x19cc2da85f5080a 0x1a7a051c19b0bb6) (w 0x13b452e80a31152 0x66c07f800f0392 0x16d42fa8405148a 0x176c55585db0ce6)) (q (w 0x28e3908736801f 0xeca34fc03b1551 0x1c34212876d0e02 0x290c1ca88f9015e) (w 0x3fc2cd85b3105a 0x602525c7c10792 0xa9c3e04181815e 0x16a41ca814303da))) (q (q (w 0x20b402682e30502 0x101441585991062 0x13d425e84ed07d6 0x19cc0cd85f30bea) (w 0xa9c0f64ab1906e 0x192441f42998532 0x20e2153c43b0882 0x187c32385130a7e)) (q (w 0x15d42e58765107e 0xa9c3828a4b0ea6 0xe5405784250766 0x25bc418882d1486) (w 0x16242cd85b10b66 0x55c07c80a51562 0xa1433983c901fe 0x20dc14c87c10392))))) (q (q (q (q (w 0x19220abc0d50336 0x8143404ab188a6 0x5c419d806f0dfa 0x18d431c851d0a3e) (w 0x187c21d843d087e 0x1b3c3b28a4b0c3a 0x1c0c38287630ea6 0xe5405784250766)) (q (w 0x16cc418882d1486 0xf2407f859b0b62 0x1f0441a88270ff2 0x602102c5ff0b96) (w 0x144c32a83930b52 0x20e42cc8831105a 0x12f427683eb080a 0x8142f985f50a96))) (q (q (w 0x20f4558883f0bfe 0x9ec140827f0536 0x62416881f903da 0x98406a81570fba) (w 0xa1433985db036e 0x20dc14c87c10392 0x9bc34f800f0336 0x23e405786a282af)) (q (w 0xfac2028441105a 0x35c02485f5107e 0x1f743be85af0e16 0x6240ca85cf056a) (w 0xb444198175031e 0x79c10782070382 0x176c137815703c2 0x7220abc00f0ce6)))) (q (q (q (w 0x19cc4fe819b0d3e 0x8161bf877c8303 0xb8c2d483950285 0x10144158831105a) (w 0x17d427a84ed07d6 0x41221fc0d70be6 0x10941ca80af1422 0x16cc4b7882d1486)) (q (w 0x35c024843f0b36 0x6543e087dd0efa 0xb3c0ba818f0312 0x19cc00781570302) (w 0x176c1e4826f01fe 0x27ac2d483b48093 0x14cc4ac418190ce 0xbf41e984bb01aa))) (q (q (w 0x13dc434886f0b9e 0x1c4c397818109da 0x1adc3a0876d0e0e 0xe5402681dd0d7a) (w 0x1014205886310c2 0x29142fa84d107d6 0x2a4124819f0bb6 0x4221fc5b50496)) (q (w 0x10943e280bb1556 0x217c2ed819b0766 0xcda31cc5a50152 0x2184433840b09f6) (w 0x10c026848d06f2 0x1cec0ee84b70abe 0x1c0c3b186b90e62 0x6dc29984d70c72)))))) (q (q (q (q (q (w 0x1a0628780108c73 0xe5431c88690386 0x283442f85db0336 0x16d41258249033e) (w 0x172c338886f0ca2 0x19a4439866310ea 0x6dc1378825087e 0x24c1c2804904d2)) (q (w 0x13ec433443f810a 0x2aac4c2463990c2 0x217c2ed819b0d3f 0x218c1f8843e8d47) (w 0x20942da824b0d46 0x21404983850092 0xe7c1e9443f84de 0xbf406a839f83ba))) (q (q (w 0x21841308869009a 0x7b4268840b0382 0xa7c1578a450bea 0x176c0cd81b70cd2) (w 0xfc41ca85b510da 0x13417e839e8d47 0x1cba1cfc3f1072a 0x12dc30d86cf92ca)) (q (w 0x17da4b2c48d0a26 0xe7c430840b09f6 0x2594433826101aa 0x176c0db853309ae) (w 0x169432a82850b6a 0x209435188730bfe 0x1872508c04904de 0x10940568a07940e)))) (q (q (q (w 0x284443481c3142a 0x21cc32a85a50bfe 0x20942da885f0d46 0xe54142826f0092) (w 0x109450346a387e2 0x281e32a85a50bfe 0x285450389d710e5 0x217c0cd81c10386)) (q (w 0x284614285b510da 0x253625d894d07a5 0x218413082fd01aa 0x6dc33485f50816) (w 0x42521c5b50bb6 0xab405d80cb037e 0x290c4398a070f8a 0x2a450888690a66))) (q (q (w 0x1a8c0cf81d5049a 0x20942da885f0336 0xe54142826f0092 0x28c37b41d587e2) (w 0x13417e83250972 0x219c43089eb091a 0x21a426884f709fa 0x176c338854b148a)) (q (w 0x2562051c3f10b6a 0x111424246a381aa 0x12c420f88730a4e 0x15e424583b30c36) (w 0xde42a985550ae2 0x12ec25c817505c2 0x1cdc0828325064e 0x1d7c34c86ef0e02))))) (q (q (q (q (w 0x9343b687210152 0xf4c0cf870d0e2a 0x21a428082fd073e 0xe542da886d10be) (w 0x2914268886f07e2 0x218402685db0cc6 0x1f84229864c873f 0x27ac2d484858286)) (q (w 0x285426084ed10ce 0x134351839f0386 0x29142fa840b10c2 0x21bc0ea88750cc6) (w 0x176c0db82690146 0x12441285b510be 0xfc41ca828504de 0x27ac026848483ab))) (q (q (w 0x130427a84ed10c2 0x198c0e18a15148a 0x173c43a86a310d2 0xfc40ea856f0b96) (w 0x217c2ed8269072a 0x9bc02488250b6a 0x7744e1876083ab 0x168c289819f0c36)) (q (w 0x2614433804d0cfa 0x12cc0e184ed1286 0x217c0cd81b704ee 0x13442fa865110c6) (w 0x20942da85db0bee 0x168c4b2439f84de 0x67c34f824c890b 0x1cbc3b686b703ba)))) (q (q (q (w 0x218402682fd0976 0x14cc242886709f6 0x17fc2e5839f10d2 0x1344439887510de) (w 0x194433486630ce2 0x218c20285f50bee 0x16d421f828503aa 0x176c024885f104a)) (q (w 0x6dc1378093070a 0x2122049c0850336 0x1a243ef859308ae 0x62442c87c30202) (w 0xa94151804d09b6 0x81c4fe884705a2 0x66c0e3884f14be 0x16d44868853108a))) (q (q (w 0x284c339826f1046 0xe16134827710ae 0x1f0c1cfc0ad140d 0xa1415282a310b2) (w 0x7940d98248887f 0x63c068824683cb 0x7b416682cf03ee 0x714004800303ca)) (q (w 0x21241ca843f13fa 0x215427683eb080a 0x175c2a585f30bea 0x214c0cd80ff070a) (w 0x9bc41185b5121a 0x9dc42b8a130ce6 0x63c169438584d2 0x35c0a1817d0f86))))))))) (q (q (q (q (q (q (q (q (w 0x26ac2d481ed0fbe 0xe44268a0303ca 0x71427680030076 0x214c0cd89fd038e) (w 0xe5420583eb0be6 0x17542fa84051092 0xb420bec6730b6a 0x28fc42c82070d12)) (q (w 0x211c026817d054a 0x17d4202840b1092 0x19cc1c2885b0baa 0x284c429890d0b6a) (w 0x66c04988571046 0x9a413b826f010a 0x29e43448a84810b 0x10144238849009a))) (q (q (w 0x17d426883eb0656 0x175442c87c30be6 0x16d415282a3147e 0x214c486885b0ce6) (w 0x9bc42b87ff1046 0x24e17d826904ee 0x97c2da8157151d 0x112c18941578bb6)) (q (w 0x83c0e0864d06da 0x199c130825f0076 0x206c47681ed0bc2 0xa8414b815711ba) (w 0x55e04982db04ee 0x20bc30a8589156d 0x12412f417d8ce6 0x20ec41f85db02fa)))) (q (q (q (w 0x9bc0498157038f 0x71a049c08504ee 0x2a3a0abc27704de 0x3e2da8a67001e) (w 0x131452c85890c8d 0x97c01d82070392 0x17843338261059a 0x3c46e881b11da)) (q (w 0x24c042827702ae 0x13411482ce82af 0xcac20288471092 0x16d42ea85f30bea) (w 0x208c486885b0ce6 0x9bc049815710ae 0x24e042826904ee 0xcac2688101109d))) (q (q (w 0x19cc2da85f30bea 0x55e53182488203 0x71e37a894b07a5 0x1342288a871091) (w 0x213c2c985b5062a 0x7962f684d10bae 0x8a620c836d08a9 0x136c53b8a8710b1)) (q (w 0x213c4248847009a 0x163c2eb84050816 0x16d433985f30bf6 0x1f0c22887de870b) (w 0x2a1c0c781891092 0xdb41b48859090e 0xc54026830b14ee 0xf242da867305b6))))) (q (q (q (q (w 0x17b42c9858f09a2 0xc2e2eb884f070a 0x12d22aac7630e61 0x14cc2468a610d9e) (w 0x13ec42a884d02ae 0x213c185884709fa 0x19cc3ff82fb0bae 0xe1426885cb0b6a)) (q (w 0x215421f81568617 0xe54080854b09da 0x10144238849009a 0xc2c2fa83eb0656) (w 0x243433985b5070a 0x9bc42b87ff1046 0x92a080c26904ee 0x2964130430b930a))) (q (q (w 0x3c46e825f0657 0x2ec06586fe887f 0x2a41d884250fae 0xf401f82628763) (w 0x1a260cf82468adf 0x6dc0e081dd147e 0x1afc38383b104be 0x1bdc37a87210e82)) (q (w 0x138c17183f9064a 0x16f42df88c7115a 0x237417d843f1242 0x1342b7800f1036) (w 0x9340d78ab2887f 0x10e234cc5bd04be 0x184423f85990b7e 0xa9415183dd07b6)))) (q (q (q (w 0x7240f389fd04c2 0x10e423f469f8ade 0x124c34f825e88ff 0x206c46e82db0d32) (w 0xa8c1ed847e8d33 0x7244fe8261054a 0xda434c898504be 0xc4419e834306da)) (q (w 0x206c16d843f061e 0x10fe18a856f001e 0x144c28d81a90575 0x1dc40ee855b0c7a) (w 0x1fcc00986b70e72 0x3d4557876d0ea6 0x12ec130872f0e66 0x234418885c90a66))) (q (q (w 0x206446d82db05f6 0x6a60db85ff0ade 0x1c1c0ee83b10d11 0x1bd439087410d7e) (w 0xb8c1fc83250dee 0x16f42df88c7115a 0x109426e43b1809a 0x28fc1d8832a88ff)) (q (w 0xbec0db81a90382 0xc542b7881b11ba 0x1bfa0d4c4e7009a 0x92c124809f004a) (w 0x23940d4825e8657 0x1944337867511d6 0x18c413b826f087e 0x24720d4c101001e)))))) (q (q (q (q (q (w 0x144c29984ff142e 0xec62ff854f0caa 0x10fe25c81cb0931 0x1d8c3a987310e52) (w 0x134c24687610eca 0x14ec29e897a8d33 0x1a7e12f81008a7b 0x1fcc0ba81250289)) (q (w 0x22ec35a80f505a2 0x9841748425015a 0xf4c45d46a38516 0xf0c08183930736) (w 0x67c0d9802903ba 0x16fc4c28403049a 0x2a42367c2771036 0x187430f86550a22))) (q (q (w 0x239248ec5ff0d6a 0x194433a86190a26 0x17fc48e828513fa 0x250e10782070b46) (w 0x1f5c0c782a30595 0x1b3c4568943084a 0x1d043af86b70e26 0x1cbc39a80d50eda)) (q (w 0x78410384b904c2 0x7242e4848d09a6 0x9dc007881b11a2 0xc2a367c495036e) (w 0x22ec17488ad0b7e 0xb6c0e08307147e 0xc2e2b7881b11ba 0x9341e181af11f5)))) (q (q (q (w 0x206c4c2840305de 0x15fc25c48fb8b7a 0x4141d981db12b3 0xce41c688e483b7) (w 0xeda4b2c4d109ae 0x15fc29e835186a2 0x77425c84bb03e6 0x49c0ed810312ca)) (q (w 0x52c0a2801b024a 0x1ae439886a90e0a 0x1d4c0bb824d0d36 0xbcc0d787630dda) (w 0x1d843b487650fe6 0x247407a8aaf07b6 0xba421280ad1176 0x1f5c47d88ad0b4a))) (q (q (w 0x35419582850546 0x83c46382610b7a 0x72436785c9040e 0xb6c17d830b11a2) (w 0x2064443881b11b6 0x3c0d4889d0ade 0x1a7c0db82770202 0x982081c0850126)) (q (w 0x23ac49082a50656 0x404007856f0206 0x40e13b80850126 0x10941d9895b1239) (w 0x23ac3eb81a98b4a 0x53414282a50546 0xfc0e48207041e 0x206c545839507e2))))) (q (q (q (q (w 0x261445641db91a2 0x53640d824b029a 0x2a44c281db1159 0x6ca0f9c81b05b6) (w 0x100c47d83c30052 0x76a179c24d1036 0x7cc17988ad015a 0x7840a682a30fae)) (q (w 0xb6c12e803f0392 0x9720a6c00f1036 0xb6c0a68311007e 0x22b20a6c00f1176) (w 0xc440f982a105e6 0x96c01e832b1516 0x179c46888bb029a 0x161c2c985c10bca))) (q (q (w 0xb6c13b800f0206 0x3e04280930202 0x14cc2ad896d0969 0x20e424686550a26) (w 0x25bc26884fd1062 0x102c2fa85fb0b62 0xfe453541038b92 0x20ec2d885b3105a)) (q (w 0x9bc415804d04ee 0x18540248a66829b 0x20cc2e48103029a 0x24c08085db05f6) (w 0x3c41d8673010a 0xc92081c27704de 0xb8c1ca814d838e 0x10145368831105a)))) (q (q (q (w 0x1241fa84d109da 0xbec30a85f30bea 0x21404981010bb6 0x9bc007883b0ce6) (w 0x136026810304ee 0x130c41783ff0bf1 0x24c08085db0092 0x3c41d8673010a)) (q (w 0x126081827704de 0x1320e3c5db0d8d 0x17cc27a882b0b96 0x40c02481c70c2a) (w 0x3c41d85db0ce6 0x9dc13780930202 0x532007c08504d2 0x12618a839513d6))) (q (q (w 0x13620584f50bed 0x284c13b8a6710e1 0x92c50686808127 0x1014432886303aa) (w 0x24c26185f707fe 0x15bc2da880305b6 0x21c42ed826f104a 0x2140078a1304ee)) (q (w 0xffc20583108203 0x1d4c39e410385b6 0x71e399855b029b 0x6dc43384bb0a26) (w 0x13444348a6709f6 0x4424f8a4083ab 0x9841ee80f10b32 0x7240f081e70c22))))))) (q (q (q (q (q (q (w 0x176c2b785b505b6 0xc3c280834304be 0x172429981d50622 0x19c4439887510de) (w 0x17dc32886690cc6 0x40443481030bea 0x284c2ed85b50ade 0x21c4401882510da)) (q (w 0x21417d82db001e 0x982007c26f04ee 0xd4489408581da 0x61c073811f0236) (w 0x1dc431e82bf0fc2 0x12ec41287330ea6 0x21442081bb04ca 0x1944268880310be))) (q (q (w 0x40617d88690b92 0xae415e843d12f5 0x18ec1b3834f0a36 0x1dc42af855b0c7a) (w 0x1ccc3b687530e72 0x17fc0dd84bb0e5e 0x47a081c5330b92 0x61c0728311006a)) (q (w 0x110443387e109f6 0x1dc42ad863b0a26 0x1344207885f0e7a 0x19a443985ff0ca2) (w 0x19c443785330b92 0x2194331887510d2 0x13ec2b7831083ab 0x1ccc25a848d10ce)))) (q (q (q (w 0x40c42081d50ea6 0x217c17d810110ca 0x103c435885d1002 0x1944268800f0f42) (w 0x172433488730bfe 0x21a4338886f0a66 0x98a080c66310ea 0x172417e84bb036e)) (q (w 0x6dc25b41d58a66 0x13ec433848d04c6 0x172426881d510c2 0x21d4338886f0a66) (w 0x15fc1eb41d58cc6 0x21840edc2fd096a 0x156c289886709f6 0x18ec3b5876d0e72))) (q (q (w 0x35407287e10882 0x1344388873303aa 0x19a443985ff0ca2 0x19c443785330b92) (w 0x1f820eac66310ea 0x1dc431d8441149e 0x17fc32881d50ea6 0x14cc2e4866910e6)) (q (w 0x198c43a867110de 0x71e0e384b683ab 0x13ec433848d0a26 0x6ec08182fd10c2) (w 0x217440081d51082 0x21cc32884d110d6 0x21bc29985c90cd2 0x75633188750ce2))))) (q (q (q (q (w 0x10ec3f080e707d1 0x7ce31e863b057e 0x35407389f904b1 0x47c1d188f08573) (w 0x1e040c882b907ce 0x219c27d886106fe 0x156c25b85130b02 0x1ce436f87330abe)) (q (w 0x1dc43b686ed0ea6 0x6ec0f9876b0eee 0x1344207880310be 0x7ce29985c90bfe) (w 0x21940f980851081 0x21d4437810103aa 0x19a4331867110e6 0x3c3d088690ca2))) (q (q (w 0x14cc32a84848203 0x24cc1e941d58bfe 0x173c17e83ed078e 0x261c30f41f3872a) (w 0x1d4c3a087650da6 0x1264394872b0573 0x218427e886f0a26 0x2cc149842503e6)) (q (w 0x12215ec48d09a2 0x218402182fd07da 0x6344df84110242 0x35407482bd0f8a) (w 0x21443285cf04c2 0x209413281a51082 0x16d4439886710c6 0x166c2d785b10b66)))) (q (q (q (w 0x200c42f81010bea 0x3c3d0840f10d2 0x19540e3410189a2 0x71e24685330a26) (w 0x314090801d0499 0xc3e22088f68617 0xd3e0c3830b01c5 0x1c4c12c858307ad)) (q (w 0x1cd43a083678db6 0x219c17e848d0972 0x134427e84f710c2 0x190c2be82588747) (w 0x1d4c3a087710db6 0x18e21edc7330e6a 0x12ec25b82fd091a 0xe8c437853307b6))) (q (q (w 0x1f8415f83a38882 0x200c42f80d5069e 0xe8a1eec4d1081e 0xe8e26882bf01b6) (w 0x6041bf84f710dd 0x13443778701064e 0x10ec0b943e990c2 0x1db438683cd087b)) (q (w 0xe541f682fd07d2 0xbc43188610f02 0x244c0648051009e 0x249c08d80430152) (w 0xf741d187e1030e 0x21040dd8265104a 0x17642ed887510ca 0x4042c385c10baa)))))) (q (q (q (q (q (w 0x103c434880310be 0x122027c00f0f42 0x3541f681c7039e 0x16c4130886310ce) (w 0x21042ed85f70812 0x217440082fd0206 0x19a4439865110d6 0x135c33188750b92)) (q (w 0x13c2fd867110de 0x21a400787a1081e 0x12d44cc84988093 0x219c0d2848d0a26) (w 0x28ec2cd85b1104a 0x40c42085db0bee 0x1944435885d1002 0x135c2e4866910e6))) (q (q (w 0x21d4338886f0a66 0x40620785fb0cc6 0x121624c89010ab5 0x219c0d2848d0a26) (w 0x28ec2cd85b1104a 0x19a443986510bee 0x19c4437853309ae 0x103c2fd866310ea)) (q (w 0x23f4050811a893f 0xcdc0c3834f02de 0x18ec1bc87e10876 0x1ce43b8855f061e) (w 0x1cbc399876d0ea6 0x2862ff880310be 0x1f8421d81870901 0x1874187863b083e)))) (q (q (q (w 0x1d4c14287650ee2 0x77405b86bb0496 0xcdc0cf804311fa 0x157c2888379095a) (w 0x17fc401885f0ab6 0x17e6017891282df 0xd3c0b9811f0236 0x18ec3f0843b030e)) (q (w 0x1cfc3a08773061e 0x28425b857102de 0x124430810105f6 0x17fc328880310be) (w 0x20942c885870a66 0x6ec0e3886704ca 0x21cc24f85db1082 0x198c43a85c90cd2))) (q (q (w 0x17ec338886f09ae 0x3c3d0840f009e 0x1764432404990d2 0x21a4027849f0092) (w 0x40a024c00f0f42 0x2863dc804f8caa 0x1e5c0c482cf054a 0x1e8c299894d01b6)) (q (w 0x1eec2e787990f62 0xb42080c79f0376 0x5be51f8103844a 0x18e60c4849f859e) (w 0x160439087370971 0x246452b86818e2a 0x4043da86390f2e 0x1e7c0dd82650f3a))))) (q (q (q (q (w 0x19cc2ea85db0f76 0x136c3d9879b07d6 0x173c2f4892b05fa 0x1eac20287a9072a) (w 0x12e2080c40f07fe 0x1bc43988325039e 0x1a7e4f487270ec6 0x1eb43ce848d05c6)) (q (w 0x17cc2cd85b10b6a 0x136c17e85cf0202 0x101449587ab0f52 0x17ec1f5840f07fe) (w 0x1a7a080c6730bd2 0x173c24682e307da 0x1b3e0db825e8d3f 0x1c9c3b187310972))) (q (q (w 0x13f43da85130932 0x166c268869f0f4e 0x16cc3d485af0f72 0x16c43d681a5091a) (w 0x16d43ce82650f3e 0x14c432349018b9e 0x71c25b87bb12cb 0x1c9c3b187310d9e)) (q (w 0x13f43da85130932 0x173c48082fd0f4e 0x1ee42cd858909a2 0x1eb40d2848d0b5e) (w 0x1e74132879f0b62 0x13f43da49018b6a 0x126417185130f4e 0x26324b6c4d10936)))) (q (q (q (w 0x261e0598293084a 0x1a1616882250d09 0xb8c4c38795031e 0x1e6c33984fd0f4e) (w 0x19542ad498d8f66 0x26343da85130a66 0x1d0439d87070da6 0x25b4393872b0ec6)) (q (w 0x24043d58ab70f76 0x123413281a50f3e 0x1ee43d687a90f3a 0x16bc2d885b30b6a) (w 0x134433985890b36 0x74c24d49018202 0x1db43778725064a 0x6dc25c896d8e5e))) (q (q (w 0x12342d482e314ce 0x9824c6c5cf05fa 0x81c4d049c381aa 0x183c16882cf04be) (w 0x1eec326864708c6 0x1ecc3cd85310a66 0x183c4e1894c8c1f 0x1b3c2e782fd07d6)) (q (w 0x26343d684f70f6a 0x24ac1f5810109a2 0x25f43d583950bd2 0x24042fa84050f52) (w 0x8240b9460f8ce6 0xb44167843b147e 0x1e5c389818913da 0x1cd406a80db0e82)))))))) (q (q (q (q (w 0x1ecc3cd84bb129a 0x1eea4c6c3950b9e 0x8243da89ab009e 0xa9451f87b9044a) (w 0x1e5c0c482d1059e 0x1e8c3cd80d501b6 0x26863cc87b30f62 0x109430e85510c3d)) (q (w 0xb3c14282a30f2a 0x1c2c32687b908c6 0x13dc3da85330f76 0x15c42bc848d0f5a) (w 0x1c843af87370972 0xf4c38687150eda 0x19cc4c685311342 0x24ac17e83eb09a2))) (q (q (w 0x1ea41ca85cf0bd2 0x1b722a8c1bb080a 0x15c62e783d30d02 0x1e7c13285510f39) (w 0x17d44be87ab0c1e 0x154608086731202 0x12343da84f70f59 0x134425d84b90a66)) (q (w 0x36c22083668c1f 0x2843da4367857e 0x6241678639054a 0x1cd43a083670f2e) (w 0x1e6c26886730c1e 0x1e643d987b10f46 0x2863cf81bb0f76 0xa1415281d50f71)))) (q (q (q (w 0x13ec27e81570f6a 0x28417e87a712a6 0x1e7c0dd82650f3a 0x17642ed87bb0f56) (w 0x15442c385c10baa 0x134433985e90f36 0x11041ed40a18202 0xd3c3fa82bf0aa3)) (q (w 0x12dc028811f01aa 0x2324126848d1226 0x227c44584fb0366 0x161c18585c109a2) (w 0x28643f54681881e 0x47c2d28425069e 0x244c0648051114a 0x1f3c0d9887d049a))) (w 0x1b762c3830b112a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,616563056231787055120546717844),(7,4295360537),(36,1121522763937873968),(38,1121531563521925321),(39,1416267480067650672121834800711030942051205154),(46,900810645385060486),(49,172881056492390892499089600031124338384909),(63,332154474354385888163865222988711658143878),(65,927833343063613574),(66,135254360121497),(73,105564256862233),(80,9187347827005235527704),(81,338961284341303514863938667791484140699673),(87,810733700538114069),(94,3432831),(97,689132662241525788),(113,7158066371160383348868),(125,9187518989084071223321),(128,9187523489930691346456),(129,1153054008711438496),(151,340322913121418695868669572767536471277703),(161,19275591001400993670816077920654770184),(166,3432817),(171,77380255493371067972886690),(176,9372022478412281618606),(183,633898146528692007296277168288),(190,631424682789082421010192924724),(192,6896583826352857004366684597256212),(194,7969862721992052097160),(197,7969862734086948462728),(211,15503646886),(212,185597373980071645807922038158096627982758981298003988),(216,810742502000967817),(218,125429300556103683204612104),(227,2576175540341064600133237580628006),(234,2576175540341064600133237580726310),(237,59489889687646532752506192862074445846),(242,186346485269867990909440036540292632509636254105837593),(249,287233222348656069942127542292),(258,6641476447009623318580),(276,9371950413671753638046),(286,8397234526345281967821624187584565),(295,4949452702198146596731154582487174),(323,90068884545782217355575325),(326,4949388312993354419131753360236568),(328,139104663273524),(332,8633945525139679756445),(334,8633927506343123763357),(339,633900867054449399502438039583),(342,58035413026009263534243868),(348,70291428916271429484721409257346727956),(349,90069659511700793812336671),(350,186345205998677482027993281093512049576382557606617110),(356,41211057832374460962673789834468261913),(372,41211057795235654804482052884477247513),(376,140754200477909),(377,337600653760115636839777424285690594639992),(378,22290509446439970372308043079610002509582096777348),(389,9002983985006314201221),(391,115457138711705833821364255),(405,74962403673991224975474808),(423,604180028323676705329180254359),(424,841834288957411171793499226125),(426,8560262140434176327816),(428,5192920853161189796119410466226348),(435,1049811541062598690640387948575),(450,75264192429555663145189401),(462,1520418180026971574396709082851655568517808877419516059673),(463,2576175538828984902831325090914329),(464,609137229421859835142104170632),(465,338959955113169061622530740129468894199839),(466,7121294492298940530812),(472,1520407703800580920685527657614237816675671385932877832284),(479,990910679573102740),(483,102762974726247580644745236),(487,12617996333166656798742),(490,1153060608667254972),(493,7281699520148298554487117869006870),(494,186346211238309630068953842075243406264613148689883174),(497,999917878962077846),(500,37636443921224367770975823524791158232435191324680),(516,1121531562716471449),(520,616554895244715960418088231065),(542,720663361621180511),(543,59490173641382797412200011205400346694),(546,1148546562806874306),(552,332151483591395351850322873557217800593433),(555,1495890766931855261323933954806973600230129320513748836377),(575,21270183520995355420514909812359987229),(578,21270000971880375883730585089565130788),(591,77380144839928223009882272),(618,911162559004888583535002779696),(622,21270183520995355420532925860942520356),(646,9076897091781157093527),(647,135252212359315),(670,21103746043025966306876933333882077218),(677,136905574195431),(678,9372022478413690888366),(680,59651682469054861500104052550970630166),(682,3400039),(695,135253286379655),(696,17282053251296826546188019068156821526),(701,63145226135999178799854289615189475388),(731,9371635122109512581172),(764,58639580702331460104872073),(765,140754200363224),(775,59488003708292296752517968932548952088),(778,9187577525978253492276),(789,1098984424098472084),(791,3383639),(796,77380144839928223009882271),(799,945824880326280696910311858207),(821,619041354088282107534048395328),(830,9002875889268602437684),(832,103679292612172833133825195768695325072045423583826328601965813798),(833,12212221990245149016098),(834,77380144839928221734797469),(835,3465593),(836,103366240927781),(837,3367221),(844,115154538272371761660862534),(847,2353017036685331617514552470061109),(849,156337196041077045768008621515713724224653884469573381178414833689),(858,7707952025528349268896646261604412),(867,9187586568917004763188),(869,9445872513898734067869),(871,16510279719),(878,101621357172361421709594466034597157813030746156833792701996957751),(895,1116972980930379896),(997,3465557),(1144,7158066367861378654345),(1145,99517413433477),(1146,115457138711705835902058558),(1147,115457138711705834291126303),(1148,103367511432038939215175702),(1149,614087478347939859460363698296),(1150,7416464905029660328073),(1151,9408830388271108858016),(1153,2596435665512667378229767603396625),(1154,2810185),(1155,38884564075933958272548142594678603927),(1156,3121521),(1157,8412634141899923931285),(1158,9187298251122162434073),(1159,1116971880478679089),(1160,1053964922042990751),(1161,7158151941202570813574),(1162,3137917),(1163,2596462903820604222816333502840863),(1164,103366367693365725098336287),(1165,135802303979668),(1166,4237479187377414084677175930313074889930276924),(1167,619041354383425509113773686836),(1168,134702322122872),(1169,619044982046580322895316058176),(1170,9335174031760506454232),(1171,972864940955320456),(1172,119307280253000),(1173,119305065267224),(1174,3137913),(1175,73752592536779443454517401),(1176,3367253),(1177,2810197),(1178,2393557093766823631470802110021652),(1179,1116981226327506974),(1180,108203214814092343112425542),(1181,3121473),(1182,77380440032882039328735304),(1183,1148557009576755388),(1184,103669669072943054303297556),(1185,517270407864938024942205726001190532849756),(1186,1116981228542558238),(1187,119307279958088),(1188,119307279974472),(1189,3465559),(1190,19608344260406572067310777442180055062),(1191,17114259606),(1192,963857191877664901),(1193,8596867351469420511256),(1194,824242304759873560),(1195,684629615188557848),(1196,108203214755541698256355366),(1197,3121493),(1198,977386682523910208),(1199,1144033612632408136),(1200,9445881522748867313852),(1201,3137857),(1202,1153061709118619759),(1203,1153058409979510985),(1204,7379386762146062336052),(1205,3137905),(1206,7281672281235861884105234573738052),(1207,136905640345652),(1208,6715303975492518330420),(1209,9150274193224595308596),(1210,3400049),(1211,8855126288044705611828),(1212,21103644591356310488466181658163560479),(1213,2150158270771006118241827568320546),(1214,140754200461527),(1215,77380255439331716170956872),(1216,1153058410180837559),(1217,1103491867922202676),(1218,7859186773244654035078),(1219,6896781874088979628817020902211613),(1220,2924885),(1221,9334926299141418229894),(1223,810736453880905780),(1224,4949487368448255573191138580381832),(1225,3088725),(1226,8634071639125533491394),(1227,3383655),(1228,2941285),(1229,9408893442515055165597),(1230,1153040265822601309),(1231,9445881502405485650073),(1233,4949487366634977537749384296939668),(1234,77380661402828024273510594),(1235,103065649033630440672264280),(1236,123919250437554026389979206),(1237,1148524018523095182),(1238,7932973739093527814276),(1239,118208439959606),(1240,7932973734145591115830),(1241,7158160948401825570948),(1242,76772766979742599463551030),(1243,3432829),(1244,33617838484718079386676426780540202452785299767332),(1245,115759370157600644539449404),(1246,869298093920936096),(1247,7158066370060871704710),(1248,534855083892249513476656144518),(1249,16510279703),(1250,534850852651880862274746032281),(1251,93998336330025013019721750),(1252,73753035317191154666643620),(1253,97021019953573892331372604),(1254,7158066366762068263044),(1255,3137879),(1256,12212041833064035303428),(1257,2150098843603384418178676142686212),(1258,5152356035465265090715387740963002),(1259,9335106447525834768546),(1260,2150158270771006118228631549427716),(1261,1098977826491760773),(1262,99438428704291852191825940),(1263,792320315380849830560279035933),(1264,4949487369052017385115465068814470),(1265,3514711),(1266,5030515481875813138333954353061913),(1267,1107969081283624984),(1268,107598678045244540498509877),(1269,8412616123095850721344),(1270,103366625961301253502320695),(1271,515041091276034264519015923728),(1272,8855464076159572877366),(1273,5192920853161189796119410466488524),(1274,1148555905367113890),(1275,97021019953573892331503676),(1277,2721006734310974264158116904353992429816946708),(1278,1153027620096827559),(1279,8855464086055177527368),(1280,8412616116498780954676),(1281,8412616117598292582454),(1282,3547433),(1283,2576175538828984902831325090914324),(1284,21270183535851542844576617163546837012),(1285,604185468452971489610318381189),(1286,134153036537989),(1287,1098977826491900052),(1288,1526538430964203020983721344593799797105249003290277126164),(1289,12886392857),(1290,4949479930229144054414502172786713),(1292,2596462903820604222816333368582175),(1293,7268890954089855336582),(1294,66497856775239681491239059),(1295,67102024537136867916021790),(1296,100066161860638),(1297,3367241),(1298,117660629778485),(1299,116561118134325),(1300,129057111374932706155069476),(1301,62870046267194771252543621),(1302,3367209),(1303,63142711327679592285288297204177338476),(1304,62870046285213568009879685),(1305,1148553160883421371),(1306,103368729025234195102449734),(1307,125732639067887431091535894),(1308,3465597),(1309,1121531562716209305),(1310,549711270762787298127209767054),(1311,8633945525140149616802),(1313,189339822853647458417793871103259750960794618104004672),(1314,1153058410315186357),(1315,990910679572709445),(1316,115154464377298079441371204),(1318,3367269),(1319,135252212441241),(1320,107598678076773038303895588),(1321,103065649051647038204903484),(1322,316950433490317721422740758557),(1323,2576083923407838528698169916964895),(1325,1026918032893821060),(1326,77380255493371067502968989),(1328,7707909929522384756158619192385590),(1330,21092631296420749544657567620928786062114325093359479379378224),(1331,16711606438),(1332,135802303979653),(1333,37887054807484913966684463877904039944),(1335,62870636662092569238446216),(1336,77379886400857008009117841),(1337,9445786914167115235473),(1338,1153043015205920956),(1340,102763306745121808962527257),(1341,1099004215777730733),(1342,1153060605781254304),(1343,9445872513350589128900),(1344,77380587629359780008001717),(1345,812122821762932697843678453768),(1348,2765555134011783763604797614617075202924994585),(1350,841837009925962532695685963796),(1353,7969898772232433442952),(1354,17613853160286055090968586459025743899),(1355,124221850840853255627276336),(1356,21104030036379033007921962922684317744),(1357,6896623436806930975424411270266948),(1358,614087781132864643172786536584),(1359,337594838144039641570171077351775325110320),(1360,3121509),(1361,21270183535851542844630667504759832612),(1362,2720952275671845683979394607304768292087398452),(1363,40546078795684650818091780960240050240),(1364,16711606422),(1366,14429905046),(1368,1153061709118619807),(1371,1153061709118365879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s118094,get4 s118094 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s118094 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb42c086df04b1 0xc3c1ed8777096e 0x1c2e15f80db0882 0x5cc0b68447026d) (w 0xb4405b820902db 0x1f941a7811b088f 0x21dc44c81ed0e16 0x71c32a86dd09f6)) (q (w 0x103c26886730d02 0x14cc2e085870326 0x71c27d880c8d03 0xa84340881d100e) (w 0x134415282a3052e 0x1222340c2850b82 0x28f236ec433070e 0x64c16882091222))) (q (q (w 0x36c2a8487783da 0x10a443b87dd057e 0xa6c36e852b123e 0x12dc41e82a90556) (w 0x13ec418848d03aa 0x1fec41488371056 0x19cc2f482850d02 0x163c0c9840f09a2)) (q (w 0xb3c299854f0b82 0x12da2a8c1930ce6 0x49c20b43db87b6 0xedc4ad861e882f) (w 0x1a062d182e50a3a 0x68c30f8aa10931 0x5bc0ab487d8a3e 0x226c403816f89ee)))) (q (q (q (w 0x24062c381930ce6 0x19243ec5a310f9 0x5141db801702f2 0x5e35287010292) (w 0x1c643ad876d0d1a 0x77c09384170d86 0x1d4c37140658a7a 0x49412c827d0db2)) (q (w 0xf6c43e8065046a 0xd3c3f882bf0882 0x109408f868101aa 0x2dc4bb88fd072a) (w 0x6cc101824d0152 0x1f5414282a1147e 0x168c52e81570bfe 0x235c40a88e7091a))) (q (q (w 0x13f44628817110a 0x1344339890109f6 0x64c18581bb0b82 0x2362032c40f0b0e) (w 0x55a0a4c89909fa 0xa9454082490332 0x103c339806504fb 0x20e2032c1490b0e)) (q (w 0x196032882b09fa 0x6ec16a82fd0aa2 0x14741cb853c8293 0x1d7c380861f076e) (w 0x5ba340c5a30bfe 0x176445b880b0ce6 0xeba0b7c5870326 0x157c2bf831b062e))))) (q (q (q (q (w 0x1cc439d8705096e 0x1d843b287630ea6 0xc6e2d284250c3a 0x1b661e184a70499) (w 0x1f3418d88a30192 0x25fc16782850546 0x17fc32a88b309f6 0x161c26885e9038e)) (q (w 0x14cc2ec85c10b26 0xa9454081568637 0x22e418d88bd0dc7 0x524405882f02de) (w 0x161c0c9840f0ce6 0x274a0a4c1bb0bb2 0xedc11a823705ce 0x1d4c3a287050b0a))) (q (q (w 0x187c3af87650eda 0x25ea0b7c5a310fa 0xedc24c82e50346 0x77a11ac7050e52) (w 0x5e4364814b00c2 0xe3c37e87930e3e 0xb8417283330676 0x207c47082fb05aa)) (q (w 0xc6e390872c846f 0x8dc1db8989092d 0x180c11a87530d4e 0xd3c3fb816f0c02) (w 0x23f41ca8425023e 0x93405480b70b6e 0x6cc10185a30a26 0xa8451f87db11de)))) (q (q (q (w 0x29742468285054a 0x24f427d88cb02ae 0xbf4181830b1142 0x238440f88e30602) (w 0x22fc41f888f1042 0x134433982650292 0x2840c9840f0202 0x17542e08587001e)) (q (w 0x12120a4c2d50bb2 0x19542d185130396 0x8d6299848d038e 0xa1c19d81270289) (w 0x1c7c3a586c90df6 0x40bc867f0cf6 0x23f402b809b0efe 0xb8417282e70666))) (q (q (w 0x1f0c1ca80b3076e 0x10bc21b87df1092 0x121c2448911083e 0x157441181b906f2) (w 0x1a9c5328707096e 0x1d4c3a087310e76 0x1c9c394872b0ec6 0x1ff442987ff108a)) (q (w 0x14cc426848d10a2 0x64c36e885b10aa 0x8de15281568373 0x69424681b90931) (w 0x21343ff82371046 0x904345876a8373 0xaec30382330c86 0x1db400b428783be)))))) (q (q (q (q (q (w 0x181409384170e32 0x1c7c34686fd0676 0xa1c36186c90eb6 0xe5405987df0882) (w 0x10bc214884910ee 0x7b44928203083e 0xaac14d852b0f86 0x103c33982850552)) (q (w 0x175442d85c10b0e 0x1ffc42285d91096 0x176c42887fd10a6 0x5c2888626802f) (w 0x163c0dc85150a2e 0x14cc2ec884b0b82 0x64c36e885b10aa 0x8dc41181a5081e))) (q (q (w 0x19cc2c385d50ffe 0x208c2d585db109a 0x215411a8859046e 0x211c27d84fd109a) (w 0x1ffc18082fd0606 0xbec0a4885b1096 0x404268867305aa 0x17042c3800f0142)) (q (w 0x5262ed85d90baa 0x16ac42c82371045 0x6e624a87ff0b46 0x1f7c1f684411269) (w 0x18e42128a03108e 0x2154054897109fa 0x21640d98235049a 0x297411b82a10f86)))) (q (q (q (w 0x19cc411830b02ae 0x216c0c9840f09a2 0x8de24a88530ffe 0x160c11984170a79) (w 0x12d430f82410a3a 0x1cc43b2871d0da6 0x1cac3b187530e82 0x17fc24687270e52)) (q (w 0x1c643b686a48467 0xe640938417028a 0x1dc415d8642850f 0x1ccc38f87530d92) (w 0x14f419d84b50dfa 0x1dfc13d8179050e 0x15a4115822d056a 0xd941c1848706e6))) (q (q (w 0xef421684270696 0x126c288851d05c2 0x211443e82330932 0x214442187fd10a6) (w 0x184c0d28239091a 0x110409c82850bfe 0xf041c4890a8273 0x164c2c38489077a)) (q (w 0xf0c00f82f68467 0xa1e2c985870242 0x107c0a881390f85 0xe0c24389110fbe) (w 0x214c42284270696 0x1cca09cc0a9085a 0x4e416740bd817a 0x2124119842d050e))))) (q (q (q (q (w 0x215427e88470d3e 0x64c20784d1046a 0x1254422885b0b26 0x212c11b86730372) (w 0x17042ea85db0bb2 0x10bc11941398b0e 0x13f4423869f1092 0x21142ec884b09a2)) (q (w 0xd2a143c4950bb6 0x249400b842906ca 0x144428a85170c4e 0x1cbc3b687250932) (w 0x140429986dd096a 0x4e442c828710aa 0x12340dc8237034a 0x4042688673092a))) (q (q (w 0x3c0508193081e 0x5242e0858f0b0e 0x212c2ea885b0092 0x210c42988450bb2) (w 0x10ec24340178bb6 0xc9c1e6813986f2 0x1d8c02186f10e1e 0xf1c06a8703023e)) (q (w 0xe542d680b303e6 0xa9454041b987da 0x1f0c0dc8823046f 0x19cc21784371092) (w 0x6e620f8193081e 0x1d8c08d870f1469 0x187450387610152 0x16941ca86550bfe)))) (q (q (q (w 0xaee498876a850f 0xa1415182870f85 0xa1e2e083ed059e 0xa1c42489710db1) (w 0xa1e2c985871046 0x4e62af81390c75 0x19542ff873b0ede 0xf1c218884885ab)) (q (w 0x1874149823f0f86 0xb543b187030ec2 0x17fc32a82870b4e 0x19cc20f81b910b2) (w 0x17040c9840f09a2 0x13ec42385d91096 0x216c27b88550a66 0x2a620dcc5db0baa))) (q (q (w 0x1c4c1e642878bfe 0x21243a0839507da 0x128c2ae8a7f0e7e 0xa1c42c89250a22) (w 0x120c244843b06f2 0x211c42a85330372 0x5c42684fb09ee 0x1344339885b1096)) (q (w 0x2840c9840f0202 0x17542e08587001e 0x1240a485db0bb2 0x15441f689ec802f) (w 0x24bc45e866b0373 0x103c2f4891f124a 0x17642c9858f0b0e 0x12ec39a87410e26))))))) (q (q (q (q (q (q (w 0xb5626885c10a66 0x61408d85f902e5 0x222c1b387f5069e 0x64c45e883d103a) (w 0x18540dc882c830b 0x6142178627054a 0x103c33982d508b2 0x1c4c2ec858f0b0e)) (q (w 0x157428887350e82 0x1cbc3b6873906f2 0x13442e085330976 0x21dc1b387dc8373) (w 0x1fec41488370c2a 0x189c15282a90536 0x6141ab84370852 0x14440dc843b0906))) (q (q (w 0x103c33983790aba 0x17642c785870326 0x1db439c87350e82 0x170429984bb0e5e) (w 0x24443ee418589a2 0x140411b8829106e 0x19cc2a88367062a 0x1cd43a0854f081e)) (q (w 0x13442e085330976 0x202c371882e8373 0x103c33984330372 0x12c20dcc5d90b0e) (w 0x46c1af835b0486 0x14041a782cf1222 0x15441b383150fea 0x20f440e88df1116)))) (q (q (q (w 0x121c24481b9117a 0x12ec39a8741030a 0x103c26886730a66 0x17042c885870326) (w 0x23ba0c2c54f0bb2 0x19cc41f88210dc6 0x161c339827c8373 0xa6c08181ec846f)) (q (w 0x20dc41c82cf0552 0x9f633982370ff6 0x12e416ac7410e69 0x23243fa848d06ce) (w 0x207446f84f70c72 0x9f445e883d11ce 0x134433981b9030a 0x17042c38193081e))) (q (q (w 0x22920c2c5d90baa 0x123452b806507da 0x12e42c0857f05ae 0x13441b387410e6a) (w 0x40a0dcc1bb0b82 0x7ca13ec1930ce6 0x36c2d182d7884a 0x24f446587db0b6e)) (q (w 0x28fa173c0a9117e 0xb9c0dc827d116e 0xa840d9824d0192 0x19cc27b815714ba) (w 0x64c18585d90baa 0x9620dcc40f0b0e 0x12e42c0857f138e 0xd9c15f87410e6a))))) (q (q (q (q (w 0x22e447480db0882 0x17542e084d10372 0x28fa0dcc1bb0bb2 0x46c1518297088e) (w 0x1fc413ec34f059e 0xb9e0c988d9110a 0x111e25c85550e05 0x1694212848d078e)) (q (w 0x1f943de87e70fd6 0x10ec49a44598fd2 0x10941f682e30906 0x22a43e988c30872) (w 0xd041a488b71132 0x2a406484590c72 0x297415081b3049a 0xb9c27e84f702ae))) (q (q (w 0x170426886730372 0xc2c30981bb0bb2 0x6e620785870326 0x220445b804f11c5) (w 0x4e2173c5091022 0x1db43a987390ee2 0x195425d872f0e66 0x5b209cc5ff0a66)) (q (w 0x30405b8913005e 0x9f60c9827c82db 0xf0c38989191161 0x13ec25387411142) (w 0x7f40ee81b30d7a 0x9341258043033e 0xd0618584d10242 0xf5c0ae81630289)))) (q (q (q (w 0x1a9436d871304b2 0x1cd42be876d0e82 0x80c25c816f0e5e 0xa1451f848d0a26) (w 0x228427d81571196 0x1694212802d03e6 0x16dc48987db072a 0x36c1a080a90182)) (q (w 0x223445f827d0fee 0x4e444788e1103e 0x134433981b905ce 0x164c2c38193081e) (w 0x6ec2ec85d50b82 0xecc2468446805b 0xe542d28425101a 0x1efc40484f707da))) (q (q (w 0x304064881700ca 0x202c126804f0152 0x66440288131042 0x161c268802d032e) (w 0x6ec2ec85d50b82 0x24441c18486805b 0x8cc21684270696 0x161412b83d28273)) (q (w 0x4e4416839507da 0x1c4c3a383670fba 0x168c25c87350e82 0xc5427b8831091a) (w 0x13c2ff80651072 0x209c41a8615107e 0xb441488370ff2 0x5c0dd8265030a)))))) (q (q (q (q (q (w 0x161c2e085d50292 0x103c08084d10ce6 0x12400780a10326 0x20bc2268486802f) (w 0x29ac19183ed06f2 0x1bbc392849b03a6 0x280425c872f0eda 0xb6418848d062a)) (q (w 0xbf4417844d07c1 0x6ec363414985f6 0x5f441f415d836e 0x17442e785c91046) (w 0x5240ae802c82df 0x16d42d8859b0b1a 0x105a016c6730bea 0x9ec340853d0752))) (q (q (w 0x15a4112822b03da 0x190c30b87c10a62 0x17fc15f88f7086a 0x107c411883f0696) (w 0x10ec22584430892 0x20bc2438489010a 0x29ac19183ed06f2 0x74c0d185110a3a)) (q (w 0x1c743b8849b092e 0x1db43a986ef0e4a 0x1fec0c9872f0e66 0x209c3fc88371052) (w 0x123418a8a01106a 0x21441741499062 0x6ec535882307da 0xc540a484b9039e)))) (q (q (q (w 0x21f20a4c831091a 0x1d8c356415d852a 0x49c20b81670e36 0x5e40ae853d072e) (w 0x8b40f6877d04f6 0x15a43e082250456 0x14c420f843506be 0xd341c483db0912)) (q (w 0x20fc1a585ff057e 0x110c22480d50376 0xf9c411843b0896 0xbf4417808507c2) (w 0xb43ee814905f6 0x209c41a848d02de 0x1fec41488370ff2 0x16340c9896f1062))) (q (q (w 0x17d42da85b10b36 0x1a7a016c40f0ce6 0x2143e6414985fa 0x3b44d7415d8f86) (w 0xe0c224848682fb 0x21442288530696 0x202c45b8684830b 0xe2421a8488832f)) (q (w 0x110c21584828347 0x5740cb81a3030a 0x1c1c36989870292 0x6944f4872b0e82) (w 0x576132819305c6 0xf1c0c2c3791339 0x16140e7823b064e 0x1c0439b87490972))))) (q (q (q (q (w 0x1c543b687210dde 0x17242ff83d30e1a 0x65e1f6839505fa 0x232c323856305a1) (w 0x98445980d5032e 0x13440ae884d010a 0x99418a85010326 0x2140a488bc82bb)) (q (w 0x65e13288591192 0x68e11281c904bd 0x6e613080e905a2 0x574246880d109a) (w 0x13440168265032e 0x16bc2cd85890326 0x17d42d883150a02 0x1cba016c40f0ce6))) (q (q (w 0x6e4424415d945a 0xb4404882d04ca 0x64c08083150a02 0x17d42da85b30b62) (w 0x2842078673002e 0x211a116c00f0092 0x260c40382650372 0x17d40c985e909fa)) (q (w 0x7220dcc40f0ce6 0x3a4168825f040e 0x20e4132885504c2 0x16d40c981b9102e) (w 0x6e620786730bea 0x66c10380e90391 0xc4a119c25f04c2 0xbb4001833307be)))) (q (q (q (w 0x10e4069833d067e 0x48420c809f02a2 0x15c2438489023e 0x99441f423b871e) (w 0x99442c425790b6 0x20c213dc5af12de 0x8d414ac84d04ca 0x191c12b827b0b92)) (q (w 0x8cc11d82310416 0x64c16882cf03f2 0x16cc2d885af0b12 0x103c33985f50b6a) (w 0x172411a42e78a9e 0x109405982b8846b 0x1f6c394872b0526 0x20840d284110932))) (q (q (w 0x144c11a883f111e 0x1cc4e942b9891a 0x5a4092812300e2 0x1402039c17902ce) (w 0x8b40dc854f05ce 0x103c00b85f50b62 0x3c08084d10142 0xbda00bc0490ce6)) (q (w 0xf0c21684a7065e 0x3244978121049a 0x213c13288330616 0x16cc2fa85930bb6) (w 0x28620785fb10fe 0x230414285130c35 0xfb444b84fb02ae 0x1d4c3af871107a2)))))))) (q (q (q (q (q (q (q (w 0xc3c3b587710eda 0x9f43f6844101b6 0x19541ca82651066 0x235445a884f0bfe) (w 0x17042ea85d90bb6 0x21fc466880f0b0e 0x229c2d2840f0bf6 0x28633981930142)) (q (w 0x23e4080c933075d 0x20ca0abc425024b 0x233c1328225147e 0x203c2ed80a1109e) (w 0x19cc16782d1119a 0x99442740a18326 0x16d4119822d9066 0x19cc16880a10bea))) (q (q (w 0x8b2050c193081e 0x16bc2fa85db046e 0x1ebc20780a111a6 0x3c0248673002e) (w 0x14c417d84ce802f 0x7742ae8323036e 0x1582024c04b06fe 0x17fc32a8619030a)) (q (w 0x121c4cd8488830b 0x11142988644845b 0x8b41bc838b0aba 0x1243bf818504ae) (w 0x1c1c36989870f86 0x1ae4378873b0eca 0x1cac3b187530e82 0x27c424e87270e52)))) (q (q (q (w 0x211c42288531406 0x9940d2884910aa 0x24141e8422d852a 0xfb406d85d30652) (w 0x114c41787dd072a 0x120c025843b0896 0x9f61c583570efa 0xe541f68707075d)) (q (w 0xf8439f882f0e82 0x107c29884bf0aba 0xb9e26884830c8a 0x12241e8841f0201) (w 0xe541f680db0ba6 0x114c417827d0fba 0xb9c21d844b088a 0x40641b882909a2))) (q (q (w 0x186c13ec285059d 0x158439f87410ece 0x40412b85ff0caa 0x20ba080c82309a2) (w 0x15fc22683af07da 0x1ca447b84970fba 0x1d8c3a9876f0e0a 0x195430c87610eca)) (q (w 0xb9e21d85130bfe 0xfb406d85d30249 0x112c3ee882f072a 0x107c1738257133e) (w 0xde424384890876 0x260c50085130202 0x8b441688391046 0x64c2f4827b052a))))) (q (q (q (q (w 0x13d427684f109a2 0x16342c585890bf6 0x17d42da85b30b36 0x4062eb840f0ce6) (w 0x49632384c104bd 0x1f04116c0a9140d 0xa641ca83ed0242 0x260c417883f11e2)) (q (w 0x20b441488371072 0x16d42d985e912de 0xa643e74257850a 0x1d7c30d85131186) (w 0x29541e8870d0eda 0xa141ca83ed0b96 0x2a8a13dc6550bfe 0x69414ac2e30a26))) (q (q (w 0x17fc32a827b1166 0x1c1c1e3427b850a 0x1cac05484250e82 0xa6424e81210fb6) (w 0x694171851311e2 0x232c44788e3117e 0x55c3ea427b84f6 0xb8c1ca83ed0b96)) (q (w 0x231445c88e90532 0x9020abc27b11b2 0x1d4c36b872914a2 0x2cc3b487650dda) (w 0x17fc32a87c90c36 0x27fc45081a50532 0x55c44d88951132 0xc7c24e4157850a)))) (q (q (q (w 0x1ca40ee856104f7 0x1d8c3a986b90e76 0x195430d87610eca 0x22c40d285130bfe) (w 0x55c45588a51122 0x2cc4a04157850a 0xfb42e587d907a2 0x23bc14c82e3072a)) (q (w 0x22bc464889f117a 0x1fd20abc15711be 0xb9e45e88ef0882 0x1f9c3de865514a9) (w 0x17fc22087f10fca 0xc7e4ba856085ef 0x19541718513047a 0x228c45c88931166))) (q (q (w 0x1c2217bc5ff05ee 0x69417185131452 0x228446588bf078e 0xb9c17b88e91162) (w 0x107c09080a902a2 0x121c2418379011a 0x8c412b81570876 0x70406a80df01da)) (q (w 0x9840fc81b70336 0xb441678a4f04be 0x13b427884d10326 0x16cc2d7859b09ea) (w 0x17d42c48101024a 0x175c339840f0bf6 0x1d4c3b28184811b 0x12743b187290e76)))))) (q (q (q (q (q (w 0x6941718513047a 0x187a080c6550bfe 0x261a0a8c49d1542 0x98a0abc7070da6) (w 0x61607683e70986 0x6dc12bc0d504c5 0x1adc38881dd07a2 0x1dac3b8876d0ea6)) (q (w 0xcc00d805a85ef 0xc8e08f811b04c6 0x23c2197c96b0ac1 0x634090811b01be) (w 0xed43e287810152 0x1cec38381570092 0x1d8c3a086b90de2 0xe541f687270e56))) (q (q (w 0xb8c4328513093a 0x21cc4318825034a 0x16d44338861030a 0x16342cd85af0b66) (w 0x134427684f50b16 0x103c2eb85fb0bea 0x1e0219fc80310be 0x23f4478886106fe)) (q (w 0x217c090811b01be 0x28144dc43419006 0x544430876905c2 0xa4c2128a550c36) (w 0x6dc1a089bf0f8a 0x14c426384c90ade 0x200c42f85610ab6 0xd2628981a50b4e)))) (q (q (q (w 0x27ac21284110f89 0x1d8c3b3823d0c32 0xd2439f873b0e82 0x169c401885f0bae) (w 0x98211ec8670a26 0x21841708339021a 0xa4c2128a5502a2 0x8f40c6847d0f8a)) (q (w 0x17fc328840f0bae 0x6942d3866310ea 0x19a443988670a26 0x218c19f85ef0b16) (w 0x8f600b808d0b66 0x55c1a4c7410e55 0x27044f587c5093a 0xf9c2b783070713))) (q (q (w 0x218c11e886501da 0x103c2eb858d0b66 0x6942d3880310be 0x19a443988670a26) (w 0x8f600b808d067e 0xe6c0e1838910c5 0x200c42f818504c6 0x61607688670b4e)) (q (w 0xe2608f801b0235 0x1f121cbc2e310c5 0x31c4df886314aa 0x289a1d4c80310be) (w 0x1d041718767145e 0x15843c0873f1206 0x4841a088f1003e 0x144c2d3880310be))))) (q (q (q (q (w 0x240c5238a2687b7 0x1f143c08a5506fe 0xf6c0c6819108ea 0x37c07489b30752) (w 0x169c328880310be 0xefc51343db8a26 0x1f1402d8a55003e 0x4740c6819108ea)) (q (w 0x10ae43086510236 0x4452a80b9144d 0x10ac4df83a90f8a 0x21941ed82630386) (w 0x17dc0268861030a 0x219c0d28513047a 0x200c42f840f0bae 0x198c43a85ff0ca2))) (q (q (w 0x23419f866910e6 0x16c42fb4185802e 0x17ea11ec5d709da 0x9821edc67109e2) (w 0xdfc18f442b8bae 0x186c3c0831f8ec2 0x283418582850322 0x13d4430842b1366)) (q (w 0x16d42d185130bfe 0x209443988751476 0x61432886690cc6 0x200c42f85d7067e) (w 0x219c1ed886f09be 0x5c046840f047a 0x26b40c8830a830b 0xc3c1bf88650f02)))) (q (q (q (w 0x1f8439d876f0ac2 0xcfe42f8803069e 0x67c06483970939 0x186c14282490496) (w 0x1d8c3938761072f 0x17fc28985a3067e 0x23c219fc86710c2 0x64408f811b016e)) (q (w 0x1d9c39383968857 0x1cfc39d87410ec6 0x10ac3c0837f0ac2 0x168c28985ff067e) (w 0x19a4331887310ea 0x13d42fa88610ca2 0x9944128a3b0b6a 0x21bc26f81851082))) (q (q (w 0x200c11e886707b6 0x175c207808d10be 0x534379408d802e 0xdfc1948561029b) (w 0x74c19441858096 0x1d4c39386f3093a 0x158439d873d0ec6 0xe5e10382d0867f)) (q (w 0xa8c1284435947e 0x67c21280a90f2a 0x1c1c24e83af076a 0x1bd439087410e5a) (w 0x12c1bf83290dee 0x1e6c2898a730ef2 0x16a417183950f66 0x14ac0fd82d2888f))))))) (q (q (q (q (q (q (w 0x189c314835f08de 0xf5423782d283f7 0x12740d9851103ee 0x92c124819f004a) (w 0x2a6c38487210e5a 0x16a422387b9054a 0x1ea41ca87ad05c6 0x1eac26884ed0f6a)) (q (w 0x152c1f584051256 0x16d42fa897d0be6 0x19cc3cd85d70bd2 0x1de40ca82ce888f) (w 0x1ae4378873b0092 0x144424e87270ec6 0x7ec2ca8a7507aa 0x16a417187b50f66))) (q (q (w 0xb3a024c7ad034a 0x55c0fdc795031e 0x144c24e872b0e82 0x16a40d280490f72) (w 0x1ed43d487ad05c6 0x101449584d109da 0x17a42fa85f30a96 0x111c3ce86730bae)) (q (w 0x1e543a081568093 0xb8c24e818f0e56 0x1e9c3dd85130202 0x13d42f881250f6a) (w 0x19cc2eb84d109e2 0x166c2c482650f3e 0x16cc3d485af0f72 0x1e742d887ad034a)))) (q (q (q (w 0xbec2664101888e 0x1bd40ee8325036e 0x55c02587410d7a 0x63c0ca87950ef2) (w 0x24ac27182e3059e 0x69408085fb07d6 0x16cc3dc87ad0f52 0x162c2cd85af0b62)) (q (w 0x19cc2eb85e90092 0x902024c4470f3a 0x27a439085810daa 0x1d041d7872b0e12) (w 0xb8c0ab84250166 0x89414c43d5834a 0x70412f445985a2 0xf543ca829908df))) (q (q (w 0x24ac3d58395090b 0x1ea42fd83eb07fe 0x16cc08087b90f5a 0x17a42cd85af0b62) (w 0x19cc3d9879b0bae 0x111c3ce82650f3e 0x1212080c049050a 0x16a414287b30f36)) (q (w 0xa6c23781ec890b 0x1eb424287b90552 0x1eac27687a9072a 0x17cc1f584051256) (w 0x12408085f512fa 0x111c3ce82650f3e 0x1e6c3d987a10ce6 0x17a400b85d7011a))))) (q (q (q (q (w 0x19343dd4017801e 0x15ea024c6510ca6 0x1d4c3b187650e06 0x1242f587510e9e) (w 0x70410787af0b8a 0x179c130825f07b2 0xe9c21282e30826 0xc541f587b70b3a)) (q (w 0x1c4c1c983d28203 0x144a8874100fe 0x93425c81b30e6a 0x1ebc4c2848d05fa) (w 0x3540db81c1037e 0xa843d2826104be 0x12543cd87b3147e 0x26a21ecc7ab0b7e))) (q (q (w 0x1d341ac876d0a62 0x1ed42f58675044a 0x8d4329848d05fa 0x17943dd87af0a06) (w 0x1eac2e383d90bc2 0xc5408087a907f6 0xa8c3ca82a1050a 0x1e7c3cd87b3147e)) (q (w 0xa943dc859d04d6 0x12541f582710f3a 0x1d42080c7b709c2 0x17ac30e83d9936e) (w 0x104e2ce85ff0ca6 0x81c326846305a1 0x1784333825f041e 0xbf44ac83d2888f)))) (q (q (q (w 0x1c3439787a70f56 0x1ea43b6840307f6 0x104c2f584250e9a 0x6dc0e087af09b2) (w 0x1674130825f01aa 0x121632985c307d6 0x1ed425386750acd 0x2614299824d078a)) (q (w 0x83c0df82070976 0x12563d2879b036e 0x1e5c07980ef00fd 0x3541e7807f8882) (w 0x14443d6849504ba 0x1e9c30d810105fa 0x100c3b2870d0e5e 0x1d343d487530eda))) (q (q (w 0x17ac20f84250ea2 0x1ebc3d584d90826 0x161c2c985e50bce 0x170c2ff8653090a) (w 0x1e941f584470f76 0x28fc1518795050a 0x9ac3cf879b0f66 0x1e7415287b90b3a)) (q (w 0x1d32080c7b704e2 0x17ac1e784958c5e 0x12da1e7c3f305fa 0x1c94399849b0396) (w 0x1dac3b8876d0ea6 0x89410985310c76 0x1eb424682350f6a 0x11041e787a705de)))))) (q (q (q (q (q (w 0xb8407980370f2e 0x1e6c1e083bd130a 0x1674138879d0f4a 0x161c32985ff0b86) (w 0x13642f387ab0b26 0x97406a85e50f5e 0x14ba1dec26b0f3e 0x8942b5856909f2)) (q (w 0x14c429987b50cea 0x1fc31d44a38f66 0x1d8c1c0876f0946 0xd2c1f987610f4e) (w 0x10b421384130c3a 0x1e943cd83bd083e 0x1674138879d0f66 0x1ee432985ff0b86))) (q (q (w 0x179c3d585930b0e 0x9742f287af09b2 0x104a03fc26b0f3e 0x170c1f783bd884a) (w 0xfcc17787a6897f 0x107c01484130366 0xf0412684f18786 0x1ea403f81bf130a)) (q (w 0x1ebc3d584d9097e 0x161c2c985e50bce 0x9ac3cf87a50f36 0x170c3dc82710f3a) (w 0x18ec1e584ba80ff 0x6244a881b28797 0xe342b582d109f2 0xf2c29987b50cea)))) (q (q (q (w 0x1e9c3b187310ede 0x104c30e83f30ec2 0x17fc2e1859d0f36 0x286a1e5c3c90ca6) (w 0x14261e083bf014a 0x16641e184a10925 0xf2c30887ab0736 0x934284841f084e)) (q (w 0x1e943cd85bf130a 0x1ebc31887b90f66 0x123417d84b88797 0xa400e87ad153a) (w 0x12ba249c7af035e 0x14cc3d687b509f2 0x12e425d848b091a 0x9c00d83a105f6))) (q (q (w 0x14563d987a5049a 0x125c54a83ab0289 0x128c0ba8511069a 0x19d41c682d10ad2) (w 0x21f425b87b50a76 0x16f43d6848d046a 0x1aa439484930a2a 0x1d4c3cb80110e62)) (q (w 0x3c43d387630dda 0x1d843b4876501ea 0x104c30e87ab07ee 0xf2c3d48425097e) (w 0x6fc10387af09b2 0x97c0db81c1041e 0x17fc329807f04c2 0x1ec43d187a50b86))))) (q (q (q (q (w 0xa8414b82850f32 0x28fc10182a30f2a 0x9ac3cf879b0f66 0x1e7415287b90b3a) (w 0x1fe08087b704e2 0xebc28882e106c5 0x1db43af87010c3e 0xfbc1ca83d10e1a)) (q (w 0x27c4d187a9084a 0x254407c87ab00d6 0x113c229844b08ba 0x17f421d8467088a) (w 0xb442e285890b2e 0x81c3d786470c9a 0x3540e0820f037e 0x199c539826104be))) (q (q (w 0x40403f87bb0bc2 0x28fc3dc87950b3a 0xa1415282a30542 0x1e7c3d987a50f36) (w 0x1edc138879d04d6 0x18ec49685ea80ff 0x179c3d5844107de 0x1ea4068809f04c2)) (q (w 0x924125824f035e 0x14cc2ff87ad0b7a 0x1eec3cb859d046a 0x13642e287b90f6a) (w 0x63c23a818908f6 0x194433786750cce 0x6fc4fe89bd0f5e 0x1e743d2879b0382)))) (q (q (q (w 0x406135879f04e2 0xe542f5849507a1 0x241c3d4824f87de 0x167432983cf0f4e) (w 0x3543d987a50f36 0x63c21780d08757 0x11ee33782cf0c52 0x1e5c22083ab0f72)) (q (w 0x6cc26c80f3007a 0x1eec3d787ab0022 0x29a448d809f0492 0x17042f085e50bce) (w 0x9742c3858f0b26 0x1e6c0f0810104be 0x1e74135879f0f4a 0x2423d410184e2))) (q (q (w 0x11041d5447b8006 0x974079803d0f2e 0x19d416644958b86 0x7dc251c7b5092f) (w 0x1eb40d982350a5f 0x1eac23d87b9092a 0x164c2f382490496 0x1e7c3cd85870b1e)) (q (w 0xc138879d04d6 0x273c47c449589b2 0x1e7c24a825e8aa3 0x69c3d7449584d6) (w 0x1256135879f092a 0x246a2aac5e104bd 0x97c12e8a69139a 0x15543dd84950acf))))))))) (q (q (q (q (q (q (q (w 0x9ac3cf87a50f36 0x1ed224ac2710f3a 0x74123457b8cea 0xbb41d045978036) (w 0x4cc14181ec85db 0xb3c166818f0456 0x14c426385070cea 0x1d443a987710c76)) (q (w 0xbb43d383f70bd6 0x1eec2e185ff0ca6 0x110c22584490696 0x1e943cd83e10876) (w 0x29c2115c7b70f66 0x1de428981950af6 0xc940e9804b093a 0x1d8c39087270dee))) (q (q (w 0x170c2f5874f0eae 0x1243dd83f705c6 0xc1c262864f0f4e 0x1ecc3cd82fb07be) (w 0x1e74135879f04c2 0x131a024c4e104e2 0x144c2ad82ed8a62 0xf7e3d687b50a0e)) (q (w 0xee40ee80a90d11 0x1e543bc84250096 0x19d4167818f032a 0x1cf4360870307be) (w 0x1d3c3a986ed0ec6 0x194c2f587510eb2 0xb8c3db84e10b86 0x2ada1efc7ad0f4e)))) (q (q (q (w 0xff41ef87bb0cce 0x165c024822b07d6 0x1e9407a80f10022 0x16342c58589036e) (w 0x1ea42dc87b90b36 0x16f43d684e10b7e 0x161c130803b0392 0x9c43ce826b0f3e)) (q (w 0x1fc24a81010f36 0x144c0c240498f6e 0x14fc3da865d0457 0x199c53986470ef2) (w 0x1e9c1ef82e30f76 0x1eb427087b30f36 0x16419b43df8f6e 0x1924233895108c6))) (q (q (w 0x29cc09282cf1562 0x54a02cc2610cce 0x23cc06581ed025a 0x186420f84250f2a) (w 0x4433a87b50a26 0x1e5c0c480ef059e 0x1d9438688f90882 0x1d443a687530eda)) (q (w 0x1e6c2ff86530bd6 0x171c06a87b30f4a 0x1641ef412587de 0x1eec3338647098a) (w 0x1243d583ef024a 0x1ea401d84e10392 0x16fc13087b90f5a 0x162c2cd85b90b7a))))) (q (q (q (q (w 0x1ecc3cd85870b12 0x9ac3cf82710f3a 0x1fc24a81b70202 0x179428740498f6e) (w 0x14ba02cc1c90022 0x1e6c3d681b3038e 0x1cbc4ac83cc824b 0x17ac3a6876d0e1a)) (q (w 0x26443d383f305fa 0x194c2ce8441024a 0x1eec3d587b90f2e 0x179c23d812f05ea) (w 0x17142c785930bc2 0xfc3d7826109b2 0x70c01d80390066 0x924125802500b2))) (q (q (w 0x40424a81b70092 0x9ac3ce879f00fe 0x1ecc3d087b704e2 0x5c007879b0f4a) (w 0xd741b084aa807f 0x244282804980da 0x16442158477081a 0x3407480390066)) (q (w 0x3611881c90466 0xfbc2f589930765 0xe542e184e50b3a 0x1f1c21286ff00ff) (w 0x2214445887910f6 0x98448980ed136a 0x6cc00685e50386 0x30406280b70192)))) (q (q (q (w 0x92412581f70152 0xeca006c65104a6 0x10941ca830f0576 0x215c45d87f30b4a) (w 0x23ac47689730fae 0x109403f41018152 0x216c42587c3024b 0x9ac424885510b2)) (q (w 0x2a406081730202 0xfac203840108c2 0xe4019811f0232 0x199c00681c50076) (w 0xb3c328866f0cea 0x64c11c89bd0596 0x244c0df8a3e801b 0x1f0c3e387d3025b))) (q (q (w 0x1fc43d412f8546 0x22da0a9c885111e 0x28fc47188d900fe 0x179c0a98913037e) (w 0x47a03fc0a904c2 0x170c209803307d6 0x211442d84e51226 0xa14212807f10aa)) (q (w 0x4b4424407f825e 0x4b606488791152 0xe9442c81bf1225 0x9ac096807f1116) (w 0x5cc080407f854a 0x47c1f5840108c2 0x28fc01c8033037e 0x199c03f88dd0dfe)))))) (q (q (q (q (q (w 0x64c11c86510cea 0x2dc06282a3054a 0x238c26c84be80ff 0x10042f088cd116e) (w 0x214c08f82610386 0x1f4c489826b0066 0xe9444188dd1152 0x1fc1688207147e)) (q (w 0x32415182850326 0x1664333861080ff 0x2114103825b05a2 0xb7c1a3826b147e) (w 0x244c37f888305ba 0x31405b807f0076 0x3414b82a50326 0xb7c1a389d480ff))) (q (q (w 0x136444b412d85ba 0x10943bd412f89d2 0x7744ff804b0f0a 0x1bb43b286c10c36) (w 0x104c3a887590ea6 0x7162ce85c30bd6 0x2284465847f0fb5 0x7140e3c8e91162)) (q (w 0x16841e741c58b3a 0x22f4469889f0b86 0x8ce47788af05ce 0x16740e285ff038d) (w 0x1034047812f0466 0x8c00e83eb080e 0x4b44d9830b035e 0x70416886510cea)))) (q (q (q (w 0x64c0f48207041a 0x39406a819f036e 0xc2a047c0ed04b6 0x220c28689b3080e) (w 0x96c076808f147e 0xa8c15282850326 0x1684457408f852e 0x1d5432885eb0b3a)) (q (w 0x1af40f4874114e2 0x4bc0ee805b0392 0x10c00e85c10bca 0x9841f58407081a) (w 0x6dc0c9811b0232 0x142c32341c5833e 0xb441038a3f13ea 0x64c12d808f0cce))) (q (q (w 0xcc0e2408f8542 0x64c126808f0232 0x1094424408f854a 0x170c1f584070826) (w 0xfdc02a8846838b 0x109442584131362 0x71e2e18845097e 0x107c35e8a390c39)) (q (w 0x9340cf850903ba 0xec02181c71092 0x17fc0e2811b0242 0x199c42a885b09ca) (w 0x81c16886510cea 0x21643e18a3f0b3a 0x9ac047884510a6 0xa9414281b70326))))) (q (q (q (q (w 0x25402d408f8546 0x10b423888fb00da 0x93418585090366 0x22ea0f4c1211112) (w 0xd3c4d687f3061e 0x934119c889003a 0x1ad43b087630ede 0x7a445684250b4a)) (q (w 0xa8414281930242 0xa8c3eb82a511d6 0xaee33388ed0ca2 0x77417ac19f0499) (w 0x12c3b087630d72 0x10942d2878f0d6a 0x11dc45684e7012e 0xaec203892b0222))) (q (q (w 0xa140db81930076 0xa8c3eb82a511d6 0x237451f820d040e 0x1fca1a3c67511ca) (w 0x5cc21285a51432 0x100423088ad1176 0xa141a3811b080e 0xa8c3eb82a511d6)) (q (w 0x199c4768651041a 0x237451f820705a2 0x57425d43478326 0x10c45d82fd03ba) (w 0x46c08c84011256 0x14cc46381af1366 0x67c26b85c903aa 0x215c0e0824d11a2)))) (q (q (q (w 0x199c47288ed068e 0x28fc10382d10cea 0x23c46e888911d6 0x3414282a500fe) (w 0x216a006c1b70326 0x199c42c8855024a 0x23e328866f0cea 0x49645383951169)) (q (w 0x22c413585551091 0x1554425415d915a 0xe5445d88bf04d6 0xef445e434782ba) (w 0x18ac14282a50f9a 0x974074810b0ace 0x9ac274884b06bb 0x22ec451887b1292))) (q (q (w 0x10041a3857707d6 0x194c4574361880e 0x159c22082a5079e 0x35407280e90fce) (w 0x4941dec87904ba 0x13a4424825f0bca 0xe54456894704d6 0x15dc2b9834706c2)) (q (w 0x126a092c401080e 0x1234171876d0e4a 0x6bc1e988cb0e1a 0x23544da85a105fa) (w 0x1554129815d1142 0x576097819f01aa 0xf4c24d8a4d0e19 0xd8624682fd05c6))))))) (q (q (q (q (q (q (w 0xd8444f84bf0f91 0xef44a343df8b3e 0x17041f5859f07be 0xef612e80d504be) (w 0x229446484bf0f9d 0x1f4425f88a687bf 0x12fc43c43e191a6 0x6bc4d9888b0f8e)) (q (w 0x5741f083bd07be 0x170412e83eb025e 0x231a0aec19f04be 0x136c0d785a506c2) (w 0x22b446886ff11d6 0xa940cf815d1256 0x92c126862b050a 0x354074810b01be))) (q (q (w 0xfac12f825d0b82 0x34092840d080e 0x231a0aec00d034e 0x9ac42941a789d6) (w 0x30412543bd91ba 0x154418743fd8546 0x11ee2e980db0882 0x2a40608a8d0fad)) (q (w 0x7dc128447f8b4a 0x11ea128c2a105a6 0xf408c44958caa 0x113c267830d006a) (w 0x1774323864d0b2a 0x1612287c40d0802 0x1c8c0ee848f04aa 0x19fc258871f033e)))) (q (q (q (w 0x144446380010922 0x158417082e305fe 0x1cec3a28329064e 0x1d8c3b686b90de2) (w 0x2ac05887610ebe 0x17fc32a8a070c3a 0x139c1bf850f11da 0x1f5c47285a5084a)) (q (w 0x894105804b11d6 0xa1415282a3147e 0x29c416782d10f1e 0x12cc09283eb0326) (w 0x2064443888911b6 0x9562e98407115a 0x21a17fc2c70495 0x12c1bf8089027e))) (q (q (w 0x4fe03780770f1e 0x3542af831707a5 0x4fc10981730a62 0x1c3c39d8705075e) (w 0x1d943b187530d22 0x109450386b50ec2 0xa141518a3f0fae 0x12543f982ff0596)) (q (w 0x239447685a509ce 0x19d4333846111d6 0x64c12a86510cde 0x101c456812507d6) (w 0x1f40b9413f8ba6 0x194433384610202 0xb2c16882a5147e 0x10041f581930472))))) (q (q (q (q (w 0x2224489810b0182 0x27b421e87f280fb 0x1bd43a087131232 0xdfc17d84e7064e) (w 0x1e3c02088e50096 0x9561118209044a 0x1a440448141010d 0x1e3c3b1804b06fe)) (q (w 0x281c03780750e06 0x2394476817308fe 0x199c230810111d6 0xb3c328866f0cea) (w 0x1f5c03e8255147e 0x30408581171226 0x22b442b813f0152 0x64c11c88891256))) (q (q (w 0xef4200840707d6 0x1f6006812502ba 0x2a4060808f0f85 0x28fc167824b0113) (w 0x12fc42d408f8326 0xb1c42c87c30a1e 0x92c14282a50546 0x101c42488450326)) (q (w 0x1bd43e58a8c827f 0xbec152832710b2 0x2243e18041059e 0x30408581171226) (w 0x12c1bf813f0152 0x824112877f10aa 0x64c04782230416 0x21242d0884507d6)))) (q (q (q (w 0x103442384e9080e 0x1f0c0e2885a8083 0xa94151866710b2 0x4fe16582d1050a) (w 0x9ac42384e90082 0x494206819300fa 0x1060ae83bd001a 0x216203ec193027d)) (q (w 0x506167813f854a 0x1d5c2f586510cba 0xdfc19386f70e42 0x8943bf88550096) (w 0xbf403e808f0446 0x2124423884f0b42 0x64c13585c7025e 0x23e206840707d6))) (q (q (w 0x123417084af118d 0x12e41d7819f0916 0x1afc39b870703ba 0x1bdc37a87210e82) (w 0x2394025837f064e 0x1694212878f0a0a 0x23ac3eb8223044a 0x136c15282a3147e)) (q (w 0x13c476412f91a2 0x19d433388eb11ca 0x206444388db0cde 0xb3c09782d0809f) (w 0x136c2e881bb009e 0x22b4468885705fa 0xef4020808f1256 0x101c1f5819302ba)))))) (q (q (q (q (w 0x1060068125081a 0x15542e0835d117d 0x9ac274884b04be 0x22ec451887b1292) (w 0xfac20384010082 0x21ec4d94041801a 0x23e12e804f81da 0xf0a092c5c7049d)) (q (w 0xa94445412f8192 0x4943288653059e 0x136409788790b42 0xb643f1887f0882) (w 0x26d44d985930bca 0x97412f80d501ca 0x64c2aa830b011e 0x19bc53e408f84d6))) (q (q (w 0x1f0a127c19302bb 0x4842728285038e 0x215442d824b0c56 0x212c33a86670112) (w 0x21140c9830b1362 0x10ec325885a84ab 0x139432e8125097e 0x82c11287c310aa)) (q (w 0xb4414282a3147e 0x93c42c8255059e 0x211406a89b11096 0x64c185858f0b42) (w 0x10ec38783cc849f 0x82c381864b0ec6 0x213c16883c705fa 0x177c2ee884b068e)))) (q (q (w 0xa1451f841310b6 0x16841d383bd04d6 0xfdc27485c10b1e 0xa1a12ac425059e) (w 0xf8c427843b0a66 0x216c425837f0bc6 0x19d4333808910aa 0x1dfc05485c104aa)) (q (w 0xd406087c30856 0x23f442384e91226 0x93c08d80b7023e 0x9ac4228193077a) (w 0x255811e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,616563056231787055120546717844),(6,5030641754782134800663818109583384),(7,4295360537),(11,16710631472),(22,41377211418517583517802654881007870016),(31,10201071664),(32,5030641762036132503259756970246168),(36,604184865318429916486136078468),(38,1121531563521925321),(39,6752237998240103956566),(44,480376050019194043804740010116),(46,900810645385060486),(49,172881056492390892499089600031124338384909),(50,22747373690169431895738923896060196833087988359220),(57,3189150858733221330172583010611119795462086660),(62,4401760783860379945320630075588662),(63,614092011081803564534157484181),(65,927833343063613574),(66,135254360121497),(68,42705364320308811028017395090334588982),(70,136899465838640),(71,4949442791725401987701524002971769),(73,105564256862233),(80,9187514482734792679526),(81,338961284341303514863938667791484140699673),(87,810733700538114069),(94,3137895),(97,689132662241525788),(113,7158066371160383348868),(125,9187518989084071223321),(128,23204148724118767211247316545911671130846317445172),(129,1153054008711438496),(146,316949224343213744051458842646),(150,76776087812561766664659130),(151,73752444949314404689027225),(156,348490188530050985199251304043447451910303),(159,7121294492849165795382),(160,77378373718303367790297142),(161,19275591001400993670816077920654770184),(164,287233524986002394716131893301),(166,3023177),(168,20771662175345689966629207121901092900),(169,42207857174373232036376091682996396052),(171,1049810936525892898732061786141),(174,139101174407328),(176,9372022478412281618606),(182,32237551874153750749292487446111625353),(183,75262753524936478793662516),(190,968374536138596406),(192,6896583826352857004366684597256212),(194,2596428236361126758926598617301009),(197,7969862734086948462728),(203,343045504241944594099756100492015235047477),(209,609139345595410445909814952070),(211,9150670556178741657700),(212,185597373980071645807922038158096627982758981298003988),(216,810742502000967817),(218,125429300556103683204612104),(220,616568497099244348970095214664),(226,36059001163061747684863064666198687773),(227,2029576090966799745249930702908222093723615261),(234,2576175540341064600133237580726310),(237,59489889687646532752506192862074445846),(242,186346485269867990909440036540292632509636254105837593),(244,105736123073607793115534449154282214744492894240385504086840098936),(249,287233222348656069942127542292),(253,9445602263831666720792),(258,6641476447009623318580),(276,9371950413671753638046),(277,21270183513564995101708488649916940305),(278,3022393505497178603239286843605021),(281,2341838784365288600470059162778193494777365987002489438263),(282,38388006967746843095375920),(283,9335174033408431497397),(285,348491019074397274453832431691427554205841),(286,136904701681880),(295,22564652535750223044632964881916959580303869517878),(296,77380255335738482938347668),(298,22656029852812496949790465612523726209142498172976),(299,135252212498455),(317,7220825053633943386419414843031561),(318,140750441676861),(323,2576175540341064627155384631164976),(326,4949388312993354419131753360236568),(328,139104663273524),(330,174245343525695840494371702726625738588196),(332,8633945525139679756445),(334,8633927506343123763357),(339,633900867054449399502438039583),(342,58035413026009263534243868),(348,1557201811802638204428341839417490135899416443802274668592),(349,12907241586133763585052076694062456284397223087193426777538615),(350,186345205998677482027993281093512049576382557606617110),(356,41211057832374460962673789834468261913),(362,3481959),(363,2535588433678622982608812165480468),(371,9372081014208897974367),(372,41211057795235654804482052884477247513),(374,9076843046387410583663),(376,140754200477909),(377,337600653760115636839777424285690594639992),(378,134152566505509),(379,4270927573776148520485260674749342556163964936),(389,9002983985006314201221),(391,115457138711705833821364255),(397,3498341),(399,943348999731138044204341919761),(401,609131788702188161412631806096),(405,74962403673991224975474808),(407,115759370103549751624073264),(415,174243847961639086270327252896857440419888),(416,4381475898678106292203153772912704),(420,3481957),(423,604180028323676705329180254359),(424,841834288957411171793499226125),(426,8560262140434176327816),(428,5192920853161189796119410466226348),(432,1315901875013611364281224367501917269960982550),(435,1049811541062598690640387948575),(450,75264192429555663145189401),(452,972865490711134341),(459,1153027619224346784),(462,1520418180026971574396709082851655568517808877419516059673),(463,2576175538828984902831325090914329),(464,609137229421859835142104170632),(465,338959955113169061622530740129468894199839),(466,7121294492298940530812),(468,2141079816627085029638756684478533048453300277),(469,1403923074177301199265172613754372975088968448469608620056),(472,1520407703800580920685527657614237816675671385932877832284),(478,16644923574),(479,990910679573102740),(483,102762974726247580644745236),(485,56998211042049847557720812608239536503475374091952552080865700418800354377752),(487,21270102396309607776087469480242389014),(490,20771540443743821547885328405765726237),(492,3121529),(493,136905372786904),(494,186346211238309630068953842075243406264613148689883174),(495,41875306781548212027310776925620461628),(496,41875347346367419330651624820257251388),(497,999917878962077846),(500,37636443921224367770975823524791158232435191324680),(510,1098984424098472089),(516,1121531562716471449),(520,616554895244715960418088231065),(521,314474553374993094760607711292),(523,856691382891383663476418535453),(533,65289152411131178004955281),(538,633896029395856648853542682784),(543,59490173641382797412200011205400346694),(546,1148546562806874306),(547,1148537214944600239),(552,332151483591395351850322873557217800593433),(555,1495890766931855261323933954806973600230129320513748836377),(556,633898146528692007295002083485),(567,135255433863343),(573,316951038063912497879529742367),(575,56497220306621171344277607955120693330),(578,334873908071703396316885881525040469745688),(585,32703864740779241392439092177971213807883313791000),(586,314474553079710072246114902047),(587,132504104698032),(591,77380144839928223009882272),(593,7121289985949057286168),(607,314474553374930035019505696797),(618,911162559004888583535002779696),(622,21270183520995355420532925860942520356),(632,822369298323024152476544147868996546637403967416259032872939319427096),(644,40545916536407216920318025102206861446),(646,9076897091781157093527),(650,2194717715864475520075718192515909139322396679476296859672),(670,21103746043025966306876933333882077218),(677,136905574195431),(678,9372022478413690888366),(682,17114259622),(695,135253286379655),(696,17282053251296826546188019068156821526),(715,103366240837765),(765,140754200363224),(775,59488003708292296752517968932548952088),(778,9187577525978253492276),(789,1098984424098472084),(799,945824880326280696910311858207),(830,9002875889268602437684),(833,12212221990245149016098),(835,3465593),(836,103366240927781),(844,115154538272371761660862534),(849,156337196041077045768008621515713724224653884469573381178414833689),(858,7707952025528349268896646261604412),(869,9445872513898734067869),(871,16510279719),(878,9445872495206029926560),(895,1116972980930379896),(901,174245675893546966387757725768657836228639),(997,3465557),(1144,7158066367861378654345),(1146,115457138711705835902058558),(1148,103367511432038939215175702),(1149,614087478347939859460363698296),(1150,7416464905029660328073),(1151,9408830388271108858016),(1154,2810185),(1155,38884564075933958272548142594678603927),(1156,3121521),(1158,9187298251122162434073),(1159,1116971880478679089),(1161,7158151941202570813574),(1162,3137917),(1163,2596462903820604222816333502840863),(1164,103366367693365725098336287),(1165,135802303979668),(1166,4237479187377414084677175930313074889930276924),(1168,134702322122872),(1169,619044982046580322895316058176),(1171,972864940955320456),(1172,119307280253000),(1173,119305065267224),(1175,73752592536779443454517401),(1177,2810197),(1179,1116981226327506974),(1180,108203214814092343112425542),(1181,3121473),(1183,1148557009576755388),(1185,517270407864938024942205726001190532849756),(1186,1116981228542558238),(1187,119307279958088),(1189,3465559),(1190,19608344260406572067310777442180055062),(1191,17114259606),(1192,963857191877664901),(1193,8596867351469420511256),(1194,824242304759873560),(1195,684629615188557848),(1197,3121493),(1198,977386682523910208),(1199,1144033612632408136),(1200,9445881522748867313852),(1201,3137857),(1202,1153061709118619759),(1203,1153058409979510985),(1204,7379386762146062336052),(1205,3137905),(1206,7281672281235861884105234573738052),(1207,136905640345652),(1208,6715303975492518330420),(1209,9150274193224595308596),(1210,3400049),(1212,21103644591356310488466181658163560479),(1214,140754200461527),(1216,1153058410180837559),(1218,7859186773244654035078),(1221,9334926299141418229894),(1223,810736453880905780),(1225,3088725),(1226,8634071639125533491394),(1227,3383655),(1228,2941285),(1234,77380661402828024273510594),(1235,103065649033630440672264280),(1237,1148524018523095182),(1238,7932973739093527814276),(1240,7932973734145591115830),(1241,7158160948401825570948),(1242,76772766979742599463551030),(1245,115759370157600644539449404),(1246,869298093920936096),(1247,7158066370060871704710),(1249,16510279703),(1250,534850852651880862274746032281),(1252,73753035317191154666643620),(1253,97021019953573892331372604),(1255,3137879),(1256,12212041833064035303428),(1259,9335106447525834768546),(1260,2150158270771006118228631549427716),(1261,1098977826491760773),(1262,99438428704291852191825940),(1263,792320315380849830560279035933),(1264,4949487369052017385115465068814470),(1265,3514711),(1266,5030515481875813138333954353061913),(1267,1107969081283624984),(1268,107598678045244540498509877),(1269,8412616123095850721344),(1271,515041091276034264519015923728),(1272,8855464076159572877366),(1273,5192920853161189796119410466488524),(1274,1148555905367113890),(1275,97021019953573892331503676),(1277,2721006734310974264158116904353992429816946708),(1280,8412616116498780954676),(1281,8412616117598292582454),(1283,2576175538828984902831325090914324),(1284,21270183535851542844576617163546837012),(1285,604185468452971489610318381189),(1286,134153036537989),(1287,1098977826491900052),(1288,1526538430964203020983721344593799797105249003290277126164),(1289,12886392857),(1290,4949479930229144054414502172786713),(1294,66497856775239681491239059),(1295,67102024537136867916021790),(1296,100066161860638),(1297,3367241),(1298,117660629778485),(1299,116561118134325),(1301,62870046267194771252543621),(1304,62870046285213568009879685),(1305,1148553160883421371),(1307,125732639067887431091535894),(1311,8633945525140149616802),(1313,189339822853647458417793871103259750960794618104004672),(1314,1153058410315186357),(1316,115154464377298079441371204),(1319,135252212441241),(1321,103065649051647038204903484),(1322,316950433490317721422740758557),(1325,1026918032893821060),(1328,7707909929522384756158619192385590),(1331,16711606438),(1333,37887054807484913966684463877904039944),(1335,62870636662092569238446216),(1336,77379886400857008009117841),(1337,9445786914167115235473),(1340,102763306745121808962527257),(1341,1099004215777730733),(1342,1153060605781254304),(1344,77380587629359780008001717),(1345,812122821762932697843678453768),(1348,2765555134011783763604797614617075202924994585),(1350,841837009925962532695685963796),(1353,7969898772232433442952),(1354,17613853160286055090968586459025743899),(1355,124221850840853255627276336),(1358,614087781132864643172786536584),(1359,337594838144039641570171077351775325110320),(1362,2720952275671845683979394607304768292087398452),(1363,40546078795684650818091780960240050240),(1364,16711606422),(1366,14429905046),(1368,1153061709118619807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s118094 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c12a815d10b1 0x50212ac26b011e 0x29f447541418326 0x5c0c9814104d6) (w 0x9ac47541418586 0x5c0a0866f10b2 0x24242b041418586 0xfb408042ff8c32)) (q (w 0x133a080c9731176 0xa8453d43478922 0xbfc28988c70b7a 0x2224215878f06fe) (w 0x169406087d7084a 0x8e40c9811b12e6 0x194433388ed0bfe 0x9221aec67511ca))) (q (q (w 0x1dbc31e443d8b7a 0x1fcc2988763057e 0x18740b682130ec2 0xa1414b8a3f058e) (w 0x17fc2e686510326 0x1694017866711da 0x109444489130066 0x8e44b980c10fae)) (q (w 0x128425384ca8917 0xd2c299836311a2 0x1124232845b050e 0x4041f1843b0886) (w 0x8c40f3820b02da 0x1ac24582cb087a 0xbfc28988c706ba 0x1694019837f084a)))) (q (q (q (w 0x244c01a878f0fae 0xe2421580c112e6 0x64c11c811b023e 0x239444486510c26) (w 0x17fc42b85cd0cea 0x2342035c66711da 0xcd419984ef153e 0x1db438083b705c2)) (q (w 0x1104187889d0ed6 0x1fcc45d8101072a 0x38c4d685a5084a 0x2a406289730212) (w 0x173444486130472 0x5b63eb885711da 0x48401882c70575 0x10e424042bb8326))) (q (q (w 0xcf41a183750702 0x15c06e808111f6 0xcf6018888911fa 0x22b21aec5bd0499) (w 0x132c2d284a7025e 0x4ec468861d0922 0x7740b4816b0376 0x11043af86b70d66)) (q (w 0x2943b686ed057e 0x1dac3bb87f31176 0x8cc1a789ad0022 0x8441ae819f035e) (w 0xa1451f82bb00de 0x48402180310496 0x19440c987d702da 0x23b42ff88571112))))) (q (q (q (q (w 0x1be2de80d50cce 0x26b407380530101 0xaec19e8371061a 0xf448981210496) (w 0x16f400683fd00de 0x184c1de819301fe 0xb0c00b88571112 0x186448a830e80df)) (q (w 0x26b421287f31176 0x1f5c062897301c6 0x222411c818b0242 0xa144dd40818bfe) (w 0x22ec3f98247061e 0x38406e813b8366 0x17fc44488fd00aa 0x5ae08488c70b46))) (q (q (w 0xa143c7831f0c35 0x4ea108c59700a6 0x227410880e3135a 0x168c2ff888902d6) (w 0x4ee08488c70a26 0xa8412381f70595 0x144c04081090276 0x64c03788c70b46)) (q (w 0x19d447288570ca2 0x199c161801711da 0x1ac28882fe80df 0x1694212889d06fe) (w 0x244c028878f0fae 0x47c21580c112e6 0x64c11c806f0236 0x23944448651077a)))) (q (q (q (w 0x5c47685ff0cea 0x29ba035c6670586 0x1f5a037ca3f058e 0x13740aa816b884a) (w 0x38c123819f0046 0x8ce1f588890216 0x2a4060816b1411 0x1bc119811882d7)) (q (w 0x256c30c42338ca2 0x1f5c212831f875e 0x44447880a70256 0x6143c7816b0466) (w 0x231c3f9851305c6 0x166c2de8395092a 0x24ac45688bb0b1a 0x1004020846d08ee))) (q (q (w 0x3fc03583eb080e 0x222432883bd0326 0x17fc33a88e510ae 0x199c161801711da) (w 0x79c098841c80d7 0x11c41c081610696 0xd542c7859308ca 0xf426684cb066e)) (q (w 0x31405b891301c6 0x64c08f818b0242 0xcf415d412b8cce 0x244c08d824b0c56) (w 0x16f4006812b00a2 0x227446888c70922 0x139c26b84df1256 0x215c472806b09a2)))))) (q (q (q (q (q (w 0xef40c980ff1112 0x19d430982c3002e 0x2244d8884a80d7 0x47c09080c512e2) (w 0x4ae42281930472 0x1c9c53086890939 0x280c3a987630eca 0x1d3c044884d13e2)) (q (w 0x212442585bd0ea2 0x100420680410bd6 0x5c07f83eb080e 0x13942ce86510586) (w 0x216c2e1867510aa 0x4c6035866704d6 0x586126830b0365 0x1f0c0e388490b7e))) (q (q (w 0x42414282a30542 0xcf622081248577 0x16fc42587df1092 0x165c12589b101c6) (w 0xd7608480d5108a 0x104c17783f3108d 0x212c052841f0786 0x9344d880110a12)) (q (w 0x16f40e388490616 0xa1415182bb0f86 0x1674084803106ba 0xd1a0e3c5c3108a) (w 0x14cc2de884f04aa 0xbfc14389f10a62 0x211c1f1837f0876 0x109401980351096)))) (q (q (q (w 0x2243bf87c311fa 0x30405b89711226 0x4ac0e3811b0856 0x13942e185ff0262) (w 0x1674422885510b6 0x19d4333806b04d6 0x5c0c982390ca2 0x24cc47c406b8586)) (q (w 0x22644e83ed078e 0x4c632a810311c9 0x177426785950c8d 0x2a741aa82f884ab) (w 0xbe40f9889c85f3 0x82c12a88d109fe 0x4c447682d1044a 0x4c62d28889147e))) (q (q (w 0xccc20c835b0871 0xd1e1c684870912 0x110432a88e50112 0x1f5c21285a50c26) (w 0xbe627f82f88113 0x1f5c2128131059d 0xcb422284868263 0x16444d2432d85d6)) (q (w 0x192a1aec3330962 0xcb422284ad0b2a 0x23fa196c35d05d6 0xcb4296838706be) (w 0x28fc12182d10416 0xd1c16785bd0542 0xd7651f82ce865b 0x177424884cf0a8e))))) (q (q (q (q (w 0x22741b8c1f311a2 0x2244768131065a 0x169405488890c26 0x2262e987d7084a) (w 0x4c651f854704a9 0x2044768255859e 0xd1c17c88e50a26 0x22ec04485a50c26)) (q (w 0xf407187f3135a 0x25cc44489130076 0x35406280c90472 0x64c0c58121023e) (w 0x95446842f9918e 0xbe444e810103e6 0x10942d280a90c26 0x26b445d80890fae))) (q (q (w 0xec01e80e30fe6 0x8e44b988891226 0x47c06a80c50192 0x64c42b818b0242) (w 0xb8438083b684ab 0x13443b583350eda 0xcb4476816d061e 0x32405488570c26)) (q (w 0x62c3eb84250b4a 0x38c3f98913007a 0x3144d688bb072a 0x4844b98889023e) (w 0x4020b6c2390326 0x9540b6889d06e2 0xf43f988bb0112 0x26b42d284250076)))) (q (q (q (w 0x3244b9891301c6 0x3543eb80a9018a 0x8e408f818b0242 0x215c44486130326) (w 0xb442b185068113 0x5b621a84cd099e 0x894476865511c9 0xb3c51f82d11562)) (q (w 0x956002800301fa 0x234447685470c89 0x23e417e843b0882 0x1c0c3b1870f1232) (w 0x28fc3eb8425075e 0xbe61ca85d30546 0xb4c196ca5b048d 0x222407187f305f2))) (q (q (w 0xbe606a88c705c6 0x8943c7822b11c9 0xb3c51f82d114e2 0x64c08582f904aa) (w 0x100445d83eb10ae 0x22b446382e309c6 0x95607f892b080e 0x95408c8245059d)) (q (w 0x161c2c4859b0b7a 0x64c07f80890082 0xb0c00b806b077a 0x9562f184ce8113) (w 0x112c326820b05a1 0x195409d42f98bbe 0x23b408188e50277 0x28fc150819305f2))))))) (q (q (q (q (q (q (w 0x192c20d813686e3 0x23b4229848302e2 0x82c10488e50276 0xdc407e82d1044a) (w 0x1402a889d09c6 0x231c01888570326 0x28fc15082970546 0xb44105864686e3)) (q (w 0x239426f813b11da 0x9342c385890206 0xa8451f83710366 0x231c08488570326) (w 0xb4c2cb832c8277 0x4240c9813b065b 0xdc62de830a8277 0xdd627c838d0ad5))) (q (q (w 0xe0615f8655122d 0xcec0a2801513a1 0xc041818a950116 0x105c1eb851b0aae) (w 0x1a9c38e87130c3e 0x1d4c3a087650d26 0x6ec0ee86bb0d7a 0xd7c25584ef11a2)) (q (w 0xd341c382eb0912 0x19342fe843b088a 0x221c44488db0c8e 0x23b40bc85d31032) (w 0x18454a40158702 0xede0bc81450296 0x1bec19d8601082d 0x2c4000867b0e96)))) (q (q (q (w 0xf5c1808303076e 0x1d04353871d0e26 0x77435d86bd0ea6 0x10ec22281bb069a) (w 0x163c2ee864b11a2 0x2064443888911b6 0xc0e1ca84250ba6 0x13bc0ee81bb11a1)) (q (w 0xd7c3b184ab0d72 0xbac30e84890ec2 0x16542228015070e 0xc0c323864d0bfa) (w 0xe0447683951112 0x132200ac5a5084a 0x135c46884910bba 0xb44105801509a2))) (q (q (w 0x10941c088ed0406 0x23ec3c788ad0b4a 0x10c444819300ae 0xfb424a40158b7a) (w 0x54538805a8377 0x9340cf810311ca 0x443f988bb0136 0x28fc1b880e3135a)) (q (w 0xff412587d7050a 0xc409d85bd001a 0x64c07f80d50212 0x215c444806b077a) (w 0x5604482c3002e 0x4ee2ff865505fd 0x22ec46880db03e5 0xc0e51f82f90262))))) (q (q (q (q (w 0xb3a1a6c44b07c5 0x23b44d587f30606 0x2394289837f0276 0x169446384e3093e) (w 0xc0e44e87d7084a 0x14cc468849104a9 0x23b42e682870a62 0x9561f1834d0876)) (q (w 0xa140988a0711d9 0xc9c17e88d1059e 0xfb438187630de2 0x95445d8395078e) (w 0x127c47284e706fe 0xd4017889d0606 0x23f42d284250066 0x25cc489878f0fae))) (q (q (w 0x10ac05480c1016e 0x64c11c80150236 0x215c444806b077a 0x22402182c3002e) (w 0x234417d816c802b 0x1f2c1d7413185fa 0x1f5c19284250dea 0xb8c1ca82a30262)) (q (w 0x231c271832d118e 0x161c2c5859b0b7a 0x24ac08b88ad1176 0x101c200840d0082) (w 0x224021801507d6 0x5c1de819301fe 0xca200ac06b0586 0xd1c4238a030096)))) (q (q (q (w 0x13842f5865d10aa 0x2262ce8613109a 0x2242de824f0c91 0x10e4539860d0efe) (w 0x120c42d837906ae 0x23e421d8441090e 0x1d8c378870f0e9e 0xfbc1ca8a8d0e06)) (q (w 0xf442587df0b8e 0x25c448989b101c6 0x1f0c05480c50192 0x47c0c5812101aa) (w 0x167430981930472 0xbe442d4089908a 0x26c42cb8a3f0576 0x17aa098c8450326))) (q (q (w 0x19740b6c62107b2 0xb44112885513e2 0xa8c51f87c3084a 0xfbc196859d050a) (w 0x46c098884b0b8e 0x127c42a41318326 0x1bc4194837f0317 0xfdc1dc87030ec6)) (q (w 0x10944238a030efe 0x2dc3e188fd11e2 0x64c09880a90182 0x4c602188450b3a) (w 0x25c42df825102c1 0x213427081311092 0x4c604481930472 0x93c092843b0c99)))))) (q (q (q (q (q (w 0xbbc097416181aa 0xb4410581611092 0x71c42d8a7300b6 0x40c42a84e50cba) (w 0x4451f884b014a 0xc41b8824b1362 0x21142ce81930236 0x40e09885bd0112)) (q (w 0x216c2e1827d0825 0x19740c54131869a 0x1c0c3b1874f0bd6 0x4c442585c7078e) (w 0xd442384e907ee 0x4243e188fd084a 0x30405b89711226 0x8e404481030152))) (q (q (w 0x226422859d0326 0x216c323820b00f9 0xa8c51f87c3038a 0x162427482cf050a) (w 0x103402088470b0e 0x1ac00a826b0112 0x5c1de819301fe 0x97a00ac1410586)) (q (w 0x28fc2c3806b872e 0x4844d985970616 0xcc12e41038236 0x26cc0a0c11f0263) (w 0x22240c980c51226 0x231c289821082c3 0x166c2de84e70bfe 0xc2c44e88e511da)))) (q (q (q (w 0x23f432886750cce 0x48408180df1366 0x23740c981610236 0x1ac1ae41619112) (w 0xc7a0e2c8dd0317 0xdec1be833b0842 0x23b428985ff067e 0x194433a866711ca)) (q (w 0x231c27182e3038a 0x161c2cd85bd072a 0x10449588ad1176 0x5841f584070802) (w 0x9e4370875d0df2 0x3fc11c88db110e 0x94c16180170326 0x340474161802a))) (q (q (w 0x54161801701fe 0x342c3818a801b 0x23e0c9801502c2 0x62e2c485870c8d) (w 0x3b43f7833d116d 0x23f20e2c0d501ca 0x47c2158323016e 0x194c0e282118236)) (q (w 0x230c270818b11c6 0x23c28588831152 0x161c2ce80150326 0x58400685bf0b7a) (w 0x93e171822a811f 0xf8425f82350fa9 0x22d2128c61307be 0x94445988b9046a))))) (q (q (q (q (w 0x956171818484a3 0x144c1f788a10f26 0x23a445f88fd11e2 0x9f6128888f1196) (w 0xaee27284e11189 0xa8c51f846f04f9 0x9f615d8651050a 0x13c4da833d0fc5)) (q (w 0x94c13e85971366 0x35415d86510b3a 0x9f606f80ed01ca 0x165c453846f147d) (w 0x229445589b3046a 0x48413e88791162 0x21e213ec2bb0236 0x13c4da87e3067a))) (q (q (w 0x94c06a80e51366 0xf9c212815285f3 0x244c16d88790f8e 0xbe408f82630066) (w 0x167405480c1018a 0x22a40e288e282a7 0xaec0a9811b04fa 0x23c32886750cce)) (q (w 0x161c2c685bd0b7e 0x167400a8193001a 0x714130408f82c2 0x62c27088e30ca6) (w 0xd7428588a91186 0x16f42c3859d00d6 0x28fc237825084fb 0x94615d82850546)))) (q (q (q (w 0x24409983430105 0x26f40f682310506 0x8c0aa82cb04be 0x1e4a048c2470356) (w 0x257c46588e9049e 0x94412f820d012e 0xbe40488a3f058e 0x394074811101be)) (q (w 0xaec32883eb0b3a 0x42c130413384c2 0x772099c1330357 0x244c123819f04f6) (w 0x131c264856f036e 0x156c2b082850a62 0x1cf436087270c36 0x1d4c37687630eca))) (q (q (w 0x229c3a887590e9e 0x17fc28982350bd6 0x22c445288ab0b8e 0x167443c89471146) (w 0xc32127c2bb07d6 0x233413184c70386 0x23644718235038a 0x142c1a288831186)) (q (w 0xaec283824f0266 0x19d4333846d08ee 0x162c2de827d0ca2 0x103402085870b12) (w 0x167404784070802 0x5c0c980ff02c2 0x23aa047c0150586 0xcc131413382ba)))))))) (q (q (q (q (q (q (q (w 0x31448989b3023e 0x16e444588df0206 0x23c099800d0b0e 0x64c1618017002a) (w 0x5760e182628207 0x161c03583a5059d 0x23c07f81030082 0x64c1618017002a)) (q (w 0xb9c09288bc8207 0x58606a80e501da 0x166c2df88af0422 0x199c328800d0b0e) (w 0x19d447384e51116 0x23c09981030cde 0x64c1618017002a 0x166c0b08260801b))) (q (q (w 0x101c02088af0b0e 0x199c47384e5001a 0x40c328866f0cea 0x5c00a808f0266) (w 0x360c982c301fe 0x244c00ac8f10241 0x10ac07480df0083 0x2394110878f011f)) (q (w 0xb4433986751112 0x1562081c2150326 0x1d8c29c837b0e76 0x108c21087270676) (w 0xb8c28984dd093a 0x8c04c41c38b4a 0x42c08889b3049a 0x1fcc06c894c8423)))) (q (q (q (w 0x5cc000853305fa 0x83404d80b111a2 0x23c4503825d0382 0x4643eb8285147e) (w 0x222446e862b0496 0x172c1ca8819110e 0x1f5c1458a068137 0x84404d80a90182)) (q (w 0xfac0e188c70b7a 0xe54443888911b6 0x77c09982d10ca2 0x85c110821b0f1e) (w 0x11dc23088e511da 0x22ec16886750cce 0x24ac46d8819115a 0x40c20784070802))) (q (q (w 0x1d7436286f90cf2 0x3fc11c82790dc2 0x74410a81930586 0x94c00681cd03b2) (w 0x22a40e2811a8137 0xb42058c5bf048a 0x12fc3ea40d98326 0x7543c441039172)) (q (w 0x170c08182210f16 0x23a411087928207 0x22ac0ea88a68267 0x93e2e18103114a) (w 0x93c05881c1147d 0xa14151825f0266 0x3b417c859700a6 0x16fc0a9811b0242))))) (q (q (q (q (w 0x19442c3858d0b7a 0xb641e140b18b3a 0xbe44d980c905ba 0x17a403f825c82a7) (w 0x8843c3407f8136 0x54c03f811a84a3 0x64c2ce80b10616 0x199c33a8651039a)) (q (w 0x8540ec809b01b2 0x23c3c840b1801a 0x2c444588e70442 0x64c06c866f0cea) (w 0x40a058c00d042a 0x97c0e0820d012e 0x24414282a3147e 0x16743288215038a))) (q (q (w 0x161c06f80e901ca 0x1f6a081c5bd0b12 0x24426e82a3084a 0x238c4af88e91196) (w 0x167432883eb0206 0x44408580e901ca 0x16f42c4858701be 0x97c0e088a68207)) (q (w 0x171c2208a3f079e 0x228c45887e70122 0x162408188a9128e 0x3a407280d50b0e) (w 0xbe406f81110216 0x167410a82d10ca2 0x97c0e08a0a8123 0x6bc12785e50a1a)))) (q (q (q (w 0x92c1268133050a 0x1c04882110c56 0xb44328810b05f2 0x982048c59d042a) (w 0x12404a41038b0e 0x16c28281c9041a 0x98401985910bca 0xa8400e81b304ba)) (q (w 0x40c315824b049a 0x40c03f40498232 0x7340e880910092 0x199c33a840d0bd2) (w 0x1004168847708da 0x8540ec809b080e 0x1fe0588193001a 0x244c04b803904b9))) (q (q (w 0x5843c88049022e 0x239c45782210b42 0x199c23b807f1116 0xb44328866f0cea) (w 0x17a40588407081a 0x76410a81930136 0x8843c74049801a 0x14cc32a870a80ff)) (q (w 0x2394215807e8123 0x85406c407f9112 0x6ec3f9409b801a 0x38406e889d1176) (w 0x144c04088f100ae 0x16f42df88c7115a 0x102040c8890b36 0x2652020c0eb01c2)))))) (q (q (q (q (q (w 0xf0c1e0807b06b6 0x1fcc0dd88ad03d2 0x29444e82a1147e 0x23c402b824b01ba) (w 0xff446e81210062 0x239433388ed0102 0x194433788eb0cea 0x64c44480411176)) (q (w 0xe3c44e407b8ce6 0x38c01b8101012e 0x1ec06281091226 0x1e3c04083fd0082) (w 0x239403f88ed0442 0x199c444885711d6 0x1944339866f0cea 0x8540c982390136))) (q (q (w 0x287203dc049001a 0x8cc3eb88f10546 0x144c26e816b084a 0x194444488dd07d6) (w 0x6bc123407f8b4a 0x1be08880e300de 0x92c51f807702e5 0x25a037c5bd00de)) (q (w 0x1bc08b891300ea 0x1fcc3c7807f118e 0x23b423d82210bfe 0x11dc23088eb11ca) (w 0x19bc33a866708da 0x22ec1ca82d10ca2 0x23744448857115a 0x103c20384011256)))) (q (q (q (w 0x64c07f807b07d6 0x12400681d1042a 0xb4c044813e80df 0x10ac3bf40758326) (w 0x215442d81c70442 0x19d4333812b10b2 0x64c03a86510cde 0xef403e8845042a)) (q (w 0x12403785e904d6 0x36006821503b2 0x212024c5cb0c7d 0x1d645d806f8bce) (w 0x1b943b6876b0092 0x17fc32b82b7058a 0x72203bc7f310e2 0x191c12f85410a7e))) (q (q (w 0x1f62c4807b8bc2 0x1fe438826710ae 0x276a040c28100f5 0x26cc04082b300fe) (w 0x184c444810701d2 0x1f5c147807711da 0x215c0ba8187031a 0x984006887104ce)) (q (w 0xa3c03b88ed0bc2 0x5d40c3818d0fae 0x34438826710ae 0x195c15b891680ff) (w 0x22403d88ec8113 0x166c2df88ad084a 0x3b419588bb0b12 0x22ea04dc28f01d2))))) (q (q (q (q (w 0x1db43b58049155a 0x195c15b82c50dca 0x21c414787f30bfe 0x3664a788ec8163) (w 0x1fc04d80dd8162 0x34438826710ae 0x1f5c0c387f302ea 0x49c4ec407f831a)) (q (w 0x22b41f683288137 0x93401585bf05c2 0x774045819f00be 0x1d4c36086950de6) (w 0x157c3a1873d0dda 0xd5444e804b06fe 0x131429884c1088a 0xa040e486470c92))) (q (q (w 0x6dc44488dd03ce 0x22741f6818481c3 0x1314222851306aa 0x192446388ad0982) (w 0x16f42df82e10c8e 0x276c0e4802b0b12 0xacc0f081fd0402 0x222446e825f01c2)) (q (w 0x1784438865f0c26 0x144c21286208057 0x932070c8c7115a 0x23b2071c5bd035e) (w 0x1f5c14780770056 0x38c46384df10e2 0x1cec4b2855a8057 0x188447687610ec6)))) (q (q (q (w 0x16fc45684250112 0xac195891b0b12 0x231c2d184df0a26 0x3b44d988bb01c6) (w 0x2224083810d01d2 0x1e3c0c387f302ea 0x6343eb828f0322 0x382015c8710cbe)) (q (w 0x3862cd85bd0b7e 0x1fc472802b01b9 0x5d40c3818d0fae 0x34438826710ae) (w 0x239432f822a8057 0xb8c03b88ed00f6 0x22740bf84e307da 0x23c447e88ad0f1e))) (q (q (w 0x4842c485bf118e 0x244c45d830b01c6 0x3b406f89b30fe6 0x222443880e501d2) (w 0x195c529407f850a 0x23b445d83c70bfe 0x17842f380dd884a 0xc8c3eb85a5113a)) (q (w 0x30405b897311fa 0x46c08f842b0152 0x21c411c828500fe 0x165c090407f9112) (w 0x40607489b31226 0x17842f3828f01b9 0xc8c3eb85a5113a 0x30405b897311fa))))))) (q (q (q (q (q (q (w 0x46c08f842b0152 0x8e4015807f0202 0x21c413388571112 0x48c04d402b801a) (w 0x5a40b382e500e2 0x1d4c39286af0936 0x1c4424683650eda 0xf5c46883130e1a)) (q (w 0xccc19c82fb09e6 0x221c44488db071a 0x16a445d83951032 0xebc09e816680e3) (w 0x1d4c38086af076a 0xf4438687110eda 0x16a41ca83ed05c6 0x1c4268833880ff))) (q (q (w 0x22ec03f889d071a 0x26e217850880e3 0x1cc28b806103e9 0x1db43b186ab0d9a) (w 0x196c16286e50dce 0x172c220807111ca 0x206444388db056e 0x83c12f40619176)) (q (w 0x1c62f086090c8e 0x26c46380611159 0x4c071819f0052 0x3a407689b3049a) (w 0x222406a8107021a 0x1f5c0c387f302ea 0x3760c8878f031a 0x4401a802f06ed)))) (q (q (q (w 0x4d41a580a70a86 0x10cc214847308ba 0x1902017c5210c4a 0x196c29982c512c6) (w 0x7401781b28203 0x6340c3811d049a 0x1cdc21f412383da 0x1c543b687210e4a)) (q (w 0x4ae24684d30e1a 0x244c09ec1bf04b9 0x110408088e50246 0x17942f388d11176) (w 0x9842c785930b82 0x1c447682b701ba 0xa14157829f03da 0x99c42b888911ba))) (q (q (w 0x2484475800d10e2 0x61c3f981750056 0x9842c7862681bb 0x48a09fc5250247) (w 0x92409f81b30a42 0x9240ff8122827f 0x156c4b586408247 0x144426b85330882)) (q (w 0x179c31388d11176 0x9842c785c10bca 0xadc09f88e50cb6 0x41c06c87f310e2) (w 0x61c06e824b018a 0x34438826710ae 0x376015892111d6 0x41e2af814d064d))))) (q (q (q (q (w 0x244a0a6c37f0a66 0x54e08d811f0262 0x248406e830b1366 0x99c42b88890056) (w 0x23a015c00d10e2 0xac10e878f0322 0x21c4444826710ae 0x12fc431402b801a)) (q (w 0x23e2dc85bf10e6 0xfcc43083050665 0xd2c12f84130392 0x109c2c9841f08e6) (w 0x79c1e18509085a 0x184c25f82b310c6 0x1f142e3886d10be 0xbec54e40dd850a))) (q (q (w 0x12c24688610972 0x6dc0e081dd10d2 0x14442b4416190ce 0x105c4ec4167871a) (w 0xecc0de86330156 0x107c25c84b506ca 0xccc31282fb0626 0x21841728511071a)) (q (w 0x12341b0849b0932 0x97c2c785e510d2 0x1c9438e873702c2 0x1d4c39086b70e02) (w 0x1c4438a886f0eda 0x49447c86590e1a 0x7b4431839507de 0x374439829f0136)))) (q (q (q (w 0x9344ed819f0052 0x21b442f8285011e 0x354435885d1002 0x167c27085c70026) (w 0x11043e280e310ce 0x194c09240ab90ca 0x16fc439886302c3 0x2ac0b4c24b0b72)) (q (w 0x138443280d50882 0x2ae07188670b3e 0x21bc32e851302d9 0x218c21283ef00f6) (w 0x16242dc85bf10e6 0x219c2cf84e10b8e 0x1f14135884101c6 0x11120b5c28504ea))) (q (q (w 0x14a4233845d06c6 0xacc14080810c92 0x1c40f6416d8bc2 0x8c014816d053e) (w 0x217c0b5824d13b6 0x9ac42080e310da 0x1974092416b84ea 0x1ec324886f0876)) (q (w 0x16e42df887310c6 0x17840b5824b0b12 0x38c433859f09c2 0x5ae13a826b1082) (w 0x11ba0b6c48d096d 0x5b40d7c8690bca 0x1abc39b80730c6e 0x1c4438a87530e42)))))) (q (q (q (q (q (w 0x218c1f7812511f2 0x21cc14f809b03da 0x9344ed802901ba 0x21b442f8285011e) (w 0x354435885d1002 0x219c2cf85c70026 0x5a422087c501c6 0x110405581cd0432)) (q (w 0x4343c0816b10ea 0x1f8406a818d0322 0x1384076886501ca 0x26cc07188670b3e) (w 0x210442f80e91226 0xac13a800d04d6 0x26e2208160811f 0x21bc32e82210455))) (q (q (w 0xfbc04d887500f6 0x218c3c0886113d6 0x16fc47888fd10e6 0xc2c09085890b72) (w 0x219c270859f011e 0x1f84489886501c6 0x3a407680df1366 0x210442f80d501ca)) (q (w 0x34015827504d6 0x15342f28260811f 0x12a4159833103ce 0xdd427c856d0a42) (w 0x16a055c1fd071a 0x740d980ab0262 0x474126824b03fa 0x7b2055c18d0856)))) (q (q (q (w 0x376157829f027a 0x5a64368161827e 0x2a320b5caad10c9 0x16841ca83ef134e) (w 0x15a429181b2837b 0x71e0de816a838b 0x218c0b488730ca6 0x2a406280c91226)) (q (w 0x1f14436885f0156 0x40c2e18631031a 0x8540ec822110de 0x10ac3c0826b1082) (w 0xac13a885f011e 0x1a1c2f540ab801a 0x156c2d083ef0e7e 0x1894497851110c6))) (q (q (w 0x136429986590852 0x21a4432886f026a 0x17942f3802f014e 0x7b4130858f0b26) (w 0x61c436885f053e 0x740d985c3031a 0x92c12681fd023a 0x9842c980a6805f)) (q (w 0x63401782b304fe 0xbe125824d03fa 0xbc09ac1310021 0x217c08e824d003a) (w 0x14840958866805f 0x4f442041698a22 0x1c0a09ec27504d6 0xfbc1d9855b12ea))))) (q (q (q (q (w 0x107c2888533072a 0x18a4313886910ca 0x19642c785e50bce 0x4fc437826109ca) (w 0x2104436813d13ae 0x7a62d0827504d6 0x21a41c68309066d 0x139426c886110de)) (q (w 0x194c0e384d109d2 0x244c43181e910e6 0x2a406280c90226 0x9ac420885f005e) (w 0x9d40c687c5011e 0x2ac01585c3001a 0x9d413588410206 0xbe047800d0056))) (q (q (w 0x21d2055ca0f0499 0x9ac420802f129e 0x23c006802b04ea 0x217c420808f02a6) (w 0x34015827504d6 0x21040e683dc8057 0x234432887510d2 0xc07e402f8b6a)) (q (w 0x278c1eb4003800a 0x212432083950eea 0x4bc32d853305fa 0x13ec2538855108e) (w 0x93405581b309ee 0x87c08040058b6a 0x213403f8846811f 0x14aa07ec4f709fa)))) (q (q (q (w 0x18a454081ff0866 0x17d4124858f0c4e 0xa3c42c41138b6a 0x23c089c2850226) (w 0x1f0c0bd80fd10aa 0xc00280c112e2 0xd3c5108441056e 0x214c425885b109e)) (q (w 0x3540178267108a 0x25f42fd800d0472 0x175c2ea85c10b26 0xac2da85f50bb6) (w 0x12e44cb83e8800b 0x123417e83ed072a 0x2a4433886110c6 0x46c27b84fd0272))) (q (q (w 0x1f84110818710de 0x75c0e683a30f02 0x21d443488410856 0x217c436808d10ca) (w 0x17ec268897d001a 0x176c2eb85d50b82 0x1401585b50bea 0xadc0808854805f)) (q (w 0x6cc51084f70882 0x5d40c3801d050a 0x474126824b0156 0xc92047c5b50236) (w 0xbf41f6804b13ba 0x21344238a030b52 0xe5426884f709fa 0x176c429811281fb))))))))) (q (q (q (q (q (q (q (w 0x402089c5b50bea 0x41a080c441056e 0x211c17e83ed06fe 0x2884493804311fa) (w 0x196c29981130202 0x1f0c0c180fd10aa 0x2a406080b712e2 0x10ac3bf821d011e)) (q (w 0x2114425885b109e 0x176c002802f04ce 0x13442e085d50bae 0x16d42fd897d0bea) (w 0x1422002c2390056 0x16fc185824d08ea 0x167c09288630057 0x38c220886709c2))) (q (q (w 0x26cc3f0891310ca 0x35407280e901da 0x972017c85f0ca2 0x8840ee808f836e) (w 0x19b4376886f0d82 0x12fc2f588730eb2 0x218c26c85a107de 0x164c2f283c110d2)) (q (w 0x92c0cf828504c2 0x40c2e18651049a 0x63423a80430f8a 0x10ac3c0811b023a) (w 0x13fa07ec85f005e 0x14412183390962 0xb8420f88610c5a 0xecc1bc837f0a22)))) (q (q (q (w 0x14cc26a855b076a 0x21bc39e87030442 0x1d3c33687530ec6 0x6f42f588730ea2) (w 0x16442f2886909b2 0x170c32882610b1e 0x168406087c50152 0x32443183ef072a)) (q (w 0x13840de405190e2 0x16e42de887310ce 0x244c3e2886300a2 0x3f405480c10192) (w 0x10ac3c085c30ca2 0x5ac42f8871005e 0x2182017c871005e 0xfbc21284dd0666))) (q (q (w 0x28cc43181c9098a 0x1f14284825f03ce 0x4340cf80290566 0x634234847508fa) (w 0xc2c126824b0156 0x199443785e10ca2 0x219433088730b3a 0x26cc071886701da)) (q (w 0x14642f80e91226 0xebc170833313d5 0x11f408687c5084a 0x8843c040fd831a) (w 0xd044788561020f 0xf4c17d80fd0242 0x1db439e87030e1a 0x1d3c3a687530ec6))))) (q (q (q (q (w 0xe541f785eb0ea2 0x144c02885bf10c6 0x219407185c710ce 0x3b406f89b31226) (w 0x217c32880d501d2 0x139433088730b3a 0x6f2028c66510de 0x14413040fd8b8e)) (q (w 0x21c401788750bc2 0x1e3c10e8060805f 0x67c01482850fae 0x5d40c68191021a) (w 0x354185824d0496 0x14607188c70026 0x1e3c142821d00ed 0xa40ba8191048e))) (q (q (w 0x23f41c683330242 0xf5c1f682fb113a 0x1dc43a9871111f2 0x16e4490867711ea) (w 0xf24328839500a2 0x244c4d980df01aa 0x172c318888901d2 0x3943f982b70882)) (q (w 0x244c0154051805e 0x1d844ba855a8057 0x109451986210a62 0x11a414282b30fae) (w 0xc2c12580ab031a 0x144c2f085a90ca2 0x1984475866511ca 0x193a030c0e3118e)))) (q (q (q (w 0x1d8c39d855b0a62 0x1f5c14780e10ec2 0x23ac328818d08d2 0x162433288e50cc2) (w 0x22741f68254821b 0x48447888fd0f1e 0x137c2898061021a 0x178447588e5043e)) (q (w 0x14447686610cca 0x38c463802b115a 0x3a406f89b31226 0x146444802f0ca2) (w 0x404475866d11c9 0x92c468828500ee 0x172c13085870bca 0x46c0c387f302ea))) (q (q (w 0x144130406181b2 0x1dac2888a96821b 0x135c14286410c5a 0x19b447281010a66) (w 0xadc22085cb0ca2 0x40405888ea8203 0x60c0c384750fe6 0x87403080c10fae)) (q (w 0x2224028842b0f1e 0x1794468858f005e 0x1844898141021a 0x144215878f043a) (w 0x249a080c02f1112 0x248413180b10066 0x60c48981010b0e 0x87403080c10fae)))))) (q (q (q (q (q (w 0x2224028842b0f1e 0x1d402880d9005e 0x14006802f04ea 0xc2c0c88780805f) (w 0x23443789b30442 0x19c42da800d10be 0x1e32028c005005e 0x1fa030c21f043a)) (q (w 0x232444f88af056e 0xf243ec82e70fea 0xfb426e40b18b96 0x2243f287f10fd6) (w 0x12c17b41018b4a 0x1f24220804907da 0x40421287bd0ef6 0x4062ff80610b96))) (q (q (w 0x144c024837f065d 0x1f9c45587851122 0x2c42ff8101114a 0x1c015839300c2) (w 0x13425e81b30b32 0xa0412f81c909da 0x6340c882b303ce 0x19a4331865102ea)) (q (w 0x176c2fb84d10ce2 0x2ac07480e501aa 0x92c142824d033e 0xa042cc40078b6a) (w 0x220c16e82df025a 0x92c003830b1366 0x176c33486630b6a 0x10942d28088800f)))) (q (q (q (w 0x1f8c44580b1851e 0x32448987c710f2 0x39433480070182 0x12c0ee400781d2) (w 0x1d8c02686b91142 0x97c3b081b70392 0x1e4c21281e70c42 0x168c28987db0566)) (q (w 0x22c40c68191033e 0x87c12682851196 0x38c01589db0616 0x26d44748913141a) (w 0x144003888f11de 0x94c328800d01d2 0x1433886690cc6 0x16d42ed85f709a2))) (q (q (w 0x10ac0834007805e 0x3442f808d10de 0x982015c0050ce2 0x1e01785db000e) (w 0xb142d1851313ed 0x87c14288b302ea 0x38c18582b70bfe 0x22fc45c80c5141a)) (q (w 0x13c02887e9117a 0x16d432880e501da 0xbc33886690cc6 0x176c1308007000a) (w 0x9ac4204007805e 0x99c42b402f90e2 0x21a2017c02f04ea 0x8f4430804f85fa))))) (q (q (q (q (w 0x2ac09081b300ae 0x1462da830b049a 0x6ec04b838f10c1 0x4244898863006e) (w 0x160c1eb80510192 0x1d4c36f871104b2 0xc3c3bb87710dda 0xd3c3f082bf0882)) (q (w 0x21942e680d50b6a 0x1e040c8885f0082 0x21bc10a81cd0442 0x2104015887510e6) (w 0x19a43318651011a 0x34003802f0ce2 0x76c423402b800a 0x1dfc29984d700ae))) (q (q (w 0x5d40bf884f0242 0xa140d982c5047a 0x16d4126824b0156 0xadc22085cb043e) (w 0x25c405887c28083 0x1c4439980410182 0x1dc43b687530dca 0x288400180490ed6)) (q (w 0x16d43288239069e 0x17fc3388855108a 0x99c42d866910b2 0x3401786630056) (w 0xf2406a8007000a 0x10617e814c8007 0x168c30d893b0589 0x21344f88175050a)))) (q (q (q (w 0x146071830b0496 0xa3c21289cb0589 0x16940ba818d0f86 0x288415b80508163) (w 0x3ac07389b11226 0x16d432880031096 0x19a442c85ff108a 0x215410f866310b6)) (q (w 0x1c017867104ce 0xe0158005001a 0x1ddc16286ed0dd5 0xadc024828f00a3) (w 0x61c0c68a210f86 0x281a073c5ff02ea 0xe54147884707da 0x2dc4b887c311fa))) (q (q (w 0x46c08f80a90182 0x2de422823901ce 0xadc1cd80b11091 0x61c2348a2107ca) (w 0xb12058c5ff0ca2 0x1d8c51086e7056e 0x18741f18761089a 0x109401a828f0306)) (q (w 0x25c448987c30b4a 0x2c408d811f0182 0x1dfc05b884b0bb2 0x17fc10f80030856) (w 0x211442d885910aa 0x19a4338802b04ce 0x1944003802f0cc6 0xe0068239000a))))))) (q (q (q (q (q (q (w 0x67c4eb8361035d 0x21cc2dc824d0496 0x1f84071809b10ce 0x354072810b1366) (w 0x1684436885f07d6 0x5ca002c5c7072a 0x61c12e8007841a 0xae21d84410fc2)) (q (w 0x15a401ac20704b9 0x10a4235834b0a86 0x21bc0b486250866 0x1d342f586510cb2) (w 0xac1e6870d0eda 0x163c2f2886905fa 0x16e412589d704c2 0x1684436885f07d6))) (q (q (w 0x13a400285c7072a 0x101c431840110ca 0x103c017887112ba 0xf32058c00d0006) (w 0x98401585e5009e 0xa1425f82ac8057 0x13c081824a809f 0x1d343b6870d0056)) (q (w 0x2c443986530bd6 0x171c1ca85a107d6 0x100443284e9000a 0x21c44ae840710c6) (w 0x34001840f005e 0x4f44eb813e809f 0x194432c886f0b72 0x2194274800510da)))) (q (q (q (w 0x257420388630802 0x314207802f10e2 0x217c02789130006 0xdfc2b040b1801a) (w 0x1b404c87810442 0x1444293886f045e 0x18a431684770cda 0x9240d681ed0c16)) (q (w 0x604015841f13ae 0x1cf4381870d0766 0x1d343a987630eda 0x2c42f587510e9e) (w 0x168443683eb0b72 0x13a400285c7072a 0x101c431840110ca 0x103c017887112ba))) (q (q (w 0x454054800d081a 0x13c08b80c50182 0x194c07e40058006 0x3043e2800510e6) (w 0x101c431804f0152 0x2574274840110ca 0xc207800d10e2 0x275c0d5824a800b)) (q (w 0x178433085b900e2 0x97c0e088688057 0x67c040836103da 0x21b4126824b0156) (w 0x21bc03e85e1072a 0x13a41f586510cba 0x101c43185a112ba 0x21c420088650b8e))))) (q (q (q (q (w 0x1443a802b10e6 0x219c07480d510da 0x42c42f89b301c6 0x34001840f005e) (w 0x91c0118154809f 0x21a412f81c1055a 0x107c21282fd0f8a 0x1c0c38683af07a6)) (q (w 0x1d3c3a687630eda 0x38c4f5804f0bd6 0x354085810f1366 0x13a442f840d07d6) (w 0x218c1ca85a112ba 0x100443285c7080e 0xac43985e110e2 0xbc436800510ea))) (q (q (w 0x13e0068003081e 0x1b617e848d0971 0x21d42f0804f04c1 0xc207802f000a) (w 0x5ec03f4005801a 0xadc3eb88c7009f 0x1fcc4c580e30882 0x394074810b1366)) (q (w 0x1f62e5888901aa 0x742b584790231 0x103420781b30a06 0x1894235856880ff) (w 0x83c103807f0a42 0x251408c407f84ba 0x7741e680430882 0x1db43a086b70e26)))) (q (q (q (w 0x172c25d872f0e6a 0x87c058c533011e 0x2394336807e816f 0x234417e84db016e) (w 0x275c130858f0bca 0x2ac126824b033e 0x1f4490839507d6 0x23ac46e802b11da)) (q (w 0x101c45684011176 0x1fe20780ff1256 0x37205bc66d02c1 0x24e41e340dd91ba) (w 0x1d043b687070e5e 0x14cc2ad873f0e72 0x234420f851105fa 0x163c2f286290c4e))) (q (q (w 0x39e32d85cb04c2 0x1cbc047c08f0975 0x14cc2ad87390eda 0x18b4468851105fa) (w 0x11b4130858f0bca 0x196c27380dd01ce 0x244c05b88e5043e 0x1f403f80a9018a)) (q (w 0x248401588ed0b96 0x24ac44488dd11d6 0x22ec20388ad01fe 0xf42015c401081e) (w 0x195c220863f139e 0xd6203ec5cb0bfe 0x15040e082070a06 0x97c332808103da)))))) (q (q (q (q (w 0x82414e407f8bc2 0xde43eb80991462 0x61419f84250f1e 0x87c32f851309ba) (w 0x67c011807f11ca 0x103419580ab049a 0x3a42d2861311ba 0x138c171810f0222)) (q (w 0x22244d980e3118e 0x23b407f892b0216 0x35407287f300fa 0xe54006802f0056) (w 0x100445d8407115a 0x9d4001840f07d6 0x199403d4023800a 0xbf409583d280ff))) (q (q (w 0x20c51540b78b9e 0x1924222844f00d2 0xc32034c5e104be 0x31626684c906de) (w 0x1f5c2128a4901c1 0x169446e8285053a 0x91c0fb822e81bb 0x151404180dd012e)) (q (w 0x70403484610c9e 0xde405b88d1018a 0x144c0c2833f0f1e 0x2394283821f0cbe) (w 0x8c2c4858b00fe 0x138c03e88ed0bc2 0x1fcc07188c705c6 0x42c088810f1366)))) (q (q (q (w 0xfac06a80e501d2 0x24ac44488dd081a 0x100445d839501fe 0x34017802b0b4a) (w 0x103c0028275115a 0x1da011c003080e 0x5d40c38191121e 0x83412e4077850a)) (q (w 0xacc113814f012a 0xe44053827f03da 0x74098805b0dfe 0x9842c980770232) (w 0x934055861311ba 0xbf4058405b8496 0x2394468821f09ce 0x23b4130805b0bca))) (w 0x16e126819f129e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,118759403831449),(2,99516675203136),(3,8191142590481790394518),(5,616563056231787055120546717844),(6,106115020112025),(7,4295360537),(10,534848735851001328216241750161),(11,16710631472),(17,99516675203223),(21,537321292084553430534416433217),(22,41377211418517583517802654881007870016),(23,16644571318),(26,100617193644182),(31,10201071664),(32,174245675650123386706627137832342794674184),(36,115457138711704184554004511),(38,1121531563521925321),(39,160630060596891669320068085504498980855830),(40,115759369887351677789798432),(44,480376050019194043804740010116),(45,102033536682642370282069775487725990692190223618771792618555252801),(46,900810645385060486),(48,131951059542065),(49,172881056492390892499089600031124338384909),(50,22747373690169431895738923896060196833087988359220),(52,23386869882628510404746248989247427622292767686789),(53,9445840957362778005664),(54,886400735277397602012808945702),(55,14429905049),(56,1153061709319430319),(57,3189150858733221330172583010611119795462086660),(58,1116993323170463830),(61,77380661420846269328539782),(62,314474552157368362210888507414),(64,633902378027297060032435470470),(66,135254360121497),(68,314474553190408551085539557407),(70,136899465838640),(71,886420382019134353461530648646),(72,21104030026474001204291474564392992799),(73,105564256862233),(77,2576175541247869645299854552064022),(80,9187514482734792679526),(81,338961284341303514863938667791484140699673),(85,134152566710420),(87,810733700538114069),(94,3137895),(97,689132662241525788),(108,1116993322969186424),(113,125906229297285),(125,9187518989084071223321),(126,316950433453500795569303691284),(129,16443170966),(145,633901773675063211361320673430),(146,316949224343213744051458842646),(153,1144046256412147761),(154,58639654489306105474261124),(157,2576175539736601708340870654853168),(161,19275591001400993670816077920654770184),(164,287233524986002394716131893301),(166,174245675650123386706627074780298744045576),(168,20771662175345689966629207121901092900),(171,1049810936525892898732061786141),(174,1108012514208301191),(179,9445818464104860745837),(182,108203214782563847118823462),(183,75262753524936478793662516),(190,968374536138596406),(197,140754603122926),(203,343045504241944594099756100492015235047477),(209,609139345595410445909814952070),(211,9150670556178741657700),(212,185597373980071645807922038158096627982758981298003988),(216,810742502000967817),(218,125429300556103683204612104),(220,616568497099244348970095214664),(225,30144898690526792523277696647416416507262356963364),(226,42540184515154118391912767110006456452),(234,2576175540341064600133237580726310),(242,186346485269867990909440036540292632509636254105837593),(249,287233222348656069942127542292),(253,9445602263831666720792),(258,6641476447009623318580),(276,9371950413671753638046),(278,3022393505497178603239286843605021),(282,38388006967746843095375920),(283,9335174033408431497397),(285,348491019074397274453832431691427554205841),(286,136904701681880),(296,963849492678492209),(299,135252212498455),(323,2576175540341064627155384631164976),(326,4949388312993354419131753360236568),(328,139104663273524),(330,174245343525695840494371702726625738588196),(332,8633945525139679756445),(334,8633927506343123763357),(339,633900867054449399502438039583),(342,58035413026009263534243868),(348,1557201811802638204428341839417490135899416443802274668592),(350,186345205998677482027993281093512049576382557606617110),(356,41211057832374460962673789834468261913),(362,3481959),(363,2535588433678622982608812165480468),(372,41211057795235654804482052884477247513),(374,9076843046387410583663),(376,140754200477909),(377,337600653760115636839777424285690594639992),(378,134152566505509),(379,4270927573776148520485260674749342556163964936),(383,21270183535851543029116124291243049008),(397,3498341),(415,174243847961639086270327252896857440419888),(419,42540407629089816906005962753448312968),(420,3481957),(424,841834288957411171793499226125),(428,5192920853161189796119410466226348),(432,1315901875013611364281224367501917269960982550),(435,1049811541062598690640387948575),(450,75264192429555663145189401),(452,972865490711134341),(462,1520418180026971574396709082851655568517808877419516059673),(463,2576175538828984902831325090914329),(464,609137229421859835142104170632),(468,2141079816627085029638756684478533048453300277),(469,1403923074177301199265172613754372975088968448469608620056),(472,1520407703800580920685527657614237816675671385932877832284),(479,990910679573102740),(483,102762974726247580644745236),(485,56998211042049847557720812608239536503475374091952552080865700418800354377752),(487,21270102396309607776087469480242389014),(490,20771540443743821547885328405765726237),(493,136905372786904),(516,1121531562716471449),(520,616554895244715960418088231065),(521,314474553374993094760607711292),(523,856691382891383663476418535453),(546,1148546562806874306),(547,1148537214944600239),(552,332151483591395351850322873557217800593433),(555,1495890766931855261323933954806973600230129320513748836377),(556,633898146528692007295002083485),(567,135255433863343),(575,56497220306621171344277607955120693330),(578,334873908071703396316885881525040469745688),(585,32703864740779241392439092177971213807883313791000),(587,132504104698032),(593,7121289985949057286168),(607,314474553374930035019505696797),(622,21270183520995355420532925860942520356),(632,822369298323024152476544147868996546637403967416259032872939319427096),(644,40545916536407216920318025102206861446),(646,9076897091781157093527),(650,2194717715864475520075718192515909139322396679476296859672),(670,21103746043025966306876933333882077218),(677,136905574195431),(682,17114259622),(696,17282053251296826546188019068156821526),(715,103366240837765),(765,140754200363224),(775,59488003708292296752517968932548952088),(778,9187577525978253492276),(799,945824880326280696910311858207),(830,9002875889268602437684),(833,12212221990245149016098),(844,115154538272371761660862534),(849,156337196041077045768008621515713724224653884469573381178414833689),(858,7707952025528349268896646261604412),(869,9445872513898734067869),(871,16510279719),(878,9445872495206029926560),(1144,7158066367861378654345),(1146,115457138711705835902058558),(1148,103367511432038939215175702),(1150,7416464905029660328073),(1154,2810185),(1155,38884564075933958272548142594678603927),(1158,9187298251122162434073),(1163,2596462903820604222816333502840863),(1166,4237479187377414084677175930313074889930276924),(1169,619044982046580322895316058176),(1171,972864940955320456),(1172,119307280253000),(1173,119305065267224),(1177,2810197),(1179,1116981226327506974),(1183,1148557009576755388),(1185,517270407864938024942205726001190532849756),(1189,3465559),(1190,19608344260406572067310777442180055062),(1191,17114259606),(1192,963857191877664901),(1193,8596867351469420511256),(1194,824242304759873560),(1195,684629615188557848),(1200,9445881522748867313852),(1203,1153058409979510985),(1204,7379386762146062336052),(1206,7281672281235861884105234573738052),(1207,136905640345652),(1212,21103644591356310488466181658163560479),(1214,140754200461527),(1216,1153058410180837559),(1218,7859186773244654035078),(1223,810736453880905780),(1225,3088725),(1228,2941285),(1241,7158160948401825570948),(1246,869298093920936096),(1247,7158066370060871704710),(1249,16510279703),(1250,534850852651880862274746032281),(1252,73753035317191154666643620),(1259,9335106447525834768546),(1263,792320315380849830560279035933),(1264,4949487369052017385115465068814470),(1266,5030515481875813138333954353061913),(1267,1107969081283624984),(1268,107598678045244540498509877),(1271,515041091276034264519015923728),(1273,5192920853161189796119410466488524),(1274,1148555905367113890),(1277,2721006734310974264158116904353992429816946708),(1280,8412616116498780954676),(1283,2576175538828984902831325090914324),(1286,134153036537989),(1288,1526538430964203020983721344593799797105249003290277126164),(1289,12886392857),(1290,4949479930229144054414502172786713),(1295,67102024537136867916021790),(1297,3367241),(1298,117660629778485),(1299,116561118134325),(1307,125732639067887431091535894),(1311,8633945525140149616802),(1313,189339822853647458417793871103259750960794618104004672),(1314,1153058410315186357),(1319,135252212441241),(1322,316950433490317721422740758557),(1331,16711606438),(1333,37887054807484913966684463877904039944),(1337,9445786914167115235473),(1340,102763306745121808962527257),(1345,812122821762932697843678453768),(1348,2765555134011783763604797614617075202924994585),(1350,841837009925962532695685963796),(1353,7969898772232433442952),(1354,17613853160286055090968586459025743899),(1358,614087781132864643172786536584),(1362,2720952275671845683979394607304768292087398452),(1363,40546078795684650818091780960240050240),(1364,16711606422),(1368,1153061709118619807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s118094 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a036c5cf00d9 0x24ac20683eb0206 0x100445d839501fe 0x101c20788ad0056) (w 0x17fc32b861c80b7 0x1d4c3b280d900ef 0x1f5c382828f084a 0x8c02d80c108fe)) (q (w 0x22ec1ca802b0b4a 0xbc0028275115a 0xfac20784070802 0xb32001c00d0006) (w 0x124a002c66f054a 0x443d387630e62 0x187407883f70ec2 0x12fc21287ab0826))) (q (q (w 0x70410783cb0f52 0x1e942f4825f0076 0x17fc32985c30b3a 0xf02006c0050f72) (w 0x1eac25f87a909e2 0x34011c5930bce 0xa8c14b8a3f0f2a 0x2ac126824b050a)) (q (w 0x170c3d980050f72 0xa8c25f8794801b 0x1e5c0c482cb050a 0x59a015c59d0136) (w 0x1ca43da84990cea 0x1e9c3a9848d03aa 0x83c1fb87650f5e 0x97c209861d0382)))) (q (q (q (w 0xa8c51f8795084a 0x170c2ce87b3050a 0x128a017c5ff0ca6 0x1db439284990a26) (w 0x1ebc249848d0e5e 0x1ecc3d283a1060e 0x7ea02dc0290b2e 0xebc3da84250cea)) (q (w 0x126c24e857f0a26 0x1d3c3b187030e4e 0x1e9c1fb82e30bd6 0x44017824700b6) (w 0xac3d580f701e2 0x16f42df87ad0f52 0x170c329800d0b0e 0x167406a87a50bd2))) (q (q (w 0x712006c0050f72 0x112c233844512a2 0x1ed40c5864d049a 0xa8451f8221041e) (w 0xb4416687790312 0x199c2f0855514e6 0x1e9410a800d0f76 0x1cc428a400d8f66)) (q (w 0xfdc3b087a70ec6 0x10943d584130c3a 0x443d787a90056 0x97c01d81c1130a) (w 0xa8c51f82430f2a 0x167406a87a5050a 0x17fc32985c3013e 0xbe3d980050f72))))) (q (q (q (q (w 0x4402dc03b04bd 0xbc124802500ff 0x125a017c09f0f4a 0x14cc10987b5147e) (w 0x1d8c398816d0a62 0x1234170849b0e4e 0xeac3d387ad153a 0xc43cb8441079e)) (q (w 0x26140798037007a 0x1ebc3d5802b0f52 0x164c2f285e704b6 0x167406a87a50bd2) (w 0x143dc86530b86 0xec425140838f66 0x1e941d083070f5e 0xee204ac7ad0f66))) (q (q (w 0xfdc17185eb1326 0x1e5421280950f4e 0x4406580270036 0x1ea401587ab01ee) (w 0x16f42df82450f5a 0x170c3298083005e 0x167406a87a50bd2 0x27c05480050f72)) (q (w 0x83c225864c805f 0xec0c48a3f01f2 0x17842aa82d1059a 0x27c01787bb0cce) (w 0x363d98215001a 0x982017c2150009 0xa1415187950046 0x170c055824d0496)))) (q (q (q (w 0x1ea40df89848047 0x28fc3ca80fd04ba 0x2a43d987a50546 0x1de411087b48107) (w 0xb340ca8675012b 0x20c04bc2150596 0x8c13085e70f56 0xbc3dc86530206)) (q (w 0x360068955001a 0xa8c51f84850f29 0x42011c7b3050a 0xc92053c0f701e2) (w 0xf143d382e105fa 0x1eac3d480b18806 0x179c20f84250f5e 0x1e542c385930bca))) (q (q (w 0xa1415180230c3a 0x1d4c3b285ff012e 0x1d5c39086f70ea2 0x16741f586530bd6) (w 0x170c10a80050f72 0x1ee40118096816f 0x3160068215000a 0x1e9c258806d0f59)) (q (w 0x186c20183bb0a22 0xac14282430f52 0x179c3d787ab012e 0x3142c385910bca) (w 0x1db43b2872f016e 0x17ac3a8874d0ea6 0xfac2e186530bfe 0x1ee42ce80d5001a)))))) (q (q (q (q (q (w 0xb32002c215000a 0xae3338447147e 0x1eac3d480830161 0x179c20f84250f5e) (w 0x1e542c385930bca 0xa1415180230c3a 0x1d443a987650bfe 0x17ac3ab87210dee)) (q (w 0x170c2ce83eb0ca6 0x1401787b9012e 0x1e7c006802b0f76 0x9dc13587b30f42) (w 0x7640e881d7042a 0x16001803f039a 0x219c17e84fb10c1 0x172c29981d5129a))) (q (q (w 0x28540568a10801b 0xfc41ca800d10d2 0x3614285b510be 0x1304005807906ed) (w 0x79c0e484ed0986 0x116c23882b30696 0x1424218842d084e 0x35401d800d10c6)) (q (w 0x21d42fb886d10be 0x21bc33488730cc6 0x19f42ed85f50ce2 0x16d405587a10472) (w 0x8e2ed825f0792 0x1234434804d154d 0x1d943a987290932 0x168c289861b154a)))) (q (q (q (w 0x44071802910ce 0x8c43280f701e2 0x194442f82390cfa 0x21cc2ff867110de) (w 0x17d433188750cd2 0x8e14285b50bb6 0xec006898510c5 0x1e8412f885f01aa)) (q (w 0x21d433488730bee 0x8843c080230cc6 0x176c2fa867110de 0x73400288710b6a) (w 0xc01f81d103b2 0x219c2e481d4801b 0x218402684fb10d2 0x1d8c34d810507f2))) (q (q (w 0x10940bb861d0ec2 0x218c06585a50f8a 0x3d44c280110fc2 0x27c006886501ee) (w 0x75c14280230152 0x3540e681d903a2 0x19442fb885f0f42 0x21d433488730bfe)) (q (w 0x21bc11087810cc6 0x16d42ed85f50ce2 0xc01f800510e2 0x92c04f807e801b) (w 0x16d442f800d141a 0x3600288710bb6 0x284443485331485 0x1f1405685cb072a))))) (q (q (q (q (w 0x8e2ed825f0562 0x172c29982fd1299 0x21a40e08092805f 0x21cc1cf82ad005e) (w 0x172c051886f0046 0x35401f81cd03b2 0x21841f580030f42 0x101443183950816)) (q (w 0x21c400683ff10ca 0x275a011c285000a 0x8844f7407180e2 0x1934437845f08c6) (w 0x173c107820d0146 0x176c10a88690392 0x101443183ff10ca 0x27d432340798cc6))) (q (q (w 0x17403c81c10982 0x73411c867d0156 0x16d400187a1007e 0x176c3318a450816) (w 0x193202ec00510e2 0x6c22980790982 0x17404f801101f2 0x1e8401f81cd0076)) (q (w 0x341ff885f0006 0x21c42ed8663148a 0x21c42ed825f000a 0xf407d405d800a) (w 0xbc00888690076 0x2834125886f013e 0x21d42e580230146 0x218c430839500ba)))) (q (q (q (w 0xffc202840b10ca 0x21c42da800d07d6 0x7340ec87a110be 0x3540028003007e) (w 0x1cd44a588f8801b 0x1e5c3d4860f0882 0x101449585c905fa 0x1ebc0c487ab07d6)) (q (w 0xb444be85f5148a 0x19cc53385db0382 0x1ecc3db8a3f0b6a 0x3e40c481708047) (w 0xd0c1b680a5026e 0xc4c2df898505e6 0xba416488ad0622 0xec12d81c1041a))) (q (q (w 0x6ca02ec8890792 0x1e612683c305de 0x168c24689990935 0x14c446382e102da) (w 0xc41098907153a 0x1e44c28037007a 0x2a244568451113a 0x17943f9895111a2)) (q (w 0x97c4f285870b26 0x23ac3eb8a3f00ba 0xa8c15288dd1112 0x35401182a1052e) (w 0x2602018c5cb0792 0x1a6201bc5b50ce6 0xe3417d85690a22 0xd642818943153a))))))) (q (q (q (q (q (q (w 0x231c0ea88e50cea 0x934071801d0052 0x83c46e82a1050a 0x10942d288d10b92) (w 0xa9447582a30fae 0x7bc1a88a9480f3 0x52c0a2853b0afe 0x1aa438284bb0972)) (q (w 0x1d8c37687530e62 0x1d843b4876505f6 0x236c10a891d0742 0x2064443888911ba) (w 0x1fe21285a50b92 0x49c2bf853d096d 0x5141d981f106a6 0x1c0c351861f0296))) (q (q (w 0x1d8c3b286a70e6e 0x1a8434d87530e42 0x22741fc81050d3a 0x1e4013801b00fe) (w 0x8542d280ad084a 0xa140e681d903ae 0x17fc40c888711b6 0x83c10182a511d6)) (q (w 0x172415187d702ee 0x179c12f81c111a2 0xa41e1401b806e 0x33c1cd8079849a) (w 0x6e01b801b115a 0x1d4c28887290931 0x24741c687650ad2 0x239433a83590a06)))) (q (q (q (w 0x22b40ea848d084a 0x166c2de85bf118e 0x83c46885c90036 0x97c3f980110382) (w 0x179c07b80f501e2 0x1f5c0188a3f1176 0xdc46e888911d6 0xa9414281d903a2)) (q (w 0x3401182a10546 0x8540e6800501aa 0xc4200dc003007e 0x100c44e8457007a) (w 0x1fcc4688a89115a 0x27942c385930bca 0xf242e5805d04be 0x1f5c44482a1052e))) (q (q (w 0xc646e8a3f0546 0x144423c856911c9 0x187430f82d10caa 0x1a743a987650d6a) (w 0x16940568425020a 0x1fcc456820f02ee 0x179c07a83fb04be 0x28fc2ff80311176)) (q (w 0x35446e88eb0fae 0xfac15182a5050a 0x1e4411088e68063 0x226c05682d6807b) (w 0x1e0a03fc5a50faa 0xe5403f8221005e 0x233c110878a80ff 0x1e1411088aa8107))))) (q (q (q (q (w 0x1fc12888b88127 0x13dc01e80830126 0x27c0e0824d0016 0x6240ca80f9147e) (w 0x2914168803b0a1a 0x176c1ff84050816 0xc42da867314ce 0xa8c011801b07d6)) (q (w 0x7640eb8215054a 0x14001803f039a 0x239200dc00d01aa 0x65433a878f0442) (w 0x8e10a82cb059a 0x6c01186730599 0x14001803f042a 0x112c45d401b801a))) (q (q (w 0x28fc107805d0c9a 0xb340c782970542 0x199c2f0855505a2 0xc63db88dd11da) (w 0x27c27b800b0499 0x65401580f90266 0xb4401d850d0312 0xdc1ff8405148a)) (q (w 0x16d43398a670bb6 0x854006801b0062 0x360028003007e 0x21c200dc395073d) (w 0xae00680051552 0x2b41f883950351 0x22b44c282f28063 0xb42018c8890062)))) (q (q (q (w 0x239406b8675126e 0x1694212801b03e6 0xfd41ce88ad015a 0x22ec018889d0622) (w 0x179c0df820f11a2 0x9742c385930bca 0x28fc47587d704c2 0xa1415282a30542)) (q (w 0x6e44488dd0f6e 0x15fc350831b0935 0x5dc2d48143020a 0x85400d80228063) (w 0x1e2200dc94f11da 0x6a011c8c50442 0xfc006802b1552 0x1e82006c0050006))) (q (q (w 0x9a442b401b9426 0x624168402b8f6e 0x1ebc1b087ac80bb 0x1fe1ca854b09ee) (w 0x169403f8a730129 0xfac202892b0f52 0x1ee42e985f50be6 0x1743cb80db054a)) (q (w 0x25f43d582150f66 0xd9a03fc5b50ce6 0x1eb417e806d05aa 0x174c27e84f70f4e) (w 0x2462e980908127 0x1ea417e83950ae1 0x17ec1f584051256 0xafc04887b50126)))))) (q (q (q (q (q (w 0x17542eb87bb0f5e 0x1743cb80db00fe 0x1eac10a82a50f72 0xb342da867312fa) (w 0x1fe33982150f3e 0x1c0c06b81770369 0x1740568a790fbe 0xa9415188590f86)) (q (w 0x102c4248847059a 0x8542fa83eb080a 0x2152048c6730b6a 0x13ec27e884d03aa) (w 0x1743ef81e5108e 0x19cc14282a30f86 0x175c427885b0b82 0xe142f6823710b2))) (q (q (w 0x243404882cd0baa 0xac339807f04d2 0x734002800d0036 0x8540eb81d103b2) (w 0x160018239007e 0xb8c3978a230649 0x1eb43d482fd00da 0x13dc1f584051256)) (q (w 0x29142fa87af0f56 0x1ed4338854b12fa 0x75c0ec821f039a 0x9d43db85db0b6a) (w 0x9cc00182670f3e 0x16a44b6400d800a 0xbf4246806d05c6 0x152c27b87af0f5a)))) (q (q (q (w 0x13c3d6401b89a2 0x1ebc15884ed0f2a 0x35403e802f0f72 0x172c15b844104c2) (w 0x1e5c1ca84d10bb6 0x5940ac82c48057 0x1ba438983cd07a6 0x1aec35e87530e82)) (q (w 0x77c094809c807f 0x1c7c33d86c90002 0x1bec37e83ad0e96 0x146c2a9833b0642) (w 0x187430d84230842 0x1a5c25c85810af2 0x1bb43af86ef0e6e 0x1c5438b876d0e42))) (q (q (w 0xf4c29a85370e1a 0x173c2d28395129a 0x3544a7400185fa 0x77402380450002) (w 0x1ebc2e782fd007e 0xe543cc87b10f46 0x632f82850f52 0x10943ca846f0539)) (q (w 0x427687ad09ba 0x169426885db0f66 0x3e2000c65f0f52 0x2ec130803f80b6) (w 0x15d40af88f8808b 0xb1430e814502c6 0x1b9c38787650d4e 0x1c0c38287630ea6))))) (q (q (q (q (w 0x1e540bd8425151a 0x67c12680a9008a 0x1ee42d2865f0002 0x1ed401587bb00e2) (w 0xf2400687b30036 0xe5449583eb148a 0x16d42fa84050f52 0x1edc133879f0bb6)) (q (w 0x9cc3cb828504ea 0x176c3678003000a 0x9d43db82670f3e 0x6001800504e6) (w 0x173c2d4825706c1 0x1ebc3d681b70396 0x176c2a584f70036 0x1eba015c39509a2))) (q (q (w 0x97c06a802f0382 0x275c03882610f76 0x169414a40458f66 0x1ebc4e1802e808f) (w 0x17fc02387ad09da 0x197c1ca84d10bb6 0x83c26081c8809f 0x3cc229825f0c9a)) (q (w 0x16e3cf89570f76 0x1344022804f0f71 0x16d42fa83eb148a 0x17614283950bb6) (w 0x2784126822d0f29 0x1743d787b9033e 0x3cc0db802f008a 0x16c4f3825f01aa)))) (q (q (q (w 0x1ecc3d282850002 0xac3da839509a2 0xfac49584050f52 0x16d42ed8a450bea) (w 0x9d43db82670f3e 0x600282730006 0x14cc25d80bd0c81 0x162022c5cb05fa)) (q (w 0x784091825f0076 0x1143d784ed0366 0x1e9415b84410cb6 0x28342ed8a4509a2) (w 0x1e5c2da824b0492 0x12941af852a80b3 0x1eec4b0893f03fe 0x176c52287b300b2))) (q (q (w 0x1662da82490f6a 0x354146815d0f5d 0x110403e804f008a 0x176c2da87a5056e) (w 0x11632f839509a2 0x1eec4a7809f007d 0x1643dc8045007f 0x1ea41f58a450792)) (q (w 0x1ed42ed85f5080a 0x16d41258249033e 0x17f436540458f2e 0xbdc3dc8049086e) (w 0x172c220865b00fa 0x35404f80d1007e 0x1140db81cf04c6 0x13441e4800d0f2e)))))))) (q (q (q (q (q (q (q (w 0x1ea401587b5072a 0x17d41f5892b080a 0x67c50685db148a 0x1e7c000824b0492) (w 0x9cc3db85b504ce 0xae001800504ea 0xfe07780f30021 0x2834015804584c2)) (q (w 0x176c2da87a50002 0x99c3cf82750f6e 0x600282730006 0x1ebc268823512a5) (w 0x1e9c495804d0bee 0x19a43dc86630f76 0xae3db86710f6a 0xefa027c3ed11f1))) (q (q (w 0x17dc126800b094e 0x1ea420280cd0862 0x3540bd8795009e 0x16d41428261058a) (w 0xadc2e583c90bb6 0x2e3dd87970882 0xf3417b83190769 0x1c041ca83ed0b4a)) (q (w 0x1d4c388876b0eda 0x5ec4ef40598ee2 0x1643d480cd0f2a 0x924125819f0152) (w 0x1d4c37287110016 0x18fc3b587710eda 0x16d43cb82b70882 0x1eec2ff85cb0bb6)))) (q (q (q (w 0x67c02387ac8017 0x281c054824d01c6 0xbc3d789e10f2a 0x354079803f036e) (w 0xe541f689e704be 0x176c2da87b30f4a 0x16614285ff0f3e 0x1d8418b8763146d)) (q (w 0xe4c03b815105fe 0xf0c20f85a30a26 0x38c01485090f5a 0x3cc01f8985049a) (w 0x172c2da87a501aa 0x261417a40298bfe 0x16d43d280f30052 0x54418e82fe8053))) (q (q (w 0x1eb420f85a30a26 0x934071819f0a12 0x3cc01f8029130a 0x1643d484051552) (w 0x1e7c2da87a5050a 0x112014c7bb0bfe 0x139c0058029141a 0x19c43dc87b50056)) (q (w 0x432886630cd2 0x1edc2ed85b50f4a 0xc133879f04ea 0x6006800504e6) (w 0x1e5431e817b00a1 0x1ebc06585330b92 0x2e15b823d01c6 0x1b9c3ca817b0589))))) (q (q (q (q (w 0x1d8412687630196 0x1694023861b033e 0x1e2014c5130b6a 0xa43d4839b130a) (w 0x3c4008800b0f5a 0x1e94142826101ee 0x16d42ed85f709a2 0x1eec3cb82b70bfe)) (q (w 0x283405382608017 0xffc32887a50016 0x19a43dc86630bb6 0x16d44be86710f6a) (w 0x2c07a82608017 0x43d5897d0056 0x1e7c2da85db001a 0x9d413982670f6e))) (q (q (w 0x5f2000c003000a 0x27ec406400384a6 0xfbc21284d109c2 0x2a4064880901fa) (w 0x160ce8199049a 0x203440484e1097d 0x17fc00285bd0b7e 0xa8c40e87bf0ca6)) (q (w 0x15544108285054a 0x16001880b0336 0x14124858704bd 0xda002c19b0332) (w 0x16002881b081e 0x19427d81d51019 0x19cc2fd8805100e 0x175441085c1081e)))) (q (q (q (w 0x13dc036880c8017 0x281c3b188170e62 0x2c1e383ed0e06 0x2842d28395084a) (w 0x20743df88091042 0x32440585d50bae 0xa1415282a30152 0x17d42fd81d9039a)) (q (w 0x234124824d12fa 0x206c2da840f0ce6 0x8e400287ff04d6 0x1600088030332) (w 0x9a440d8a670ffd 0x66c002879b04ee 0x19a415940058002 0x92412685f50182))) (q (q (w 0x1ffc2da840f0bb6 0x9cc133881b0f36 0x7ac00282c304ea 0x600081e30332) (w 0xf02002c5a10249 0x20b420380c7085e 0x20fc32c8441000a 0x1f7412f85930bc2)) (q (w 0x139406a80e51366 0x894103883904ba 0xaa414d81ed05a2 0x9d44c788250cde) (w 0x413888371052 0x39404d87dc8017 0x81c12e800d81aa 0x12fc3e082d10532)))))) (q (q (q (q (q (w 0xa62ce8285106e 0x10e429182eb0955 0x271424484870832 0x20c4206838d0922) (w 0x138441588391066 0x134427484e509b2 0x9c44148275131e 0x3a4130402b8002)) (q (w 0x7e411281ed0102 0x193410589f4806f 0x143ee843b054e 0x197413080d501ca) (w 0xb440fc80371072 0x20940158029107e 0x20f441b8275131e 0xe9c13880010016))) (q (q (w 0x362ce800c800b 0xfe272802b84c2 0x19d43338839107e 0x20f413a8825000a) (w 0x1613880010016 0xefc1f9841f0825 0x48447e801f1056 0x20a406f89b3018e)) (q (w 0x2e409a40458b8e 0x46c02cc11f0712 0x20a4022c04500b7 0xce202ec82d080e) (w 0x272417781fd0362 0x20cc418838d0922 0x1364270882b1072 0x19626884e909ca)))) (q (q (q (w 0x484478806b0461 0x1b606f89b3018e 0x16a008c0330021 0xb440fc803700da) (w 0x20dc414805d107e 0x1b64168407050a 0x1b43338045107d 0x14416840700ca)) (q (w 0x20a413a898f104a 0x4005883d050a 0x1034415400584e2 0x12ec4df82fd0236) (w 0x1db429981bf0e5e 0x1d3441c81b70532 0x17ac33a825d0f82 0xfbc014800d097e))) (q (q (w 0x171c14288371052 0x136402e86530b3a 0x17842f2883f1066 0x2094005883d000a) (w 0x41388275131e 0xa6c0f64005850a 0xbec176400b8552 0x1dbc21d83cd0c76)) (q (w 0xe343b184870e1e 0x20e44198761081a 0x139426c861d1056 0xa421284d109d2) (w 0x2c41e86530bfe 0x209403582990f82 0x9c441b8275131e 0x161c2e382850002))))) (q (q (q (q (w 0xfbc002859b0b16 0xfc41c4029872a 0xa43378675107a 0x413a8271104a) (w 0x1a2014c0050b0e 0xdc4d982310716 0x984222803b03f2 0x19242aa806b05a2)) (q (w 0x16242c386671562 0x20c4270805c8077 0x20b414885bb107a 0x1401d883f0052) (w 0x20a413a898f104a 0xa140008271106e 0xa6037882e800b 0x160008271000a))) (q (q (w 0x9d44c782cf1049 0xee002800104e2 0x4608f83890021 0x20f4333802b107d) (w 0x19d441c84e50cde 0x9c413a88250076 0x1244258402b8002 0x144c418803f8b76)) (q (w 0x107c419813b0a22 0xefc1bf83cf0442 0x14c00f882b0efa 0x1104090801d00aa) (w 0x3944d987dd018e 0x16742e3882901aa 0x101c02d804589ca 0x20e441f802b105a)))) (q (q (q (w 0x19bc33a8667107a 0x263c412803b0ca2 0x4138882904ea 0xb3c337883c8057) (w 0x362f0883f001a 0xe421d8441143d 0x1dc410381c90c76 0x14cc3a982cb04ba)) (q (w 0x20f441c87510bfe 0x194433786750bd6 0x16841f7800d059e 0x20cc2f0883f0b8e) (w 0xfcc020400d8bca 0x23f43be89690442 0x47c05c804311e2 0x20f441c80450236))) (q (q (w 0xb3c328866f0cea 0x1364006882d080e 0x17842f2883f1066 0x9d44c788250056) (w 0x1400082711052 0x1600082710052 0xde42b086370ab9 0x1cc31284890a22)) (q (w 0x9041d981a1083e 0x1b4438087390d5e 0x1c34388876d0ea6 0x172c1ca85ad11f2) (w 0xce2006c0b30882 0x13fc54e834b06d2 0x237449184b10852 0x1ca014c8eb1112))))))) (q (q (q (q (q (q (w 0x74c0d0808b00c6 0x1a541eb82410602 0x1bb438986b10da6 0x1cfc3a184150e82) (w 0xde41b5855d08aa 0x144431184830912 0xf2446885330052 0x172c31883950b5a)) (q (w 0x1b740bc80b30882 0x239400683ed113a 0x9b443882ab0fae 0x441d87f3050a) (w 0x23ac46d88871032 0x23ac035800a801b 0x9b4438819311ba 0xae00280011076))) (q (q (w 0x16b401dc0b31519 0x7840f382b4808b 0x23e4499804480b7 0x8a41a3405d872a) (w 0xe3447e8489090e 0x1f5c02e83ed113a 0x64c44488dd08b2 0xe9c06f80d50792)) (q (w 0x1fcc22085cb0c62 0xa62032c61301ca 0x1be46e806d80d6 0xf5c11882fb1525) (w 0x48438781f9004e 0x1d8447e876305a2 0x109452a861d113a 0x195403787d700b6)))) (q (q (q (w 0x3540c9806511ca 0x16b444489b301be 0x11042e583951076 0x184c14280e50fe6) (w 0x1b43eb406f8bfe 0xac03783eb00ba 0x9b4438819311ba 0x172c06a80011076)) (q (w 0x1407287f30882 0x9b44388193059e 0xae00280011076 0x1a4324838b0889) (w 0xdc03589f50462 0x23b416782d103f2 0x21c40c988dd0056 0x394000883b04da))) (q (q (w 0x1444489b301d2 0x146c29c89788057 0x23d431d84230842 0x1d7c3b886b50c36) (w 0x1c34388876d0ea6 0x194440c888711b6 0x23ac2ff867511ca 0x17633388ed0cde)) (q (w 0x146c28c85391529 0x5e42b0855f028a 0x1e3c39d86a90442 0xe3c26887630dda) (w 0x1d843b482c106f2 0x1ad448b8333066a 0x4840598425004e 0xbec4e288fd0fae))))) (q (q (q (q (w 0x13c1eb83eb113a 0x221c46d805d07a2 0x37c06a81931032 0xe542d688891366) (w 0x239433788eb0ca2 0x23b422085cb0cea 0x1a607287f30cce 0x107c3b68701078d)) (q (w 0x6402781550e1a 0x3544e28121113a 0x222407489bf1366 0x23d40ad808a80db) (w 0x8841bf804b010e 0x1d4c3c7868f0ee2 0x1c4402f80670eda 0x11b447c81550e1a))) (q (q (w 0x26fc03683eb1252 0xa14149823f0fae 0x23b42e5844100d2 0x19d433388eb11ca) (w 0x16b401586510cde 0x20ec13688710326 0x26cc07480d50002 0x1407287f31112)) (q (w 0x6940d385648057 0x1adc30f81dd0a22 0x131a02fc5a70ebe 0x105a033c9f30922) (w 0x2a540a380630732 0x147c28e80730582 0x1d4c3b286a70c3e 0x1aac38c81dd0d76)))) (q (q (q (w 0x17c463876d034a 0x6dc03384d109d6 0xb4410a81a304be 0xe0c243836d06e6) (w 0x206444388dd11b6 0xa4c2d3826d10e2 0xd943eb81791076 0x447585ff0882)) (q (w 0x234401f88c680bf 0x4ec29985110a26 0x139c110837f050e 0x239433a805e807f) (w 0x21c42e58441007e 0x20ec47585a704da 0xdc118403f8002 0x1ac16782d103f2))) (q (q (w 0xd2c01f88ed0cce 0x10bc218842d084e 0x22743c783bf083e 0x7402a8053003e) (w 0x101c06381210086 0x1fcc009802b115a 0x35407280e91366 0x21c40c9888911ba)) (q (w 0x14000883b04da 0xae01a82d0803b 0x234200ec01d04c1 0x9740e083cd05fa) (w 0x2374142829900ba 0x23b422083950b96 0x73c04540358cce 0x190c25b830100c6)))))) (q (q (q (q (q (w 0x1dcc34a872f07ae 0x1d04376876d0e26 0x1cfc3a18739082a 0xde41b5855d0696) (w 0x144431184830912 0x34014857d0b02 0x1b740908025004e 0x222446e88db11fa)) (q (w 0x21c40c98819110e 0x4c000883b04da 0x135c47583950882 0x5e446888e50a66) (w 0x2414193400d8fe6 0xbf4027837f0096 0x135c006889d07da 0x89411188e50f1e))) (q (q (w 0x21c446e88eb0016 0x2344000883b04da 0x3610a87f30882 0x7cc118823b1139) (w 0x184c032842500b6 0x161c3eb80b3001a 0x23b42e085910b1e 0x3542f288d10bc2)) (q (w 0x22244d980df01ca 0x64c16782d103f2 0xe9c00e826d10e2 0x4002883b0b5a) (w 0x10c0a6878e801b 0x135c32a83ed05fa 0x239444e81210446 0x27144df829911d6)))) (q (q (q (w 0x237400682ab08b2 0x23442f088ed1112 0x85416780e90bca 0x9b4438819305a2) (w 0x7400280011076 0x48400f83c2801b 0x4e2c98587018e 0xa4c11f806d0fad)) (q (w 0x19bc03488eb050a 0x4c45685ad001a 0x3944d987f30882 0x9b443881931112) (w 0x23b42e080011076 0x36002801d0bc2 0x34c00481c904b9 0xe9c01588dd0532))) (q (q (w 0x2402c88ac8013 0x742f28889059e 0x64c006811b0712 0x441d826d10e2) (w 0x16c0e44009800a 0x9740088033016a 0x722008c11f0236 0x4412e89bd0066)) (q (w 0x3408f80090cde 0x9b443881931112 0x742f280011076 0x12c5414009800a) (w 0x89411188e50f1e 0x1f5c01d88ea801b 0x1c0400682990016 0xb44386876d0dde))))) (q (q (q (q (w 0x237406a83d3059e 0x234417e84db0b82 0x361ca85ad0bca 0x1cc41e68635011d) (w 0x295438187630e1e 0x1f5c47585ff008a 0xbf446e82990016 0x3401582cf072a)) (q (w 0x136c2f088ed0b82 0x18ea005c5e511a2 0x1c4422087530ee2 0x35407283d30fe6) (w 0x97400387f2801b 0x1e46e80350532 0x1fcc3b884410c75 0xe439981730ea6))) (q (q (w 0x6dc4de81c90976 0x3400388d104ba 0x17fc2998a550fae 0x19d423088eb11ca) (w 0xe5400586510cde 0x22b426d82fd0b5a 0x241f584071252 0x17842f288ed11a2)) (q (w 0x21c40c9801d0b82 0x14000883b04da 0x1522002c00500ea 0x1ec227820f0982) (w 0x1e12f86490c8e 0xfb42e782fd14d5 0x1c41f40099056 0xa3c21280890017)))) (q (q (q (w 0x1f743e0896f105a 0x17ec0008825106e 0x17d42d9859b0b12 0xf6c434400d8bb6) (w 0x74411082bd10de 0x1f143c0887310ce 0x341368a27011a 0x6340c380d501d2)) (q (w 0x166c2fd81930322 0x17d42d985b10b5e 0x36002840f0bb6 0x2343c0822110dd) (w 0x34130401184da 0x18fa006c0050bb6 0x172c15b85ff00a2 0x20f441f8061051e))) (q (q (w 0x4441287dd0f82 0x194433186690ce2 0x6340c88193001a 0x140008175030e) (w 0xfb40e98360801b 0x20cc41585cf0012 0x20c426883db09fa 0xae2008c3950002)) (q (w 0x16244198501000e 0x20dc2fd84d10b36 0x16c441885af107a 0x176c2fa85b3105a) (w 0x20e410f8005081e 0x1f400540078002 0x1c27a882b07da 0x39407487dd0022))))))))) (q (q (q (q (q (q (w 0x166c2c4800d01aa 0x16bc41e88370bf6 0x16cc41683950b62 0x1420785db0bea) (w 0x441282610002 0x2182003c0050bb6 0xf6c27e88690292 0xf52005c26d09a2)) (q (w 0xa4c1c7886107da 0x2fc01087c50132 0x461ca80530242 0xfb4009c29307a9) (w 0x15c4df88610f8a 0x46c08f82630066 0x8843c080111366 0xe5410a800b10de))) (q (q (w 0x23442f887310ce 0x34003826d144e 0x16c42d7859b0bf6 0x103c2ed85f50b66) (w 0x65c4694007800a 0xb40dc400b913e 0xf6c27e800b0142 0xb0c268840f0a9e)) (q (w 0x173c0ea81b88017 0x20c01e80230266 0x418a84f50476 0x17d42d985b10b5e) (w 0x73420785fb09a2 0x23410a82d3050a 0x195402340118586 0x854168401d8bfe)))) (q (q (q (w 0xb0c011c08d003f 0x1e0068005000e 0x10940448a4f0fb9 0x176c20887c1051e) (w 0x46a012c5a51052 0x22405487dd01ca 0xe541478425140e 0x1f43ee40278b4a)) (q (w 0xcfa014c0d501ca 0x16944188a010a26 0x20ca015c82b09ce 0xdfc015823d0082) (w 0x2d402188f10efa 0x1f04014811b023e 0x20ac1f684e7004e 0x20fc41c821f004a))) (q (q (w 0x44128829107a 0x19cc328800d081e 0x1c33886690cc6 0x26ca012c395000a) (w 0x47c09080990042 0x1a0a010c057071e 0x17fc02381c30512 0x47c05a88f0804f)) (q (w 0x21a401780d50236 0x1f140138867047a 0x8443083ed14aa 0x85c110821b0f02) (w 0x7440ec81cd0bfe 0x21cc43a886f042a 0x217c400885d10d6 0xe54012826d011a))))) (q (q (q (q (w 0x19cc328800d081e 0x1c33886690cc6 0x8d44184025800a 0x402684fb1066) (w 0x2e4478402789a2 0x394493811b0053 0x1241bf87dd0efa 0x20a439d876f0ac2)) (q (w 0x55400c89b28057 0x1f04061811b0242 0x1864142828f083e 0xac3b187610c36) (w 0x20b441485a30a26 0x14c10240198bfe 0x31c2208121050e 0x20a407289b30fba))) (q (q (w 0x20cc29982610b96 0x20ac00c8831047a 0x102410f84d1004e 0x20b441f88390b66) (w 0x103c0008825107a 0x19cc328800d0bb6 0x1c33886690cc6 0x5200cc025000a)) (q (w 0x3a406f89b30752 0xa408f401590be 0x8443080150236 0x8542ff82210f02) (w 0x217c439887510de 0x641368a27011a 0x198c3348671004a 0x3400386510ce6)))) (q (q (q (w 0x212003c005081e 0x4417800d8bb6 0x289200ac007000a 0x1c0028015001a) (w 0x64c3398022800f 0x1600280070586 0x1e41d826b1045 0x1c138826510ad)) (q (w 0x3633982d0800f 0x263c4128673003d 0x1c4118267011a 0x3200ac001000a) (w 0x23442082150326 0x1c00a826d04ca 0x20ea002c001000a 0x1eda003c79d04ee))) (q (q (w 0x1e003827104de 0x20ca006c40b12cd 0x17cc2a584f70012 0x344158a7912de) (w 0x20e434d87630e06 0x2bc06b8221020a 0x63c3ee877d0f82 0x75c0ba8189032a)) (q (w 0x9cc4128673001e 0x413488230bb6 0x7c007400987e2 0x1e7413988250ce6) (w 0x240008005000e 0x208c2ed82f1105a 0x9cc412867304d2 0x400280070f3a)))))) (q (q (q (q (w 0x29ac17d83e68013 0xfe4018816f01aa 0xf6c4158a011066 0x2bc1108839001a) (w 0x63c3ee877d0f82 0x7440eb8189032a 0xbc4416800f03b2 0x19cc13488230bb6)) (q (w 0x20c41ff8273104a 0x16342d882d10002 0x19cc004882f0c2a 0x9cc0078825042a) (w 0x400280070f3a 0x73400d85f28013 0x343d383ed002e 0x1e7c2ed82f10f52))) (q (q (w 0x9b43d0867304ca 0x241378001000e 0x4c3d6400f800a 0x3c2d785b10f72) (w 0x1e5400687a707da 0x5c0ca818f012a 0xbc43d483950b5a 0x19cc132879f0bb6)) (q (w 0x4003826d0f42 0xb44002800904de 0x1e843398017042a 0x9bc000800704da) (w 0x27a2007c009000a 0xb8c24681570692 0x341ed87a70f5e 0x6540c780950f2a)))) (q (q (q (w 0x1eb416885ad0ce6 0x25f42d785b10f72 0x1ea400787ab07fe 0x8540e885db05e2) (w 0x1e8400b879f0ce6 0x24136826f04ca 0x160008005000e 0x205c008801d100d)) (q (w 0x202440e880d0016 0x166c2d785b1050a 0xb4c40582f11042 0x176c2aa85fb0bea) (w 0x8540e881d90006 0x1ffc20781930ce6 0x206c40180170f36 0x9c4136826f04ca))) (w 0x4002819b0ff6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h89 h95 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s118094 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1110 85),(R u112 Z2256 112),(R u57 Z3111 57)⟩,⟨⟨(R Z348 u69 69),Z4092,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1482 85),(R u112 Z2483 112),Z3326⟩,⟨(R u28 Z568 28),Z1782,(R Z2696 u84 84),Z3707⟩,⟨Z788,(R u112 Z2042 112),(R u57 Z2927 57),Z3903⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4016,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1201 20),Z2335,Z3184⟩,⟨⟨(R u65 Z437 65),Z4113,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1537,Z2577,Z3437⟩,⟨(R Z617 u92 92),Z1839,Z2790,Z3763⟩,⟨(R u20 Z894 20),(R u121 Z2102 121),(R u57 Z2949 57),Z3925⟩⟩,⟨⟨⟨Z139,Z4050,Z139,Z139⟩,Z1313,Z2401,Z3236⟩,⟨⟨Z497,Z4141,Z497,Z497⟩,Z1573,Z2627,Z3515⟩,⟨Z685,(R u101 Z1892 101),Z2841,Z3830⟩,⟨Z980,Z2166,Z2999,Z3944⟩⟩,⟨⟨⟨Z261,Z4067,Z261,Z261⟩,(R (R (R Z1390 u89 89) u92 92) u95 95),(R u112 Z2467 112),(R u112 Z3293 112)⟩,⟨⟨Z542,Z4160,Z542,Z542⟩,Z1712,(R u20 Z2662 20),Z3582⟩,⟨Z738,(R u101 Z1941 101),Z2885,Z3874⟩,⟨(R u85 Z1060 85),Z2217,(R u121 Z3038 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1158 85),Z2265,(R u121 Z3132 121)⟩,⟨⟨Z378,Z4098,Z378,Z378⟩,Z1507,(R u112 Z2487 112),Z3339⟩,⟨Z593,Z1801,Z2700,Z3713⟩,⟨(R u112 Z813 112),(R u112 Z2051 112),(R u121 Z2931 121),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,(R u112 Z2358 112),Z3207⟩,⟨⟨Z459,Z4119,Z459,Z459⟩,Z1541,Z2586,Z3458⟩,⟨Z630,Z1844,Z2801,Z3778⟩,⟨Z908,Z2121,(R u57 Z2954 57),Z3929⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4054,(R u20 Z158 20),(R u20 Z158 20)⟩,(R (R Z1336 u89 89) u92 92),(R u112 Z2413 112),(R Z3260 u95 95)⟩,⟨⟨Z501,Z4146,Z501,Z501⟩,Z1648,Z2642,Z3524⟩,⟨Z696,(R u101 Z1901 101),Z2855,Z3840⟩,⟨(R Z985 u84 84),Z2170,(R u57 Z3010 57),Z3949⟩⟩,⟨⟨⟨Z286,Z4072,Z286,Z286⟩,(R u28 (R u20 Z1402 20) 28),(R u112 Z2471 112),(R u112 Z3302 112)⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,Z1749,(R u20 Z2667 20),Z3616⟩,⟨Z749,(R u101 Z1985 101),Z2909,Z3879⟩,⟨(R u85 Z1068 85),Z2221,Z3052,Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1171 85),Z2269,Z3155⟩,⟨⟨Z401,Z4103,Z401,Z401⟩,Z1517,(R u121 Z2516 121),Z3393⟩,⟨Z600,Z1815,Z2753,Z3719⟩,⟨(R u112 Z821 112),(R u112 Z2057 112),(R u121 Z2936 121),Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4042,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1231 u84 84),(R u112 Z2368 112),Z3211⟩,⟨⟨Z477,Z4123,Z477,Z477⟩,Z1545,Z2592,Z3464⟩,⟨(R Z665 u69 69),Z1865,Z2806,Z3786⟩,⟨(R Z930 u84 84),Z2139,(R u121 Z2974 121),Z3934⟩⟩,⟨⟨⟨Z176,Z4059,Z176,Z176⟩,(R Z1340 u92 92),(R u112 Z2417 112),Z3264⟩,⟨⟨Z507,Z4151,Z507,Z507⟩,(R (R Z1657 u92 92) u95 95),Z2647,Z3563⟩,⟨Z716,(R u37 Z1912 37),Z2861,Z3860⟩,⟨(R u28 (R u20 Z1000 20) 28),Z2193,(R u57 Z3014 57),Z3954⟩⟩,⟨⟨⟨Z305,Z4076,Z305,Z305⟩,(R u28 (R u20 Z1409 20) 28),(R u112 Z2475 112),(R u112 Z3307 112)⟩,⟨Z554,Z1753,Z2678,Z3653⟩,⟨(R Z774 u95 95),(R u101 Z1997 101),(R u57 Z2916 57),Z3883⟩,⟨(R u21 Z1080 21),Z2227,Z3092,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4011,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1194 20),(R u101 Z2304 101),Z3179⟩,⟨⟨Z405,Z4109,Z405,Z405⟩,Z1529,Z2563,Z3432⟩,⟨(R Z612 u92 92),Z1822,Z2767,Z3733⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2076 57),(R u121 (R Z2945 u89 89) 121),Z3920⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1288,Z2380,Z3221⟩,⟨⟨Z489,Z4129,Z489,Z489⟩,Z1566,Z2618,Z3509⟩,⟨Z671,Z1870,Z2814,Z3826⟩,⟨(R u20 Z943 20),Z2143,(R u121 Z2979 121),Z3938⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4063,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1367,(R u112 Z2463 112),Z3269⟩,⟨⟨Z530,Z4155,Z530,Z530⟩,(R u101 (R u65 Z1692 65) 101),(R u20 Z2656 20),Z3575⟩,⟨Z731,(R u101 Z1934 101),Z2880,Z3864⟩,⟨(R u28 (R u20 Z1007 20) 28),Z2203,(R u121 Z3028 121),Z3959⟩⟩,⟨⟨⟨Z335,Z4082,Z335,Z335⟩,(R u28 Z1417 28),(R u112 Z2479 112),Z3319⟩,⟨Z560,Z1763,Z2685,Z3663⟩,⟨Z779,Z2011,(R u57 Z2923 57),Z3895⟩,⟨(R u85 Z1104 85),Z2238,(R Z3103 u92 92),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R u112 Z2260 112),(R u57 Z3112 57)⟩,⟨⟨(R Z352 u69 69),Z4094,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1496 u89 89) u95 95),(R u112 Z2484 112),Z3328⟩,⟨(R u28 Z585 28),Z1785,(R Z2697 u84 84),Z3708⟩,⟨Z791,(R u112 Z2045 112),(R u57 Z2928 57),Z3906⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1216,Z2346,Z3204⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1538,Z2579,Z3439⟩,⟨Z619,Z1841,Z2791,Z3773⟩,⟨(R u20 Z896 20),(R u121 Z2106 121),(R u57 Z2951 57),Z3926⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,Z1331,(R u112 Z2409 112),Z3237⟩,⟨⟨Z498,Z4143,Z498,Z498⟩,Z1606,Z2630,Z3517⟩,⟨Z692,(R u101 Z1895 101),Z2842,Z3832⟩,⟨Z982,Z2167,(R u57 Z3000 57),Z3945⟩⟩,⟨⟨⟨Z262,Z4068,Z262,Z262⟩,(R (R Z1391 u89 89) u92 92),(R u112 Z2468 112),(R u112 Z3296 112)⟩,⟨⟨Z543,Z4161,Z543,Z543⟩,Z1726,(R u20 Z2663 20),Z3593⟩,⟨Z740,Z1957,Z2892,Z3875⟩,⟨(R u85 Z1061 85),Z2218,(R u121 Z3039 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1159 85),(R u112 Z2266 112),(R u121 Z3138 121)⟩,⟨⟨Z379,Z4100,Z379,Z379⟩,Z1510,Z2488,Z3341⟩,⟨Z595,Z1812,(R u101 (R u85 Z2742 85) 101),Z3715⟩,⟨Z815,(R u112 Z2052 112),(R u121 Z2932 121),Z3911⟩⟩,⟨⟨⟨Z87,Z4038,Z87,Z87⟩,Z1223,(R u112 Z2359 112),Z3208⟩,⟨⟨Z466,Z4120,Z466,Z466⟩,Z1542,Z2588,Z3460⟩,⟨Z645,Z1852,Z2802,Z3780⟩,⟨Z926,Z2132,(R u57 Z2955 57),Z3930⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4055,(R u20 Z160 20),(R u20 Z160 20)⟩,(R (R Z1337 u89 89) u92 92),(R u112 Z2414 112),(R Z3261 u95 95)⟩,⟨⟨Z502,Z4147,Z502,Z502⟩,(R (R Z1653 u92 92) u95 95),Z2643,Z3525⟩,⟨Z697,(R u101 (R Z1904 u69 69) 101),Z2856,Z3854⟩,⟨(R u28 (R u20 Z991 20) 28),Z2175,(R u57 Z3011 57),Z3950⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4073,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u28 (R u20 Z1403 20) 28),(R u112 Z2472 112),Z3303⟩,⟨⟨Z547,Z4165,Z547,Z547⟩,Z1750,Z2674,Z3619⟩,⟨Z750,(R u101 Z1986 101),Z2910,Z3880⟩,⟨(R u85 Z1069 85),Z2223,Z3073,Z3973⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R Z1180 u95 95),Z2273,Z3158⟩,⟨⟨Z402,Z4104,Z402,Z402⟩,Z1519,Z2537,Z3394⟩,⟨Z602,Z1817,Z2764,Z3721⟩,⟨(R u112 Z822 112),Z2064,(R u121 Z2937 121),Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4043,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1242 57),(R u112 Z2369 112),Z3213⟩,⟨⟨Z478,Z4125,Z478,Z478⟩,Z1550,Z2594,Z3467⟩,⟨(R Z666 u69 69),Z1866,Z2811,Z3787⟩,⟨(R Z932 u84 84),Z2140,(R u121 Z2975 121),Z3935⟩⟩,⟨⟨⟨Z178,Z4060,Z178,Z178⟩,Z1341,(R u112 Z2418 112),Z3265⟩,⟨⟨Z510,Z4152,Z510,Z510⟩,(R Z1658 u92 92),(R u20 Z2651 20),Z3568⟩,⟨Z720,(R u37 Z1915 37),Z2862,Z3861⟩,⟨(R u28 (R u20 Z1003 20) 28),Z2194,(R u57 Z3015 57),Z3956⟩⟩,⟨⟨⟨Z308,Z4077,Z308,Z308⟩,(R u28 (R u20 Z1411 20) 28),(R u112 Z2476 112),(R u112 Z3309 112)⟩,⟨Z555,Z1754,Z2679,Z3654⟩,⟨(R Z775 u95 95),(R u101 Z1998 101),(R u57 Z2917 57),Z3884⟩,⟨(R u21 Z1082 21),Z2231,(R Z3100 u92 92),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z1195 20),(R u101 Z2310 101),Z3180⟩,⟨⟨Z406,Z4110,Z406,Z406⟩,Z1530,Z2565,Z3433⟩,⟨(R Z614 u92 92),Z1823,Z2768,Z3735⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2093 121),Z2946,Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 Z1291 28),Z2382,Z3232⟩,⟨⟨Z491,Z4130,Z491,Z491⟩,Z1569,Z2619,Z3510⟩,⟨Z675,(R u37 (R Z1888 u5 5) 37),Z2823,Z3827⟩,⟨(R u20 Z945 20),Z2158,(R u121 Z2980 121),Z3939⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4064,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1387,(R u112 Z2464 112),Z3273⟩,⟨⟨Z531,Z4156,Z531,Z531⟩,(R u101 (R u65 Z1698 65) 101),(R u20 Z2657 20),Z3577⟩,⟨Z732,(R u101 Z1936 101),Z2881,Z3866⟩,⟨(R u28 (R u20 Z1009 20) 28),Z2205,(R u121 Z3029 121),Z3960⟩⟩,⟨⟨⟨Z336,Z4084,Z336,Z336⟩,Z1447,(R u112 Z2480 112),Z3321⟩,⟨Z561,Z1765,Z2687,Z3665⟩,⟨Z780,Z2017,(R u57 Z2924 57),Z3896⟩,⟨(R u85 Z1106 85),(R u112 Z2250 112),(R Z3104 u92 92),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1154,(R u112 Z2261 112),(R u57 Z3117 57)⟩,⟨⟨Z374,Z4096,Z374,Z374⟩,Z1500,(R u112 Z2485 112),Z3333⟩,⟨Z587,Z1797,(R Z2698 u84 84),Z3710⟩,⟨Z809,(R u112 Z2046 112),(R u57 Z2929 57),Z3907⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1217,Z2348,Z3205⟩,⟨⟨(R u65 Z447 65),Z4116,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1539,Z2580,Z3451⟩,⟨Z621,Z1842,Z2794,Z3775⟩,⟨(R u20 Z898 20),Z2112,(R u57 Z2952 57),Z3927⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4052,(R u20 Z151 20),(R u20 Z151 20)⟩,Z1333,(R u112 Z2411 112),Z3258⟩,⟨⟨Z499,Z4144,Z499,Z499⟩,Z1630,Z2639,Z3519⟩,⟨Z694,(R u101 Z1896 101),Z2849,Z3833⟩,⟨(R Z983 u84 84),Z2168,(R u57 Z3001 57),Z3946⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4069,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u28 (R u20 Z1396 20) 28),(R u112 Z2469 112),(R u112 Z3298 112)⟩,⟨⟨Z544,Z4162,Z544,Z544⟩,Z1729,(R u20 Z2665 20),Z3614⟩,⟨Z743,Z1958,Z2906,Z3876⟩,⟨(R u85 Z1062 85),Z2219,(R u121 Z3040 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1167 85),(R u112 Z2267 112),(R u121 Z3143 121)⟩,⟨⟨Z398,Z4101,Z398,Z398⟩,Z1513,(R u57 Z2490 57),Z3372⟩,⟨Z596,Z1813,(R u101 (R u85 Z2745 85) 101),Z3716⟩,⟨(R u112 Z816 112),(R u112 Z2054 112),(R u121 Z2933 121),Z3914⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z1228,(R u112 Z2366 112),Z3209⟩,⟨⟨Z472,Z4121,Z472,Z472⟩,Z1543,Z2589,Z3462⟩,⟨Z647,Z1856,Z2803,Z3782⟩,⟨Z927,Z2135,(R u57 Z2956 57),Z3932⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4057,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R Z1338 u89 89) u92 92),(R u112 Z2415 112),(R Z3262 u95 95)⟩,⟨⟨Z504,Z4149,Z504,Z504⟩,(R (R Z1654 u92 92) u95 95),Z2644,Z3528⟩,⟨Z702,Z1905,Z2858,Z3858⟩,⟨(R u28 (R u20 Z994 20) 28),Z2191,(R u57 Z3012 57),Z3951⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4074,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 (R u20 Z1405 20) 28),(R u112 Z2473 112),(R u112 Z3304 112)⟩,⟨⟨Z548,Z4166,Z548,Z548⟩,Z1751,Z2675,Z3620⟩,⟨(R Z771 u95 95),(R u101 Z1995 101),Z2911,Z3881⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2225,Z3086,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4009,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1182,Z2276,Z3172⟩,⟨⟨Z403,Z4106,Z403,Z403⟩,Z1520,Z2541,Z3399⟩,⟨Z604,Z1818,Z2765,Z3722⟩,⟨(R u112 Z823 112),(R u57 Z2067 57),(R u121 Z2939 121),Z3918⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4044,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1248 57),(R u112 Z2370 112),Z3219⟩,⟨⟨Z486,Z4126,Z486,Z486⟩,Z1551,Z2615,Z3488⟩,⟨(R Z668 u69 69),Z1868,Z2812,Z3789⟩,⟨(R Z933 u84 84),Z2141,(R u121 Z2976 121),Z3936⟩⟩,⟨⟨⟨Z182,Z4061,Z182,Z182⟩,(R u28 Z1343 28),Z2434,Z3266⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R u37 (R u1 Z1672 1) 37),Z2652,Z3569⟩,⟨Z723,(R u101 Z1932 101),Z2867,Z3862⟩,⟨(R u28 (R u20 Z1004 20) 28),Z2195,(R u121 Z3026 121),Z3957⟩⟩,⟨⟨⟨Z331,Z4078,Z331,Z331⟩,(R u28 (R u20 Z1412 20) 28),(R u112 Z2477 112),(R u112 Z3310 112)⟩,⟨Z557,Z1755,Z2681,Z3656⟩,⟨Z777,(R u101 Z1999 101),(R u57 Z2919 57),Z3885⟩,⟨Z1102,Z2232,(R Z3101 u92 92),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z1199 20),Z2325,Z3181⟩,⟨⟨Z429,Z4111,Z429,Z429⟩,Z1532,Z2567,Z3434⟩,⟨(R Z615 u92 92),Z1829,Z2770,Z3737⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2096 121),(R u57 Z2947 57),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u28 Z1299 28),Z2394,Z3233⟩,⟨⟨Z495,Z4131,Z495,Z495⟩,Z1571,Z2624,Z3512⟩,⟨Z678,(R u101 Z1889 101),Z2824,Z3828⟩,⟨(R u20 Z946 20),Z2164,(R u121 Z2981 121),Z3940⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4065,(R Z191 u84 84),(R Z191 u84 84)⟩,(R (R (R Z1388 u89 89) u92 92) u95 95),(R u112 Z2465 112),Z3275⟩,⟨⟨Z539,Z4157,Z539,Z539⟩,(R u101 (R u65 Z1703 65) 101),Z2659,Z3578⟩,⟨Z734,(R u101 Z1938 101),Z2882,Z3868⟩,⟨(R u20 Z1012 20),Z2211,(R u121 Z3036 121),Z3964⟩⟩,⟨⟨⟨Z343,Z4088,Z343,Z343⟩,Z1470,(R u112 Z2481 112),Z3322⟩,⟨Z564,Z1773,Z2690,Z3668⟩,⟨Z782,Z2023,(R u57 Z2925 57),Z3901⟩,⟨(R u85 Z1107 85),(R u112 Z2254 112),Z3105,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1156 85),(R u112 Z2262 112),(R u57 Z3118 57)⟩,⟨⟨Z376,Z4097,Z376,Z376⟩,Z1506,(R u112 Z2486 112),Z3335⟩,⟨Z592,Z1799,(R Z2699 u84 84),Z3712⟩,⟨(R u112 Z810 112),(R u112 Z2048 112),(R u121 Z2930 121),Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1218,(R u112 Z2356 112),Z3206⟩,⟨⟨(R Z455 u89 89),Z4117,(R Z455 u89 89),(R Z455 u89 89)⟩,Z1540,Z2583,Z3454⟩,⟨Z622,Z1843,Z2796,Z3776⟩,⟨(R u20 Z899 20),Z2117,(R u57 Z2953 57),Z3928⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4053,(R u20 Z157 20),(R u20 Z157 20)⟩,(R (R Z1335 u89 89) u92 92),(R u112 Z2412 112),(R Z3259 u95 95)⟩,⟨⟨Z500,Z4145,Z500,Z500⟩,Z1647,Z2641,Z3521⟩,⟨Z695,(R u101 Z1898 101),Z2850,Z3839⟩,⟨(R Z984 u84 84),Z2169,(R u57 Z3002 57),Z3948⟩⟩,⟨⟨⟨Z284,Z4071,Z284,Z284⟩,(R u28 (R u20 Z1399 20) 28),(R u112 Z2470 112),(R u112 Z3300 112)⟩,⟨⟨Z545,Z4163,Z545,Z545⟩,Z1732,(R u20 Z2666 20),Z3615⟩,⟨Z747,(R u37 Z1960 37),Z2907,Z3877⟩,⟨(R u85 Z1066 85),Z2220,(R u121 Z3041 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1168 85),(R u112 Z2268 112),(R u121 Z3144 121)⟩,⟨⟨Z400,Z4102,Z400,Z400⟩,Z1516,Z2511,Z3392⟩,⟨Z598,Z1814,(R u101 (R u85 Z2746 85) 101),Z3718⟩,⟨(R u112 Z819 112),(R u112 Z2055 112),(R u121 Z2935 121),Z3915⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1230 u84 84),(R u112 Z2367 112),Z3210⟩,⟨⟨Z475,Z4122,Z475,Z475⟩,Z1544,Z2591,Z3463⟩,⟨Z654,Z1860,Z2804,Z3784⟩,⟨Z929,Z2138,(R u121 Z2973 121),Z3933⟩⟩,⟨⟨⟨Z172,Z4058,Z172,Z172⟩,(R Z1339 u89 89),(R u112 Z2416 112),(R Z3263 u95 95)⟩,⟨⟨Z505,Z4150,Z505,Z505⟩,(R (R Z1655 u92 92) u95 95),Z2646,Z3538⟩,⟨Z705,(R u37 Z1908 37),Z2859,Z3859⟩,⟨(R u28 (R u20 Z997 20) 28),Z2192,(R u57 Z3013 57),Z3953⟩⟩,⟨⟨⟨Z300,Z4075,Z300,Z300⟩,(R u28 (R u20 Z1408 20) 28),(R u112 Z2474 112),(R u112 Z3306 112)⟩,⟨⟨Z550,Z4167,Z550,Z550⟩,Z1752,Z2676,Z3652⟩,⟨(R Z773 u95 95),(R u101 Z1996 101),(R u57 Z2914 57),Z3882⟩,⟨(R u21 Z1079 21),Z2226,Z3089,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4010,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z1189 20),Z2299,Z3173⟩,⟨⟨Z404,Z4107,Z404,Z404⟩,Z1527,Z2562,Z3410⟩,⟨Z606,Z1819,Z2766,Z3724⟩,⟨Z830,(R u57 Z2070 57),(R u121 Z2940 121),Z3919⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4045,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1251 57),(R u112 Z2371 112),Z3220⟩,⟨⟨Z488,Z4128,Z488,Z488⟩,Z1563,Z2616,Z3508⟩,⟨(R Z669 u69 69),Z1869,Z2813,Z3791⟩,⟨Z936,Z2142,(R u121 Z2978 121),Z3937⟩⟩,⟨⟨⟨Z185,Z4062,Z185,Z185⟩,(R u28 Z1344 28),(R u112 Z2462 112),Z3268⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,(R u37 (R u1 Z1678 1) 37),(R u20 Z2654 20),Z3570⟩,⟨Z724,(R u101 Z1933 101),Z2873,Z3863⟩,⟨(R u28 (R u20 Z1006 20) 28),Z2196,(R u121 Z3027 121),Z3958⟩⟩,⟨⟨⟨Z334,Z4080,Z334,Z334⟩,(R u28 (R u20 Z1414 20) 28),(R u112 Z2478 112),Z3312⟩,⟨Z558,Z1761,Z2684,Z3658⟩,⟨Z778,Z2009,(R u57 Z2921 57),Z3886⟩,⟨(R u85 Z1103 85),Z2237,(R Z3102 u92 92),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1200 20),Z2329,Z3183⟩,⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1533,Z2571,Z3436⟩,⟨(R Z616 u92 92),Z1831,Z2771,Z3756⟩,⟨Z883,(R u121 Z2100 121),(R u57 Z2948 57),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1300 28),Z2399,Z3234⟩,⟨⟨Z496,Z4132,Z496,Z496⟩,Z1572,Z2626,Z3514⟩,⟨Z682,(R u101 Z1890 101),Z2837,Z3829⟩,⟨Z979,Z2165,(R u121 Z2982 121),Z3942⟩⟩,⟨⟨⟨Z247,Z4066,Z247,Z247⟩,(R (R (R Z1389 u89 89) u92 92) u95 95),(R u112 Z2466 112),Z3279⟩,⟨⟨Z541,Z4159,Z541,Z541⟩,(R u101 (R u65 Z1704 65) 101),(R u20 Z2660 20),Z3579⟩,⟨Z736,(R u101 Z1939 101),Z2884,Z3873⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2214,(R u121 Z3037 121),Z3965⟩⟩,⟨⟨⟨Z346,Z4090,Z346,Z346⟩,(R u85 Z1481 85),(R u112 Z2482 112),Z3325⟩,⟨Z565,Z1774,(R Z2695 u84 84),Z3670⟩,⟨Z785,Z2030,(R u57 Z2926 57),Z3902⟩,⟨(R u85 Z1109 85),(R u112 Z2255 112),(R u57 Z3106 57),Z3986⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
