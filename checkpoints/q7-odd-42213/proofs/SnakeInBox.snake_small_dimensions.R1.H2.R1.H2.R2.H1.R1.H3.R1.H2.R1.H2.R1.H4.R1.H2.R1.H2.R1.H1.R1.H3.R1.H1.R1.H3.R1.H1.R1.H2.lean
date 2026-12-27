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
private def s118094 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131951059927056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 102762974726246480931749908) (lf 8389599349)) (node (node (lf 96216999387271) (lf 14228414548) (lf 96216999387271) (lf 96216999387271)) (lf 991257) (lf 14832853149) (lf 114852675792889672658419804)) (node (node (lf 7896026205551489900690) (lf 16107044931) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1728707) (lf 9003074085041039229092) (lf 3522841)) (node (lf 35736342749201) (lf 1925325) (lf 139104396091565) (lf 3490135))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (lf 4362477585) (lf 103367511405016791359471638) (lf 16443547861)) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (lf 68723570810909) (lf 17114587355) (lf 14093889002893577470062)) (node (node (lf 720660063086346376) (lf 138551887888456) (lf 720660063086346376) (lf 720660063086346376)) (lf 8412670170696942895236) (lf 9076870068535266394278) (lf 3162411)) (node (lf 6778363941) (lf 8707854109071898083468) (lf 132507191861423) (lf 3424615))) (node (node (node (lf 7305658333200028598407) (lf 117658213859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92484965266054652776169490) (lf 48934106603545) (lf 16712130743)) (node (node (lf 99516339658901) (lf 116560447045686) (lf 99516339658901) (lf 99516339658901)) (lf 9298023808194401632412) (lf 14966988961) (lf 17249067257)) (node (node (lf 51129237069845) (lf 136353804124246) (lf 51129237069845) (lf 51129237069845)) (lf 8486466157489772093634) (lf 7584161865) (lf 3522871)) (node (lf 127005875364007) (lf 62127843418129) (lf 111225898279994892218925104) (lf 3424633))) (node (node (node (lf 1155085) (lf 126454441230366) (lf 1155085) (lf 1155085)) (lf 1499191) (lf 136903761928345) (lf 1153058410315186392)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 864793395251757214) (lf 1153042465383121056) (lf 3482023)) (node (node (lf 8117414157133615890572) (lf 16643981419) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 99135754527527676485877768) (lf 1117024664621449416) (lf 3195211)) (node (lf 1532077) (lf 6107619411) (lf 811091) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 11142328842871013425166) (lf 9003002018649834406084) (lf 8389566549)) (node (node (lf 927828394321764486) (lf 15436374118) (lf 927828394321764486) (lf 927828394321764486)) (lf 1548475) (lf 16980353229) (lf 114852675792886373586534460)) (node (node (lf 1677893641) (lf 16912449603) (lf 1677893641) (lf 1677893641)) (lf 46734143692805) (lf 61029808365639) (lf 3408159)) (node (lf 10805829777) (lf 1794243) (lf 8855504637150434525356) (lf 3440987))) (node (node (node (lf 13221798021) (lf 131951596797976) (lf 13221798021) (lf 13221798021)) (lf 132504104607919) (lf 119311441649815) (lf 8523817079)) (node (node (lf 1220629) (lf 125356405981236) (lf 1220629) (lf 1220629)) (lf 139101174472891) (lf 14967038111) (lf 17249067231)) (node (node (lf 972865490711117960) (lf 126458065109076) (lf 972865490711117960) (lf 972865490711117960)) (lf 56630151028807) (lf 9076870067985174806694) (lf 3326251)) (node (lf 99517413499013) (lf 14966972615) (lf 9372026984762365821102) (lf 3375473))) (node (node (node (lf 1677795333) (lf 131951865233436) (lf 1677795333) (lf 1677795333)) (lf 4094074917) (lf 48933972287513) (lf 16577781975)) (node (node (lf 117110136316053) (lf 12214689846) (lf 117110136316053) (lf 117110136316053)) (lf 17114341563) (lf 14832836769) (lf 17249050873)) (node (node (lf 51129505521685) (lf 15772450916) (lf 51129505521685) (lf 51129505521685)) (lf 8486466157489704943750) (lf 128108608659657) (lf 3375425)) (node (lf 1035923583015338118) (lf 14027448521) (lf 9445818464107209818288) (lf 3539321))) (node (node (node (lf 9887797121270329483268) (lf 138549069316126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16577388711) (lf 14832853147) (lf 8389615707)) (node (node (lf 87421443301511) (lf 136352327729216) (lf 87421443301511) (lf 87421443301511)) (lf 11806492703664571285536) (lf 15504023779) (lf 3383707)) (node (node (lf 52228882915351) (lf 17046683755) (lf 52228882915351) (lf 52228882915351)) (lf 128107132035269) (lf 2056427) (lf 3178833)) (node (lf 1053944579064430754) (lf 14698602707) (lf 2023669) (lf 3539327)))) (node (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433743) (lf 9003002018649834291348) (lf 7852433461)) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 2056379) (lf 1826911) (lf 9445872513900345000124)) (node (node (lf 84122774184073) (lf 116561655005256) (lf 84122774184073) (lf 84122774184073)) (lf 97926681079912863791333380) (lf 108203214782563847118569510) (lf 3522847)) (node (lf 12953329821) (lf 7315497029) (lf 62129856897103) (lf 3375461))) (node (node (node (lf 10134560903) (lf 86871887822876) (lf 10134560903) (lf 10134560903)) (lf 132504104607889) (lf 8191327264458147414166) (lf 8523800663)) (node (node (lf 46732801155093) (lf 131953475846196) (lf 46732801155093) (lf 46732801155093)) (lf 106115557138589) (lf 9371950412022486253726) (lf 70927023841401)) (node (node (lf 32437673615379) (lf 136353669906516) (lf 32437673615379) (lf 32437673615379)) (lf 56630687948871) (lf 7584161895) (lf 3309875)) (node (lf 1026915284114751620) (lf 14966972559) (lf 62129856946257) (lf 3482023))) (node (node (node (lf 4899151881) (lf 98966650126366) (lf 4899151881) (lf 4899151881)) (lf 134702859460773) (lf 14564384921) (lf 113643749955258445950943320)) (node (node (lf 7822122132367603810436) (lf 138550679928886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953444511) (lf 17248755921) (lf 17249018049)) (node (node (lf 85837127663780156267462668) (lf 139653278580836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 48933703852103) (lf 136905372803301) (lf 3547567)) (node (lf 401445) (lf 16174948557) (lf 958563) (lf 3391869))) (node (node (node (lf 112711552966797) (lf 12214255651) (lf 112711552966797) (lf 112711552966797)) (lf 532535) (lf 51133398294557) (lf 17114833147)) (node (node (lf 118207768879239) (lf 13423370312) (lf 118207768879239) (lf 118207768879239)) (lf 17248559281) (lf 107598678076773038304280612) (lf 3391763)) (node (node (lf 10805829783) (lf 139654083887216) (lf 10805829783) (lf 10805829783)) (lf 7969930299079227113608) (lf 62129722662957) (lf 3424597)) (node (lf 12685025453) (lf 48933972369429) (lf 2056439) (lf 100065222246416)))) (node (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (lf 3288719377) (lf 47834326425623) (lf 16712114357)) (node (node (lf 7674638256168252850312) (lf 17046986878) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570860061) (lf 52232641437727) (lf 2089087)) (node (node (lf 119307280507017) (lf 13422649416) (lf 119307280507017) (lf 119307280507017)) (lf 125908377247941) (lf 128108608413863) (lf 3424553)) (node (lf 1351843) (lf 14832738501) (lf 69826438291535) (lf 3506533))) (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (lf 3959857203) (lf 9076798001593970114710) (lf 7986667575)) (node (node (lf 117108257235091) (lf 105565330604086) (lf 117108257235091) (lf 117108257235091)) (lf 139101174472861) (lf 14967054545) (lf 70927023743041)) (node (node (lf 981886983818403986) (lf 126458199326806) (lf 981886983818403986) (lf 981886983818403986)) (lf 113812943986823) (lf 7584161893) (lf 3359031)) (node (lf 6912663591) (lf 62127843434569) (lf 111225898279995991999184976) (lf 3506547))) (node (node (node (lf 110511187370117) (lf 109961766567966) (lf 110511187370117) (lf 110511187370117)) (lf 134153036538020) (lf 136903762026649) (lf 136905641238745)) (node (node (lf 47830836387863) (lf 109964048269376) (lf 47830836387863) (lf 47830836387863)) (lf 17114292407) (lf 999920078052524192) (lf 3293443)) (node (node (lf 121508719730837) (lf 138553901154406) (lf 121508719730837) (lf 121508719730837)) (lf 99135754527527676485877828) (lf 1117024664621465828) (lf 3424585)) (node (lf 10920940892388130586632) (lf 16174948497) (lf 974931) (lf 3506557))) (node (node (node (lf 17043571204103) (lf 1335363) (lf 17043571204103) (lf 17043571204103)) (lf 434201) (lf 68725718556701) (lf 2072701)) (node (node (lf 100615985488007) (lf 14362894422) (lf 100615985488007) (lf 100615985488007)) (lf 581699) (lf 130307766132933) (lf 3408153)) (node (lf 18144022470681) (lf 8560262142083443753096) (lf 68726792429613) (lf 3359063)) (node (lf 11611185293) (lf 102762974726248130400632900) (lf 2056403) (lf 116557896908816))))) (node (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 102762974726248130400518164) (lf 8121131109)) (node (node (lf 113809185431687) (lf 14362001443) (lf 113809185431687) (lf 113809185431687)) (lf 11511308769138041061400) (lf 14832804045) (lf 114852675792889672658419772)) (node (node (lf 7896026205551422750854) (lf 16107724912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1859779) (lf 9003056068993060733092) (lf 3375389)) (node (lf 35736342732817) (lf 1695939) (lf 132507057627309) (lf 3539287))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (lf 7583834161) (lf 103367511432038939215052822) (lf 16443547829)) (node (node (lf 14161191059) (lf 109963242962996) (lf 14161191059) (lf 14161191059)) (lf 68723570745373) (lf 14967070879) (lf 14093889002893577470046)) (node (node (lf 972865490711134356) (lf 139651399532616) (lf 972865490711134356) (lf 972865490711134356)) (lf 8412670172895966150788) (lf 8781695141208057757862) (lf 3195179)) (node (lf 3557072901) (lf 1695823) (lf 140203773452463) (lf 3457383))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 66526426882121) (lf 17114783975)) (node (node (lf 117108525703317) (lf 117659958689846) (lf 117108525703317) (lf 117108525703317)) (lf 9298010295745849426076) (lf 17248805025) (lf 17249067249)) (node (node (lf 33537051025421) (lf 138552827412566) (lf 33537051025421) (lf 33537051025421)) (lf 7896134315035445444742) (lf 8121032777) (lf 3211577)) (node (lf 127005875298439) (lf 62127843385361) (lf 132507192107241) (lf 3449251))) (node (node (node (lf 15944059559941) (lf 15771877406) (lf 15944059559941) (lf 15944059559941)) (lf 3691405335) (lf 1794139) (lf 1153058410180968664)) (node (node (lf 87421443301523) (lf 12885778496) (lf 87421443301523) (lf 87421443301523)) (lf 1144019870952046750) (lf 1859683) (lf 3514795)) (node (node (lf 1302559) (lf 16644923512) (lf 1302559) (lf 1302559)) (lf 99135754527527676485861384) (lf 1941739) (lf 3244363)) (node (lf 1532079) (lf 5839151123) (lf 811059) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 86871619387416) (lf 1335431) (lf 1335431)) (lf 1450159) (lf 8117540287063797563540) (lf 8389566517)) (node (node (lf 927837191354310790) (lf 16107044899) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685107355) (lf 14832738461) (lf 139104127525053)) (node (node (lf 5972893705) (lf 16913031292) (lf 5972893705) (lf 5972893705)) (lf 55531042086981) (lf 108203214782563847118798918) (lf 3440927)) (node (lf 12953329823) (lf 1925339) (lf 9298226494919463764140) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 136349643374616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030849681) (lf 122609976631495) (lf 8121147495)) (node (node (lf 29139004465171) (lf 126455917625396) (lf 29139004465171) (lf 29139004465171)) (lf 103916399665309) (lf 17114587343) (lf 17114718431)) (node (node (lf 17044376608787) (lf 14227955796) (lf 17044376608787) (lf 17044376608787)) (lf 56630687899719) (lf 1908841) (lf 3375405)) (node (lf 125906229502117) (lf 16040714439) (lf 9372022478413690945710) (lf 3408241))) (node (node (node (lf 4899020805) (lf 136349911810076) (lf 4899020805) (lf 4899020805)) (lf 4094074901) (lf 14564384981) (lf 16577781943)) (node (node (lf 99516339626117) (lf 15772074038) (lf 99516339626117) (lf 99516339626117)) (lf 12953510063) (lf 17248788689) (lf 17249050865)) (node (node (lf 85835946946058649289785356) (lf 131956697071716) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1646665) (lf 136905372803303) (lf 3408193)) (node (lf 319525) (lf 16174948559) (lf 9445818464106941382832) (lf 3187075))) (node (node (node (lf 95117487743109) (lf 139648580960286) (lf 95117487743109) (lf 95117487743109)) (lf 16577388695) (lf 9224371956933029675162) (lf 8389615675)) (node (node (lf 100615985504407) (lf 138551351017536) (lf 100615985504407) (lf 100615985504407)) (lf 12953559217) (lf 8634112179769926238370) (lf 3178765)) (node (node (lf 10551960966121102983190) (lf 17047576702) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 128106595131529) (lf 1941613) (lf 3211601)) (node (lf 1417261) (lf 14430134419) (lf 2056437) (lf 83572547584016)))) (node (node (node (node (lf 1089541) (lf 100065759117336) (lf 1089541) (lf 1089541)) (lf 1958063) (lf 1761367) (lf 16980582645)) (node (node (lf 7674566190327676371080) (lf 16912449571) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1548349) (lf 69825364451415) (lf 9445872513899808129212)) (node (node (lf 119307280507029) (lf 117661166649416) (lf 119307280507029) (lf 119307280507029)) (lf 125907840344261) (lf 128108608643239) (lf 3211559)) (node (lf 10805780625) (lf 14027432133) (lf 62129856897071) (lf 3391845))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 864788446912544912) (lf 9076798002144061571222) (lf 8523800631)) (node (node (lf 46732801187861) (lf 136351522422836) (lf 46732801187861) (lf 46732801187861)) (lf 139101174472885) (lf 14967087321) (lf 70927023841393)) (node (node (lf 87421711769747) (lf 138552693194836) (lf 87421711769747) (lf 87421711769747)) (lf 56630687883271) (lf 8121032807) (lf 3375413)) (node (lf 1026919682161262724) (lf 16040714383) (lf 70926084202577) (lf 3359091))) (node (node (node (lf 84122371432583) (lf 100066161770526) (lf 84122371432583) (lf 84122371432583)) (lf 134702859460757) (lf 14564368585) (lf 141303956300009)) (node (node (lf 7822230218758660702340) (lf 139650191573046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17114341551) (lf 14564335777) (lf 17248952513)) (node (node (lf 85837127663781805736230924) (lf 15772467302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 44535120453641) (lf 132506789388489) (lf 3195205)) (node (lf 303113) (lf 14027432081) (lf 958547) (lf 3416479))) (node (node (node (lf 774704907479523460) (lf 12215148598) (lf 774704907479523460) (lf 774704907479523460)) (lf 450585) (lf 68725718605853) (lf 16980598971)) (node (node (lf 118209782161559) (lf 14227767363) (lf 118209782161559) (lf 118209782161559)) (lf 17248559265) (lf 107598678058756990325784612) (lf 3473683)) (node (node (lf 10671579279) (lf 138555109113976) (lf 10671579279) (lf 10671579279)) (lf 8560226109437932765320) (lf 68727060930637) (lf 3473749)) (node (lf 11879686285) (lf 51133264076869) (lf 2023651) (lf 105562780467216)))) (node (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (lf 7583703087) (lf 103367511432038939215151174) (lf 16980549861)) (node (node (lf 7674638256168252833928) (lf 100067638165556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723839311925) (lf 69825364418591) (lf 70927023825007)) (node (node (lf 88520954912905) (lf 15772221512) (lf 88520954912905) (lf 88520954912905)) (lf 8412670172896167502018) (lf 127008828350631) (lf 3457321)) (node (lf 1368227) (lf 15906480325) (lf 69826438291503) (lf 3539301))) (node (node (node (lf 11208417415) (lf 13087506460) (lf 11208417415) (lf 11208417415)) (lf 3557187603) (lf 1777753) (lf 17114800375)) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (lf 103915996946589) (lf 17248805081) (lf 70926889590897)) (node (node (lf 981886983952621714) (lf 14362173526) (lf 981886983952621714) (lf 981886983952621714)) (lf 127008023060679) (lf 8121032805) (lf 3424567)) (node (lf 6912532487) (lf 44535523123217) (lf 111225898279995991999184944) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 116558836432926) (lf 110511187435657) (lf 110511187435657)) (lf 134153036538004) (lf 16711885001) (lf 1153058410315284712)) (node (node (lf 30238650327059) (lf 116561118134336) (lf 30238650327059) (lf 30238650327059)) (lf 12282355871) (lf 1153043565163249824) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 139653412798566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 99135164195684672269221896) (lf 1080992019110461640) (lf 3457353)) (node (lf 10994736881380318609442) (lf 1728595) (lf 1007715) (lf 3539325))) (node (node (node (lf 25840603766799) (lf 13422362659) (lf 25840603766799) (lf 25840603766799)) (lf 991285) (lf 68725718491165) (lf 70926889607277)) (node (node (lf 118209782210711) (lf 15302418532) (lf 118209782210711) (lf 118209782210711)) (lf 811075) (lf 130307766132901) (lf 3424537)) (node (lf 18144022470673) (lf 12175328519692063703106) (lf 139104396091621) (lf 3408215)) (node (lf 15906218149) (lf 102762089264516544363790356) (lf 1859795) (lf 117657408552976))))) (node (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (lf 3288719375) (lf 117112149942421) (lf 8121131093)) (node (node (lf 96217938927759) (lf 14362632278) (lf 96217938927759) (lf 96217938927759)) (lf 1531963) (lf 16980353237) (lf 114852675792889672658288700)) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (lf 1613893) (lf 9003074083391570215076) (lf 3440925)) (node (lf 106113677910173) (lf 1794255) (lf 139104127590605) (lf 3359067))) (node (node (node (lf 11074183301) (lf 10201423896) (lf 11074183301) (lf 11074183301)) (lf 7583703057) (lf 103367511432038389123694614) (lf 16443416757)) (node (node (lf 14161207443) (lf 116560312827956) (lf 14161207443) (lf 14161207443)) (lf 106115557187765) (lf 14967038159) (lf 14093889002893308969054)) (node (node (lf 972861642219094152) (lf 117661971955796) (lf 972861642219094152) (lf 972861642219094152)) (lf 1630279) (lf 9076843046387410583718) (lf 3244331)) (node (lf 6778429477) (lf 7449731143) (lf 9372026984762366017710) (lf 3506535))) (node (node (node (lf 4899020807) (lf 126454307012636) (lf 4899020807) (lf 4899020807)) (lf 3557187621) (lf 48934106505241) (lf 17114783959)) (node (node (lf 99516071190661) (lf 125356540198966) (lf 99516071190661) (lf 99516071190661)) (lf 12953542839) (lf 14832836817) (lf 17249067201)) (node (node (lf 51129237069837) (lf 139652339056726) (lf 51129237069837) (lf 51129237069837)) (lf 8486430125394151096454) (lf 132506789404901) (lf 3359035)) (node (lf 819750800901554310) (lf 12396716465226540220488) (lf 132507192074417) (lf 3473785))) (node (node (node (lf 24740957921293) (lf 131951999451166) (lf 24740957921293) (lf 24740957921293)) (lf 11437512780695877238806) (lf 104576584825608357357961242) (lf 2056315)) (node (node (lf 100615582834835) (lf 15772155968) (lf 100615582834835) (lf 100615582834835)) (lf 1144016572148727966) (lf 6913040483) (lf 3522821)) (node (node (lf 52229017165847) (lf 16912449643) (lf 52229017165847) (lf 52229017165847)) (lf 128107668906183) (lf 1958123) (lf 3293515)) (node (lf 1925295) (lf 14430150867) (lf 679987) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 10200834072) (lf 1597575) (lf 1597575)) (lf 1433767) (lf 9003002018649834406036) (lf 7852564565)) (node (node (lf 82209907429036952849072136) (lf 16107462768) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16845873339) (lf 16980353181) (lf 9445872513900345131228)) (node (node (lf 84628054144109948558278664) (lf 17046683715) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 55530505150469) (lf 108203214782563847118798886) (lf 3473695)) (node (lf 106113677893785) (lf 1053962173398220994) (lf 1957999) (lf 3514795))) (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (lf 106114751766673) (lf 122609976533143) (lf 8121147479)) (node (node (lf 46731190509587) (lf 12080472116) (lf 46731190509587) (lf 46731190509587)) (lf 139100906021045) (lf 14966972575) (lf 9445881521099734106334)) (node (node (lf 32437673631771) (lf 15772319828) (lf 32437673631771) (lf 32437673631771)) (lf 47833655336967) (lf 7047274597) (lf 3391789)) (node (lf 125906229436549) (lf 13893165199) (lf 1974385) (lf 3441009))) (node (node (node (lf 1677860873) (lf 138548935098396) (lf 1677860873) (lf 1677860873)) (lf 93091568025196665124454420) (lf 14564384969) (lf 16577650871)) (node (node (lf 117110136348821) (lf 131953610063926) (lf 117110136348821) (lf 117110136348821)) (lf 12953510047) (lf 14832771233) (lf 17249050817)) (node (node (lf 85837127537679366701088780) (lf 136354743648356) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 44535120453701) (lf 132506789404873) (lf 3440961)) (node (lf 401447) (lf 14027448465) (lf 9445818463007429755056) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 12080021539) (lf 95118293082253) (lf 95118293082253)) (lf 135252212498582) (lf 1810525) (lf 8523833435)) (node (node (lf 118208171548823) (lf 139650862661696) (lf 118208171548823) (lf 118208171548823)) (lf 17248559293) (lf 1876069) (lf 3375377)) (node (node (lf 10551960966121102950414) (lf 136355548954736) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 128107668971721) (lf 68727060930661) (lf 3375445)) (node (lf 90673421238059478307602444) (lf 8043744303020015894674) (lf 2007267) (lf 85771570872336)))) (node (node (node (node (lf 4630618117) (lf 105563317338136) (lf 4630618117) (lf 4630618117)) (lf 16040452239) (lf 52232775721031) (lf 16712114405)) (node (node (lf 7674638247921714299016) (lf 16912769148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33539064504349) (lf 69825364451359) (lf 9335178535360133824700)) (node (node (lf 88520954929289) (lf 125357748158536) (lf 88520954929289) (lf 88520954929289)) (lf 112713432342661) (lf 131407277777095) (lf 3375401)) (node (lf 12953329817) (lf 14832771277) (lf 69826572574799) (lf 3424613))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (lf 1080969475564880044) (lf 9076770979996205891734) (lf 7986798679)) (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 106115557073053) (lf 17248805085) (lf 70927023841345)) (node (node (lf 837756402579759250) (lf 139652204838996) (lf 837756402579759250) (lf 837756402579759250)) (lf 118211393167559) (lf 7047274569) (lf 3473717)) (node (lf 1368103) (lf 8781650092566125265038) (lf 70926084186193) (lf 3391859))) (node (node (node (lf 110511187370119) (lf 105563719991326) (lf 110511187370119) (lf 110511187370119)) (lf 134702322458773) (lf 16711885013) (lf 136905775456473)) (node (node (lf 7822230220957683957892) (lf 12885450816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 17114341535) (lf 17248690337) (lf 9482770506747171700928)) (node (node (lf 103914386186381) (lf 131956831289446) (lf 103914386186381) (lf 103914386186381)) (lf 48933703852101) (lf 136904835899593) (lf 3375433)) (node (lf 401417) (lf 16174948553) (lf 958515) (lf 3441021))) (node (node (node (lf 918828892453707908) (lf 12885426211) (lf 918828892453707908) (lf 918828892453707908)) (lf 991287) (lf 68725718556749) (lf 17114816731)) (node (node (lf 100615985488019) (lf 14228676692) (lf 100615985488019) (lf 100615985488019)) (lf 141300197728433) (lf 107598678076773038304034852) (lf 3522835)) (node (node (lf 8191075032088930599054) (lf 139654620758136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8560262138234951729288) (lf 68727060930605) (lf 3490133)) (node (lf 15906250925) (lf 48933972254741) (lf 2023635) (lf 13087408144)))) (node (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (lf 3288702993) (lf 103366625961301253300994070) (lf 16980549845)) (node (node (lf 1204243) (lf 105565196386356) (lf 1204243) (lf 1204243)) (lf 68723839311901) (lf 69825364353055) (lf 70927023726687)) (node (node (lf 119307817394325) (lf 131954818023496) (lf 119307817394325) (lf 119307817394325)) (lf 7822338331541218279556) (lf 131407143297191) (lf 3506473)) (node (lf 1859747) (lf 15906611405) (lf 140203907735783) (lf 3359079))) (node (node (node (lf 13355901063) (lf 109961632350236) (lf 13355901063) (lf 13355901063)) (lf 3959873587) (lf 48934106603593) (lf 16712130791)) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971885) (lf 14967054497) (lf 70926889525313)) (node (node (lf 1286173) (lf 15772336214) (lf 1286173) (lf 1286173)) (lf 127007083520135) (lf 7047258185) (lf 3473719)) (node (lf 88859811120685952352403462) (lf 62127843418185) (lf 111225344864161882050265136) (lf 3375481))) (node (node (node (lf 900799099506311300) (lf 117658348077086) (lf 900799099506311300) (lf 900799099506311300)) (lf 134152566636692) (lf 14564270233) (lf 1153058410315284696)) (node (node (lf 47830836371475) (lf 117660629778496) (lf 47830836371475) (lf 47830836371475)) (lf 17114259631) (lf 1153043565163184288) (lf 3375365)) (node (node (lf 8117414157133615939732) (lf 16107044971) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 99135754491495030974873608) (lf 1117020816129425608) (lf 3490121)) (node (lf 1433773) (lf 5839167571) (lf 1007699) (lf 3359103))) (node (node (node (lf 43432789811215) (lf 13423108168) (lf 43432789811215) (lf 43432789811215)) (lf 532505) (lf 14832853205) (lf 70926889492573)) (node (node (lf 118209782145159) (lf 15436636262) (lf 118209782145159) (lf 118209782145159)) (lf 1614019) (lf 128108474179749) (lf 3473689)) (node (lf 35736342749213) (lf 1695949) (lf 132507057823949) (lf 3424599)) (node (lf 12684992653) (lf 102762974726248130400632852) (lf 1126035163149254866) (lf 125353990062096))))) (node (node (node (node (node (lf 1597573) (lf 139647641436176) (lf 1597573) (lf 1597573)) (lf 7449468943) (lf 121510330671253) (lf 8389566565)) (node (node (lf 113811198713999) (lf 15302156388) (lf 113811198713999) (lf 113811198713999)) (lf 11585104750433446281242) (lf 14832803997) (lf 114852565098911132447113276)) (node (node (lf 1677910037) (lf 16644595832) (lf 1677910037) (lf 1677910037)) (lf 55531042054213) (lf 1892455) (lf 3359007)) (node (lf 10805829785) (lf 1925327) (lf 139104127590573) (lf 3391835))) (node (node (node (lf 13221666949) (lf 15771828248) (lf 13221666949) (lf 13221666949)) (lf 106114751783057) (lf 122610110881991) (lf 2023543)) (node (node (lf 945840594210685075) (lf 117659824472116) (lf 945840594210685075) (lf 945840594210685075)) (lf 106115557187741) (lf 17114587351) (lf 14093884496544902529118)) (node (node (lf 972865490711134344) (lf 125358553464916) (lf 972865490711134344) (lf 972865490711134344)) (lf 47834058006599) (lf 9076870068535266164902) (lf 3309867)) (node (lf 6778298373) (lf 14027448519) (lf 8855513644349823500462) (lf 3539303))) (node (node (node (lf 1140924421) (lf 15771861020) (lf 1140924421) (lf 1140924421)) (lf 3557187605) (lf 66526426865737) (lf 17114783927)) (node (node (lf 117108257235077) (lf 126456051843126) (lf 117108257235077) (lf 117108257235077)) (lf 12953542815) (lf 17248788697) (lf 141304224751857)) (node (node (lf 51131384569883) (lf 126459138850916) (lf 51131384569883) (lf 51131384569883)) (lf 8486466154191170060422) (lf 136904835916005) (lf 3440955)) (node (lf 1035927981531652258) (lf 12396576851988690042896) (lf 9445818464107210014896) (lf 3506553))) (node (node (node (lf 42333143965709) (lf 136350046027806) (lf 42333143965709) (lf 42333143965709)) (lf 12282290327) (lf 14967087323) (lf 8523849851)) (node (node (lf 118207768879251) (lf 131954281152576) (lf 118207768879251) (lf 118207768879251)) (lf 1581121) (lf 106993846205060452603936802) (lf 3547567)) (node (node (lf 17044242358287) (lf 16913358972) (lf 17044242358287) (lf 17044242358287)) (lf 128106595147913) (lf 1925347) (lf 3342667)) (node (lf 1532067) (lf 14295916691) (lf 111830139851395718072385586) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 11745419407) (lf 9002984002601856041108) (lf 7852564533)) (node (node (lf 82209907429036952849055752) (lf 16643981347) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1532059) (lf 9298154428528259072156) (lf 9445872513900345131196)) (node (node (lf 88520954929301) (lf 17047249022) (lf 88520954929301) (lf 88520954929301)) (lf 55531042021381) (lf 108203214755541699262988326) (lf 3490079)) (node (lf 10805813401) (lf 1679437) (lf 69826572574823) (lf 3309923))) (node (node (node (lf 9597689991) (lf 139648178307096) (lf 9597689991) (lf 9597689991)) (lf 132504104607917) (lf 9076798002144061571270) (lf 8523800679)) (node (node (lf 46731190542357) (lf 15772057652) (lf 46731190542357) (lf 46731190542357)) (lf 106115557138605) (lf 17114587295) (lf 2105473)) (node (node (lf 50029859676187) (lf 131955623329876) (lf 50029859676187) (lf 50029859676187)) (lf 56629748359175) (lf 66528037642343) (lf 3440943)) (node (lf 810742502000967812) (lf 16040845519) (lf 70926084202605) (lf 3457393))) (node (node (node (lf 4899086345) (lf 139648446742556) (lf 4899086345) (lf 4899086345)) (lf 103915996881045) (lf 16711885015) (lf 2039929)) (node (node (lf 117110136283269) (lf 136351656640566) (lf 117110136283269) (lf 117110136283269)) (lf 17114341559) (lf 17248788641) (lf 17249018097)) (node (node (lf 85837127663781805736280084) (lf 138553766936676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 40136939708425) (lf 136904835915977) (lf 3522881)) (node (lf 319497) (lf 14027432137) (lf 974965) (lf 3375485))) (node (node (node (lf 112711552868493) (lf 12080930868) (lf 112711552868493) (lf 112711552868493)) (lf 450613) (lf 68725718605909) (lf 8523833403)) (node (node (lf 100615582834823) (lf 13422362691) (lf 100615582834823) (lf 100615582834823)) (lf 12953460897) (lf 107598678076773038304280644) (lf 3440913)) (node (node (lf 10551960965571011592206) (lf 138554572243056) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8560262142083443769540) (lf 62129722662989) (lf 3391829)) (node (lf 11879686309) (lf 1744981) (lf 2007251) (lf 98965710602256)))) (node (node (node (node (lf 78582687194285503361908741) (lf 10201096216) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1450033) (lf 48934106488855) (lf 16712114389)) (node (node (lf 7674638256168252850316) (lf 17046683683) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570860085) (lf 69825364418639) (lf 9445872510601273245884)) (node (node (lf 119307817394327) (lf 126457259802696) (lf 119307817394327) (lf 119307817394327)) (lf 125908377215173) (lf 131407277777063) (lf 3408169)) (node (lf 12953329809) (lf 15906513101) (lf 69826572574767) (lf 3457381))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 1080961229026328720) (lf 9076798002144061472918) (lf 7986798647)) (node (node (lf 99516071190675) (lf 139650057355316) (lf 99516071190675) (lf 99516071190675)) (lf 139101174472877) (lf 14967087265) (lf 70927023808625)) (node (node (lf 981886983952629915) (lf 125358687682646) (lf 981886983952629915) (lf 981886983952629915)) (lf 127007486189767) (lf 62129454227529) (lf 3506485)) (node (lf 6912598055) (lf 1712209) (lf 62129722499121) (lf 3473779))) (node (node (node (lf 84122371432581) (lf 13087522846) (lf 84122371432581) (lf 84122371432581)) (lf 103366241058964) (lf 14564368537) (lf 141303956283625)) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (lf 12550856863) (lf 1153043565163249872) (lf 3227907)) (node (node (lf 103914386137229) (lf 136354877866086) (lf 103914386137229) (lf 103914386137229)) (lf 44535120437257) (lf 136905372803273) (lf 3408201)) (node (lf 860209) (lf 14027399313) (lf 974947) (lf 3473789))) (node (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (lf 532533) (lf 51132995575837) (lf 9372081034554964132026)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 1153027620096835744) (lf 128108474425509) (lf 3375385)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 8560262142083443769480) (lf 68726792429645) (lf 3539285)) (node (lf 12684992677) (lf 51132995510293) (lf 2056419) (lf 109960827043856)))) (node (node (node (node (lf 13221568645) (lf 117657945423896) (lf 13221568645) (lf 13221568645)) (lf 7583703085) (lf 103367511432038939215151126) (lf 16980549813)) (node (node (lf 82814444134824463330082835) (lf 12080144436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33538661785629) (lf 14967070935) (lf 115457138711704186634747998)) (node (node (lf 119307280490633) (lf 136352864600136) (lf 119307280490633) (lf 119307280490633)) (lf 8412634141899923931268) (lf 9076870068535266394310) (lf 3522857)) (node (lf 1351717) (lf 15906480269) (lf 140203907735759) (lf 3408231))) (node (node (node (lf 13356032135) (lf 116558702215196) (lf 13356032135) (lf 13356032135)) (lf 3691405331) (lf 66526426882133) (lf 16712130775)) (node (node (lf 86321931657349) (lf 109963377180726) (lf 86321931657349) (lf 86321931657349)) (lf 139100905971869) (lf 17248805073) (lf 17249067261)) (node (node (lf 51129505521691) (lf 131955757547606) (lf 51129505521691) (lf 51129505521691)) (lf 127008023109831) (lf 8121098345) (lf 3506487)) (node (lf 100617059360903) (lf 44535388905489) (lf 111225898279995991730552880) (lf 3408249))) (node (node (node (lf 900803497552822404) (lf 125354929586206) (lf 900803497552822404) (lf 900803497552822404)) (lf 1098981675319459988) (lf 16711884953) (lf 1121531563521933528)) (node (node (lf 47830836371463) (lf 125357211287616) (lf 47830836371463) (lf 47830836371463)) (lf 17114259615) (lf 1153043564894748832) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 16108052592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 99135754527523827993837576) (lf 1117024664621465800) (lf 3162443)) (node (lf 1417379) (lf 6107603027) (lf 1007667) (lf 3383707))) (node (node (node (lf 87420906365063) (lf 14227767331) (lf 87420906365063) (lf 87420906365063)) (lf 991297) (lf 16980353243) (lf 70926889492541)) (node (node (lf 7895918115861830975622) (lf 1925315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1630403) (lf 9003074085041039229124) (lf 3490073)) (node (lf 18144022437905) (lf 1679555) (lf 139104396091597) (lf 3473751)) (node (lf 15906349229) (lf 102762974708232082422267924) (lf 2007157) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e602980570021 0x32c0d482bb04ad 0x25f633386a292f7 0xf7420f497f8c66) (w 0x1a042ee83f89303 0x1b7c37087d50ee6 0x14dc27a87950f2e 0x7a229bc56d060e)) (q (w 0x1a8a164c2c905a6 0x4236fc5d90bba 0x1e4a4c1c05500b2 0x261e3d589858fa6) (w 0x14e411285c109ea 0x176420e4989834a 0x1894191441d8846 0x17ac34944238c46))) (q (q (w 0xac412d46938d2e 0x262e3ef87788d2f 0xd7c20e898d8eaa 0x1f424c7c32b0a6a) (w 0x163c35049918fa6 0xb824cac6b91327 0xc7a170c6ad0c8e 0x262c37b4997804e)) (q (w 0x266e11088029333 0x128c1c6499d80a6 0x12841c644a3895a 0x17bc20544ad8956) (w 0x10f41fe440b8822 0x1914219441187ba 0x2dc06280108c8b 0x1f3c3ef87dc933f)))) (q (q (q (w 0x126c34286a31343 0x424d1c6670c62 0x1082074c0e301d2 0xf7431c843d01c2) (w 0x10c42fa8436934b 0x269e25283350863 0x1a044c8c9910f55 0x187c4b949a98b72)) (q (w 0x1b3434649ab8c32 0x1a324d6c97311d2 0x26be364865d0be2 0x7a24d8c187024d) (w 0x247a163c2c705a2 0x206a4d9c45f08ba 0x26d64d9882b08b6 0x26de3ee87df0f79))) (q (q (w 0x1db24dcc0c90819 0x26f63bc89bb8fbe 0x142a4dfc41b07f6 0xf744df49c18ba2) (w 0x270e3e9874a937f 0x18ec491855712e1 0x19824e2c65d0cc6 0x1a42331c6630bd2)) (q (w 0x26f41ff49c78ce2 0xf74302843f0836 0x185c31e865e9393 0x236446d88e90a9e) (w 0x115c48849cb91c2 0x1f3439149cd88ba 0x14be29785be939f 0x2746228845d1225))))) (q (q (q (q (w 0x1e8c4e9c7b10efd 0x275e2f084f293ab 0x20aa4ecc7d30edd 0x276e40d88210aaa) (w 0x1cca4eec2df105d 0x277440946e98dd2 0x23b416f88b893bb 0x278619d843493bf)) (q (w 0x1c144f1c7c30ee1 0x1f9a4f2c1530802 0x117446c49e78dc6 0x27ae22e892293d3) (w 0x1d224f6c6710d1d 0x1afc4e349ef8fbe 0x27c61ea8376938f 0x198a4f9c7df0f9d))) (q (q (w 0x32441f49f58aae 0x1c40af49f7906a 0x239c36388ea80e3 0x1a94351858f0cce) (w 0x244406488a28d8f 0x27ee3ef87a893f3 0x184c45a49fd8f3a 0x32446049ff8c32)) (q (w 0x3244984a019136 0xa540ed4a039166 0x7ec0f44295853e 0x24cc06488b4853f) (w 0x187630e88a4940b 0x281e45b80c91269 0x1eaa30ec61f0c39 0x3244974a098fa6)))) (q (q (q (w 0x27844554a0b9162 0x1e2c3b249e1914e 0x28360ed837b0e4e 0x244c507c63f0cb9) (w 0x184c4594a11923e 0x190432e4a138c3e 0x247c30c88a2942b 0x2f605e8010942f)) (q (w 0x100a50cc5df0499 0x1a421fdc3fb0ba6 0x5340a5846d0526 0x76c36d87288297) (w 0x17bc21a414d8ece 0x1ca62f184f28db7 0x1d9e15f861f0d21 0x27dc06080c31149))) (q (q (w 0xdd41c983768187 0x27de0f781e88727 0x286e44889070021 0x28763ba878d0e6d) (w 0x1dca50fc2dd03d1 0xffc510c7970f62 0x289615f825a9447 0x1f72513c2d903d1)) (q (w 0x179420049ef93de 0x161c0f44a29849a 0x28b60ca889c9457 0xe32517c9d90f7d) (w 0x28ce2418a3188fa 0x1e7251ac4c30865 0x28e63c88a378fbe 0x143a51dc5f504d9)))))) (q (q (q (q (q (w 0x18ec32e4a3d9472 0x290624f838c947f 0x1382521c48b0959 0x12bc26f4a4588da) (w 0x27ec3ee4a47830e 0x163c352852f13f7 0x292e4fd86a09493 0x1d9a370c6e10f89)) (q (w 0x84c2d34a4d891a 0xe3425686750d5a 0x19422d3c3c9079e 0x27bc4ca4675945e) (w 0x42527c2e90c5e 0x4a2528c0f101ce 0x216a0c6c18d0182 0x294e47a888101d2))) (q (q (w 0x66c439864d04d9 0x2944079887294ab 0x289630f8a2494af 0x296607780e50021) (w 0x1f5252dc90f11a6 0x33c05e4a5d8f86 0x33e2b68688817b 0x7641db804306f1)) (q (w 0x26843414a5f8b82 0x2fc05a801094c3 0x1f42532c12314c7 0x1f4c38b4a679386) (w 0x260c05f812894d3 0x260a535c0e514b2 0x29ac0938123016a 0x1094373878294d7)))) (q (q (q (w 0xc5c2814a6d8e82 0x29c637387da94df 0x1f0c3be4a738d0a 0x1b5a53bc7e314eb) (w 0x43928a798f76 0x29f633b85fc94f7 0x1c6253fc2bd03d1 0xab453f4a818f86)) (q (w 0x453c876294ff 0xa4433b4a7986f6 0x6a412e46778bfa 0x1dbc3e987569507) (w 0x2a1e14e82e8950b 0x96c16b81f703d1 0x2ec0084a8984ba 0x2024545c25b0196))) (q (q (w 0xa4c14d829d1022 0x2a363c687808537 0x2ec5124a8f8e7e 0x2a4e0658a249523) (w 0x2a560d2853d09e5 0x2a5e46f830711b1 0x2a66462856d1199 0x198c2f584270d59)) (q (w 0x299c34144278cb6 0x1c743c6875c94cf 0xbdc15a82c69537 0x2bc41a4185830a) (w 0x278e4f187d4953b 0x15ac182868107f6 0x2a7e30485010a06 0x13fa550c6d70001))))) (q (q (q (q (w 0x2a141ad4aa38c2a 0xe5c2c5435b87f6 0xd6a1cbc5c70b96 0x14f41af4aa5876e) (w 0xc1c4544aa780a2 0xc1c45f4aa99146 0xa442fe4aab918a 0x7040cd81e9155b)) (q (w 0x2ac6373871e955f 0x76a559ca951239 0x278c1fe4a7b94f6 0x7a255bc681156b) (w 0xaac0f44ab9854a 0x239441c82ab8576 0x13d44c287569577 0x261438b4abd86be))) (q (q (w 0x2afe012825a930b 0x1d6a560c1f704b5 0x2a72561c6fd0f62 0x2a141ff40b18162) (w 0x27664ec86f8953b 0x18544ff81a5129d 0x2a2e1558a8a958b 0x1c6a563c98b0e65)) (q (w 0x2a2a564c6fd0f62 0x22e2565c19b0382 0x2272566c27304fa 0x239441c82791596) (w 0x2a4c0084acf84fa 0x1b9c3bb4a919522 0x1dde4e1876e8dcf 0xde24e1c0d910a5)))) (q (q (q (w 0xa40084a93876e 0x29ce539874e95a3 0x572371c6e30fb1 0x8b404b47d98266) (w 0x2b56138885295a7 0x6ba56bc7df0ea9 0x9dc46e41af803a 0x2b6e13b88da95b3)) (q (w 0x2b763c6879909e9 0x17f256fc0570125 0x185c32f4ae187da 0x1f7c38a445988b2) (w 0x2b961f2843295c7 0x2b9e205846d0d01 0x29aa53aca750835 0x35c210446188c2))) (q (q (w 0x2bae3bd842095d3 0x18e41328a8f0841 0x2bb630c865e951f 0x96c577c2af1571) (w 0x2bce0fb82c095e3 0x198a57ac0a507d9 0x11044534af788be 0xd0a57cc811114a)) (q (w 0x17ac35683a908b6 0x18f432d8661084e 0x147428c803f05fe 0x196c30c88b6884f) (w 0x186432d4afb84f2 0x109c57d882e95fb 0x109e28c863d15ee 0xd7a576c45f15d9))))))) (q (q (q (q (q (q (w 0xc142054a9b9536 0x2bb413b88b695ef 0x1b44476827d105e 0x2bee21385190c7a) (w 0x103a57fc9e307f1 0x15ac1004b0187ca 0x2c163ef87909607 0x109e21386c115f5)) (q (w 0x1a1257dc49b0d45 0x11e42088b0793c6 0x2c2630582a10166 0x1a0a585c0e1151d) (w 0x1e4c3e884f50492 0x63c5324b0d8c16 0x83c0454a6581e6 0x96c5418ab8841f))) (q (q (w 0x2c3e0f781b09573 0x96c12c82f70196 0x16f2588c1910562 0xacc1db88d11532) (w 0xa400e825b06e2 0x233443981b1004a 0x181c35986829627 0xacc46886671532)) (q (w 0x2c5646688c50526 0x78417b818b05c9 0x2c4c58bc1ef03ba 0x1f543d68b1504b2) (w 0x2c5c0d84b1991a6 0x2c4a58bc25b004a 0x2c5c0fb8b151322 0x13c2589c8d310e6)))) (q (q (q (w 0xacc4688a990c0e 0x14340e58b1304b2 0x2c643e187950f42 0x233446984e50b1e) (w 0x155c313863b118a 0x198c32e852b0aaa 0x2b3446386190da2 0x116c13982791136)) (q (w 0x2c6e52585ba9627 0x163c31786670ada 0x23b447588df11c2 0x1b2436886c111ce) (w 0x14ac2aa85570d5e 0x190422d865f0cba 0x15b43598b1a963b 0x199c2ab88b10b1e))) (q (q (w 0x14b445b86630c5e 0x22ac45482cf0da2 0x185430c89ff113a 0x9e422d8b13163a) (w 0x124421788a69627 0x2c7e55386a70656 0x2c8631787570fc2 0x1f0c3aa87e3163d)) (q (w 0x14343ce87a10fbe 0x1f4c3c984f30396 0x139429a82791642 0xad41004b1f8c5e) (w 0x23c08680610162 0x1f0c3d886ef0dfa 0x1fbc3ac875b02fe 0x17241db83d906c6))))) (q (q (q (q (w 0x13bc279856b033e 0x2902030c22f0892 0x172421784a50b06 0xd8c19583b7114e) (w 0x1e4c3e98757154e 0x8bc58f858d00c2 0x17fc2f786590ab6 0x1444578aa91142)) (q (w 0x1b4430b88a50892 0x13941408a170a6a 0x186445586151152 0x18613c89ff0cce) (w 0x113c453849b131d 0x7a445b80610cc6 0x112416786d110a2 0x35c16682c50596))) (q (q (w 0x22bc44e88ab00a2 0x9b443788a51552 0x185430b8619142e 0x1904589828104f2) (w 0x13cc0e5850e80c3 0x1d743c687990f4a 0x22a41af84e50c1a 0x290645185351552)) (q (w 0x2a9e06c82cd10a1 0x2c7e28585db0d4d 0x2c8e24d8b218b1e 0xb341678851116e) (w 0x1f0c3c687e30f4a 0x2a9c210877d0f02 0xcac52085511162 0x229c452863507ba)))) (q (q (q (w 0x196c21d844f08aa 0x1b4429a80510cba 0x9e444e88ab1146 0x2c440684b258c82) (w 0x96401280a10356 0x2c9e57781e904b6 0x159c47f8af50bf9 0x3fa57ac5690716)) (q (w 0x2c9c007c00f0016 0x1974227845515ea 0x1b4416682c50596 0x5dc04d4b298c82) (w 0x284068810d0036 0xaac0f881fd0152 0x4140d5825904ba 0x2c8c42a4b2b81ae))) (q (q (w 0xb6416b8b2391da 0x2cac0f44b2d8c6a 0xb7416d8b229657 0xf0c3f98b2d1656) (w 0x2a5c1db855111ce 0x1f8c3d2835f06c2 0x1f0c3c686f70eaa 0x1de43be87810fbe)) (q (w 0x18d41ee832b0842 0x113c22a88dd11b6 0x190457e865d0876 0x2364472887701ae) (w 0xcac24d841c9647 0x32c1604b2b888a 0x440d6825904ba 0x2cac46e80fd01ee)))))) (q (q (q (q (q (w 0x7740f182db10aa 0x2cb643b88d701ae 0x4414481ad04b1 0x3f407d80f705c6) (w 0x10842f0850a965f 0x2cbc46e84450656 0x16ec2b688df165a 0x1f0c3d4877d0f42)) (q (w 0x1a843ee87e30fbe 0x239c333862f0b1e 0x1b0436788eb11da 0x14459186af0d92) (w 0x21dc47088d90a6a 0x9b406b8b2911ae 0x4143208061164a 0x1acc35040619626))) (q (q (w 0x20da598c6670b1e 0x5dc0c8810d015e 0x2bc23c84109667 0x19742fa8408966b) (w 0x96259bc455090a 0x19742f8868f09f6 0x34259cc6190cc6 0x126c4294b3b8142)) (q (w 0x176c11686a7058e 0x163c1e1850b0fe2 0x1a3c2c382c8967b 0x283a2c3c6710566) (w 0x6ac12c4a0f889e 0x2cca5a0c2c9167f 0x13724e1c18b1386 0x41c248841108da)))) (q (q (q (w 0xd84210841b076e 0x1f0c3aa876d0efa 0x1a843ee87e30fbe 0x234c33386b30b1e) (w 0x18d446588731682 0x18241ee832b088a 0x1c043738b349667 0x11140c889c3106e)) (q (w 0xb5442946e78c12 0x108459880d911a6 0x1dbc3e9877b0fc2 0x2ccc1588837166a) (w 0x18d45558551119a 0xf7432d832b088a 0x115446086e70c12 0x1b4450788c30cba))) (q (q (w 0x1082380c8bf0c32 0x1dcc3bf83ff020e 0x1c041af875b0f62 0xcac22286350c12) (w 0x115446083dd117e 0x1b4450788c30cba 0x2cf446941078c32 0x2aac2a88587119a)) (q (w 0x270c1af836105ee 0x1bdc3aa87e30f4a 0x1e043ef87c30f1a 0x232c43987790efa) (w 0x230c19584450c6a 0x22fc30c86d1141e 0x7bc12c47018566 0x62c17b82c71387))))) (q (q (q (q (w 0x1c0421080d910a6 0xf7408388d10566 0x197432d84551182 0x111431a88cb10e6) (w 0x1b4450788c30656 0x432083c8bf0c32 0x3640bc8b2b1332 0x7ec41b82c710a6)) (q (w 0x96c12c848d0152 0x21cc159868f0d22 0x283c46184451196 0x1c0646986190da2) (w 0x434429817f0fe1 0x2a40fd82c70462 0x96c12c82f71546 0x20dc46682b10aa2))) (q (q (w 0x2cd41828aab1662 0x1d543b687e306be 0x1df43ef87c30dee 0x232c43984210ef2) (w 0xf7419584450c6a 0x283c46186e70c12 0x266645f86190da2 0x96458b81ab058d)) (q (w 0x2cc61688aee9547 0x3644298b339546 0x230c46588731332 0x234c30c86d1141e) (w 0x1bdc054810c9333 0x1de418287df081e 0x5e424d8b2b131e 0x263e222805101b2)))) (q (q (q (w 0x20dc4c782d110a5 0x232c43982b115de 0x263c551885285a3 0xb4412d80cd106e) (w 0x23444cc88c108aa 0x17d431d88d30e02 0x230c08385f10be6 0x1b4429a8051141e)) (q (w 0x232c46388bf0c32 0x184439889b159a 0x18613982791626 0x2bba042c0850131) (w 0x2c4e4b182d18596 0x19f44be4b3d9122 0x13c41fe846d135a 0x2534272852d0c1a))) (q (q (w 0x67c0fd81ab0152 0x17a42f8825904b6 0x2d1623c83fc9687 0xbdc0c8884b015e) (w 0x1abc359896d045e 0x2c9a5a3c60912fa 0x2d1c4b989ab0d9a 0x1e443f18b4304da)) (q (w 0x1df43ef87c30eda 0x25d424d841f0ef2 0xb1416582cf03d2 0xfbc1ee8441167a) (w 0x18d44488963020a 0x23a4166886701b2 0x2d0e1eb8094967b 0x13403b891f1006)))))))) (q (q (q (q (q (q (q (w 0x4340b6804300a2 0x1f7c3e186f70e16 0x17225a4c7790efa 0x163c4b68b4b87aa) (w 0x1b7c35386af0b1a 0xf5c1b846df8bba 0x10c02683051006 0x1bdc3c8810d09e6)) (q (w 0x114c36f87dd0fbe 0x2cac20f891f0ba6 0x126c06c86351692 0x2d2a36fc52d09ca) (w 0x16342c7896d0da6 0x4b40978a0c9697 0x5ac0db8391169b 0x1c440ec84f309e2))) (q (q (w 0x1f7c3a887150f22 0x181c35387dd0fd2 0x135c24289730cce 0x25842d583a3075e) (w 0x25d4447890512c6 0xe464ab852d09ca 0x2d3e2798b050fb9 0x25cc33386070d4e)) (q (w 0xdbc18284070d26 0x25d41c885c90ab2 0x255c4a6852d09ca 0x1f7c3d485ba8723) (w 0x25b43ee856d16a3 0x1b3436986a512e6 0x27ec2df4b538d5e 0x2d5e359897d16ab)))) (q (q (q (w 0x13344b6869312e6 0xbdc1c883b707aa 0x42c48f8b4b16a6 0x14b436f843b088a) (w 0x6ac0fc849b129a 0x25d40f581fb03de 0xb1416582cf03d2 0x255c31a889112c6)) (q (w 0x2a412c819f01b2 0x96c066884b02f2 0x22cc3128273119e 0x219c085c28104f2) (w 0xa0413988cf059a 0xdd41ea85588723 0x2d5434f4b5986e2 0xf544b6858f0d66))) (q (q (w 0xe425aac667076e 0x258c59e893105a2 0x22cc4ab88e91122 0xa0403088cf04f2) (w 0x11345ac439184e6 0x27664ec810c96b7 0x14422483070806 0x24c423c8b5b123e)) (q (w 0x2a400d8027129a 0x17fc4d586230c4a 0x212c12c825702f2 0x2bbc0f4897b0352) (w 0xb1416588671436 0x35c07e80fb01ee 0xe444a0864d04da 0x224447488b3119e))))) (q (q (q (q (w 0xa0413c806112c6 0x170c100406184e6 0xf241b84391845e 0x15842d4844d0b87) (w 0x9c29285290722 0x17b431180210036 0x286c0d4825904ae 0xb3c13680fd01ee)) (q (w 0x258c16581e915de 0xe4632582c51122 0x1a9a5adc7c30fc5 0x11045aec98114ee) (w 0x14a433389310b1a 0x18c42f689ab0c4a 0xdc420384d696bf 0x2c9c1e483af08a6))) (q (q (w 0x14ac2a68b530b52 0x16344ba889112c6 0xf241ea85a896c3 0xdf436985a896c7) (w 0xdcc2298323164e 0x258c5b08b6306ee 0xdce4a689071122 0x2604401817f1691)) (q (w 0x114c1b68931012a 0x2d244c0436d8876 0x2d3c4be4b618882 0x101c4d686070d66) (w 0xc140bf8b611262 0x18c404a83711006 0x1022203c0a90936 0x5fc5b0893108fa)))) (q (q (q (w 0xf3c1b48803071a 0xdb420383d70792 0x17dc2fd84e312da 0x149c294852b0a9a) (w 0xc018803706e6 0x41405480a101fe 0x7ec0cf8631120e 0x2d7c12c81f903de)) (q (w 0x250416688670936 0x35c16789750722 0xb2c0f48aef04da 0x192c162889112c6) (w 0x1c4a1b4c94d11d2 0x81c0de81db139e 0x5ac35381d9025a 0x1c2c3f1871d02da))) (q (q (w 0x107c3e1878d0bba 0x4345a486fb0dfe 0x18c4447896102f2 0x5fc5b041bd8936) (w 0x33404889311006 0x14f40de884b0322 0xc401b8051088a 0x253407f891f005a)) (q (w 0x6ac05480a106d2 0x67c0f781f904b6 0x18c424d8b5f04b2 0x25d40f583911282) (w 0xb3c4338aef03d2 0x35c16682c50596 0x22cc467864b04da 0x4144b1889111d2)))))) (q (q (q (q (q (w 0x186459441bd8a0e 0x2443f787f3040f 0xda6082817702fe 0xdb630b84550cb9) (w 0x34e44e80d30da2 0x1bfc1b9c9e712f9 0x1abc364810d11d6 0x272c32e8051088a)) (q (w 0xe4631883ef08aa 0x13446c8b430fe5 0x1f7c37b810d00a2 0x236c22089810ef2) (w 0x18c406b83690722 0xdc01880a90936 0xc06986191652 0x104c050810101fe))) (q (q (w 0x196a203c10502c6 0x149e31e854b0d9e 0x82c17181e10469 0x7740f082e28bf7) (w 0x151c27485248e27 0x5e41c849ad8c7a 0x9640ab883901a2 0x17ec20387130362)) (q (w 0x34c30c8b290a4e 0x40407f800b0006 0x141c08280a90142 0x58c06b84130c7a) (w 0x2272005c49b0d32 0xb2c0f4415784ba 0x226c203c2c50723 0x55c12e88af139f)))) (q (q (q (w 0x22725a1c27304f2 0x2d0c30c88af139e 0x3fa4e7c27304f2 0x2b025a1c0050006) (w 0x3c0d981b10c32 0x1b40b041b39686 0x11b43f78191056a 0xffc1fc83c30162)) (q (w 0x1f7c3aa876d06c6 0x2aa430680510ef2 0x229445183dd1302 0x14e421d845508b6) (w 0x22c436888a90cba 0x9e4293815704ba 0x104c0d980d70c7a 0x16345ae4b4f820a))) (q (q (w 0x14a457c88a50cce 0x17b430b861913fe 0x2c0d989cf169e 0x26b431e828104f2) (w 0x104c0b1800f01ae 0x2e24d8631020a 0x226c4e7c2cf116d 0x2d760ab825d169f)) (q (w 0x2d7e30c8b4f1139 0xa244728a1f11d9 0x40406982591652 0x3c0d88b5d0142) (w 0x18f45af81051686 0x1f4c37c810c801f 0x7e43b7836916cb 0x14412c83ff03de))))) (q (q (q (q (w 0xaec1ee8a970c1a 0x116c06888db11b2 0x1b0432e843b08aa 0xdc594871311be) (w 0x40407f80d30062 0x2d0c06b80a90142 0x406082841302c6 0x3c08081b316b9)) (q (w 0x4140b1800b16be 0x26b431e827304f2 0x81c42a400b8826 0xd8a007c85310a2) (w 0x2a141b141018eae 0x2a41e183ff06d3 0x183402882570fe2 0x2aac0f7822d07ba))) (q (q (w 0x116c17b88c1117e 0x1974157843b08aa 0x233436882c70a72 0x226c56688cb118a) (w 0x2d76139827910e6 0x15b433386b3156d 0xf74220860d08f2 0x2f415e88db11d6)) (q (w 0x20e454182590152 0x4454581e90352 0x239446f88e711da 0xb6c46b8877113a) (w 0xb7c07a80f905ae 0x149c0b88b5d059a 0x18f4005800f135a 0x5c6082827904e6)))) (q (q (q (w 0x22745afc2cd1135 0x2c00781710c32 0x2e1398279020a 0x5c630c826d1135) (w 0x2d76566818b16b9 0x5c429389ad04da 0x9e4139863d0016 0x2da631e826c96cf)) (q (w 0x5fc5b5c9d907fd 0x8b412b87f10152 0x271c4684b6d83de 0x2daa373c6e70992) (w 0x20da5b5c179015e 0x18340288b6b1622 0x230445f8aab07ba 0x197421d845508b6))) (q (q (w 0x231442986d101b2 0x2da4439889b159a 0x9e4005817116ce 0x2e4d6863d04e6) (w 0x18645b3c6d1141d 0x2da644d8acd1186 0x229c594cb2904d9 0x1e525b7c6d1141e)) (q (w 0x13d43418b7194ba 0x96c0cf829316e7 0x2dd6303889d02ae 0x9645bbc2890581) (w 0x236a5bcc0250196 0xa4580ca971602 0x15b45bc815716ea 0x23b400887130cce))))))) (q (q (q (q (q (q (w 0x3ec07b854f11d6 0x1abc36486c101fa 0x113c507826d0cbe 0x237c47388dd0a72) (w 0x2dbc46b8877113a 0x2da431e81050a4e 0x10ba5b7c27904e6 0x152c32c85a9094a)) (q (w 0x227445382cf0596 0x18642928529115e 0x2da45b785ed0bde 0x6f431e89ad0016) (w 0x9cc140827900c2 0x113c133843480c3 0x19042f78619114e 0x22745b388a6837b))) (q (q (w 0x250c23c83fa935b 0x13243d886930ee6 0xbdc42083070e36 0x2a4588893703b2) (w 0x7ec0d5819f03de 0x2bbc0f4825904b6 0x244c028820d058a 0x115422d852b124a)) (q (w 0x197432d893d0876 0x66c0da86d1141e 0x2ac40ec4b678c82 0x18bc36380510fd2) (w 0x70c2aa88e111b2 0x67c01280110362 0xb8c144825904b6 0x1244254820d0e26)))) (q (q (q (w 0x6d421a843107d6 0x14ac35788d70336 0x23b4320844f0cbe 0x962363ca0f0d82) (w 0x163c2df4abf957e 0x153c1b888e1076e 0x11240864b798a56 0x1eac5bc88d900a2)) (q (w 0x1a143e887d30df2 0x20e4304817908f2 0x32c00d802711b6 0x199c46b80a9017a) (w 0x2de402888d896f7 0x1f4c38b87ab03b2 0x181c2b686830fa2 0x6b4014801d11be))) (q (q (w 0xa4c5bd8157033e 0x3dc0088855157e 0x1b1c06b803b01f6 0x23ac47688e70cce) (w 0x1b2436086cf0a56 0x113c507865f0d5e 0x26b45b388d711ba 0x6d413c8641037a)) (q (w 0x2bba0dec0610336 0x66c12d86c7841a 0x127c2174b7992c6 0xf241e7838d07d2) (w 0x9625bdc44d06e2 0x258c0cd80250d8e 0x10d25bec8b316f2 0x2dfe32680f707d6))))) (q (q (q (q (w 0x7a40c8848b00e1 0xb14068813b071a 0x2bbc20283e90952 0x2dec21a8431134e) (w 0x286c019803b037e 0x258c0cd844d16fe 0x57a038c64d120e 0x4ec1c681910916)) (q (w 0xf941f484a501a2 0x19345bf84350862 0xc1c4eb83fe82bf 0x112c498860d07d3) (w 0x1dcc3c9815f0876 0x1c6c38b87b10fa6 0x67c4a6853d03b2 0x7a412c81ab03f2))) (q (q (w 0x83416682c515de 0x241c4b1819b036a 0x269e038891f0152 0x275e01d80f71435) (w 0x1c448f8051134e 0x22cc0828b7916fa 0x7d40f983a0934f 0x94c038832105ee)) (q (w 0x12f425d86250c46 0x7a421a84b90966 0xe34106819b058a 0x10e42528963093e) (w 0x241c2f7864d13ae 0xbdc0f782568967 0x12f40f484b315de 0x10d410682c50976)))) (q (q (q (w 0x258c0cd89d70872 0x582259c5ef0c9a 0x2bc236884b0322 0x13cc2f083ff07f2) (w 0x1ec43e987730f26 0xc1c0ec871b0e2e 0x247c028853d0892 0xa400e802316f6)) (q (w 0x241c4b18257033e 0x258c0cd86c693af 0x145c2e64b799166 0xb140f445178b92) (w 0x145c5c0c22f16fb 0x25b4369820d0392 0x258c0cd856b0ada 0x2e064b18b809707))) (q (q (w 0x99c21c84bd0869 0x1acc4b68b8105ee 0x1abc0e082cf12ea 0x176c272868112ae) (w 0xd8c1db8b8309de 0x1e343ab87d50f32 0x1dc43ba87d30f86 0x112418383fb0ede)) (q (w 0x11e448f80510a7a 0x6c013884b16f6 0x2de44eb80a90196 0x253449884b30006) (w 0x17fc4d586230c4a 0x250432689a70bde 0x258c48388e91166 0xa0413c8105037a)))))) (q (q (q (q (q (w 0x6f6030819b036a 0x269e3b687e3168d 0x1de43be87df0f86 0xf74220898113af) (w 0x18c44d586251262 0x42c0e180bc96f3 0x126c5bc825b120e 0x7a4166886701b2)) (q (w 0x2bbc1678975058a 0x66c13c88b3041a 0x25ca085c28112c6 0x1db43f186cd168e) (w 0x5dc3ef87c305ee 0x26045b087790efa 0x42c49883dd0882 0x96c0fc81ef0152))) (q (q (w 0x18c424d8b7904b2 0x219c4ba81e901b2 0xb3416782c515de 0x22cc4b1819b041a) (w 0x2ada085c28104f2 0x199c4ba4b4788f2 0x2e0635786c50d0a 0x1de21f3c3e71435)) (q (w 0x42c4744b8595c6 0x42e0de80610502 0x2e1e028804d0fed 0xfb259ac6091669) (w 0xe2c47f85fd0146 0x96412e8aef0ad2 0x2bba5c4c6190c82 0x21a25c5c2b312ce)))) (q (q (q (w 0x1324086869301b2 0x7ec17b82cd02ee 0x2e2c55f81b103de 0x197421d80af166a) (w 0x2e3636886190c82 0x2e3e1ff80a904b5 0x211c306830715de 0x1dcc37e8b8d1086)) (q (w 0x1440ec871b0f62 0x2c4421d852b036a 0x144c5c4819f0a8e 0x11541068afd0392) (w 0x190436886190cba 0x2e361ee819b0826 0x3640ec8ac90219 0x5dc0cb8859170e))) (q (q (w 0x6c40f782f7059a 0x20f457780af157e 0x14ac0da8b8d1236 0x151c588845b0876) (w 0x7242898b89033e 0x197422a820d15fa 0x104c32086d10c32 0x36442d4ac98336)) (q (w 0x1bf41668177021a 0x1c6c0f787b105ee 0x96c0ec81b10152 0x24445778051157e) (w 0x2e240cf8ac9125a 0x8340e485130a8e 0x14ac209819b036a 0x116c22a843b15fa))))) (q (q (q (q (w 0x190436886190cba 0x15a41c58ae08dfb 0x2c440d584f703d2 0x2bf412c825b01a2) (w 0x1b4430c865d08aa 0x159c5704ac98c82 0x2b2457785690716 0xc00681bf058a)) (q (w 0x197422a86fd0012 0x104c0cd81050c32 0x1e9237ec6d10c82 0x1e042888ac98f1a) (w 0x22dc06c8b2b0b1e 0x18d416682cf10a2 0x29042a888b10656 0x229445180510656))) (q (q (w 0x14ac21d845508b6 0x6d4570c65b0cba 0x22ac31a86d10c82 0xff25c3c2790386) (w 0x1de423c87df0eda 0x107c41a8b898162 0x7a406c849b056a 0xb141ee8851116e)) (q (w 0x229457c82cd059e 0x2e1c2ff861713fe 0x4140e188ab0c6a 0x9e445784130336) (w 0xf745c48980970f 0x17fc30b88a515f2 0x2e2641a8413020a 0x18341ee80b1168d)))) (q (q (q (w 0x22a4452856d0d66 0x151c21d84551162 0x2e2432d865d0a4e 0xadc41a88b50cce) (w 0x364318849b056a 0xb1442888b703d2 0x1b4432082cd059e 0xad40f44b47915e)) (q (w 0x2d1c0e442a7854e 0x1bf45c386fd0336 0x2b825c3c20d04f2 0x18d4368864104f2) (w 0x584240813a95c3 0x64417b81f302b6 0x2e2424d88b68277 0x2b844ff813b059e))) (q (q (w 0xb1442881e901b2 0x2400180d3059a 0x41445581c90c6a 0x22bc320819b036a) (w 0x34e368820d04f2 0x1f8c45886b312f9 0x1df417b87c3045e 0x2be45c489810322)) (q (w 0x41430b89ff114a 0x56e31886d10826 0x8b457cc3c30fdd 0x6443aa82f706c6) (w 0x2dac3bc88350fbe 0xc1c30683dd1302 0x228c45488a500a2 0x151c21d84551162))))))))) (q (q (q (q (q (q (q (q (w 0x1974293852b0a9e 0x18c424d815b0cb6 0x214445b81e901b2 0x190416682cf058a) (w 0x34c0adc8af0da2 0x9e437e8b87041a 0x18341ff40d38336 0x21525c6c8df152e)) (q (w 0x3642c78b9193be 0x18d419584210a22 0x151c2a888e111ce 0x1dcc3bf879d171a) (w 0x1c6c38a87b10fbe 0x23641ee805103b2 0x10ec22a845b11b6 0x190457e865d0a56))) (q (q (w 0x96c0548259033e 0x116c1b84b938c32 0x16fc02883b711b2 0x1f7c38a87a903b2) (w 0x4401986a10fba 0xc1423c88390176 0x66c0da83ff07fa 0x182433380a911ae)) (q (w 0xdda5cac5310b1e 0x236446f845b0aaa 0x10c02884e5076e 0x1eac0ec850d0b7e) (w 0x1dbc3e987170f3e 0x6d42c78531172a 0x13a40d58aae972b 0x28c55b856d11be)))) (q (q (q (w 0x70c567801108f2 0xf743048b9511c2 0x239446b86410336 0x2a412c819f157e) (w 0x239c357861904b6 0x23b433386310d9e 0x2e4c36488eb0d82 0x9cc0da8279113a)) (q (w 0x1840de810b01a6 0x23642aa88de972b 0x16ec028856d172f 0x1f7c38a87a903b2) (w 0x23842c786a10fba 0x2f432f81c30a56 0x19040cd81b508aa 0x2e66333861911ae))) (q (q (w 0x2e6446d84411729 0x23ac47688e70c62 0x1abc36486c10d9e 0x96412d819f1726) (w 0x227430c81b504e6 0x1840de810b01a6 0x2e142104b9384f2 0x8340f44b8583b2)) (q (w 0x23940cd82ad057a 0x1441958b84972b 0x1e725c2c44107ba 0x143434189f393e6) (w 0x1d4a5ccc4e50ada 0xffc188876b0f9a 0x1241988573078e 0x16fc0848051009a))))) (q (q (q (q (w 0x1dc40ec85110b76 0x1f0c38b879f0f56 0xf743e887d50fa6 0x12629886090882) (w 0x1a1423c820d1575 0x163c2988b990092 0xa4c46a819b036a 0x23ac33386090d66)) (q (w 0x34c13c889d172a 0x42655a86848093 0x70c5678479015e 0x1824333804911c2) (w 0x235c5ca88eb0d66 0x9e4069889d0c32 0x12622083dd0526 0x182433384790211))) (q (q (w 0x29fc47541098d66 0x7040e18acf0212 0x186447288d70336 0x275421043118526) (w 0x6fc00843c78a22 0x20e455d80bb0196 0x2a45ca88eb0212 0x66c024819f04ba)) (q (w 0x34c44e861911ae 0x11041ee829304f2 0x143c564875c8093 0x1394028832b06be) (w 0x155c46f88d9152e 0x2bf4470852b0aa2 0x186432086cf0a4e 0x3645c845738882)))) (q (q (q (w 0x161425684dc8ea7 0x1a0c282846d11d6 0x17442ed84e307fa 0xc141db85b10b66) (w 0xd84288850f02ee 0x1db43d2810d06be 0x2a43e786f70eaa 0x1e0412e87df0f1a)) (q (w 0x2e14210819f0ef2 0x235c470855b0656 0x11041ee861911ca 0x1b0457e852b11ce) (w 0x138e46c80510c82 0x16ce5b582df10a9 0x151c46f8a970c1a 0x1d4c27181c3159e))) (q (q (w 0x197422d88d900a2 0x12447686c115fa 0x6d4139857311ce 0x227430c88d70c82) (w 0xf74149827901a6 0x1442d940498882 0x153c2a388d9152e 0x1b040e18acf15fa)) (q (w 0x18d4476875311c2 0x110402485cf0c62 0x235c320827307ba 0x9e4069889d0c32) (w 0x76453487d08093 0x181c2b6819f0d06 0x2f446f805102ae 0x141c0e185471396)))))) (q (q (q (q (q (w 0x235c0cd81b50502 0x14ac32e86af11b6 0x227430c86410cbe 0x181c5cc44e384f2) (w 0x1f0c3f186a08b67 0x144437bc7a10b9f 0x155446c832b0ed7 0x23842c785b311be)) (q (w 0x199c31884e31397 0x14ac47588ed11ce 0x1abc36486c10d9e 0x236c22a865d0cbe) (w 0x18645c982930092 0x42c32080d3113a 0x1840da8279037a 0x66c10681c68217))) (q (q (w 0x138e0578108837b 0xacc15888d1106e 0x6c412c49d58526 0x2d741724a6983c2) (w 0x9e444d861916d2 0x29a41398281119e 0x275410681c50006 0x10ec22a88c107ba)) (q (w 0x196c32e88cd0a8e 0x1a640de863d0a4e 0x226c30c8b690336 0x233c56686d104f2) (w 0xbda0dec2730502 0x2dac5b688370322 0x18340f4885301b2 0x23145558a6905aa)))) (q (q (q (w 0x71c0e285470006 0x196c465819b041a 0x23041ee845b0876 0x186431d865d08aa) (w 0x22fc02886c70da2 0x234c31d865d08b6 0x2da430c86d1037a 0x233c44d8acd1196)) (q (w 0x9e4030819b0216 0x2bba030c2730502 0x232c469810b85a6 0x9cc13c88731136) (w 0x18645c38b66837b 0x41432086191652 0x1b1e1678974838f 0x273c0de8281038e))) (q (q (w 0x273a0dec279037a 0x190459441c784f2 0x1bf45b34ab58c32 0x1bf60828619156a) (w 0x71e14081c70d8e 0x5fc1b08ac30219 0x1fc406c83c30152 0x8b442988cd04ae)) (q (w 0xb2416a822f03de 0x230402886e705ee 0x10ec1b28455117e 0x18ec32d865d0a56) (w 0x2da446986d10c32 0x233c439889b1196 0xa0413c81bd038e 0x5fe030832504e6))))) (q (q (q (q (w 0xd942958107118d 0x1b4430c865b0cba 0x6f658b8258820f 0x71e3ad89d30841) (w 0x1444c789991181 0x17cc30c86990696 0x14ac31e88c70bea 0xea425849d38caa)) (q (w 0x26644684ac388ce 0x22fc02885350e02 0x115422d88c71182 0x198c2f885f30c7a) (w 0x2b2630c86d10cb6 0x230441b898f10a5 0x137c4cc81910316 0x1c041d483a711a2))) (q (q (w 0xbfc1a580510682 0x14ac20986190da2 0x19542fa85f30be2 0x18f446386991592) (w 0x263e3e9879e8e03 0x139458a89f30a15 0x233446281bd0b1e 0x1c0445f85570aaa)) (q (w 0x21cc192863d118e 0x14ac31886190da2 0x6f2380c6991592 0x149c2a388cd13aa) (w 0x230402883dd020e 0x10ec1b28455117e 0x186456487010cba 0x21cc44d8b690da2)))) (q (q (q (w 0x9cc1408279119e 0x2f412d41078d32 0xf45778b2706cb 0xbfc13682c50596) (w 0xc1c54d81d88e03 0x6ac4a684490a7a 0x67c05e81e91262 0x2bbc12c825b058a)) (q (w 0x1c040da803f0382 0x258c17f8325020a 0x266602886fd1122 0x212c05d80cb1435) (w 0x275605483fb08f2 0x6441ff80af1095 0x7bc27982f70bc2 0xfc13649f3833e))) (q (q (w 0x27cc12b4a9b807a 0xb1416581e915de 0x95a594c89112c6 0x27545944b5d833e) (w 0x1e343d887990ee6 0x11241af875d0eb6 0x2534498853d060e 0x17fc4d586230c4a)) (q (w 0x2a6c37e83251332 0xb2c0e4499980a2 0x135a5b3ca9b1653 0x7a4577813b091e) (w 0x3dc2148a130c4a 0x1c0416682c50596 0x22444b18b6704da 0x135c065848e96cf))))))) (q (q (q (q (q (q (w 0x2842148a131436 0x2f44b1826d0e02 0x2ca417f88911536 0xe141d483a716ce) (w 0x26641a2834706fa 0x1bf444882ff020a 0x2ca2380c34b1536 0x2d724ccca9b1122)) (q (w 0x1c743b981d913aa 0x1d743ad878d0f62 0x24c4183844906be 0x1443118625129a) (w 0x284e23c85368e3b 0x2d9e0d5884b129a 0x112430481e90176 0x9449882c51436))) (q (q (w 0x96c12c80bd033e 0x26640e08aef0e3a 0x258c17f8325036a 0x26662a08a9b1122) (w 0x96405080251435 0xc1c55e4b6d84b6 0x188c224894d0ada 0x1c7449881cb0bfe)) (q (w 0x9b41768b6d0c4a 0x25cc4b685411332 0x1c0435786cd0da6 0xc94140827900a2) (w 0x1c060838a9b0dfa 0x95c42581f902c1 0x1a044ea846d08f2 0x1f0c3d887d50ee6)))) (q (q (q (w 0x1c7627a87950f2e 0x2c6a4ccc49b16f1 0x25b429c856d0b1e 0x18bc33386af0da6) (w 0x156454989a8957b 0x16b4359856d0b1e 0x72c27849a98cce 0x1e7c3ca8a938a1e)) (q (w 0x1f443ea87d30f86 0x5aa58dc52d09ca 0x142c000869d0256 0x1eec384879f0dae) (w 0x76c3c987250fa6 0x72c0db81bb09e2 0x1a7629684e50c5e 0x2de62cc859b1419))) (q (q (w 0xf140ed807b0119 0x1f2c3c587690e4e 0x12741bd875f0eca 0x13bc1858b790d4e) (w 0x1f0c37687910fc6 0x143c3ce87a10fbe 0x1a0434382990d3a 0xe3402684631636)) (q (w 0x2542b585831006 0x25b411783d50402 0x5e423c852d1352 0x212c010801b004e) (w 0x4c0d4897b04ae 0x286c045862f09ca 0x3dc214833512ae 0x24c44cc89410676))))) (q (q (q (q (w 0x188c3128667129a 0x7ac5b685ff1356 0x35c43381e915de 0x9b416682c50596) (w 0x258c4b082ff064a 0x2a6c44789051122 0x41c37e8701123e 0x4b40a7404d8502)) (q (w 0x126c4eb84209353 0xb1443381e901b2 0x2bbc1ee8441059a 0x275e318889112c6) (w 0x275c498862506c9 0x70419d8aef1282 0x22444b182ff064a 0x6b41f343659536))) (q (q (w 0x114c18b825d081e 0xf9e3118891017a 0x2a6c44883651651 0x41c37e8701123e) (w 0x1840bf804d0502 0x7e40f78b6086cb 0x18c406c849b02f2 0xb144a0886703d2)) (q (w 0x724498833b059a 0x83442580a9017a 0xacc548825b04b2 0x1341b289731356) (w 0xbfc54d8701123e 0x41c37e889112c6 0x136140806102fe 0x1a9a1b2c20d0391)))) (q (q (q (w 0x1f0c33387018fc6 0x142c34787a112e6 0x2d2c272852d16a6 0x6ac0fd81ef129a) (w 0x126c0f48aef04b2 0xb3443382c50596 0xc9437e889112c6 0x2d224ebc6fd12ae)) (q (w 0x7e40f7884b02f2 0x96c12c80a9019a 0x126c59581e915de 0x24c416282cb01b2) (w 0xfc1668b3d10ce 0x275c48f8347088a 0x255c448896305fe 0x192c32686fd1282))) (q (q (w 0x1342f485f10c4e 0x1840bf81070502 0x16ec4fe850a809b 0x1394359856d0b1e) (w 0x14ac2ab88a91162 0x1974331861513fe 0x290237ec62f08b6 0x185430b88a50892)) (q (w 0x228c02882811166 0x18bc37e8b2504f2 0x41c32083251156 0x22cc368806102fe) (w 0x1bf61408279009a 0xf740e3c1c706bd 0x2a9c45488a5060e 0x1114295854708aa)))))) (q (q (q (q (q (w 0xc944d6865b0cba 0x1840bf81070c82 0x9e402688b30da2 0x275e02886fd0502) (w 0xb2c4378b4702b5 0xedc23684d682b7 0x1acc2b685c10d02 0x10b4331854b1162)) (q (w 0x5c40ad88a7089e 0x22a42ff86d10c82 0x27f64ff86670c2a 0x1464453844f0cc1) (w 0x5fc083864101a6 0x13445986d100c2 0x34e37e828104f2 0x1f0c3ea87ad13f9))) (q (q (w 0x14f4224835f0eb2 0xcec4518aa900a2 0x22a4452815b114e 0x198619286150c2e) (w 0x153c451863113ad 0x34c33089ad0cb6 0x22cc32086d10dfa 0x9e40bf8107009a)) (q (w 0x13603082730502 0xd2c1ee8a97038d 0x7dc16d81e881a7 0x55c12d81b30512) (w 0x41406988db017a 0x35c30c88e510ee 0x2b34320889d04da 0x1482083c4450826)))) (q (q (q (w 0xeac083854709d2 0xd2c02885410686 0x9e454d82ff064a 0x2b3414088e90c82) (w 0x153c32f40518826 0x6cc0ab410788b6 0x2bf407f85470142 0x18c447686c105be)) (q (w 0x2a6c082841300a2 0x41c46c852711ce 0x9e444e826d0c32 0x2b3414088e90c82) (w 0x151c227865e80a3 0x19040288b6f11ba 0xa044748619159a 0x19da028c279113a))) (q (q (w 0x96c55f80110146 0xd0c46d8049070a 0x1b24227845511ba 0x146c34c865b0cbe) (w 0x41c02884270a32 0x1864472887705fe 0x190413c889d1536 0x134566828111d2)) (q (w 0x116c1a3404980c2 0x1eb20bfc2ff089e 0x1e842dd81c78f86 0x227430c8b1c884f) (w 0x1bf654d83648cc3 0x29dc59649d78c82 0x9b459786a113fb 0x23641a3855b13ae))))) (q (q (q (q (w 0x199c317858f0cc2 0x1b3c47588ed11ce 0x197c35786c90d82 0x124470817f0cba) (w 0x2b3432086191536 0x1344748877113a 0x9e4140806105fe 0x1361b28a3a8093)) (q (w 0x130c1a28367024d 0x3cc02684330752 0x49c51d8a3480c3 0x3cc0308035007e) (w 0x5fe0dc876a80c3 0x21dc46b80611172 0x238431786af0a56 0x199c0bf4061864a))) (q (q (w 0x49a0bfc58f0c5e 0x61c0758347006a 0x126c46f88550aaa 0x1f8c2dd869f0ada) (w 0x14ac22f88d70f5a 0x1b2447586670d5e 0x1b3c473858f0c5e 0x237436088ed11c2)) (q (w 0x155454d834686cb 0x1e8428584e511be 0x5fc45c83650f86 0x117c46b832500c2) (w 0x1abc2958049102a 0x18bc36488eb0cce 0x238436788e70b1e 0x9b2030c6c111da)))) (q (q (q (w 0x18bc1958511036a 0x6d428643478b1e 0x155446f84e504da 0x18bc295834711b2) (w 0x23b436788e70b1e 0x178421243478d82 0x23641b2c32b0a16 0x16ec2b688df0aaa)) (q (w 0x1a7c3ee87df0f52 0x35c07588550936 0x14ac3be87a1068e 0x1b2447586670d5e) (w 0x1b3c473858f0c5e 0x4e21a3c6c111da 0x173c1a3413988d2 0x1b2447586670d5e))) (q (q (w 0x1b3c473858f0c5e 0x14321a3c6c111da 0x13942b68367884e 0xcac46c855511be) (w 0xd1c45c81b902fe 0x1b2447586af0a56 0x1b3c473858f0c5e 0x9921a3c6c111da)) (q (w 0xfac4bc442781ae 0x64c2138435024e 0x155446c83c30fe6 0x14342b685e311be) (w 0x1d043d085bf0b76 0x1f7c3a887c30f52 0x1a843ee87e90fc6 0x117c43b88d70372)))))))) (q (q (q (q (w 0x163c31786670a56 0x1340198126884f 0x10dc21a84c31476 0x237421388b901e6) (w 0x23b44738061068e 0x1b2436086cf11d6 0x117c47088770d5e 0x9b2030c049102a)) (q (w 0xd1e07984350dfa 0x49c092818f01a9 0x72400480030066 0x16ca213c26d041a) (w 0x16ce333858f0d66 0x10f420889bd0841 0x173e1ee86350656 0x1cd4330ca190d0d))) (q (q (w 0x1bf63e187b10faa 0x15b427887950f2e 0x173c46c855711ce 0x14ac05982a108f2) (w 0x10f4069476b89ca 0x4a446c80430656 0x20e40c78a6308c2 0x109c06b80ef0ed6)) (q (w 0x22e41a388dd0c6a 0x236c44e826f034a 0x185c30c88eb11be 0x17bc2ff86130c2a) (w 0x21dc46b80610cba 0x12440a845f11c2 0x163c35340618a56 0x1f0c24d88e70fc6)))) (q (q (q (w 0x1c6442a85510cce 0x76407481b111d6 0x67c00e81f7057e 0x48c12e825b0086) (w 0x235c0c780c10252 0x6e4295845f10ee 0x15b4359836693af 0x9721b3c4e50b1e)) (q (w 0x28660628129003a 0x3a251ac49b12fd 0x1092553c1871432 0x1cf43bf82650bca) (w 0x143c3d187b1163b 0x236446f832b09ca 0x2c9629585570aa2 0x1a9c594c5df04c9))) (q (w 0x1f0c3d887e30e7a 0x2e5a596c7a10f46 0x1444286832b09ca 0x2c94473858f165a) (w 0x2a9c42a8b258936 0x117c43b88d701ae 0xb2f8a56 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,75264155558576711461765145),(7,616541897742484431891597787166),(36,4295360537),(38,8486452634043955724422),(40,8523292083943916437529),(48,75264709118560101124800560),(56,2765585080854219065726712104300576882019041400),(66,62870636662092569238446216),(88,810733700538114069),(94,7859186773244654035078),(97,689132662241525788),(103,940873120095325175170273607740),(105,2542546309098508845205044840914505820356657160),(116,7158066371160383348868),(128,125732122559049518329397256),(131,1121531563521925321),(132,2576175538828984902831325090914324),(133,9408893426020233158818),(156,995397782700515474),(157,5192774760216368275209206046556306),(165,47192786773696275059997253661658087436),(166,12212221990245149016098),(171,9002875889268602437684),(173,616563962151469591880184266777),(175,1434577476280683960138793463978869369099698874592135315588),(184,75264709172568109462503476),(191,316951038064025097217270923319),(194,77379886400854259230040221),(198,7969862734086948462728),(215,810742502000967817),(217,616563056231787055120546717844),(222,5192925805827672182798230687752354),(227,3432817),(259,9187347844052901101719),(263,927833343063613574),(330,90068884545782217355575325),(333,4949388312993354419131753360236568),(335,8744810635517391839394),(339,8633945525139679756445),(341,8633927506343123763357),(355,1053948427220828319),(356,1148546560793346210),(360,8633945525140283891874),(368,5192928283521508548468786924470430),(392,1526538430964203020983721344593799797105249003290277126164),(419,609136020532996765651328843929),(429,1866199586675493380595453123526664),(434,59489889687646532752506192862074445846),(435,2576175540341064600133237580628006),(436,103064763441275221303656456),(438,140754200477909),(441,15754095969527638442078),(456,8633945523491016376482),(457,8560262140434176327816),(459,5192920853161189796119410466226348),(483,19608344260406572067310777442180055062),(499,614087478347939859460363698296),(500,59157542118927522824320426773733212180),(509,12544200349672429617172),(515,1053948427959107746),(517,990910679573102740),(520,102762974726247580644745236),(526,12617996333166656798742),(529,9039823438756579811460),(531,4990042280206198702152404425711766),(536,999917878962077846),(556,1121531562716471449),(560,616554895244715960418088231065),(593,1053964922042990751),(598,1148546562806874306),(601,337600819954150216182364561381241583075448),(625,2576175538828984902831325090914329),(651,77380144848956314797605031),(659,136905574195431),(663,911162559004888583535002779696),(667,21270183520995355420532925860942520356),(697,338961284341303514863938667791484140699673),(707,5192928284428424328172180283498658),(723,5192928282312656569894540381069506),(729,2576175540341064600133237580726310),(737,7969925795479599743112),(743,287233222348656069942127542292),(765,1144046259633791134),(782,139104663273524),(802,9408839395470833500310),(816,63144577091461501332446388163447128084),(817,140754200363224),(826,103065649033630440672264280),(827,628949711360505992518968230098),(841,1153060608667254972),(843,1098984424098472084),(846,434781390603311542821364255672164551271480336079237237144079732752388),(867,1116998822741917816),(877,9076901584935490994326),(879,102033135027825562752692811911746380241021596548611374250476118036),(880,3465593),(881,3498365),(883,23295403331272651921211056083976261247874617253896),(884,3367221),(891,13245338775502938095726),(894,70291428916271429484721409257346727956),(896,15495837046146828451934),(905,139650863046814),(910,835835694486167849811307326151463341071254403904488919368277084897316),(916,107598678058756988312379428),(937,58033088312857130770309143),(947,9445872513898734067869),(949,186345205998677482027993281093512049576382557606617110),(955,2793793),(1004,66497856775239681491239059),(1212,7158066367861378654345),(1213,99517413433477),(1214,14093889002893778796638),(1215,14093889002893778599991),(1216,103367511432038939215175702),(1217,7416464905029660328073),(1218,2924841),(1219,3023205),(1220,2596435665512667378229767603396625),(1221,3383639),(1222,2810185),(1223,3400039),(1224,3121521),(1225,115457138711704186634772583),(1226,115457101795695841719935041),(1227,8412634141899923931285),(1228,2765625913408818728747790069787194105729851414),(1229,1116971880478679089),(1230,74959046136860937992806449),(1231,7158151941202570813574),(1232,3137917),(1233,316951038064038601418009444383),(1234,103366367693365725098336287),(1235,2574900826311506068488941057126259311921659351268915298329),(1236,703177749821822151431148511252),(1237,134702322122872),(1238,9187577525978253492276),(1239,9335174031760506454232),(1240,972864940955320456),(1241,119307280253000),(1242,119305065267224),(1243,3137913),(1244,73752592536779443454517401),(1245,3367253),(1246,2810197),(1247,2393557093766823631470802110021652),(1248,108203214814092343112425542),(1249,1098981675319566509),(1250,77380440032882039328735304),(1251,1148557009576755388),(1252,299617156287120403845161189396),(1253,1526539931012979412735907948383940894089813627124501151782),(1254,119307279958088),(1255,869295345477074996),(1256,119307279974472),(1257,186346485269867990909440036540292632509636254105837593),(1258,56497220306619961865055671114659438660),(1259,186346211238309630069034976665418170087830037291524144),(1260,103064172893233043472547848),(1261,8596867351469420511256),(1262,716155912091779096),(1263,864778548085784630),(1264,4990007616071304140185846294429748),(1265,3121493),(1266,19275672131039408277628379748389519372),(1267,3498367),(1268,977386682523910208),(1269,1144033612632408136),(1270,9445881522748867313852),(1271,3137857),(1272,8892375597402300137608),(1273,17879270127901442460144264665309876339046642948090847289704473),(1274,1153058409979510985),(1275,8633913993345218420898),(1276,7379386762146062336052),(1277,3137905),(1278,286617646445831345143051119874977099666992308595195929),(1279,136905640345652),(1280,6715303975492518330420),(1281,9150274193224595308596),(1282,9297848145814540156980),(1283,9371635122109512581172),(1284,3400049),(1285,8855126288044705611828),(1286,2150158270771006118241827568320546),(1287,140754200461527),(1288,77380255439331716170956872),(1289,21270183520995355420514909812359987229),(1290,1153058410180837559),(1291,1103491867922202676),(1292,9002983985006314201221),(1293,1116972980930379896),(1294,2793781),(1295,9408893422171539734690),(1296,2924885),(1297,107900909441594256414769172),(1298,139100368904340),(1299,9408893420521668313250),(1300,56498437090246746857214506357116665876),(1301,76473302901284452997382306),(1302,810736453880905780),(1303,3088725),(1304,8634071639125533491394),(1305,1053963823135441090),(1306,115457138711705833821364255),(1307,3383655),(1308,2941285),(1309,116010759012502),(1310,107900983300638041969311782),(1311,1153061709051494616),(1312,37887054807484913966684463877904039944),(1313,9408893442515055165597),(1314,1153040265822601309),(1315,9445881502405485650073),(1316,2596462902611752284762389581791280),(1317,13614273656977129128046),(1318,1153060609606459549),(1319,2596462902913799227168420503355424),(1320,7932973739093527814276),(1321,7822108621017824526366),(1322,118208439959606),(1323,7932973734145591115830),(1324,7158160948401825570948),(1325,76772766979742599463551030),(1326,3432829),(1327,33617838484718079386676426780540202452785299767332),(1328,115759370157600644539449404),(1329,7158066370060871704710),(1330,534855083892249513476656144518),(1331,97021019953573892331503676),(1332,73752887558569537643495556),(1333,534850852651880862274746032281),(1334,93998336330025013019721750),(1335,73753035317191154666643620),(1336,3531133),(1337,97021019953573892331372604),(1338,127243796369427865415598150),(1339,3137879),(1340,2150158270771006118228631549427716),(1341,2150098843603384418178676142686212),(1342,5152356035465265090715387740963002),(1343,9335106447525834768546),(1344,3449129),(1345,1098977826491760773),(1346,2793801),(1347,96718788498638894392410141),(1348,604185468084036608136127438996),(1349,604185468489864977757737558150),(1350,3514711),(1351,217903744076384856869003640854),(1352,9334926299141418229894),(1353,59490173641382797412200011205400346694),(1354,107598678045244540498509877),(1355,8412616123095850721344),(1356,8855464076159572877366),(1357,135253286379655),(1358,99438428704291852191825940),(1359,2721006734310974264158116904353992429816946708),(1360,14536331586351438807044),(1361,42540448201342103910212527737829343391),(1362,4239251414729931935391189693530120),(1363,604180028323676705329180254359),(1364,8412616116498780954676),(1365,8412616117598292582454),(1366,1108019663920054459),(1367,4990076947968166051012011911119015),(1368,3547433),(1369,7221132090569422783272422568656949),(1370,9187347844052901216408),(1371,21270183535851542844576617163546837012),(1372,604185468452971489610318381189),(1373,58035413026009263534243868),(1374,5213193344733321679987304483823664),(1375,134153036537989),(1376,1098977826491900052),(1377,9371950413671753638046),(1378,1135044011737710629),(1379,2810165),(1380,628948804149402735311900295193),(1381,4949487369052017385115465068814470),(1382,12886392857),(1383,4949479930229144054414502172786713),(1384,7268890954089855336582),(1385,62871263842383875168911500),(1386,100066161860638),(1387,3367241),(1388,117660629778485),(1389,116561118134325),(1390,129057111374932706155069476),(1391,62870046267194771252543621),(1392,5050924164385860316578415332605977),(1393,3367209),(1394,9076798002144061595798),(1395,63142711327679592285288297204177338476),(1396,103368729025234195102449734),(1397,125732639067887431091535894),(1398,1121531562716209305),(1399,8633945525140149616802),(1400,73753108942013121290322068),(1401,9298023808194401575068),(1402,9076897091781157093527),(1403,990910679572709445),(1404,6641476447009623318580),(1405,115457138711704186634559519),(1406,1153058410315186357),(1407,115154464377298079441371204),(1408,40546078795684650818091780960240050240),(1409,6936768500367971418221),(1410,3367269),(1411,103065649051647038204903484),(1412,316950433490317721422740758557),(1413,217903744076384856869003640863),(1414,8397234526345281967821624187584565),(1415,1026918032893821060),(1416,77380255493371067502968989),(1417,74960522110600407753703544),(1418,7707909929522384756158619192385590),(1419,42540448201340290521483105794067308706),(1420,21092631296420749544657567620928786062114325093359479379378224),(1421,115154538272371761660862534),(1422,1049808820094060842186686382102),(1423,7748766872050815134043690043686982),(1424,7748766872050815147554488925798470),(1425,23386802972220488463246426422425578347121355202568),(1426,22747217529135767165436515491798310401287485906966),(1427,348489689927521218689300845014161799970967),(1428,11437535333328965910550),(1429,846789374066394004993301749782),(1430,888879335955602850889070854166),(1431,186346211238309630068953842075243406264613148689883174),(1432,8633945525140149518495),(1433,5192925805827893543723816600223903),(1434,102763306745121808962527257),(1435,9445872513350589128900),(1436,77380587629359780008001717),(1437,7822122132367738052740),(1438,41209779998474329386209764126281433113),(1439,1099004215777730733),(1440,631423173144648089504438460578),(1441,963857191877664901),(1442,841837009925962532695685963796),(1444,3824915390901843181475814221136173220149510164),(1445,5030621950159800636179600081018983),(1446,17613853160286055090968586459025743899),(1447,869293692585164852),(1448,124221850840853255627276336),(1450,337594838144039641570171077351775325110320),(1451,2576175540341064627155384631164976),(1452,614087781132864643172786536584),(1453,3432831),(1454,103366240927781),(1455,869293694799757364),(1456,22655238034784532216212975583449145888577929003028),(1457,9372022478412281618606),(1458,125429300556103683204612104),(1459,185592167068240106738702361388787125006070551979565092),(1460,9187298251122162434073),(1461,19275591001400993670816077920654770184),(1462,74962403673991224975474808),(1464,3121509),(1465,21270183535851542844630667504759832612),(1466,2720952275671845683979394607304768292087398452),(1467,1135012671898615964),(1468,21103746043025966306876933333882077218),(1469,609137229421859835142104170632),(1470,8633945521841144955042),(1471,972895730301067411),(1472,7707952025528349268896646261604412),(1473,41210287088430121289686426989351510117),(1476,338961948711845626390972220994290364653590),(1477,7121294492298940530812),(1478,6896583826352857004366684597256212),(1479,6896623436806930975424411270266948),(1482,9334917296341485150272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s118094,get4 s118094 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s118094 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c9629580e11649 0x2e341e1855111cd 0x14ac3aa876d06c2 0xa3c09c4b4791b2) (w 0x106c24884db02ea 0xcac5a387df0ef2 0x23643f983dd087a 0x154029802f11b6)) (q (w 0x2a44cf80b70192 0x61c4d881230086 0x275c5978b2510aa 0x22e40dc826f113a) (w 0x190432988ed11ba 0x17a4313863b0c7e 0x238443b88d700c2 0x186024881508be))) (q (q (w 0x10f41b381cf01a5 0x109c46d88df01ae 0x197c57684590c2a 0xcac0bf88b90c82) (w 0x1b2447586af10ee 0x14c436088ed0c5e 0x18433186cf11ce 0x2384024881508be)) (q (w 0x142c51c84f08273 0x237c0d284e50ada 0x2bb42ff8615113a 0x5fc45c86410cbe) (w 0x18bc36488eb0d5e 0x1b3c473858f0a62 0x117c33186c111da 0x13c44c385ba82eb)))) (q (q (q (w 0x694272856d0ca7 0x17fc30a889d11be 0x23ac357865f15da 0x239c2c785310d92) (w 0x198c36088ed0d9e 0x199c37b498788be 0x12440c384d88def 0x28d434f846d10aa)) (q (w 0xa4c3ea87e30d0a 0x2dc38c825b0f86 0x67c021898303b2 0x15ac1db850106ee) (w 0x21dc46b85bb0b7e 0x14342e88a4b0cce 0x23640ba83250dee 0x163c33386af0272))) (q (q (w 0x9bc44e85f30bd2 0x22e40dc836711be 0x1b2447589870c82 0x14c436088ed0c5e) (w 0x18433186cf11ce 0x2384024881508be 0x4e431f88dc8273 0x20544708061130e)) (q (w 0x1acc0bf40618092 0x1e343d2850e8273 0x2c2c0bac7810bc6 0x2044599880b134a) (w 0x190440981b904de 0x10ec36885e90c76 0xcac29a8827101e 0xf7431a864f136a))))) (q (q (q (q (w 0x113c40f8455103a 0x73c287417f88be 0x1f4c3ab879f06be 0xc1c2e8ca950f26) (w 0x1864410881109ca 0x5fc32d85ff0c2a 0x207429a832b0c6a 0x113c22a89b5103e)) (q (w 0x193c331843b08be 0x10f42e8417f8da2 0x174631a84e5060e 0x20a237bc2cf105d) (w 0xc1c2b6881b0aae 0x261e29584f309e2 0x2cc15084791451 0x28a616582a693af))) (q (q (w 0x8a45be4a3985ee 0x2d4e51c8a4b845e 0xc1c4eb88090322 0x203c36885571036) (w 0x1acc2dd4b6f904e 0x2dbc414856d0b1e 0x1ec43d587730e6a 0x261c3c987970fa6)) (q (w 0x69440982cf105e 0x207440884e504de 0x185c30c882d1042 0x14ac2ff86130c2a) (w 0x74c279498782fe 0x1f7c3aa879106be 0x6d42878b6f8f3a 0xc1c2e88811156a)))) (q (q (q (w 0x18d419584e50c1a 0x1f8c3d28b20970b 0x1df43c087c30f1a 0x202c417849b0836) (w 0x20a431a82cd059e 0x14ac5c288210aa2 0x26d4195843b02fe 0x283c40f83dd0c9e)) (q (w 0x261c32e8455103a 0x5d45474b218da2 0x2cca0bac6350842 0x5d4070880b05aa) (w 0x204c0dc826f1022 0x207419583dd1642 0x10ec22a89b5103e 0x193c4c3865d141e))) (q (q (w 0x203c0bf852b0da2 0x15444104987904e 0x143c2c784e51052 0x2c72547c52b0a22) (w 0x202a590c0e10936 0x1e8c3d88b211666 0x209c40786d1151e 0x2e1640981b9105e)) (q (w 0xa4c15985b31059 0x15542ab81bd1052 0x2e14195881b13b6 0x204c0dc826f1022) (w 0x18fc320882f103e 0x261c2f486270c76 0x14ac368864f101e 0x126c596498782fe)))))) (q (q (q (q (q (w 0x35c5538869170b 0x267c2868055024e 0x6c44a7825d09ca 0x14ac490890b0aaa) (w 0x117c2f48a190c4e 0x2a9c4d1885e970f 0x249c093860908f2 0x9744cf80c900aa)) (q (w 0x245442181b111f6 0x9925c8c5e91432 0x14343a885e30e82 0x126c51a8b2d0fd2) (w 0x2ccc42c4b9381c2 0x2e442aa891b1726 0x1b445c383670d66 0x17a40ca845f0a56))) (q (q (w 0x163c320863b0c4e 0xd9c2aa8886972f 0xabc5cb889510fa 0x189c29582b30562) (w 0xf3c2704b978526 0x3845c24b998912 0x22d415b82c710a2 0x22a427285b30a1a)) (q (w 0x21bc45788a30aaa 0x189c2958293172e 0x7d42c44b858b1e 0xd9c45a868f1732) (w 0x22bc45185551152 0x189c2f885e90a56 0x2e4c42c4b978b5a 0x2e1c48d86b31546)))) (q (q (q (w 0x2c5c0f785551672 0xbdc5cb82590332 0x14ac368858f170a 0x189c2f4819508be) (w 0x143258bc6410c76 0x4b45bc4b85965a 0xe340bd8463029e 0xf641e583d10fee)) (q (w 0x15ac2bb85790b92 0x23c43e787030d0e 0x181c333891910f6 0x11960978464972f) (w 0x15dc20089e30d0d 0x13c25cdc6070616 0x15e40d0868716e2 0x11945cd8b79173b))) (q (q (w 0x1ce43c28265047a 0x11e45c28b970fbe 0x2a44fc821307ba 0x126c0d8822904ba) (w 0xa4c1578aef01c2 0x21642728607107a 0x199c48a8b11037a 0x246449085511666)) (q (w 0x1b4448e887d10f6 0x190431d86270a56 0x17a40ca8a190372 0x181c5ce4b9788be) (w 0x540bd8068973b 0x1db40a8814f0802 0x1f7c37580158e06 0x119439087850f96))))) (q (q (q (q (w 0x1a65bc81db025e 0xa1c39d87c30e8d 0x1a411e812d04ca 0x219424d8b85173a) (w 0x49c5cd80d7154e 0x282c4c183dd08f2 0x80c12e80a9016e 0xa4c1578aef0362)) (q (w 0x2c440de86671092 0x222c4b784e50c0e 0x252c446890312ba 0x1b445cb85550aae) (w 0x190431d86270a56 0x17a40ca8a190372 0x155c4af415188be 0x6640de473b9236))) (q (q (w 0x282e1598b3904b2 0x17a422f86d102a2 0x54639d86410c76 0x54445185571161) (w 0xbe41958b1702a3 0xf643fd4b978372 0x53c2b5817b0b92 0x1f7c3e787030d0e)) (q (w 0x8f409682870e8a 0x15dc1ef8b788e8b 0x1f3c3b686870802 0x7625cfc6070cce) (w 0x69c2bb84f1130a 0x49c0008b790086 0x179c06b80db07be 0x199c27281b904ca)))) (q (q (q (w 0x125403440db8c0e 0x36c2f28b9b16f2 0x2e7c3ef87390f66 0x1c943dd86d70c0e) (w 0x199c23c8b9d03b6 0xf7c1bd406989ca 0x1db434384010aee 0x14343ce87df0f9e)) (q (w 0x1c9c3c5876500d2 0xc1c5ce874503b6 0x324109892508f2 0x199c303825d0152) (w 0x250c0d882030452 0xabc577884109ca 0xca419782930566 0x6f4588893710ba))) (q (q (w 0x155c2a88b331422 0x189c29586d10c9e 0x6e417c86410c76 0x24ec441893d110a) (w 0x17a40ca8a190c7e 0xd341fc40db88be 0x14342df85e106a2 0x1f0c3cf87ab0ee2)) (q (w 0xca63e887d50fa6 0x1ea40ec83530b7d 0x1a843ee87df0e2a 0x189c2f48259033e) (w 0x11e41948684865f 0x13f412e43298c12 0x24940648351881e 0xa4c15888410652))))))) (q (q (q (q (q (q (w 0x24dc2aa8a11065e 0x193c1b386670d66 0x189c2fa85e90a56 0x6f2194c58f0c7e) (w 0x250c197c2b31672 0x229c06d893f0652 0x117c3688b97110a 0x190431f863b0bd2)) (q (w 0xc3c53d40db8372 0x179c200823d047e 0x1f7c3e187b30ee2 0x2e7434387cf0faa) (w 0x68450643298c0e 0x1e5420084f10616 0x1940ed43538ee2 0x1e2c0bd872702a6))) (q (q (w 0xdec1eb8765100e 0xbe4182830b06e2 0x125644b8969064a 0x13ba392c78d0f31) (w 0x1c1424a84011442 0x19a433583530f86 0x49c553886b0652 0x281c4c183dd08f2)) (q (w 0x15b412e80a9016e 0x25dc0d882030c0e 0xacc1578aef109e 0x6f458884e50526) (w 0x248c4e2855512a2 0xcc419583331432 0x22644b4889712d6 0x36c4a288b7121e)))) (q (q (q (w 0x5fc29586d104de 0x1244c3819508be 0x18fc31d86270bd2 0x194a06dc2f90c82) (w 0x1acc303856d0396 0xd9e2c784e506ce 0xa541bd812f029d 0x1e2c3dd87270ec6)) (q (w 0x40bd86d90dae 0x260c02d809d0fe2 0xc14185830f06e2 0x20dc1ee80b30802) (w 0x121424688531182 0x137c27084a308da 0x16f444d81b7076e 0x1c1458c87730a1a))) (q (q (w 0x1f0c3d8879f0f56 0x1e4c3ca87970fa6 0x21c44658873117a 0x163c46284e51192) (w 0x6545cc88d3119a 0x125615981bc852b 0x694272829509e1 0x231443984951136)) (q (w 0x93437487dc852b 0x76c33782390d4e 0x1e143ef80148ca7 0xdec336812f08ca) (w 0x1f2c3c586eb0eca 0x126c32987210e4e 0xb1c1ee80b310a6 0x80c23684851182))))) (q (q (q (q (w 0x162441b81e9135e 0xa4c15b82b90552 0x234c31385e908be 0x21cc31f88c30c76) (w 0x190446488711196 0x542b5868e802b 0x17c414a856f0ae2 0x163c31f88c30c4e)) (q (w 0x6545cc88d3119a 0x125444d81a508be 0x1b442f4863b10e6 0x226c3078641118a) (w 0x23341b388d1092a 0x22fc2aa8557118a 0x21cc198832b0666 0xc9406d88d31186))) (q (q (w 0x5fc29586d105f2 0x189c2f48049130e 0x36e320863f0c76 0x183c46884951135) (w 0xa5627688730c0e 0x214c21e849b137d 0x2ccc23c8aab117e 0x23340548a010aae)) (q (w 0x23440d8836704ba 0x2c4424a82af106e 0x1b4444d8a19037a 0x234c0ca845f0a56) (w 0xae627688cb10e6 0x179411c846516f1 0x142c343824d0aee 0x1e7c3ea87890e6a)))) (q (q (q (w 0x1e5c3e987c30f62 0x199c27287930f2a 0x1e143ef870285f3 0xf840978465029e) (w 0x1e843e187008ca7 0x19ae5bc850b0cd3 0x1fc4142817b0ca6 0x172411782310586)) (q (w 0xe341e584df075e 0xc14204848308fa 0x13c4279856b0aee 0x232c45e8b9d05f2) (w 0x139446488bb10e2 0x199c33c81a50486 0x4f624d813d0526 0x102420683d1132d))) (q (q (w 0x19be2fa85e909c2 0x4a4207801f063d 0x20da375c5f50bd2 0x214c2368159027a) (w 0xe341e584df0946 0x120c46588bd08fa 0x2d6c3d0413d8152 0x13c42bb866a8e03)) (q (w 0xa140bd82f90ca6 0xa8417287f1173a 0xbdc41b820b0462 0x1bac054813d090e) (w 0x137c24884a310a6 0x120c23e838d0796 0x1744460866f08da 0xd9c4668557117e)))))) (q (q (q (q (q (w 0x65422f852b0cce 0x232c45e88d30bea 0x13b446488bb10e2 0x694368829509ca) (w 0x190431f88c30572 0xbe62f486270c76 0x174446084850cdd 0x230c2958557117e)) (q (w 0x13b432088bd0c7e 0x11fc1d1838c8cd7 0x15c434789af002a 0x1e44278856b0ade) (w 0x2e64285879d0fbe 0x19ac466855b0b1e 0xae40d282f911a2 0x1b4427684e5052a))) (q (q (w 0x65422f817f0a56 0x17c42f48049130e 0x234c03080db0c4e 0x22f431f88c30c76) (w 0x5632088bb1196 0xa561db849109bd 0x1d5c3bd83610836 0x1dbc09387d30086)) (q (w 0x2cc2e7841101ae 0xae621e83dd0c22 0x226c17cc2b31671 0x123446088370572) (w 0x65422f86d1090a 0x1dec57444ed88da 0x1f4405487d30246 0x1acc33386850212)))) (q (q (q (w 0x1f72375c60907ba 0x1a8420887219376 0x189c2f4825b0152 0xac437588368e73) (w 0x182421e87390526 0x1ce635986670c4e 0x1ce44608a0106a1 0xd462fa85e91136)) (q (w 0x1ce62df82950d3d 0x1acc33387ab0fc2 0x104424388c08f0b 0x1a14150824b106e) (w 0x1e143e9876f0fa2 0x199c35983510c16 0x1b4423684ed11a2 0x189c0ca845f0a56))) (q (q (w 0x155445f863f1186 0x234c2a888cd0b1e 0x106a1a8c6410c76 0x1ec41ee843d0efe) (w 0x16f459b87af1182 0x23444d7856b09f2 0x138424883b716ae 0x23342c7835109b6)) (q (w 0x23142aa8551117e 0x1b4446988c3002a 0x65422f817f0a56 0x189c2f48049130e) (w 0x36c320863f0c76 0x2ccc434401580c2 0x22d444a89671642 0x2c8442843519286))))) (q (q (q (q (w 0x22bc4d682c709db 0x1a3c15982b710de 0xedc2de856b06a2 0x18ec2f885e90da2) (w 0x1e8c3d886410c7e 0x14443ce87df0f52 0xd4629586270b1e 0x228445784a310a1)) (q (w 0x2c841a5855b05f2 0x16b422f86d1162e 0x163c28887a30f62 0x229a17cc52b0c4e) (w 0x122417c8885065e 0x18ec2f4845f0da2 0x141217cc6410c7e 0x48c1ce8399049e))) (q (q (w 0x156c5538aa30946 0x2c5c590834b10d2 0x22d444a89671216 0x137c27082f91286) (w 0x14443d187b106a2 0x117c29586d10b1e 0x189c2f985e9032a 0x16b4320863f0c76)) (q (w 0x2264197897685f3 0x282a197c6d1116e 0x190431d85e90da2 0xbdc11782c686a3) (w 0x1e1415b82c68f0b 0x1e8c3d88b2110a2 0x154445484e50a1e 0x21bc45789ad1162)))) (q (q (q (w 0x17a429586d106a2 0x1ec43d148718c4e 0x1394590850f1177 0x1544599894f10d2) (w 0x22d44b7889512ce 0xcbc17c88711286 0x65422f852b0da2 0x18fc31d86270bd2)) (q (w 0x10f449342f98c82 0xbec2728b0b02a2 0x1e8c28785e30bc2 0x189c2958b210f62) (w 0x12741bd42fb8372 0x1004353857707be 0x1db43f187650d0e 0x1f7c3e1878b0f9e))) (q (q (w 0x1a43ce87a10e4e 0x1d145ce850f03b6 0x11e418384e5005a 0x284449b899f0c12) (w 0x24ec47c89251082 0x199c17d888311ee 0x18fc313852b0c9e 0xa4c58885570372)) (q (w 0x6c412e80c90152 0x190431d81bd055e 0x17a422f8a190aa2 0x1b4411482130406) (w 0x11e42e74069832a 0x281c0708607065f 0x25144e28951109e 0x24f4577449d8152)))))))) (q (q (q (q (q (q (q (w 0x32424e82fb00d2 0x2c4415781b104ba 0x18ec3688551037a 0x65450c86410c7e) (w 0x992034c45f0bd2 0x143c2f185e114da 0x126c59087b10f46 0x1a449f897101c2)) (q (w 0x18fc31d86270a56 0x2ccc43240698372 0x263c3b7487192be 0x139420888c98a1e) (w 0x216c42f860908f2 0x261642e88591062 0xc1c26d8491137d 0x25242478479087a))) (q (q (w 0x24f448d892d108e 0x261459983810716 0x6c412e80a90192 0x15440de8b11055e) (w 0x1b4403488710aae 0x18fc31d86270a56 0x286433c81b90c82 0x1a622f85e9032a)) (q (w 0x1ce2438c13912d5 0x1f7c3e187a90fc6 0x1acc288879d0f42 0x24d239cc6670b1e) (w 0x248c207877f134a 0x1c6c2aa84fd0f62 0x67c0fb81d90362 0x4a412e825b0086)))) (q (q (q (w 0x9924c7ca190a56 0x1e8c2ef87b10e7a 0x15b4101850f0652 0x25441498aef09ca) (w 0x173c4918555037a 0xf743048479005a 0x304503899f109e 0x21ac070898f0152)) (q (w 0x225c48689451666 0x21c439c890f12d2 0x117c29586d100d2 0x189c2fa85e9032a) (w 0x6e4320863f0c76 0xff427288c880d3 0xf743048479110e 0x20cc4408551087a))) (q (q (w 0x304064888d02a2 0x221412e81390152 0x1a40cc88791132 0x18ec31385e90a56) (w 0xffa034c1b90c7e 0xd2c1ee8aa9087a 0x128c1e584de8653 0x19bc241847d071a)) (q (w 0x179c13184208947 0x128c45283dd087a 0x1dfc3db8b2110a2 0x181c28787a30f62) (w 0xd2c2a888a909ca 0x4e433381511162 0x22bc44f89ad116e 0x9bc17c80691142))))) (q (q (q (q (w 0x18ec06d80150372 0x14ac36885e90c4e 0x261c0ca845f02fe 0x137a00ac0610092) (w 0x10f41db88a70952 0x13cc0e98a4106ba 0x1e743ef87550f22 0x13941a58aa90a1e)) (q (w 0x12a421740699152 0x36e192832b114e 0x98e30c81b916bd 0xbe631b862f169d) (w 0x17bc06d826300d1 0x197430c86150bfe 0xfc423240698da2 0x7a41428b9f16f2))) (q (q (w 0x16342e48229045e 0x122c353867f106a 0x22dc1c6866712fe 0x127c252846d1136) (w 0x13841a38491094e 0x10f41db88a709be 0x15ac2bb8a4106ba 0x13cc27781d30342)) (q (w 0x1d543c887890fc6 0x1e743d087df0f86 0x22bc450886f032a 0x2aa4456889f10da) (w 0x36e45484e50696 0x226c21e8347114d 0x143c0e781b91482 0x1394437834b01b6)))) (q (q (q (w 0xa8c5ce40db9152 0x1e1c3e9870884c7 0xf7c097846502d6 0xa140bd826316f2) (w 0x8bc11881e90fde 0xe742e488350452 0x13842c6846d0916 0x199c1c783d1170a)) (q (w 0x35c0dc88b7071a 0x1244253849f094a 0xd1c21784351136 0x36c192832b114e) (w 0x139417c806910a2 0x22bc436889f115a 0x27fc454886f1142 0x18542ff85ef032a))) (q (q (w 0x117c368865d0c32 0x36e19585d080d3 0x20dc41983471081 0xfc60798a5484c7) (w 0x129426f4739868e 0x22f4465838d0796 0x2d4c46148718e72 0x138244bc885127a)) (q (w 0x136a486c3d10916 0x2434438849f0902 0x275c06d8263112e 0x1e5c3d887730e6a) (w 0x65418381a5152a 0xedc522426384de 0x91c1b084110903 0x1ee428785e7039e)))))) (q (q (q (q (q (w 0x1e343aa876d0f4a 0x10843bc87810fbe 0xf74195862f0cce 0xb3c4a84247887a) (w 0x109c49b80d7048e 0x98c44388c5068e 0xd2c2ad81950a56 0x36c4a1424784de)) (q (w 0x234444a894f068e 0x11e415c426384de 0xcac5258a391086 0x23144a48347126e) (w 0x91c2eb84e5110e 0x14ac034826f04c6 0x184c2ff85ef032a 0xd2c2ad86190c2e))) (q (q (w 0x117c368865d0c2a 0x23c0a2816a80d3 0x1f7c3e186ed0e16 0x5160bd87790efa) (w 0x23438387df0dd9 0xdec096807d02d6 0x1eec393876303b6 0x436c86d70f16)) (q (w 0x6ee0bd81b70376 0x143c0ec8ae30f39 0x51421283e30376 0xedc1ec87f9009e) (w 0x11b423d847309c2 0x18d443f88f31256 0x15dc34e41458656 0x5ac287812d0376)))) (q (q (q (w 0x5ec27287070f3a 0x7642bb81ba848f 0x1f7c3e787150d0e 0x932123c667048e) (w 0x8ec0558425158e 0x8e45bc40ab87c6 0x119458f85e70aee 0x1f8c3d287b90d0e)) (q (w 0x1f0c3c687cf0f12 0x1de43be87810fbe 0x199c31a84e5084a 0xebc2d542b98936) (w 0x91a1f1c4df0b92 0xedc1ec87f9009e 0x2ac15c83e107c6 0x7ac0ff81451346))) (q (q (w 0xb2c149883f03d2 0x126c17b8a39058a 0xcac42d80131496 0x3ac52c89350c6a) (w 0x109c167892501ae 0x13940d288c1068e 0x2294499892704de 0x24b449588f310fe)) (q (w 0x156c034888111ea 0x6540bf852b0696 0x185430985ff0bde 0x5432e86190c2e) (w 0x1844c3845f0da2 0x155c49740ab8092 0x1ba43d941459222 0x411d85e7049a))))) (q (q (q (q (w 0xdec3b187bb0dae 0xf4411dc38d08c6 0xf8c19883330796 0x7ac0ff8b9b0572) (w 0x20f40f484790166 0x28e416282cb0526 0x4c525866705ee 0x248c31a83dd10b2)) (q (w 0x244c06b80eb14b2 0x22fc1a38427059e 0x245413784e5034a 0x23bc478887b1232) (w 0x155c50b887d1242 0x17bc0ca852b0c9e 0x186430a86130bfe 0x197430b81450e76))) (q (q (w 0x8ea123c45f0da2 0xccc1b883c9079e 0x2e6c15c83250662 0x25c40f4866703d6) (w 0x223416782c50596 0x2404445895d1206 0xa841ee863509ca 0x4a401380b308f2)) (q (w 0x212443289830026 0x35c07580e514b2 0xd1c2138a6b127e 0x156c13781a5119a) (w 0x240c458896f1296 0x1cec0a28247111a 0x17fc2f781950a56 0x186430b86150c26)))) (q (q (q (w 0x8ee22f86d10cba 0xc1b8842d0691 0x3541be837f062a 0x119c0508159091e) (w 0x137c27081270252 0x22da0acc3d700b6 0x2342123c8d304de 0xae630989ff04de)) (q (w 0xcce462826f1151 0xd4a1f0c62f06cd 0xfd42ef823d08ca 0x1df42778265083e) (w 0x1f0c3c8873f0f0e 0x1c2c3ef878d0fa6 0x5ac383870f0e12 0x13942c98591169a))) (q (q (w 0x8f607083dd0372 0x5ac198807b1699 0x1ec43858b1d02da 0x14343d087a30f86) (w 0x38441a817b047a 0x11b4453838f0916 0x1fbc24884a7095a 0x7ac11684df09c2)) (q (w 0x22b442882c90b4e 0x2284457886d113e 0x16b40dc826f10de 0x19821a9c2d509ca) (w 0x1cd441b82a10166 0x1f0c3d8848b0faa 0x1e543cb84ad08da 0x169c27884df09c2))))))) (q (q (q (q (q (q (w 0x226c45e88cb034a 0xfd431b835287eb 0x13942b683e1048e 0x18542ff82b90666) (w 0x16b4368865d0c32 0x11e405986fc86a7 0x213c3ca87970542 0x22640d2846109e2)) (q (w 0x15b41f088b7121e 0x11e44d1447389ca 0x210c245c2a108f7 0x24dc42f84610d66) (w 0x221c45488fb12a2 0x1ec53d45d788e6 0x5b4096812b00f2 0x27a330c17b02d6))) (q (q (w 0x1f4c37881bb169a 0x15bc0db86610e12 0x16d43368331039e 0x2c7c28685df0d4a) (w 0x1f9c3d284f10d4e 0x1c3c3ef878d0f22 0x201405986610e0e 0x7ac116884d0026)) (q (w 0x126c2c780d714b2 0x1184272863507ba 0x21a44bb842703d2 0x2594485894f1286) (w 0x22544b388931212 0xb142eb89ff158a 0x98439c82cd059e 0x17bc0ca820b06a6)))) (q (q (q (w 0x185c30a86130bfe 0x117c368865d0c32 0x9342ef86a68377 0x1f7c3c687330fce) (w 0x163c33087070e1e 0x4c0f580b30936 0x213443489770c6a 0x250c06b8a590586)) (q (w 0x109c51c82cd059e 0x242c15c8805068e 0x259c449890912ca 0x17bc4ff8ac5112a) (w 0x186430b86130bfe 0xa24149845f0cba 0xcc60ca86d105ee 0xccc1a382cd0bad))) (q (q (w 0xd1e34c83e1110e 0xd4e123847312a1 0x1f3c39e8b290d0d 0x1e743d187df0f62) (w 0x5ec11e80e10a1a 0x18dc0dc856d09ca 0x8f416a8850847b 0x12b423688a7071e)) (q (w 0x138441a8491094e 0x169c15381eb09be 0x227c45687ef0592 0x21bc45088af10da) (w 0x13942b683f504de 0xd4c16782d30666 0xa4c0ac8331068e 0x17bc0ca81bb05ee))))) (q (q (q (q (w 0x185c30a86130bfe 0x117c368865d0c32 0xb3c49a41bb8b5a 0x249c13783e11182) (w 0x156c0dd88a51266 0x1864055823b0b5a 0x197430986150c2e 0x14ac4c3845f002a)) (q (w 0x184368804902fe 0x13f41b5831e802b 0x4a412e840f0906 0x22ac50c80c91372) (w 0x17d432088c704de 0x198c47e86170cba 0x15b434140ab88be 0x15540de89470526))) (q (q (w 0x1df420f843d122e 0x1f8c3ef87c30f9e 0x126c0708a350fba 0x9bc4558b3310c2) (w 0x231c33386b307ba 0x18fc320895b1272 0x22242f486270c76 0x182422f866312a6)) (q (w 0x1b440ca80ab1252 0x2114359848a82ff 0x118449c886112b6 0x231c39c82cd059e) (w 0x18642ad88ab04de 0x5fc32e85ef0c2a 0x198c47e88890b5a 0x2ac494860908be)))) (q (q (q (w 0xfe20bfc6d1032a 0x21143ef84790eda 0x8bc4c08a390ef2 0xf7421e86310936) (w 0x256c43081e901ae 0xb1416584271272 0x231c39c82cf059a 0x17bc30c88ab04de)) (q (w 0x18244a988890cba 0x24a42ab8917060e 0x15444a381950156 0x117c331817f12aa) (w 0x26f41fc41bb8da2 0x11e4198c981047b 0x2184422849b01c2 0x9bc4558b331622))) (q (q (w 0x24e446383dd087a 0x18ec31f864112b6 0xc1c0dd85e90c4e 0x155c2a88917128e) (w 0x254c444817f12aa 0x24a4304845f0cc6 0x2ae36881950156 0xd44455826f118d)) (q (w 0x2564309865d0c82 0x54411845f0156 0x5602480610da2 0x6d42c683250a51) (w 0xf0c0ec85bd06ba 0x12042e04061809e 0x5fe33386b30d02 0x6ee26f8a4309c1)))))) (q (q (q (q (q (w 0x16f4256858d0d59 0x91c0dd83b707a6 0x20dc03087f102fe 0x1f543b9873513ae) (w 0x1ec438b87570f56 0x1e543cb87d30f86 0x2aac54c84f50f26 0x233445f88bd1196)) (q (w 0xccc13781a51182 0xd8c4c6841e8377 0xf7421e80e10c72 0x129c25788a710a2) (w 0x1fbc26d804f0922 0xfe21a3c3d3072a 0x1ec41ee843d0ee6 0x16f421787af114e))) (q (q (w 0x1ab4236858d0a2a 0x8f21a9c52b09b6 0x18e4270841f08da 0x21441ee843d01c2) (w 0x12b425788a7068e 0x14ac1a98491094e 0x25f211ec8af1142 0x1a0423684db0922)) (q (w 0x1ebc3d887d70fca 0x199c31986b30b82 0x226c295823d048e 0x1f4c3f0897e847b) (w 0x199c35986810fa2 0xcc21a3c4910ada 0xf7421e80e10c72 0x291c2538851114e)))) (q (q (q (w 0x12442368347048e 0x8f41db84df09c2 0x226c50b8aa90ada 0xccc0dd88a51162) (w 0x14ac0ca864f0572 0x198c2a785470a96 0x17fc2f785ed0bd6 0x1b4432e86190c2e)) (q (w 0x4220ddc63d08be 0x15b45b9423d8152 0xd5c27a4331860e 0x25dc24d8868868f) (w 0x1acc58443539286 0x216442d883106af 0xe56333849b10ca 0x1dd21faca090b81))) (q (q (w 0x12062b6847395ba 0x213c257c22d1471 0x1cd403089d7100e 0x1c5c3ab87ab0ee6) (w 0x1e4c3cb87d30f62 0xc1c2b681e909ea 0x254444c896b034a 0x16d64b889351246)) (q (w 0x1eac3e187d502fd 0x2c3427a87d30f2a 0x199c0d283070ada 0x12bc0f445d78d66) (w 0x257c2eb8948895f 0x13d45b886868bbf 0x1dcc39a89d68c6f 0x93450e84008d3b))))) (q (q (q (q (w 0x1e5c55985e30bc2 0x11e4059869d0f62 0x69418385d71092 0x10d428c826c8dd3) (w 0x2c2442146f181e6 0x245449b86b3095e 0x1bf6333894b1292 0x1ba642482a10dd1)) (q (w 0x1c3e2ef85d7095e 0xa8423c89a31225 0x216435984af107a 0x1bf4387891d1236) (w 0x25f41508a608dfb 0x15b4318849b107e 0x249442d84af0d66 0x1bf4496892f124e))) (q (q (w 0x175c43e46fd8cce 0x1c3e4438881111a 0x1f7c3e787a902fd 0x18c424d897d0fba) (w 0x15b4489885902ff 0x9b2399c6b30bae 0x107c0da873581ae 0x1f0c38a877d03b2)) (q (w 0x1cf63ee87e30fbe 0x1e441fc867d09e9 0x6c02e467d8eda 0x49c091826d0066) (w 0x1ccc374891c8f0f 0x25f44fd85c08dd3 0x15b431883950786 0x244449287f90d66)))) (q (q (q (w 0x14a21cac6e9125e 0x23fc1c182ff0b52 0x7a4153813a8b53 0x24b42ef891a8277) (w 0x24dc1ab88428bbf 0xe544a58915124e 0x298c09d43578cce 0x99c2d485df06ae)) (q (w 0x1bf43c380e501de 0xb340ca85b50e1e 0x19821abc2cb058a 0x21341cac7c30e16) (w 0x4ec009877d100a 0x39452c898112f2 0x654094812301ae 0x242c4b289091126))) (q (q (w 0x259c0f481eb10d2 0x16bc353413b912a 0x2a542ed85a98d46 0x1e343f0879909ea) (w 0xffc3b787750fa6 0x18c41ee813b0152 0x25dc1a98307087a 0x25bc4a789211286)) (q (w 0x14ac1ab8933158a 0x17b42a785470a96 0xb3c30b86130bfe 0x1bc416582c5059a) (w 0x198c32e85ef0376 0x4ee31e845f0da2 0x2144359856d02fd 0x22c445488a7116e))))))))) (q (q (q (q (q (q (q (w 0xb34378813b13fe 0x17fc30c81bb059e 0x14ac2a585470bde 0x1b440ca86630cba) (w 0x25e209dc45f0c7a 0x63c094812301ca 0xffc41c87f30152 0x1eac3b9869d00c2)) (q (w 0x1f4c3d887170eae 0xf7421e87930f2e 0xc1c46e856d09ea 0x23ac46d889d034a) (w 0x186446f88d90de2 0x17bc2ff86130c2e 0x14ac2a3854f0bda 0x117c31e86630cba))) (q (q (w 0x1fca0bfc87711ae 0x260c4bc88d90786 0x235c094812301ca 0x2ac452f41bb90ee) (w 0x18dc46c87db060a 0xa8423c8b090d06 0x6d40dd8a631072 0x163428f85211536)) (q (w 0x21dc46b85c10b76 0xd5e2b681a50c16 0x2a5c23c84611071 0x1f4c3eb8b0d0d02) (w 0xd5c3d787ab0f62 0x182c43b88d70c7a 0x20e21abc8df0ada 0x61c0c788550916)))) (q (q (q (w 0x199c357845f06ae 0x23ac30586c111da 0x5fc32b85ed0d92 0x5409d861711b6) (w 0x16be3d8879686af 0x2a5c41c84f50d3a 0x2a6c19d85b594ca 0xd5c46e80f3086a)) (q (w 0x18f42f7861711b6 0x182c43b88d708be 0x23ac46f856d034a 0x5409d817f0d92) (w 0x70c2da88da86af 0x235c378826d07ca 0x3cc46f860b10ee 0x49c00d81228b6b))) (q (q (w 0x195e18388da8bbf 0x298c46d8b091071 0x1ba643b88d7018e 0xc1c3eb8ae715b5) (w 0x1fcc3d789890f62 0x6ec4bc801f0b82 0x182c43b88d70252 0x2bdc56d46fd8ada)) (q (w 0x1fcc58483c31312 0x63c0c984cf1072 0x3bc52c86e90dfa 0x1abc43b88d701ca) (w 0x2b6a37ec56d0c16 0x174584801f0816 0x63c0c984cf1072 0x23643578123024a))))) (q (q (q (q (w 0x2c2405c8ada8e1f 0x298c37488390022 0x1bf413681c30e1e 0x41c46c85b511ba) (w 0x6942b683570cbe 0x235c22f863d11be 0x23b433386af10ee 0x5fc36488eb0d82)) (q (w 0x197a1abc0150276 0x16d631e85470c2a 0x1bf6367854b0cc5 0x97412d828915e5) (w 0x9b40e18acb133e 0xfd2387c6190c7a 0x1fcc1fac7d10786 0x286414981930d06))) (q (q (w 0x23643878a59157e 0x181c2b686670a9e 0x23ac4768aed0c32 0x1abc36486c1113a) (w 0x235c31e817f06ae 0x239c29c88e510ee 0x117c2da88df0dfa 0x28620bfc0150276)) (q (w 0x23743f98a510326 0x1f842e08a350786 0x21dc55388550f56 0x195c27a435791ae) (w 0x96412d819f0192 0x1f4432bc6830526 0x181c1ab87d30f26 0x237c46c86670ada)))) (q (q (q (w 0x48c05b897886af 0x195a387c193024e 0x1ec43e987d70f26 0xf0c2e087af0f56) (w 0x199c1ab870f0fe6 0x23ac47686070ada 0x236435786c90d82 0x2bb430c854f0cba)) (q (w 0x5fc45c826f113a 0x237c37e88e70a72 0x4ec46b88770b6a 0x4ee00a863d08be) (w 0x17040bfc1c70eb1 0xd5e02783c306c6 0x1d6427a81d306c5 0x1eb43e987c30f26))) (q (q (w 0x97a32bc5c10f56 0x13d414980a9033e 0x1e4c3e8868307fe 0xb1a399c60d0ede) (w 0x2cc43d9c2f7045a 0x1ee457d880a8f73 0x18c439987d30fc2 0xf74413880f0cce)) (q (w 0x8b417b47338ada 0xb4e16982c915de 0x1fac0cb8733105e 0xc1c413880f06ae) (w 0x65c16947338ada 0x2024158825e85a7 0xffc0cf84790152 0x1e643b984f507f2)))))) (q (q (q (q (q (w 0x1d743ad878d0f62 0x1fac02783c306c6 0x1ccc359882f05a6 0xf74413880f0ada) (w 0xbda399c60d060e 0xe74264858903ea 0xbda3dcc68f0d22 0x15ac0f786930992)) (q (w 0x67c01284f50362 0x1e343cc825b04b2 0x20b41598b8f0eea 0x2084183860d0e66) (w 0x151c414881d07ba 0x11544da881f0a56 0x283c32d85270876 0x18f432786190cba))) (q (q (w 0x13d2399c6d1101e 0x1f843cc849b0b52 0xb343e9878d1016 0x11b41fc876f0eea) (w 0x18c430683dd0876 0x202416584ae8b53 0xffc3f580b3032e 0x1d5c3d5877300c2)) (q (w 0x1e5c3e987b10e2e 0x1a4c2b584f50f26 0x19cc338882f0b52 0x203c3dc85f70cca) (w 0xf74414843b104e 0x20840d2860d060e 0xa3e14781e8895f 0x5840ae820b03e6)))) (q (q (q (w 0x11b405481911472 0x1a741fc83ff1012 0x13d43cb87b10ee6 0x694257882d0ada) (w 0xf7441083070c1a 0x14ac2a38829103a 0x10ec22a89b5103e 0x1974507865b0a4e)) (q (w 0x209c407863d0c9e 0x7ce39988110da2 0x1e5c40487b10d39 0x175c18384f50322) (w 0x20a440d882f0ada 0x152c2a78659059e 0x9bc40986d10a56 0x2074309882d0bfe))) (q (q (w 0x185441081a50c2e 0xa3a257c7331022 0x28e40ae822d0416 0x1fac23680a90322) (w 0x1841fc83ff1012 0x1d5c3d587730d3a 0x1e5c3e987b10e2e 0x203c2b684f50f26)) (q (w 0xc1c29e81a5104e 0x57652582f680c3 0xd7c0da83250a49 0x1ec438d875b03b2) (w 0x20243f5869d009e 0x20a40ae8191032e 0x14f418383dd00c2 0x10ec22789b5103e))))) (q (q (q (q (w 0x20740d284af0cc6 0x185430b882d1042 0x7cc2f685ff0c26 0x209c407863d0c9e) (w 0x204413788130da2 0x1cdc12640618e66 0x1dd454a878d0bc6 0x2cc3d883f90f2e)) (q (w 0x694183869d08f2 0x28e411482a683e7 0x152e1758a38851f 0x16a60f988090322) (w 0x113c4da881f07ba 0x208440e86630876 0x185430b84af105a 0x203c32785ff0c26))) (q (q (w 0x9bc40986d1104e 0x18414987331022 0x209c40785a8895f 0xe422d4c60d0526) (w 0x20b41c8c2b70552 0x20741ee88210b52 0x11544da881f0a8e 0x1974507865b0876)) (q (w 0x9bc4098061095e 0x205436887331022 0x18f409d880f104e 0x56024864f002a) (w 0x1a14030ca5d0f81 0x180433386b10ca2 0x16a636985c6895f 0x10742ebc98b0f79)))) (q (q (q (w 0x17de221832b0ca2 0x196627981cb0a19 0x18a421f8479095d 0x110c18b881a8e67) (w 0x11b401484af0362 0x29456847d7881e 0x143a3edc40d0816 0x20845ac84e5064a)) (q (w 0x208c0d68029003a 0x209c40782d0908b 0x9ec40882751026 0x26dc328485f9056) (w 0x19442eb841e90db 0x204a2ebc43f07ba 0x342438c2750596 0x1b343488485091a))) (q (q (w 0x2df243dc0030012 0x96458888898356 0x1b4c4c988289117 0x1f043e187e31116) (w 0x2074068843f0ca2 0x244388827101e 0x207c29986290006 0x1ac433386010c9a)) (q (w 0x204c12d887b105a 0x17c413d881104ea 0x203c44448938bd2 0x2d340b54889904e) (w 0x143428581b7082e 0xe342e483a30b1a 0x1024241847d099a 0x19442bb83050876))))))) (q (q (q (q (q (q (w 0x1c443d084f109e6 0x1d443e187910f7a 0x1f743f487e30fbe 0x62c405849b0d46) (w 0x20a436982f702ee 0xf840f581ef03f6 0x222441081b109ca 0x1ac444980cd1012)) (q (w 0x21ec41686010cce 0x96412d881f033e 0x17a42f885f50c9a 0x209440b8819101e) (w 0x9d4409880d104e 0xc438827b1022 0xdc20dbc5330c52 0x13cc2298889860a))) (q (q (w 0x1b4c1ea8791164e 0x1f74414881b0fbe 0x1ac44be83e10bee 0x9ec4088827101e) (w 0x180c06b85330c52 0x1214593489389ca 0x225e41686cd0d26 0x6ac0fd88211126)) (q (w 0x9ec4088259033e 0x203c438882703d2 0x227e53b89809127 0x2074358897d087e) (w 0x22b630f8625105a 0x202c40f849b1126 0xb1406b80fd0062 0x6dc1368a9b059a)))) (q (q (q (w 0x9ec40882751026 0x18a445641b78c52 0x18c18680169127 0x1ec3308b4d008e) (w 0x5ac0b687eb00fa 0x209440b8177032e 0x51c3414047901a 0x5ec2b6816b0d02)) (q (w 0x24436987eb1052 0x334404804705ee 0x1c44328843f103a 0x1d443e786dd0f7a) (w 0x25f43ee87e90fbe 0x126c31486670d62 0x51e301853b0152 0x7ec0fc8821112e))) (q (q (w 0x96c0cf81ab03de 0x126c0f5889304b2 0xc440581e9103e 0xb1406b80fd006e) (w 0x208c325826d059a 0x204c413880f036e 0x21c413d881104ea 0x1ac4436897c836f)) (q (w 0x1b34347430d8c52 0x180c21f830d105a 0x14cc24d8821103a 0x207c0d581fb017a) (w 0x193412c825b1046 0x203c2f485f10c96 0x28412d486d9032 0x104c24d80ff1126))))) (q (q (q (q (w 0x20a207fc0d71016 0x15b43f582010462 0x1c4434086610ad6 0x1fa43ef87510f9e) (w 0x209440b897d0fba 0x8c633381eb101a 0x19441db843b09bd 0x1f4c3d587bf0b82)) (q (w 0x20a42b686810fa2 0xbbe17882ef045e 0xc9419d8b1b1045 0x10ec223842f1036) (w 0x1f443e987bf0ca2 0xbbc100856b0d02 0x11e429d82310922 0x208440e86670d62))) (q (q (w 0x188c3128021105a 0x95c2f785ff0c3e 0x25ec0d4880904b2 0x207c07b80110026) (w 0x21b413680d701fe 0xb34162880b03d2 0xb3c4178629036e 0x204c4138819101e)) (q (w 0x21c413d881104ea 0x65c116809881ff 0xedc021804f0fd6 0x83c3ae835906be) (w 0x1f1c183833f0f1a 0x14ec328881b0392 0x11341928a9b0d62 0x20b4410881d0876)))) (q (q (q (w 0x188c31284330872 0x9a42f785ff0c3e 0x209c16281e904ce 0x207c2488629101e) (w 0x202c167882f0936 0x16a441441b7859a 0x147423c881b0a6e 0x202421d844d0a32)) (q (w 0xfac05d84330872 0x206440781c90022 0xf8436988288177 0x70c06888231116) (w 0x9a435880bb0012 0x126c40f849104ce 0xb3440582cf105e 0x7ec0f7819f04b6))) (q (q (w 0x2084301853b0352 0x3fc0db82590356 0x9d440982c503d2 0x20444078871104e) (w 0x10ca05dc3ef04f6 0x1a3c17b85f90992 0x2b92118c6cd0d26 0x20b405d881d0896)) (q (w 0x9640f781fb0462 0x124424d881f036e 0x99c134827b1022 0x20bc166880b01fe) (w 0x204c16281e9059e 0x203c438882704ea 0x28c54d80108177 0x13ca118c433086e)))))) (q (q (q (q (w 0x208c5ac84e5060a 0x207405e81c3007e 0x203c221843f1036 0x20ac41086031032) (w 0x146c33b42ef8876 0x2a6c24f842b0392 0xcfe40f815f0462 0x1e440ec804305de)) (q (w 0x1f7421d87df0e2a 0x19e4358897d061a 0x20bc31481b51032 0x6a40fc819f04b6) (w 0x6ac41086030a76 0x203c41381e904b2 0x279c35143eb9056 0x20a41fe86b70eea))) (q (q (w 0x207c28b843f07ba 0x207400482310392 0x199406884c9096e 0xbdc2368485099a) (w 0x1b34349868f1622 0x208430183eb105a 0x7bc0fd81a90152 0x206412c825b0356)) (q (w 0x18a4407882703d2 0x7221f5c82b105e 0x10d428eca9b0676 0x10fc223881f1036) (w 0x14ec186843b0b53 0x18944168821103a 0x17bc2ff861f0c46 0x99c41780bb07d6)))) (w 0xb3416782c504d2 0x204413a8813101e 0x217c07f887104f6 0xbb9056)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,75264155558576711461765145),(7,616541897742484431891597787166),(10,16710631472),(35,214034359311486482050705680860906923148686126821326868),(36,4295360537),(38,8486452634043955724422),(40,8523292083943916437529),(48,3121529),(52,5050929128237009706763019394654281),(56,2765585080854219065726712104300576882019041400),(66,62870636662092569238446216),(85,9187514482734792679526),(88,810733700538114069),(93,1116998820660903960),(94,7859186773244654035078),(97,689132662241525788),(103,940873120095325175170273607740),(105,2542546309098508845205044840914505820356657160),(109,287233524986002394716131893301),(116,7158066371160383348868),(128,125732122559049518329397256),(131,1121531563521925321),(132,2576175538828984902831325090914324),(133,9408893426020233158818),(156,38388006967746843095121975),(157,136899465838640),(158,31832390789346433026672343200603647886294971482509904481049839123184067845632036375543861),(162,9187528003976283455560),(163,5328781812936913593831600910317639326912166262130910346594467918895054870),(165,47192786773696275059997253661658087436),(166,12212221990245149016098),(168,22747373690169431895738923896060196833087988359220),(171,9002875889268602437684),(172,348491019074397274453832431691427554205841),(173,616563962151469591880184266777),(174,633898146528692006746655572128),(175,1434577476280683960138793463978869369099698874592135315588),(184,75264709172568109462503476),(186,2109625641027444646751466701504534),(191,3023177),(194,77379886400854259230040221),(198,7969862734086948462728),(215,810742502000967817),(217,616563056231787055120546717844),(219,40711522329107318072076777983518171160),(221,4381475898678106292203153772912704),(222,5192925805827672182798230687752354),(227,3432817),(249,20771540443743821547885328405765726237),(259,9187347844052901101719),(263,927833343063613574),(280,40878264100173257654875696869592440964),(285,5050929128237009706763019998781512),(286,3022393505497178603239286843605021),(291,139650192015486),(305,188591260407552451993748741722603333215346862487838773),(327,5192893616363044923772202074243229),(330,1153040262600843345),(333,4949388312993354419131753360236568),(335,8744810635517391839394),(339,8633945525139679756445),(341,8633927506343123763357),(348,136905640820860),(355,1053948427220828319),(356,1148546560793346210),(360,8633945525140283891874),(361,77380661348762286877327505),(368,5192928283521508548468786924470430),(375,266413482257491035104302307450437415168577849690193944),(380,869293692115804212),(381,1526550407331148885406985465096956121996918562176952074271),(390,38388007003782237251158104),(392,1526538430964203020983721344593799797105249003290277126164),(404,6896583820305423996690734640431124),(407,2535588433678622982608812165480468),(408,174245343525695840494371702726625738588196),(409,125356540854372),(415,3855450512355453252849295423236563078384762574432774194377775085973907294624347242520),(419,7220825053633943386419414843031561),(424,9335174033408431497397),(425,9372081014208897974367),(427,2596428236361126758926598617301009),(429,1866199586675493380595453123526664),(434,59489889687646532752506192862074445846),(435,314474553264290112320951853104),(436,103064763441275221303656456),(438,140754200477909),(441,15754095969527638442078),(456,9335106449725394968738),(457,8560262140434176327816),(458,570330861137146939027813041531986557149188),(459,5192920853161189796119410466226348),(483,19608344260406572067310777442180055062),(496,38388006967746843095375920),(497,348491351604552250574702488166928143990944),(499,614087478347939859460363698296),(500,59157542118927522824320426773733212180),(504,968374536138596406),(506,943348999731138044204341919761),(509,12544200349672429617172),(515,1053948427959107746),(517,990910679573102740),(520,102762974726247580644745236),(526,12617996333166656798742),(529,9039823438756579811460),(531,4990042280206198702152404425711766),(536,999917878962077846),(556,1121531562716471449),(560,616554895244715960418088231065),(562,856691382891383663476418535453),(569,103065206253218178898886692),(573,2596462903820604200297235719905309),(576,844312890004645893682804326436),(581,2596462903820604200297235250143261),(586,5192925808548345730370240773529762),(590,105325048265831654441011023726894404798081026215049781499360870431),(593,348490188530050985199251304043447451910303),(598,1148546562806874306),(599,314474553374993094760607711292),(601,337600819954150216182364561381241583075448),(625,2576175538828984902831325090914329),(630,70452735001556638727354469094143721510),(651,77380144848956314797605031),(654,609131486507698816142588305570),(659,136905574195431),(663,911162559004888583535002779696),(667,21270183520995355420532925860942520356),(677,633896029395856649952718749853),(697,338961284341303514863938667791484140699673),(707,5192928284428424328172180283498658),(723,5192928282312656569894540381069506),(724,22472996440311671508225621396029793255439662227480),(727,3481957),(729,2576175540341064600133237580726310),(730,136904701681880),(737,7969925795479599743112),(743,287233222348656069942127542292),(744,2353017036685331617514552470061109),(747,2596448046424512667974479154683926),(751,972865490711134341),(763,21270102396309607776087469480242389014),(765,1144046259633791134),(782,139104663273524),(795,20771662175345689966629207121901092900),(802,9408839395470833500310),(809,20272633710031183819712814503430430740),(811,174243847961639086270327252896857440419888),(812,59490173641382797485986987500238553156),(816,389300641935207676465297750378285868654596),(817,140754200363224),(820,13245334269154263154782),(821,191585055379655418440487651780004507847837010369101877),(823,42540306217045425720328154327501258912),(826,103065649033630440672264280),(827,628949711360505992518968230098),(830,560806777022727053537462886800333868662820),(841,1153060608667254972),(843,1098984424098472084),(846,1049810936525892898732061786141),(867,1116998822741917816),(877,9076901584935490994326),(879,102033135027825562752692811911746380241021596548611374250476118036),(880,3465593),(881,3498365),(883,23295403331272651921211056083976261247874617253896),(884,2141079816627085029638756684478533048453300277),(885,161645005798252416460733495209807007296067009734213661),(888,609136927780768305184714973337),(891,869295343598026776),(894,136905372786904),(896,3137895),(903,65289152411131178004955281),(905,139650863046814),(910,835835694486167849811307326151463341071254403904488919368277084897316),(912,3137877),(914,3498341),(916,107598678058756988312379428),(921,314474553374930035019505696797),(922,135252212498455),(924,609136020532996765651328770102),(925,1121525515468800072),(926,4270927573776148520485260674749342556163964936),(930,12856981857885609986824699939657895706170494699081159292461076),(937,58033088312857130770309143),(947,9445872513898734067869),(949,186345205998677482027993281093512049576382557606617110),(955,2793793),(962,633898146528692006745246269599),(963,609131788702188161412631806096),(985,633896029395852134808085061777),(988,42540427933790804778716837465044820156),(1003,822369298323024152476544147868996546637403967416259032872939319427096),(1004,66497856775239681491239059),(1005,40545916536407216920318025102206861446),(1058,32703864740779241392439092177971213807883313791000),(1085,626473226745008739485014466695),(1092,7969930299079226622021),(1093,42540245352474874933659673532835315869),(1103,115759001083088888255914006),(1117,3481959),(1124,103065280022179525270487078),(1212,7158066367861378654345),(1213,99517413433477),(1214,14093889002893778796638),(1216,103367511432038939215175702),(1217,7416464905029660328073),(1218,170629405084010827079156412861097552301316649473261588),(1224,3121521),(1226,115457101795695841719935041),(1228,2765625913408818728747790069787194105729851414),(1229,1116971880478679089),(1230,74959046136860937992806449),(1231,7158151941202570813574),(1232,3137917),(1233,316951038064038601418009444383),(1234,103366367693365725098336287),(1235,2574900826311506068488941057126259311921659351268915298329),(1236,703177749821822151431148511252),(1237,134702322122872),(1238,9187577525978253492276),(1240,972864940955320456),(1241,119307280253000),(1242,119305065267224),(1244,73752592536779443454517401),(1246,2810197),(1248,108203214814092343112425542),(1249,1098981675319566509),(1251,1148557009576755388),(1252,299617156287120403845161189396),(1253,1526539931012979412735907948383940894089813627124501151782),(1254,119307279958088),(1255,869295345477074996),(1256,119307279974472),(1257,186346485269867990909440036540292632509636254105837593),(1258,56497220306619961865055671114659438660),(1260,103064172893233043472547848),(1261,8596867351469420511256),(1262,716155912091779096),(1263,864778548085784630),(1264,4990007616071304140185846294429748),(1265,3121493),(1266,19275672131039408277628379748389519372),(1268,977386682523910208),(1269,1144033612632408136),(1270,9445881522748867313852),(1271,3137857),(1272,8892375597402300137608),(1273,17879270127901442460144264665309876339046642948090847289704473),(1274,1153058409979510985),(1275,8633913993345218420898),(1276,7379386762146062336052),(1277,3137905),(1278,286617646445831345143051119874977099666992308595195929),(1279,136905640345652),(1280,6715303975492518330420),(1281,9150274193224595308596),(1282,9297848145814540156980),(1283,9371635122109512581172),(1284,3400049),(1287,140754200461527),(1289,21270183520995355420514909812359987229),(1290,1153058410180837559),(1292,9002983985006314201221),(1293,1116972980930379896),(1295,9408893422171539734690),(1297,107900909441594256414769172),(1298,139100368904340),(1299,9408893420521668313250),(1300,8633945525140283736221),(1301,76473302901284452997382306),(1302,810736453880905780),(1303,3088725),(1304,8634071639125533491394),(1305,1053963823135441090),(1306,115457138711705833821364255),(1307,3383655),(1308,633896029395829624506663829661),(1309,116010759012502),(1310,107900983300638041969311782),(1311,1153061709051494616),(1312,37887054807484913966684463877904039944),(1316,2596462902611752284762389581791280),(1318,1153060609606459549),(1319,2596462902913799227168420503355424),(1320,7932973739093527814276),(1321,7822108621017824526366),(1323,7932973734145591115830),(1324,7158160948401825570948),(1325,76772766979742599463551030),(1328,115759370157600644539449404),(1329,7158066370060871704710),(1331,97021019953573892331503676),(1332,73752887558569537643495556),(1333,534850852651880862274746032281),(1335,73753035317191154666643620),(1336,3531133),(1337,97021019953573892331372604),(1338,127243796369427865415598150),(1339,3137879),(1340,2150158270771006118228631549427716),(1342,5152356035465265090715387740963002),(1343,9335106447525834768546),(1344,3449129),(1345,1098977826491760773),(1346,2793801),(1347,96718788498638894392410141),(1348,604185468084036608136127438996),(1349,604185468489864977757737558150),(1350,3514711),(1351,59488003708292296752517968932548952088),(1352,9334926299141418229894),(1353,59490173641382797412200011205400346694),(1354,107598678045244540498509877),(1355,8412616123095850721344),(1356,8855464076159572877366),(1357,135253286379655),(1358,99438428704291852191825940),(1359,2721006734310974264158116904353992429816946708),(1360,14536331586351438807044),(1362,4239251414729931935391189693530120),(1363,604180028323676705329180254359),(1364,8412616116498780954676),(1365,8412616117598292582454),(1366,1108019663920054459),(1367,4990076947968166051012011911119015),(1370,9187347844052901216408),(1371,21270183535851542844576617163546837012),(1372,604185468452971489610318381189),(1373,58035413026009263534243868),(1374,5213193344733321679987304483823664),(1375,134153036537989),(1376,1098977826491900052),(1377,9371950413671753638046),(1380,628948804149402735311900295193),(1382,12886392857),(1383,4949479930229144054414502172786713),(1385,62871263842383875168911500),(1386,100066161860638),(1387,3367241),(1388,117660629778485),(1389,116561118134325),(1391,62870046267194771252543621),(1392,5050924164385860316578415332605977),(1397,125732639067887431091535894),(1399,8633945525140149616802),(1400,73753108942013121290322068),(1402,9076897091781157093527),(1404,6641476447009623318580),(1405,115457138711704186634559519),(1406,1153058410315186357),(1407,115154464377298079441371204),(1408,40546078795684650818091780960240050240),(1409,6936768500367971418221),(1410,3367269),(1411,103065649051647038204903484),(1412,316950433490317721422740758557),(1415,1026918032893821060),(1417,74960522110600407753703544),(1418,7707909929522384756158619192385590),(1423,7748766872050815134043690043686982),(1424,1049811541062598690640387948575),(1425,23386802972220488463246426422425578347121355202568),(1426,338959955113169061622530740129468894199839),(1427,348489689927521218689300845014161799970967),(1429,846789374066394004993301749782),(1430,888879335955602850889070854166),(1431,186346211238309630068953842075243406264613148689883174),(1432,8633945525140149518495),(1433,5192925805827893543723816600223903),(1434,102763306745121808962527257),(1435,9445872513350589128900),(1436,77380587629359780008001717),(1437,7822122132367738052740),(1438,41209779998474329386209764126281433113),(1439,1099004215777730733),(1440,631423173144648089504438460578),(1441,963857191877664901),(1442,841837009925962532695685963796),(1443,37636443921224367770975823524791158232435191324680),(1444,3824915390901843181475814221136173220149510164),(1445,5030621950159800636179600081018983),(1446,17613853160286055090968586459025743899),(1448,124221850840853255627276336),(1450,337594838144039641570171077351775325110320),(1451,2576175540341064627155384631164976),(1452,614087781132864643172786536584),(1454,103366240927781),(1456,22655238034784532216212975583449145888577929003028),(1457,9372022478412281618606),(1458,125429300556103683204612104),(1459,185592167068240106738702361388787125006070551979565092),(1460,9187298251122162434073),(1461,19275591001400993670816077920654770184),(1462,74962403673991224975474808),(1463,7281672281235861884105234573738052),(1466,2720952275671845683979394607304768292087398452),(1467,1135012671898615964),(1468,21103746043025966306876933333882077218),(1469,609137229421859835142104170632),(1471,972895730301067411),(1472,7707952025528349268896646261604412),(1473,41210287088430121289686426989351510117),(1475,103679292612172833133825195768695325072045423583826328601965813798),(1476,338961948711845626390972220994290364653590),(1477,7121294492298940530812),(1478,6896583826352857004366684597256212),(1480,12404950826704275111034480717113910865848479755472875085692988),(1481,174245675893546966387757725768657836228639),(1482,9334917296341485150272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s118094 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fe00d801d04ad 0xd5a1f5c58d0a3d 0x217e35d85f98ada 0x5402480bb1029) (w 0x194451783fc8177 0x18a429f8601087e 0x1c841fe486d87ba 0x182423c83dd146a)) (q (w 0x212c467894110ce 0x2a44b989751406 0x21c623c886c8e43 0x240c487886d11f1) (w 0xc0c1c48a7c90db 0x14cc48b48938602 0x284c42748978a86 0x11e446048ad92a2))) (q (q (w 0x18a421d8457095e 0x111c02c88be91e3 0x11e446184af14ae 0x240e31488bd0e66) (w 0xf9c03a809700b9 0x1f6c0d884830996 0x4a4483825d1432 0x219c51a89409213)) (q (w 0x241c00e8aa714a2 0x1f4c3f0825d121b 0x11e43048b810fa2 0x65409489091262) (w 0xacc4b982af0526 0x25d435782b11096 0x67c12e49158d8a 0x11e43488972922f)))) (q (q (q (w 0x9942ea841108da 0x1f7c3c6876d0e7e 0x126c4c087790f02 0x219c4ba829101c2) (w 0x7bc16382c903d2 0x175631c896305ee 0xb1c29b81ab1299 0x1c844b684790c12)) (q (w 0x1b3436986c512e6 0x9640cf85d50d5e 0x2a44b18aef119e 0x30442582431406) (w 0x49c22889410876 0x2af44b945d5832a 0x6ac17b894d0d9a 0x7a448cc95703de))) (q (q (w 0xb3c16281c312ea 0x49c4da85d504b2 0x65412d899f0066 0x258c5778907036a) (w 0xec0e245d5841a 0x234a4a3c20d04ce 0x1b1446888cd10e2 0x21c635786cd0da6)) (q (w 0x234c466822f0591 0x1efc32886b10d76 0x11e4208876f0fa6 0x257631686051196) (w 0x161c338822f0f71 0x28aa2c3c2f70592 0x2aac34886930ce6 0x232c20883ff08da))))) (q (q (q (q (w 0x1a3a3dcc3dd117e 0xb941488a690af6 0x194435b88cd0f0a 0x1ee43b787d30f7e) (w 0x2574468858711a6 0x18b42a1887105ee 0x20dc30288c3117e 0x280421d845108ba)) (q (w 0x96c09380a90182 0x71457780030066 0x8340ca82431196 0x1a3c4b341c5928e) (w 0x7bc0f485690ac6 0x1ee65c5825905ee 0xfb40198451024d 0x159c47f85fd133e))) (q (q (w 0x7a41c5c5690716 0xbdc05b80c903de 0xfb60ca825b04b2 0x1144496847b1279) (w 0xcc4cf456788ae 0x1ac42b38123024e 0x23fc423896b10c6 0xfb414982b115de)) (q (w 0xfb60ca87b90c02 0xe2e06480b70715 0x2d14497858f1251 0x1f4c3f1876f0d42) (w 0x19443e087bf0f86 0x159e30086290cce 0x248c4a88a1312e1 0x159e3008567126a)))) (q (q (q (w 0x20c42b4c49b0619 0x18042b3884f1082 0x25a61e18a4892cb 0x20141a989210c52) (w 0x25fe4bb896f12b2 0x261e49483dd1271 0x262649f832b1239 0x163c49a83dd1289)) (q (w 0x261c28789890a1a 0x19443de87df0f3a 0x18044b285d90bc2 0x114422e889712fe) (w 0x70c09380910876 0x6ac0fc80390066 0xe2c44981e9133e 0x2a406080c9033e))) (q (q (w 0xbb4178825b04b2 0xfb435786cd0da6 0xb3416782c504d2 0x251c2ea8275038a) (w 0x7160ca81b5041a 0x24d413a82cf1181 0xb3c461438b9262 0xf744a0894504ea)) (q (w 0x44c55c43ed8716 0x175613682cb14b2 0x1b4c4a18367127d 0x6ac17b89370d9a) (w 0x7a4577825903de 0x259649e82c50596 0x230c2ea864b130e 0x23e44e882750a86)))))) (q (q (q (q (q (w 0x17640ca8941127a 0x176622b845107da 0xc343dc86cd1409 0x216c577849b04b6) (w 0x230416682c50596 0x24b44e682750a86 0xfb42ec83dd1262 0x10ec0ca82430ba6)) (q (w 0x26a2e9c45108ae 0x25fc2ecc1e903f2 0xbc4268811f12ce 0x96c35786cd0da6) (w 0x6545c587b904b2 0xb14166845d08a2 0x2d1441849878596 0x1dbc12d80a90182))) (q (q (w 0x216c43187d315de 0xc34328849b0f7e 0x10ec4c386010d62 0x18c416582cd08ae) (w 0x2bbc48c82589317 0xb2c162896303d2 0x246444b898a9233 0x159a4c5c45d032a)) (q (w 0xbdc42786af0da6 0x7bc0d580a90182 0x2bbc12c825b033e 0x25ac44b898703d2) (w 0xb14165898b12ea 0x117422b843b032a 0x13cc58287788acf 0x139419583070842)))) (q (q (q (w 0xb3c2e98566930f 0x2bd45784567838a 0x192c13682cb0226 0x114422b81c50ace) (w 0x171c2a2894c8acf 0x1a1c1fc856b060e 0x1f7c4b687cf0eda 0x26044d187790d66)) (q (w 0x126c23c86090cce 0x219c42589730c62 0x10ec4da893112ea 0x234c2a187329317) (w 0x230445f883711a2 0xb1c109898b04ea 0x232a4c5c1e90592 0x95a4c6c96304ea))) (q (q (w 0xbdc4ae81ef0152 0x263e36282c9055e 0x2a455581ab04bd 0xb1c3b78b4507f2) (w 0x126c3df88530fa6 0x1ac418682930ca2 0x11e44c788d311e2 0x22fc316843b032a)) (q (w 0x115c460860508ba 0xe3404180929327 0x11fc2628075046e 0x267c041c5850af6) (w 0x1a3c34880c5023e 0x7a4148825b037a 0xbdc2c3820b1386 0x264c46886cd0566))))) (q (q (q (q (w 0x161e45e8195106e 0x27da4c9c6cd1499 0x30412d49978416 0x150c2c389af8562) (w 0x161e22e8275117e 0x38424d889f1469 0x2d14425489f8c72 0x26de30480a90182)) (q (w 0x964060819f16cd 0x227c43382c704b6 0x25cc4b689750c12 0x1b3436986c505da) (w 0x115c498843b0d5e 0x20c34749bb919e 0x270c4cb82910d22 0x125417b82590416))) (q (q (w 0x1db44db89730566 0x126c4c087790fbe 0x654599886701c2 0x18e422b89310876) (w 0x47c06280c1119e 0x26ec4ba8907133e 0xabc4e182f68107 0x65404182c9092b)) (q (w 0x7bc12f40839376 0x262a12fc2af05ee 0xacc15882a505d6 0x219c070825b0526) (w 0x26ec041825f058e 0x6542c389b5119e 0x20e4c6845d08ae 0x20da4ddc6b3113d)))) (q (q (q (w 0x21c605480c110e2 0x159c0e285d30105 0x26fe15988d08107 0x25cc4b6813912e9) (w 0x4e636686d30d8a 0x3844338495058d 0x14d40dc813902ea 0x26d44ab88cf0656)) (q (w 0x159c4c680830b0e 0x7142e9843b032a 0x25144b289388107 0x175416786270c96) (w 0x274413a85431186 0x20c4a0893d11f2 0x20e0e2819508a2 0x4e607988f914b1))) (q (q (w 0x24e224ac53312c9 0x19344a284950c96 0x65409c826d0c4e 0x1b344ac4495859e) (w 0x126c44b830d0f72 0x21844c18605087e 0x65447e895b1252 0x159e16582c5059a)) (q (w 0xb1433c86cd0f71 0x1b4c4bf45d38596 0xb1416687b90d5e 0x2d123dcc5d30596) (w 0x1efc41887d30ede 0x10fc18686510936 0x1ac4316860507ba 0x216c221856890c3))))))) (q (q (q (q (q (q (w 0x1ee443086011222 0xb34209870f1306 0x2dc06080a9024e 0x1ee60ca81230192) (w 0x1ee4485886111e9 0x30405485d3059a 0x1ee60ca81230192 0x1efc17b86af0ca1)) (q (w 0x1dbc12c87d303de 0x10fc5a28aef03d2 0x25ac4bb884f0c0a 0x14cc3dc838b07da) (w 0x30405b80c90ace 0x48c093864b0152 0x18b420982cf04da 0xb2c1628a19092a))) (q (q (w 0x224a1c5c1950ba6 0xe2c52c826b11fe 0x286416782c50ba6 0x18b42eb438b832a) (w 0x1256064840e87db 0x15ec11b83cd0125 0x6c41c68075006e 0x82c0fa8111133e)) (q (w 0x96c12c848908fe 0x264c348868f05ee 0x24e0ca86cd0566 0x1dd424d86b106e5) (w 0x20dc1648b4511a6 0xbdc05480c103de 0x189c302825b04b2 0x268a2b3c43f07ba)))) (q (q (q (w 0xb2423c88d30d62 0xa4c15882af106e 0x21c42b345d78c0a 0x23440ca85d704b6) (w 0x295c42988c30126 0x28642f888bd01d2 0xb244694567832a 0xa4c15784af0baf)) (q (w 0x150c313898d04ea 0x124418647b9888e 0xb2446188d30862 0x96417b81ef12ba) (w 0x18144c682750f72 0x1ee623c84470a86 0x231c248858f16ad 0x230c1e186490862))) (q (q (w 0x1b1443888cd11a6 0x2a431387b90da6 0x30441b870f0fe2 0x22fc2a1899f006a) (w 0x48c05b81271306 0x22f40ca898d0ace 0x8da3dcc38b04ea 0x7bc0d8820b0af6)) (q (w 0xacc347825905ee 0x1c3c3dc88d10d9a 0x6542f88a190ace 0x9d41c588bd131a) (w 0x15ec38782368acf 0xa4453480930d1e 0x31410589c303d2 0x24e159825b05ee))))) (q (q (q (q (w 0x1ee60ca88bd11a2 0x9d4483809312e5 0x41404181950f72 0x24e1738015131a) (w 0x1b34468827512e5 0x24e17380150126 0x1ee634089910b81 0x280c4a0843d0e41)) (q (w 0x225e27485288e43 0x255c324858d0642 0x2d5c1c6858f0742 0x127c25284bf096a) (w 0x1cc39084310922 0x15ac4838679058e 0x200c48f83c30f72 0x280c304884b08f2))) (q (q (w 0x25b436289750cce 0x2cfa039c6af0da6 0x15b44a68623055e 0x1c3c40183c30f72) (w 0x3044258479120e 0x6540918a030c12 0x1b144ba86670486 0x1cc369896d0d5e)) (q (w 0x3244cf80350066 0x49c2ef870f0182 0x241c0ca82430246 0x1b144ba88cf0c66) (w 0x2d544ab40738696 0xc141ba83710a92 0x1f743ef876d0802 0xf7424d8a35123e)))) (q (q (q (w 0x11e443389410e42 0x4440748a510c12 0x90c05480c51406 0x25d431989070cf2) (w 0x2452190c84b119e 0x654094803105ea 0xf2424784d88743 0xf9c1be83850762)) (q (w 0x260c02d80e30112 0x9721c2c031120e 0x125449844b58c46 0x13a4291860909fa) (w 0x6e409f89570d0a 0x1c440ec816d02de 0x1d4424d87cf0e2a 0x219c4a080a50fbe))) (q (q (w 0x294400887dd0fd2 0x67c0d6890d154e 0xe8403b8215096a 0xc412d829315de) (w 0x212c19081290086 0x233c48386af032a 0x35c36289750cce 0x15c04440778c46)) (q (w 0xeb41a18a5101da 0x4a412d83a1070a 0x26bc03b803d133e 0x6540828623038a) (w 0x233c4838679131a 0x28d203bc2e7002a 0x219c4a086811342 0x280c0748a5108f2)))))) (q (q (q (q (q (w 0x634094884b018a 0x22633389070486 0x95c51a829314c1 0x4fe0d8894110ce) (w 0x260c02c80e701c6 0x25343038667120e 0xfd4341416f8222 0x3fc02b82931006)) (q (w 0x3a4528813e842b 0x241c0b7891f042a 0x25342b686070cce 0x3a4172413f8222) (w 0x7740f082af01fe 0x181c2b68089027e 0x1abc0ca8077129a 0x1b4c4b688cf120e))) (q (q (w 0x1b14173801512ea 0x154039891e80ef 0x1dc0918127133e 0x54483898d032a) (w 0xbd4042407385ce 0x11e4425407795de 0x8c29b8161010b 0x44c0748257033e)) (q (w 0x2ada0b7c43b120e 0x21605480c1010a 0x1abc03b816f0241 0xfe44f1868080ef) (w 0x4cc425847902df 0x1dc08c8979014e 0xc1c1ab8803010a 0x26ec4a688670ada)))) (q (q (q (w 0x17bc2ff862307ba 0x13444da89311282 0x115c2288083098e 0x65408280730876) (w 0x233c48386af131a 0x25d433386d312da 0x1ce36282e7002a 0xe340f1813508d5)) (q (w 0x12fc26583c916c6 0xddc1c985f10bea 0x3a401e85250a46 0x4a406280b7133e) (w 0x1b140ca8127031a 0x1a5c1c283a08267 0x1544cf812304b6 0x13a431181c50266))) (q (q (w 0x26d448f8957129a 0x14ac2a085310a72 0x241c467896d00e6 0x544c68195020a) (w 0x1ce369867905ce 0x28044388a571185 0x90c0938129018a 0x13d2099c8bd032a)) (q (w 0x1f543c98b1516ba 0x2a6455587c30fa6 0x1f043df8871118a 0x194446088c30c46) (w 0x115c228845d0106 0xb9c00a81050876 0x233429f86010d5e 0x9d446986290da6))))) (q (q (q (q (w 0x6c209ac0730d8a 0x18940f0c25d1432 0xabc41b89031182 0x85608882930562) (w 0x230417ac49b07d9 0x3a431288c310a6 0x22f407f825b14ae 0x22fa1c2c11101ae)) (q (w 0x103c25783170886 0x1f6c46180a508da 0x286412e8a570022 0x20dc31189031182) (w 0xe1414982b1042a 0x22f430081110062 0x159c44b43858c52 0x16342c78623118e))) (q (q (w 0x12443dc8b571532 0x230c45f84310786 0x260c23c8033006a 0x267c43887f1106e) (w 0x1c3c06080b71402 0x4d409983850246 0x234c29f86290cce 0x9d430088bd119a)) (q (w 0x1abc36986c500e6 0xb9c00a81950486 0x17241cd832280e7 0x4d62a683d516b2) (w 0x10441cdc9bd1301 0x4d41d0c91f087a 0x25b41148213072e 0x241c33c849b0d66)))) (q (q (q (w 0xe4c19141358c12 0xb244ba439396b2 0xabc577813507eb 0x119c1cc848e826b) (w 0xf5426f84e106e2 0x1acc4b683a108d7 0x11e430486790936 0x4ac04f43a19096)) (q (w 0x1eec36b8001047e 0x198424c837b0ec6 0x1bcc200830f0616 0x118c3d887730e1a) (w 0xf3c2de848f0f5e 0x1aac26f84db076e 0xe4a11fc3dd0b1a 0x17b412c43cf8ab2))) (q (q (w 0xf3c3218528896b 0x190c292423f847e 0x247c2b085cf12ae 0xf3c29c823e879f) (w 0x7bc4b6856d096a 0xbdc16481eb045e 0x258433c894d026a 0x18244478905120e)) (q (w 0xb4c401884b08f2 0x4d631c83a112ea 0xdc428285f30b4d 0x188c0858b408997) (w 0x168c5778b4089b3 0x255c32184e90a52 0x136409a45678b9e 0x18e405483a112ea)))))))) (q (q (q (q (q (q (q (w 0x7bc25a823e826b 0x42c17b82c903d6 0x2244ba82d31006 0x11ac4b685390ada) (w 0x223c48289610cf2 0x212c23c86090152 0x219c5288941026a 0xb401d803d01d2)) (q (w 0x90c5018907133e 0x49c06b80c50192 0x25340ca818d0252 0x8bc1e1896c847f) (w 0xbdc3ab82c906c6 0x200c08587d3009e 0x14f418382d30ede 0x247c390843d0822))) (q (q (w 0x2a433c894d047e 0x4d442584790c12 0x3a44338a511282 0x267c016803b007a) (w 0x3241218a03120e 0x4a409380d7018a 0x8fe0ca88cf031a 0x1f7c182876d0801)) (q (w 0x28d429587dd06ea 0x233c26c89750642 0x212c23c86090152 0x219c4cf803d031a) (w 0x29444a083dd01d2 0x280c4838127018a 0xc8612181950252 0xc8448f85670e41)))) (q (q (q (w 0x250409a823f0c46 0xb401d803d10ce 0x3a4528860908f2 0x3140648a03133e) (w 0x4a406b884b0152 0x6541218127031a 0x4d646789070cf2 0x2cc412b81a9058d)) (q (w 0x8fe00280030206 0x255c4ba85a30d59 0x260419584910936 0x1dbc3e9877b134a) (w 0x2bbc425847907f2 0xc861ee86390562 0xbdc1bacb0f04ad 0x241c07488670642))) (q (q (w 0x8fc06b894d060e 0x10ec46781950226 0x115c49884511282 0xd8a11fc105136a) (w 0x1674027896d0786 0x25d416986ad1006 0x26044ab84910936 0x159e31c80e10b9e)) (q (w 0x25b44ba86b30bf1 0x1ecc3c282d51006 0x1d5c3bd856710ce 0x212c3b784790fa6) (w 0x2a40608253136e 0x14f4183823f0242 0x17fc31183dd129a 0x24c44a085e90bd6))))) (q (q (q (q (w 0x115c2288083136a 0x65408281350876 0x544678073131a 0x2b4550413585ce) (w 0x2d343b1814f0f76 0x15dc03e807906f6 0x1c14343808d0af2 0x1d643e187d50dde)) (q (w 0xf44247835d08c6 0x10b426f84db076e 0x5ec3038679064a 0x8fe183847907de) (w 0x14a2216c5ed04b9 0x157411f85678c92 0x84c4ba83970cce 0x19e411489470592))) (q (q (w 0x2534447890512c2 0x8fe48f82031096 0x15e631283e50929 0x25b409fc6b3027d) (w 0x25d42bc8931047e 0x65407688670592 0xabc15882930086 0xb1c08140ed95de)) (q (w 0x247c29e842d01da 0x15c00f80591006 0x233c0028013003a 0xabc4a680310222) (w 0x13841ce858a81db 0xf5402e423f8b92 0x84c11f842d87b2 0x4fc1fa45798452)))) (q (q (q (w 0x3b42bc896d0a72 0x19e40ca82af15de 0x3b64a68031119e 0x4fe17b80ff06e9) (w 0x3b6088819501da 0x172a1bac6231431 0x1d22c5c55307aa 0xf6404b85c9073e)) (q (w 0x844109858b00ba 0x1acc4d1439f8452 0x54c0328b4c8b17 0xfd22d1c17b029e) (w 0x24c430484790b16 0x26ea1f3c90707ce 0xe9c04b43f5887a 0x11f403a8523071a))) (q (q (w 0x1254206831909fa 0x255c27483f51262 0x1f7c38a81d90372 0x126c359897d0fba) (w 0x89c4ba82110426 0x247c02e854105a6 0x67c1cf896d07ce 0x2504052863904ba)) (q (w 0x3a4528801110ce 0x212c1498aef06ea 0x7144d7825b04be 0x44401880ed0c46) (w 0x1cc4c68195020a 0xb9c00a88cf120e 0x10c2076c1350086 0x10f41b44227893e)))))) (q (q (q (q (q (w 0xe3411389410822 0x241c1db83cb07a2 0x8a410985c88633 0x12c42f486da8453) (w 0x8bc0f482c914d2 0x8a457782f70f0a 0x119c247837d073a 0xc1c18c84df09c2)) (q (w 0x1acc3dc4369929a 0x129c218437d8cce 0x250407083ce87cf 0xb240f784b507ce) (w 0xb54433810b05ee 0x15b41e1837d12ea 0x253429e836912da 0x212c23c86090cf2))) (q (q (w 0x15f411442d5923e 0x12941c643cf87a2 0xe6a113c431044e 0x104421e849b01c2) (w 0xf3c113839b9282 0xb1c4ba88670c66 0x241c1578aef0592 0x2d3415185a2879f)) (q (w 0x5b40b5807d00f6 0x1f60bd87050e16 0x13a42a286490a49 0x2de41ef8464896b) (w 0x16642cd85a30546 0x1c143c487e30d4e 0x762151c66708f2 0x6e415185351502)))) (q (q (q (w 0x12441c784b512ae 0x241c4b08431044e 0xe6c319888f120a 0x25d412c8633033e) (w 0x219c0f482c9050a 0xbdc3c2820b045e 0x188c23c8609079e 0x255c27485668373)) (q (w 0x18cc5ab858d0b1e 0x10c41f3849112ea 0x42c0848974850b 0x7d4282410b8526) (w 0xbdc10582370356 0xcac4ab84e90216 0x1d5c1b18361060a 0x104421e876f0fa6))) (q (q (w 0xf0c142894107ba 0x188c0dc896d0a82 0xcc01a891f05aa 0x212c4c1860908f2) (w 0x324501899f1006 0x1c3c05480c1016e 0x90c07681230bbe 0x241c039898d032a)) (q (w 0x10c1738015119e 0x38419040ed826a 0x25341838b3110ce 0x17ac2ff8623027e) (w 0x47c49889410bd2 0x115c2288083136a 0x233c09a80ed0876 0x544c68195020a))))) (q (q (q (q (w 0xd8a076c07305ce 0x11ac45f8aab009e 0x14ec32886bb119a 0x13643008679118a) (w 0x234c1db82d30fe2 0x2604248849b09be 0x1f4c3ab877b0f7e 0x10fc1ee8b450ede)) (q (w 0xf446188530c5a 0x28044cf8a5701d2 0x20dc05480c50192 0x49c0c6812901ae) (w 0x22f430081950486 0xabc10a85d68217 0x1a240308650826b 0x48c09a813e80c3))) (q (q (w 0xc342eb4135832a 0x8a457782f7045e 0x1244233848f073a 0xf0c26f84e1119a) (w 0x1f4c3ab8363076e 0x1fc422384030ede 0x25e423c88bf1556 0x30405b88371306)) (q (w 0x6541f781350152 0x10c45e86010cf2 0x189412f81e0826b 0x14ec09a88c11402) (w 0x42c0ca8243118a 0x1aec1c285d6826b 0x2bbc1cf88cd0a7e 0xc44d7837504b6)))) (q (q (q (w 0x42c0ca812304be 0x234a09ac1350c46 0x10c41f38491061a 0x263c469413f8c02) (w 0x1efc32886b1031b 0x18b4208876f0fa6 0x150c223813f1186 0x260c23c8035117e)) (q (w 0x28044cf8111106e 0x4d405480c1016e 0x18040ca82430216 0x23c40c6410b917a) (w 0x65414982b1106e 0x230c22b88c10876 0x4d622e88bf08a2 0xb1c469856910a5))) (q (q (w 0x195a09fc6010592 0x2a643f886bb0786 0x4fc117822d119a 0x2314555813505ee) (w 0x230c45f86230a86 0x114422e80831182 0x1804085843b08ae 0x41403980ed04ea)) (q (w 0xb9c00a898d032a 0x26ac13a88d080e7 0x1ce03980930c3e 0x4a452c82d101fd) (w 0x24644ba40938246 0x1e1c16785e90c96 0x2964093870f1306 0x241c0ca80c5016e))))))) (q (q (q (q (q (q (w 0x241c4b181950126 0x199c359808481db 0x265c4ba856d04ae 0x57416782c512da) (w 0x258c1658aef05ee 0xdec237816e826b 0x199c32b83b9077a 0x1b144b689750ada)) (q (w 0xc1c09a86af0da6 0x188c1ee894d0a7a 0x26d449889410bfe 0x10ec22b84510106) (w 0x1d0c3e6876101da 0x90c4b089050506 0xb9c00a8195020a 0x265a076c07304c2))) (q (q (w 0x2bbc17b8257058a 0x4d603981950596 0x5408281c50715 0x21820b7c07305ce) (w 0x296c47a88fb0a76 0x6361308a590272 0x10d424784b109b5 0xe0c17f837f0712)) (q (w 0x63409387871306 0xb3416281e9045a 0x31405b82f7059e 0x4d457780a90182) (w 0x189431185ef0cf2 0x3b40b785e90596 0x24f209ac19500e6 0x3ac079886305ea)))) (q (q (q (w 0x2dc4c1418d81ae 0x48c093870f0f0e 0xb3c4b586b1031a 0x23fc49689490a76) (w 0x18040398195026a 0x5bc31286230bd2 0xc1c2fc413581da 0x24dc49f87fb088e)) (q (w 0xc1c1ab41b99226 0x14fc29d894a838b 0x296c17a885683c3 0xbb407f8a590272) (w 0x784357860104c2 0x3fa10ac0eb01ae 0x23d452c822985da 0x8560918129042a))) (q (q (w 0x296c42b82f511e9 0x35c0758a590272 0x11e4436422f84c2 0xbfc47a883b086a) (w 0x49c1368033133e 0x2a406080c5045e 0x78410a82378c02 0x4d435786d30d8a)) (q (w 0x17a42f786230c4a 0x3b4039819502de 0x1ac443081b8826b 0xc1c42f41b983c2) (w 0x27ac4a88971100e 0x6e60f0843b0372 0x249449a856910b5 0x8b405480c10372))))) (q (q (q (q (w 0x265c0f081e904ae 0x57416782cd058a 0x10ec3008aef05ee 0xc3424d8862842b) (w 0xb3c29d896b059a 0xb2c10a8949127a 0x856311843b0c02 0x97e12b81a9080d)) (q (w 0x1804117828585da 0x147a151c1e10d5e 0x83c16ac3b3075a 0x1740e481f9012e) (w 0x3fc01981e904ae 0xb3416282ed05e2 0xa8c1368121041a 0x83c1c1899e8547))) (q (q (w 0xbc40dc80990072 0x44c08f826d059a 0x6e615180a90182 0x95c0cf834703b1) (w 0x148454d81b5133e 0x1704149858d0a3e 0x1c7c3c986830b76 0x1d443e987d50f5a)) (q (w 0x1f043e487bf0f86 0x15b41f086511252 0x249c497862d0cce 0x23d44e68925126a) (w 0xa8e0f0843b0c02 0x9b428f81c30685 0x25ac1f0818d12a6 0xe1c47f894912be)))) (q (q (q (w 0x158415181b90aca 0x1b4c36284d103c2 0x17b431182150d5e 0x114422e80830bd2) (w 0x3b4300813508ae 0xb9c00a8195020a 0x26ac2e940ed80e6 0xcc136413592e6)) (q (w 0x267c52c81270373 0x242c4b38093018a 0x4d40b785e90c3e 0xb9c00a807301da) (w 0x70c1364093832a 0x44c4cf897f02df 0x7a412b86b7045a 0xb144cb896f12ee))) (q (q (w 0xbdc0ae82cf059a 0xb2c48589671716 0x117404185e90c3e 0x4d4082809308a2) (w 0xb9c00a807301da 0xfb44a141e1832a 0x35c07580f306a6 0xc9428f8958842b)) (q (w 0x1a9420d858d0b1e 0x1f7c1a987e30ef2 0x1f043de82cd0f86 0x188c1ee86510ac2) (w 0x250c2f485ed0bfe 0x114422e80831266 0x18a4049843b08ae 0x1b144b789770a7e)))))) (q (q (q (q (q (w 0x78435786cd0da6 0x5403980ed026a 0x1ce0ca82e7020a 0x7a44b186191429) (w 0xbdc15282af0596 0x24e4bc81288107 0x3bc07280ed933e 0x89440181e18e1e)) (q (w 0x1b44369890712da 0x20e10b81950106 0x16e2151c2d105ed 0x1f4c2ca83b90f56) (w 0x11d4237879306f6 0xc1c2b6853709ea 0x8c04d42f18c12 0x44c08c8a5904ba))) (q (q (w 0xbd6176825a8047 0x30442582990211 0x253431182f50152 0x24144b0843b05e2) (w 0x258c15186af07ba 0x86c10f81db026a 0x1b4c362896d12ea 0x223c49889410546)) (q (w 0x11444da896112c6 0x1d84041845f08ae 0xa0c3a187cd0e46 0x65417381050486) (w 0x1cc0eb81d1042e 0x634091408384c2 0xa0e3128253125a 0x193414cc7331279)))) (q (q (q (w 0x3244c18787125a 0x48c093870f016e 0x18041418a1914b2 0x25ac42389670d62) (w 0xacc15882cf11fe 0x65417b82a30526 0x24fc39988488507 0x1ffc2d987fc85ff)) (q (w 0xbfe31482ff044a 0xc864b88225100d 0x249c49785b31251 0x8ba17fc62905fe) (w 0x8dc09181290452 0x1abc2f485ef0c4a 0xbf420742298c02 0x8bc52c80c90602))) (q (q (w 0xcc180899e85fb 0x324093826d046e 0x8943fd42378246 0x23e449f8979068f) (w 0x243c4bc832086eb 0x25e411287f886ff 0xdfc43088f5125e 0x8dc32682cd06ea)) (q (w 0x2a406080b70192 0x286417e8123024e 0x1abc0ca86010452 0x20c14186c50da6) (w 0x8a6039821703ae 0x25bc11281e11009 0x1b3436982291216 0x75c10b81950506))))) (q (q (q (q (w 0x24b2114c08300e6 0x25ac42389670532 0xa4c15982b1059e 0xa1211bc2f70546) (w 0x63630086af031a 0x14dc1588479109d 0x27ac4b8895104be 0x1abc21d818d12d6)) (q (w 0x63631181130c02 0x44c0c6892d0509 0x85c11b86af045e 0x70455c418d8c02) (w 0xbfc3258af50baa 0x9741908293035a 0x634011869704b6 0x1abc089822f000e))) (q (q (w 0x1e3008217046e 0x7e404b82d50115 0x95c07f805d0362 0xb2c17680330392) (w 0x188c1368561059a 0x48417a85e90bda 0x24fc50989368047 0x10ec43089d11082)) (q (w 0x126c42d418d8c02 0x10ec186818d124a 0x22b44b8418d8c02 0xb340c689eb140e) (w 0x180421d82430c46 0x24f2117c0c10152 0x6ac0f4892d10c2 0x1764190418d831a)))) (q (q (q (w 0xbb412c818d12d6 0x8bc16682c50596 0x8c05480c1023e 0x193c0e681d1000e) (w 0x1b1436986af08ba 0x115c228823709a2 0x1cc10b81d70106 0x7a2003c229032a)) (q (w 0x17a412c818d83f2 0x2041368b8b058a 0x267c04d80990072 0x8544028023023e) (w 0x25bc49982250c0a 0x134400389671216 0x1abc36686d30d8a 0x115c228845d046e))) (q (q (w 0x654041864f0452 0x1e03981d7042e 0x1cfc3cc872904c9 0xc941ae875d0f1a) (w 0xedc48f8529060e 0x8fc02c86330aba 0x84c2bc8975072e 0x25344988aef0592)) (q (w 0x188c3128963119e 0x17a42f685ff0c32 0x35c17b82af0566 0x8e0188195128e) (w 0x39c5078a191435 0x15e2040c1290062 0xb1c0818005073e 0xabc15882b315de))))))))) (q (q (q (q (q (q (q (w 0x2a9c17240838062 0x20c0f2c1e511fe 0x4a417b82a50102 0x28fc4b14081832a) (w 0x8c04080838592 0x65409482f7055e 0x15c52889408047 0x25d443388030b16)) (q (w 0xb241638479044a 0x241c425893112da 0x17fc30c862512c6 0x85611288028103) (w 0x283c50d896d00ae 0x219a114c03101ce 0x1acc30484791346 0x25d44a08931058e))) (q (q (w 0x8be4b1884b12da 0x24741ee843d02e9 0x8de466893f1312 0x11e42f18265106d) (w 0x1d043d086850a1a 0x1f7c3a887c30f9e 0x1a843ee87e90fc6 0x182411b858f0d66)) (q (w 0x1acc5c942378cce 0x24bc42d825f8b1e 0xa0e11b88c1124a 0x10f4142c32b02e9) (w 0x251449183dd0533 0x294a16ac8d3126a 0xb5411b828302c6 0x97405581b10aaa)))) (q (q (q (w 0x1974313863d1432 0x8a406b822f0cc6 0xa4c15882af0102 0x734003802305ee) (w 0x85c0ea81d103ae 0x8a603981950252 0x1d41c683cd012d 0x200c3ed848308fa)) (q (w 0x8941088a1904ba 0x258c483896d15de 0x85c17b82af0562 0x8be0ca81290062) (w 0x286412e84fd0361 0x198c32e85f5081e 0x65417b82af045e 0x20c114422f842e))) (q (q (w 0x4a40118081045e 0x7340eb81d103aa 0xabc1588293000e 0x1cc10b819505ee) (w 0x268c31983a08047 0xf44ba88671282 0xb1c52884790c12 0x212c4988a1b0592)) (q (w 0x6544b18907119e 0x1e7c286408181ae 0x15dc3c98b790fa6 0x8743a2863709e6) (w 0x1fec23c830709ca 0x23dc49d8913126e 0x230c42e88411106 0x20e3048667042e))))) (q (q (q (q (w 0x182441b832f117d 0x8be47781508453 0x20c1ee82290532 0x85c0ca82f70526) (w 0x15442ab85ad0c4e 0x8de19582fa8453 0x23044928a53028a 0xe3423182288533)) (q (w 0x341e883cb07b2 0xb1c1098103047e 0xac4159824315de 0x85c0ca82f7055e) (w 0xa64331855101ae 0x16b42ab855105aa 0x18ec33180d70486 0x23340a8893e8533))) (q (q (w 0x2e4449b42e59202 0x155417286b30b66 0x65412182830696 0xf5c04c42838c4e) (w 0xa0c19082d505fb 0xb1c05582110532 0x18ec0f2863d15de 0x2043318a0f0cba)) (q (w 0x2dc064811104a6 0x35c01180a9018a 0x1c0e681d703a2 0xabc15282b10526) (w 0x1cc10b819505ee 0x247c1e783688047 0x260c23c8609006a 0x233c42589311436)))) (q (q (q (w 0xac41598963120e 0x2dc05485df024e 0x2060ca81230192 0x11e421e832b06b5) (w 0x79641b8aab117e 0x8bc070832b1309 0xa4c114808303ca 0x16b410b819505ee)) (q (w 0x20e31385510aae 0x24940a2823710b5 0x15442d680831182 0x234c24e886a8107) (w 0xf2c1c684630106 0x3402983b707a2 0xb1c1098579047e 0xac4159824315de))) (q (q (w 0x16b406480a9055e 0x18ec3318551141e 0x65417b82530cba 0xc1c552400d842e) (w 0x172423c843d0656 0x24f4496873b1292 0x342b28563108e 0x283c29385510156)) (q (w 0x7542d680810cc6 0x1c0e681d703a2 0x2a42ef81270562 0x8c09182530192) (w 0x1cc10b819505ee 0x25b43878214801b 0x8943fa4081920e 0xd2c4c1805b05ca)))))) (q (q (q (q (q (w 0x2192041c63b06fe 0x20f20f2c8cd01c2 0xcac20c89f90212 0x1f0c3d08511082e) (w 0x1acc2c786a10fc6 0x2a4121828303ca 0x79633386270192 0x158c47f831d0a09)) (q (w 0x156c0f282c70702 0x18f41bf80ab0106 0x19741ba85f30c76 0x340408663141e) (w 0x2dc0648253049e 0x8c09181270bbe 0x1c0e681d70486 0xbdc15782b10526))) (q (q (w 0x360398217032a 0xcac12e80c905f5 0x155c2a8822f0362 0x1442011c2430b5a) (w 0x163c5c38b2d0656 0x2564070802312de 0x25dc43483531432 0xb1c4a186270c7a)) (q (w 0x198c507865d0592 0x23444b989ab12ce 0xbdc15982af001a 0x7340eb8217032a) (w 0x219a006c00700e6 0x38c48f894107ea 0x2244bc805b01ce 0x18944a689310ada)))) (q (q (q (w 0x8e48385ff0c46 0x20e07880e701d9 0x103404383991461 0xfd44988909081e) (w 0x247c1578aef10ce 0x16c12d80e3014a 0x258c094803112f2 0x1b144ba8023135e)) (q (w 0x1b344b986d312da 0x241c04189410d5e 0x247a043c6d1032a 0xdc390809907ae) (w 0x314088899f01d2 0x8c4d78083010e 0x2044ba82251006 0x241c467897312da))) (q (q (w 0x1b4436686d30d8a 0x654121800d0d5e 0x360038073042e 0x3844c5828512ad) (w 0xa9415782c710ce 0xbdc14982b30562 0x233c4b189b50876 0x1f62011c93107ba)) (q (w 0x1dc42589790562 0x15b429b808508f2 0x1abc48389630876 0x188c17a40778c12) (w 0x267c03f80988103 0x1dc4a68081023e 0x89433388671006 0x25cc4b68975113e))))) (q (q (q (q (w 0x1b4c36284c709a2 0xf7401186af0d9a 0x241c46789311282 0x115c228845d136a) (w 0x414006843b08be 0x75c0e88217032a 0x360038073039a 0x65417b810b137d)) (q (w 0x89438787f08047 0x234446688d3070a 0x1b3436986c50266 0x85c0ca80230d5e) (w 0x16bc27a4023917a 0x1b4c3288a990f8a 0x4fc15782f70d5e 0x188c46888c51556))) (q (q (w 0xf7431685870c3e 0x117446088c30c0a 0x8c21d845708a2 0x343278275131a) (w 0x85c0e881d7000e 0x2bea003c19500e6 0xa24171400d8c62 0x3cc011c26d041a)) (q (w 0x1f7400689410c9a 0x1ad417487490fbe 0x219c47486990cce 0x403c808c80e7) (w 0x1eec3b486d7078a 0xdec3af87630f96 0x2b40e985770932 0x100427984ef0cc2)))) (q (q (q (w 0x1bb43b687910e16 0x1e743d087df0f86 0x1de23c860907ba 0x1dcc330841507f1) (w 0x1e5c3e987b10e12 0x14340e584f30f26 0x139423180770a16 0xc544ab838d0c6a)) (q (w 0x17242c6859d0b3e 0x258c4b0834b07aa 0x16b44478905120e 0x11e430483dd0026) (w 0x1aac26b4077860a 0xc6c1e883990b92 0x7fc0fe802b00ee 0x253414482c103d6))) (q (q (w 0x19e4483862304a2 0x2a0c31289311096 0x29644a082d90582 0x241c06b810f01e6) (w 0x64c40188670cf2 0x212c14e807312ea 0x233c0bb8187031e 0x1de00388e904e2)) (q (w 0x154c26b83990645 0xdc42e485cd0d56 0x5a40a7407f87aa 0x1f0c3bd87050836) (w 0xcac3b787710fa6 0x247c21e85cf0822 0x250431a83dd00fe 0xb041f3895703fe))))))) (q (q (q (q (q (q (w 0x2a6c0e1860908f2 0x3244cf8a030512 0x49413680a9018a 0x19e4483824300ee) (w 0x1cc4ba864710ce 0x61c0c7884b053a 0x23a413888cf02ee 0x17ac1704077800e)) (q (w 0x7fc2e4825d0982 0x724160859d03ee 0x9b414482dd0066 0x191c03b81150236) (w 0x9c4467807312ea 0xa740c381770cf2 0x1c474818f1096 0x20635a89a280ef))) (q (q (w 0x25d4042c2dd144d 0x6a449884790102 0x95c4a085ff0c4a 0x3bc0798b6d14b2) (w 0xa744838963021e 0x188c00e81b0810f 0x22612d8257024a 0x280c30484790d09)) (q (w 0x1f4c3e887130112 0x199c35a82e90e96 0x23a414e82430d32 0x7241ea8516814b) (w 0x6a40fd803300ba 0x108a056c257024a 0x188c03f8b590b06 0x104419588c881c7)))) (q (q (q (w 0x139407180e7923e 0x18d44838623129a 0xc642e640e392ae 0x247c2ae804f060e) (w 0x6ac0fd894d00fe 0xf9c4a080e304b2 0x2a6c0e1860908f2 0x32408d899f1406)) (q (w 0x7a405680a9018a 0x9b416e82d9036a 0x21c05289750c8e 0x241c4b1824300ee) (w 0x1c4748271119e 0x212c0c3886702ee 0x1de0c98803031e 0x18941e883d50635))) (q (q (w 0x2a0c2e6802b0c46 0xb040fb81ff03fa 0x21c039897505b2 0x241c087811514b2) (w 0x61c43381770cf2 0x23a40c7884b053a 0x255c29a891e81c7 0x171c2e6859d07aa)) (q (w 0x25d414482c103fe 0x61c0bb867900e6 0x23a40c7884b053a 0x27c448f40ed8a56) (w 0x2a6c0e189570a6a 0x7a4056811b133e 0x191c13682dd05b2 0x38c07680a512ea))))) (q (q (q (q (w 0x241c4b180770a56 0x1c4748271119e 0x212c0c9818702ee 0x78c1604077831e) (w 0x29e2056c1f10466 0x3741d280e3825e 0x1f4286850f029e 0x1f4c3e1879f0e0a)) (q (w 0x1dbc3b880630922 0x10044f2838f0d5a 0xe4c18284230b8a 0x2414483896116b2) (w 0x18942ff85eb111e 0x255c272863508f2 0x39c1ee8623129a 0x2504296863509ca))) (q (q (w 0x70c23c83e712ae 0x280c4a6802d1536 0x2a4062811b133e 0x96412b85ff0c46) (w 0x9b416c8997036a 0x21c05289750c8e 0x258c1218077015a 0x19e413888cf120e)) (q (w 0x200c0c3886702ee 0x63c425829d0326 0x1a2203bc00711d2 0x2534498856d08f2) (w 0x188c31287d100fb 0x1d2c54187d30bfe 0x19e414482e90582 0x23a435e884b053a)))) (q (q (q (w 0x188c0d6825c810f 0x1f4c3a582e881cf 0x42e34480ed8fa2 0x2db4312893108f2) (w 0x2534303856d010e 0x43c0778a5901ce 0x212c14e8177120e 0x4be47486bd031e)) (q (w 0x17fc311862500f9 0x247c18284ca80fb 0x1774208894d0802 0x1a2434289410ada) (w 0x70c304847907ce 0x46c4cf8a031536 0x1f4403e825d0152 0x7dc0ff87d30ede))) (q (q (w 0xa2417482c10e96 0x1cc4ba864704da 0x19e448389630486 0x212c14e818702ee) (w 0x23a44b686bd031e 0x11e4067894c8267 0x96450181ab0c12 0x1f4c3e8807d04b6)) (q (w 0xb6417481e90e96 0x4cc052897505ba 0x1dc4b686bd025e 0x61c0c7884b053a) (w 0x233c4b1824302ee 0x1de00388e904e2 0x1d5c330829506c5 0xfe43b787d30e12)))))) (q (q (q (q (w 0xaac0f5884b08f2 0x258416c82dd03d2 0x25d4447890512c6 0x14f421e830700e6) (w 0x200c48f83dd0302 0x10c4bc89831262 0x4a42ff8625129a 0x25040098a1901ce)) (q (w 0x39452c8867133e 0x35c07580ef01e6 0x33e149890711d2 0x104433386b5160d) (w 0x4be23c89751282 0x182448f86470c9a 0x280c4c187871096 0x1c3c05480c1016e))) (q (q (w 0xa4c0678123024e 0x33e48388e90486 0x29644cf80ff0251 0xa74097413381de) (w 0x182448f86470c9a 0x280c4c187871096 0x1c3c05480c1016e 0x33c0998123024e)) (q (w 0x233c483824300ee 0x1de00388e904e2 0xc2c03c812b01c5 0x1c2c279816d02d6) (w 0xe8c3ef87c30f22 0xd243bc877d09ca 0xc942a6842512ae 0x25841ea837106f2)))) (q (q (q (w 0xf744478905120e 0x5aa03cc60d1282 0x1c2c1ff83f90282 0x1df43ef87c30eda) (w 0x10f4183841f0ef2 0xde2067c60d07ba 0x247c1ea80790a56 0x1f6a03cc941019e)) (q (w 0x1940f640e3890a 0x1c1c39686610ae2 0x1d243a587df0fa6 0x1e44b686b905d2) (w 0x24144b086310936 0x24c403cc941111e 0x67c01480e3129a 0x296412e801301ce))) (q (q (w 0x43c08a80ef01e6 0x219c0bb890701ae 0x200c0c7884b030e 0x834136412b8326) (w 0xd401783b4825f 0xe3405385a10022 0x11fc26684b7026e 0xbe2bd868d0912)) (w 0x163c17489ef0d49 0x358d72 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,106115020112025),(5,75264155558576711461765145),(6,14093889002893577216031),(7,616541897742484431891597787166),(10,16710631472),(17,76775866208408262279413910),(23,7068240970283175169980370685826609338607742126965424681539264667882430596),(26,2576158207668988350352738587377696),(35,214034359311486482050705680860906923148686126821326868),(36,4295360537),(38,8486452634043955724422),(40,8523292083943916437529),(48,21270183533376267524135635498289528892),(52,5050929128237009706763019394654281),(56,2765585080854219065726712104300576882019041400),(57,2765553772882316022901773203363365655264231456),(59,5192910942082985887358765249790000),(60,56092757054427869105301093850314101653510420638650102928886055883285312184324),(62,63143360444010537443299369753709608989),(63,2854842513473959675890534502652601043170427012),(64,314474553190408551085539557407),(65,4381532847245234227426121565266065),(66,1148546560122257570),(67,2765553772882275453129294806967407262768168992),(68,534846923163302229217109000340),(73,534848735851001328216241750161),(82,1520397224468153611117860852539313281733566960549994168349),(85,9187514482734792679526),(86,9298023808193797521552),(88,810733700538114069),(93,10201071664),(94,7859186773244654035078),(97,689132662241525788),(103,19608161693956502602547355574788661270),(105,2542546309098508845205044840914505820356657160),(109,287233524986002394716131893301),(113,42041784809495734917424982779053113478),(115,125906229297285),(116,7158066371160383348868),(118,14056995480657136582688),(127,103366240837765),(128,125732122559049518329397256),(131,1121531563521925321),(132,2576175538828984902831325090914324),(133,2596457949340068839245044148207648),(149,1551071085278489952282069488147519141090881291855352791088),(151,135252212572310),(154,614076596908668593789075423352),(156,6752237998240103956566),(157,136899465838640),(158,31832390789346433026672343200603647886294971482509904481049839123184067845632036375543861),(162,9187528003976283455560),(163,5328781812936913593831600910317639326912166262130910346594467918895054870),(165,47192786773696275059997253661658087436),(166,12212221990245149016098),(168,22747373690169431895738923896060196833087988359220),(171,9002875889268602437684),(172,348491019074397274453832431691427554205841),(173,616563962151469591880184266777),(174,633898146528692006746655572128),(175,1434577476280683960138793463978869369099698874592135315588),(183,1108012514208301191),(184,75264709172568109462503476),(186,2109625641027444646751466701504534),(191,3023177),(194,77379886400854259230040221),(198,8633913991695346974861),(215,810742502000967817),(217,616563056231787055120546717844),(219,40711522329107318072076777983518171160),(220,1107986123714535559),(221,4381475898678106292203153772912704),(222,5192925805827672182798230687752354),(226,21269940112270350888809605131315576849),(227,3432817),(240,534848736625859159852825387153),(249,20771540443743821547885328405765726237),(259,9187347844052901101719),(263,927833343063613574),(275,70730130409281732606443670),(280,40878264100173257654875696869592440964),(285,5050929128237009706763019998781512),(286,3022393505497178603239286843605021),(291,139650192015486),(303,21104030026474001204291474564392992799),(305,188591260407552451993748741722603333215346862487838773),(327,5192893616363044923772202074243229),(333,4949388312993354419131753360236568),(335,8744810635517391839394),(337,633896029395829627256382439584),(339,8633945525139679756445),(341,8633927506343123763357),(348,136905640820860),(355,1053948427220828319),(356,1148546560793346210),(360,8633945525140283891874),(361,77380661348762286877327505),(368,5192928283521508548468786924470430),(375,266413482257491035104302307450437415168577849690193944),(376,30144898690526792523277696647416416507262356963364),(380,869293692115804212),(382,7416383839136319127688),(390,38388007003782237251158104),(392,1526538430964203020983721344593799797105249003290277126164),(400,1144046256412147761),(404,6896583820305423996690734640431124),(408,174245343525695840494371702726625738588196),(409,125356540854372),(415,3855450512355453252849295423236563078384762574432774194377775085973907294624347242520),(419,963849492678492209),(424,9335174033408431497397),(425,9372081014208897974367),(427,2596428236361126758926598617301009),(434,59489889687646532752506192862074445846),(435,314474553264290112320951853104),(438,140754200477909),(441,15754095969527638442078),(446,2576175539736601708340870654853168),(456,9335106449725394968738),(458,570330861137146939027813041531986557149188),(483,19608344260406572067310777442180055062),(496,38388006967746843095375920),(497,348491351604552250574702488166928143990944),(499,1148536666665304214),(500,59157542118927522824320426773733212180),(501,9076843046387410583663),(502,316949224343213744051458842646),(504,968374536138596406),(506,314474553079705567546170597407),(509,12544200349672429617172),(517,990910679573102740),(520,102762974726247580644745236),(526,12617996333166656798742),(531,4990042280206198702152404425711766),(534,1085482418356404356),(536,999917878962077846),(556,1121531562716471449),(560,616554895244715960418088231065),(562,856691382891383663476418535453),(565,42540407629089816906005962753448312968),(569,103065206253218178898886692),(573,2596462903820604200297235719905309),(576,844312890004645893682804326436),(581,2596462903820604200297235250143261),(586,73752444949314404689027225),(593,348490188530050985199251304043447451910303),(598,1148546562806874306),(599,314474553374993094760607711292),(601,337600819954150216182364561381241583075448),(625,2576175538828984902831325090914329),(630,70452735001556638727354469094143721510),(651,77380144848956314797605031),(654,609131486507698816142588305570),(659,136905574195431),(663,911162559004888583535002779696),(667,21270183520995355420532925860942520356),(677,633896029395856649952718749853),(697,338961284341303514863938667791484140699673),(721,25942836127355921462632720756362311845709443399697),(724,22472996440311671508225621396029793255439662227480),(727,3481957),(729,2576175540341064600133237580726310),(730,136904701681880),(737,7969925795479599743112),(743,287233222348656069942127542292),(744,2353017036685331617514552470061109),(751,972865490711134341),(763,21270102396309607776087469480242389014),(764,21270183513564995101708488649916940305),(765,1144046259633791134),(782,139104663273524),(795,20771662175345689966629207121901092900),(802,9408839395470833500310),(809,20272633710031183819712814503430430740),(811,174243847961639086270327252896857440419888),(812,59490173641382797485986987500238553156),(816,389300641935207676465297750378285868654596),(817,140754200363224),(820,13245334269154263154782),(821,191585055379655418440487651780004507847837010369101877),(823,42540306217045425720328154327501258912),(826,103065649033630440672264280),(827,628949711360505992518968230098),(830,560806777022727053537462886800333868662820),(841,1153060608667254972),(846,1049810936525892898732061786141),(867,1116998822741917816),(879,102033135027825562752692811911746380241021596548611374250476118036),(880,3465593),(881,3498365),(883,23295403331272651921211056083976261247874617253896),(884,2141079816627085029638756684478533048453300277),(885,161645005798252416460733495209807007296067009734213661),(888,609136927780768305184714973337),(891,869295343598026776),(894,136905372786904),(896,3137895),(903,65289152411131178004955281),(905,139650863046814),(910,835835694486167849811307326151463341071254403904488919368277084897316),(914,3498341),(921,314474553374930035019505696797),(922,135252212498455),(924,609136020532996765651328770102),(926,4270927573776148520485260674749342556163964936),(937,58033088312857130770309143),(947,9445872513898734067869),(949,186345205998677482027993281093512049576382557606617110),(955,2793793),(963,609131788702188161412631806096),(988,21270183535851543029116124291243049008),(1003,822369298323024152476544147868996546637403967416259032872939319427096),(1005,40545916536407216920318025102206861446),(1058,32703864740779241392439092177971213807883313791000),(1072,3205006993057227969405073270415380),(1085,626473226745008739485014466695),(1092,7969930299079226622021),(1093,42540245352474874933659673532835315869),(1097,76776087812561766664659130),(1117,3481959),(1163,134152566505509),(1187,11208507543),(1204,21270224098195474716773495453564403729),(1212,7158066367861378654345),(1213,99517413433477),(1214,14093889002893778796638),(1216,103367511432038939215175702),(1217,7416464905029660328073),(1219,1315901875013611364281224367501917269960982550),(1226,115457101795695841719935041),(1227,1053944579265700002),(1228,2765625913408818728747790069787194105729851414),(1229,1116971880478679089),(1230,74959046136860937992806449),(1231,7158151941202570813574),(1233,316951038064038601418009444383),(1235,2574900826311506068488941057126259311921659351268915298329),(1236,703177749821822151431148511252),(1237,134702322122872),(1238,9187577525978253492276),(1240,972864940955320456),(1241,119307280253000),(1242,119305065267224),(1243,56497220306621171344277607955120693330),(1244,73752592536779443454517401),(1245,314474553079710072246114902047),(1246,2810197),(1248,108203214814092343112425542),(1249,1098981675319566509),(1251,1148557009576755388),(1252,299617156287120403845161189396),(1253,1526539931012979412735907948383940894089813627124501151782),(1255,869295345477074996),(1257,186346485269867990909440036540292632509636254105837593),(1258,56497220306619961865055671114659438660),(1260,103064172893233043472547848),(1261,8596867351469420511256),(1262,716155912091779096),(1263,864778548085784630),(1264,4990007616071304140185846294429748),(1268,977386682523910208),(1270,9445881522748867313852),(1273,17879270127901442460144264665309876339046642948090847289704473),(1274,1153058409979510985),(1276,7379386762146062336052),(1277,3137905),(1278,286617646445831345143051119874977099666992308595195929),(1279,136905640345652),(1280,6715303975492518330420),(1281,9150274193224595308596),(1283,9371635122109512581172),(1284,3400049),(1287,140754200461527),(1290,1153058410180837559),(1292,9002983985006314201221),(1293,1116972980930379896),(1295,9408893422171539734690),(1297,107900909441594256414769172),(1298,139100368904340),(1300,8633945525140283736221),(1302,810736453880905780),(1303,3088725),(1305,1053963823135441090),(1306,115457138711705833821364255),(1307,3383655),(1308,633896029395829624506663829661),(1309,116010759012502),(1310,107900983300638041969311782),(1312,37887054807484913966684463877904039944),(1319,2596462902913799227168420503355424),(1323,7932973734145591115830),(1324,7158160948401825570948),(1325,76772766979742599463551030),(1328,115759370157600644539449404),(1329,7158066370060871704710),(1331,97021019953573892331503676),(1332,73752887558569537643495556),(1333,534850852651880862274746032281),(1335,73753035317191154666643620),(1336,3531133),(1337,97021019953573892331372604),(1338,127243796369427865415598150),(1339,3137879),(1340,2150158270771006118228631549427716),(1343,9335106447525834768546),(1345,1098977826491760773),(1346,2793801),(1347,96718788498638894392410141),(1348,604185468084036608136127438996),(1349,604185468489864977757737558150),(1350,3514711),(1351,59488003708292296752517968932548952088),(1352,9334926299141418229894),(1353,59490173641382797412200011205400346694),(1354,107598678045244540498509877),(1355,8412616123095850721344),(1356,8855464076159572877366),(1357,135253286379655),(1358,99438428704291852191825940),(1359,2721006734310974264158116904353992429816946708),(1363,604180028323676705329180254359),(1364,8412616116498780954676),(1365,8412616117598292582454),(1366,1108019663920054459),(1367,4990076947968166051012011911119015),(1370,9187347844052901216408),(1373,58035413026009263534243868),(1375,134153036537989),(1376,1098977826491900052),(1377,9371950413671753638046),(1380,628948804149402735311900295193),(1382,12886392857),(1383,4949479930229144054414502172786713),(1385,62871263842383875168911500),(1386,100066161860638),(1387,3367241),(1388,117660629778485),(1389,116561118134325),(1391,62870046267194771252543621),(1392,5050924164385860316578415332605977),(1397,125732639067887431091535894),(1399,8633945525140149616802),(1404,6641476447009623318580),(1405,115457138711704186634559519),(1406,1153058410315186357),(1407,115154464377298079441371204),(1408,40546078795684650818091780960240050240),(1409,6936768500367971418221),(1411,103065649051647038204903484),(1412,316950433490317721422740758557),(1417,74960522110600407753703544),(1423,7748766872050815134043690043686982),(1424,1049811541062598690640387948575),(1425,23386802972220488463246426422425578347121355202568),(1426,338959955113169061622530740129468894199839),(1427,348489689927521218689300845014161799970967),(1429,846789374066394004993301749782),(1431,186346211238309630068953842075243406264613148689883174),(1433,5192925805827893543723816600223903),(1434,102763306745121808962527257),(1435,9445872513350589128900),(1436,77380587629359780008001717),(1437,7822122132367738052740),(1438,41209779998474329386209764126281433113),(1439,1099004215777730733),(1441,963857191877664901),(1442,841837009925962532695685963796),(1443,37636443921224367770975823524791158232435191324680),(1444,3824915390901843181475814221136173220149510164),(1445,5030621950159800636179600081018983),(1446,17613853160286055090968586459025743899),(1448,124221850840853255627276336),(1451,2576175540341064627155384631164976),(1452,614087781132864643172786536584),(1454,103366240927781),(1456,22655238034784532216212975583449145888577929003028),(1458,125429300556103683204612104),(1460,9187298251122162434073),(1461,19275591001400993670816077920654770184),(1462,74962403673991224975474808),(1463,7281672281235861884105234573738052),(1466,2720952275671845683979394607304768292087398452),(1467,1135012671898615964),(1468,21103746043025966306876933333882077218),(1469,609137229421859835142104170632),(1471,972895730301067411),(1473,41210287088430121289686426989351510117),(1476,338961948711845626390972220994290364653590),(1477,7121294492298940530812),(1478,6896583826352857004366684597256212),(1482,9334917296341485150272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s118094 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97400e802f0361 0x7a40c78187024a 0x1e443d28a928267 0x1de43c087df0f1a) (w 0x52a09fc4e50a5a 0x9041bd812d00ce 0x1e2c3dd87310ec6 0x5a096c6d90dae)) (q (w 0x4b4000830f00c6 0x73c34d85990bce 0x1b94174850f163e 0x1e7c3f087050f6e) (w 0x1f0c3d887510e96 0x1e543cb879b0fa6 0x14b413884f10f26 0x26a200bc60d09ca))) (q (q (w 0x1c9c27781db07e6 0x1f7c3c587030f22 0x143c000879d0db2 0x5c0e581a70342) (w 0x4fc212841b01ba 0x15ac2bf838d08c6 0x126c1ea83390b92 0x14b419283dd005a)) (q (w 0x172a00bc60d09ca 0x5c1a0855d0796 0x241c4b18961129a 0xd44b6888f120a) (w 0x5e4ab89410936 0x15ec34684cd0b91 0x84c1088041002e 0x267c50181bf0416)))) (q (q (q (w 0x25b409980a90236 0x255c4a0849b006a 0x17d4313864b0c9a 0x25d4095812f0be2) (w 0xab40f4820305ba 0x258c1218293057a 0x23a413888cf120e 0x1dc4d58973000e)) (q (w 0x212c0c3886702ee 0x5e0c98803031e 0x17c4339812f03d1 0x1c4c0d8857b0d1e) (w 0xed41c6412b84b2 0x122423f84cd096e 0xb8c2d282910d22 0x4bc54d81c30072))) (q (q (w 0x27ec352412d84da 0x163c24d81418b76 0x255c4a0856b0a62 0x189c325864d0d1e) (w 0x25b435c812d0be2 0x258c47486990256 0xa7a0a5c867120e 0x19c416e868f05b2)) (q (w 0x267c0a589750343 0x96c12c80c5021e 0x241c4b18187002e 0x1c4748271119e) (w 0x5e03b89ab12e6 0xeec270846d0b45 0x1d541b083b7077e 0x106c3bc87df0e06))))) (q (q (q (q (w 0x80c16d88670936 0xa4c15e82ad03d2 0x223c482896312c2 0x16fc0bf8360821f) (w 0x5fe1e1858f0297 0x6c42bd896d0d72 0x43c12c868f03f6 0xcac29a83dd087a)) (q (w 0x19344ba89571282 0x17c431386470c96 0x212c4c1891f0f0e 0x2dc50180431006) (w 0x49c38780a90182 0x5c50c8a590246 0x90c03b89731356 0x23a413888cf120e))) (q (q (w 0x64c0f04017800e 0x233c00b82211006 0x1c474890704e2 0x23ac39988da802f) (w 0x2dda03bc61f0c4a 0x15ac2e4410f8cf2 0x19446c81ed07aa 0x265c1098661019e)) (q (w 0x238c46a887511ca 0x1f0c395870b033e 0x1de43be88e70fbe 0x10fc1f689810d6e) (w 0xab407181e911b6 0x974541810f11d6 0x239446b829300ee 0x14ec316801301ae)))) (q (q (q (w 0x5dc07388df0c06 0x19646e849b1072 0x236c0d6c6b107d9 0x96c30f862511d6) (w 0x35c24d806503c3 0x237c301853b11ba 0x139432c406581ce 0xb842c6859d11c2)) (q (w 0x1e7c3cc86610922 0x1dd43e9878d0e12 0xac18283f90ede 0xb0416e81eb03fa) (w 0x238c46a887505b2 0x23ac23c801310aa 0x15b403041e59072 0x10fc0f288e70d76))) (q (q (w 0x23ac46d847907ba 0x17ac30f862504a2 0x237c301853b0c5a 0x20e413a88b901ce) (w 0xb02030c29304fe 0xab450f41e585b2 0x23940308a8303ca 0x79613f82751172)) (q (w 0x79412b81a90109 0x9fc13a88b911ca 0x7b6272850c83cb 0x10fc4c083950ef9) (w 0x43c47580e311b6 0xa4c03b825d1506 0x238c46a887511ae 0x20e4316801301ae)))))) (q (q (q (q (q (w 0x19410e81e10936 0x1fcc0f288ed0936 0x35c0c78193022a 0x3cc46e80eb10aa) (w 0x39c46f86030a76 0x235c077899f14b2 0x9fc00382751172 0x126c0d64065802e)) (q (w 0x1674133852880ef 0x1aec11285f881c7 0x1dc47680e311ce 0x34c192832b11c2) (w 0x1fcc46c8a97087e 0x25e44c188eb11b6 0x17b430f86250086 0x19450c81290bd2))) (q (q (w 0x18b446f853b0c06 0x21544cf88dd01ce 0x3bc07980e514b2 0x22e446b80d701d6) (w 0x1c00b827f04ea 0x17342bd8b7680cb 0x34e0fb83d50aa6 0xa242f881330581)) (q (w 0x174019826d1476 0x7dc00e81b101a6 0x1c3c092825d04b6 0x2d3414340d3831e) (w 0x1a6c2cc8b790bc6 0x2c7c287847108ee 0x1f8c3d283fd0ca2 0x1e343b687bd0e8e)))) (q (q (q (w 0x1df43c087df0f86 0x104192841b0ef2 0x84424d83dd087e 0x192c32688e111ba) (w 0xab40f4812f037e 0x23940958293057a 0x215447188d510ea 0x38e30286290d32)) (q (w 0x1ccc46e864d0045 0x2d12087c6990526 0x18141ee843f0cea 0x17242be81b0835b) (w 0x1c4c0e182270b56 0x4bc54d84a50982 0x2374326823104da 0x1ac40878259035a))) (q (q (w 0x267c46d80e311d6 0x2a406280c90236 0x61c47288d701a6 0x18a434c818f1072) (w 0x2a6c21a88dc81a7 0x224054899f10c2 0x236c389810f01c7 0x17bc30f862511d6)) (q (w 0x86447380d30bd2 0x75c0e68225043a 0x1fcc13a88b9042e 0x61c46b80650e1e) (w 0x5c13f818f1072 0x1942069c699000e 0x181421f87af0dc2 0x26e42b588db0b76))))) (q (q (q (q (w 0x163c35b847f0d1a 0x237447381370a66 0x193401780a711c2 0x4bc2f885f50c96) (w 0x239446b82ad03d2 0x6c4314818f030e 0x9740fb8125003a 0x7dc0c78b7704b6)) (q (w 0x25a2017c25b04ba 0x4cc24d88e70d6e 0x193416088e111ba 0x28ec14485f10c96) (w 0x260c01988d904da 0x7dc00e802f0022 0x2394092825d04b6 0x63c46b870f0fe6))) (q (q (w 0xbe314818710aa 0x15ac2bd813f11bd 0x1adc34688e70267 0x1ef41fe865108da) (w 0x106c3bc87df0eda 0xf7421f8041064a 0x237410885330936 0x17c4325864d11c2)) (q (w 0x9d445c812f037e 0x786302862904fe 0xff42dd8a090edd 0x15ac2c783dd087e) (w 0x1a3c47088dd08da 0x17c4325864d0d22 0x239c096853f0d6e 0x235c0f08a7f0256)))) (q (q (q (w 0x215413a88b911ca 0x4b6302869904fe 0x23841ea833d06ed 0x14fc29988d911ce) (w 0x2dea0f2c52b0a86 0x6c422388d90626 0x12443898227061a 0x237432682311536)) (q (w 0x79408781ad04b2 0x181409688eb0d62 0x32408d899f11b6 0x235c01780a9018a) (w 0x19413a88b911ca 0x9fc0c78839030e 0x5c3148699000e 0xa24071402f81a6))) (q (q (w 0x236c38982e30a76 0x189409788eb11be 0x17a42f7861f0c46 0x22e446b8699005e) (w 0x1c00b827f04ea 0xbe0c7818700ca 0x106a069cac104b9 0x38e19585cf02d2)) (q (w 0x1dec38288d9029e 0x239c3e987c300fe 0x2d1435d876f0ee2 0x7fc4758479035a) (w 0x235c14982bd015a 0xf7431586051072 0x13ca087c8db087e 0x1e3403f8799152e))))))) (q (q (q (q (q (q (w 0x2d1435d877511ce 0x13944f688eb035a 0x265c0d581fb11be 0x10fc0878259033e) (w 0x238446e862b07ba 0x2a6c0e1860507ce 0x46c4cf88db03ca 0x34c05480c50192)) (q (w 0x21540bb88d70e1e 0x9b40c78839030e 0x2394323808505b2 0xf0c28b88e680ff) (w 0x1f4c3ab8363076e 0x236454b83f90ede 0x16fc0e387c0821f 0x239c35d82250ca2))) (q (q (w 0x135c2c6859d076e 0x4dc25084690d5a 0x10fc0878983014e 0x11e446b862d07ba) (w 0x10c46f853b1072 0x4b62538644821f 0x1fcc05681ff021d 0x2b609688dd11d6)) (q (w 0x95c4cb81fb021d 0x49401981c9015a 0x235c38787f311ca 0x2b609688dd11d6) (w 0x19fc0d3865314f1 0x37427784f30cf6 0x2d6420f838f060a 0x1ab446c8491095a)))) (q (q (q (w 0x143c2c683a50656 0x1dec3cf879903da 0x23843e9878d09ca 0x2a6c0e1876f0eea) (w 0x267c0d68b45005a 0x10fc05680a90236 0x4b446e862d07ba 0x237c46d84790a76)) (q (w 0x187c311862511d6 0x1fc2f585ef0bfe 0x4bc16c8085036a 0xbc476864704da) (w 0x61c0c788551072 0x21d447288d702ee 0x9d445c88e311aa 0x194003801704fe))) (q (q (w 0x14142bd855e805b 0x27241828a970a06 0x29fc16d88550936 0xcac05488e5049e) (w 0x1942017c8d911c2 0x239c3e986b70f7e 0x6c4208857b0ede 0x1a3c34881fb08da)) (q (w 0x1814054802f04b2 0x6b2017c8d9088e 0x237401788eb0d62 0x191c325864d11da) (w 0x17a42f885f30c4e 0x236c46c87870a86 0x2dc06488391306 0x49c2ef80a90182))))) (q (q (q (q (w 0x194387802d0246 0x9fc13a88d71172 0x2cba00bc007002e 0x23b447088b9039a) (w 0xb630c813b11ba 0x1600280030205 0xf743f38a8d0849 0x163c19588c10d4a)) (q (w 0x233445f84950d72 0x6c42a8855509fa 0x19630c825d01a6 0x22fa03fc2230069) (w 0x15442ab88c5019e 0x7ec2448588815b 0x17c434786911672 0x40e30c865d04b2))) (q (q (w 0xa4c081829d11a1 0x2b4466807f0207 0x304500883702fa 0x2b5424d800500ca) (w 0x230c46988c7154e 0xb413888bd1196 0x198c003824301ae 0x18ec31385f5141e)) (q (w 0x186432e86410c7a 0x28dc5a3402d802e 0xcac21e83dd0a1e 0x237c46c88db09ca) (w 0x15442ab84a30152 0x8940c388e70246 0x73459287f310aa 0x238445c870f03aa)))) (q (q (q (w 0x239409d88dd11da 0x14ac507800711ae 0x18f431d86270cc6 0x5c30c865d0c82) (w 0xd44664065805a 0x6c456a85510936 0x5dc0c3801d0526 0x49412e825b01a6)) (q (w 0xd7a03fc6190246 0xcac21e804f153a 0x231445f8aab0c1a 0xf7429585510aae) (w 0x19044658102821f 0xd2081c6190cba 0xf0c0a540358936 0x260c45f832b087a))) (q (q (w 0xd456a89b10086 0x233435c858f0206 0x280441b8183021e 0x1fc05480c1016e) (w 0x231c38787f10442 0x9c445e88c311a6 0x18f4320802d00ca 0x197429586270c76)) (q (w 0x5c30c8663141e 0x133c3ed40178486 0xb63128a1904ba 0x14ec30183ed11b6) (w 0x2374073849b11be 0x3cc52c8855133e 0x1abc06b80eb01de 0x163c352406591ae)))))) (q (q (q (q (q (w 0x1b2c3e188e70fc6 0x1ccc32888eb0f82 0x236c2998605087e 0x17d4325840d11c2) (w 0x1abc12d82930046 0x215424d86290d32 0x8c389808880ff 0x20e403f85e90113)) (q (w 0x48c0c3818f099e 0x16ea03fc0650d32 0x15ac3d682250b1e 0x1b2c34a87c311ce) (w 0x194447582910f82 0x133c430802305c6 0x49c4d881e511c2 0x9b409780330386))) (q (q (w 0x181431486990d5e 0x14142ac4103887e 0x1a5402a824f06f2 0x15ac182846d11b2) (w 0xffc1fe83b70786 0x8942c7852f0b76 0x1f4c47387ad0ede 0x1f043df86cb0f86)) (q (w 0x14cc0d6865111d6 0x17c42f9864b11c2 0x2a431486af0206 0xf7430280c11072) (w 0x23a406488db087e 0x237c29d81ac80ab 0x15430f862311d6 0x3244cf883911b6)))) (q (q (q (w 0x1abc03f80a90182 0x19438787f30c52 0x22202ac8d711d2 0x49a03fc123030e) (w 0x267c11880330986 0x9b403f8089818a 0x19402a88dd0c9a 0x15647488d70d32)) (q (w 0x2394032c0d30109 0x235c077899f0207 0xc141b88a96821f 0x45441c847907f2) (w 0x1fca08dc18f09aa 0x25e42e08137844a 0xc9408d81290376 0x1eb43b787790842))) (q (q (w 0x1ef43e187d30fbe 0x10fc32887c10f7e 0x43c31288db07ba 0x39c31688df0ada) (w 0x39452c899f11ba 0x1abc06b80ef01e6 0x1afc475860111ae 0x43e36188e70a7e)) (q (w 0x1a240ec829316b9 0x1f0c3a887d50e3e 0x18b432887c10f92 0x11e446e856d087e) (w 0x20e409688df11b6 0x10c2f786230c4a 0x48c09280d3031e 0x6b208dc53f0c02))))) (q (q (q (q (w 0x236c46e81258c5a 0x31406482311072 0x89408d80a90182 0x1fcc04286a9036a) (w 0x14fc087870f04da 0x1b0c32388eb11ce 0x23a402a88ed0d7e 0x15635788d711ca)) (q (w 0x212c401822100f1 0x4540cf80290526 0x96c0bb818f0326 0x4c06b8a1904ba) (w 0x1ca03cc0e7129a 0x95c40182930442 0x4a401481770326 0x247c4c183d506e2))) (q (q (w 0x2604212843d064a 0x25f43f187c30efa 0x1e430f89ab0daa 0x35c20986af07ba) (w 0x3bc4cf8a5901ca 0x126c3188699120e 0x1e602a80eb10ce 0x21a016c99f0059)) (q (w 0x286412d8177031e 0x1afc4b986c312da 0xa74076807c810f 0x1abc0bb818f1096) (w 0x1b0c4b686bf12e6 0x247c21e81c4821f 0x4a44bc89831006 0x14e42b68087021e)))) (q (q (q (w 0x1b0c4b9896d0446 0x24c403c89750d7e 0x267c073894d005a 0x1abc07780e514b2) (w 0x25b2016c90700aa 0x1cc01a89730d96 0x192c12d89570526 0x1a64318807f0bd2)) (q (w 0x48c0c3886702ee 0x1d3c538807c80f3 0xa7404282e901a6 0x1afc361897312da) (w 0x63c425807912ea 0x258c357812302ee 0x163c298814080f3 0x1b2c34a896d0ad6))) (q (q (w 0x126c052829112e6 0x133c433802305c6 0x70c09389b112ae 0x1abc136812f0066) (w 0x3044258183133e 0x1c3c401822100f2 0x1a6402a8907005a 0x15ac5a840878c62)) (q (w 0xa4c35286950fba 0x25b401a858f0a62 0x126c31886af0d96 0x29414e8072821f) (w 0x133c433810f12e6 0x3044258183030e 0x1c3c401822100f2 0x17c402a8907005a)))))))) (q (q (q (q (q (q (q (w 0x43e043864b12ae 0x26dc08ac77705d1 0x25b43658973053a 0x10f429a832b02fe) (w 0x49c0218983123e 0x21c3258957021e 0x280c1ee80b70d5e 0x30442581830486)) (q (w 0x1c3c401822100f2 0x21e02a8907005a 0x9b405280331361 0x21c2f489ab04a6) (w 0x3044258183133e 0x1c3c401822100f2 0x21e02a8907005a 0x10442008889123d))) (q (q (w 0x1d2c26a87d30ede 0x11e401982e9024e 0x9b454d829d0c12 0x25d435f864712e6) (w 0x212c1ee8183010e 0x2a4060899f1406 0x1c3c401822100f2 0x1543578243005a)) (q (w 0x224136402d920e 0x34a03cc0f30c9a 0x1fc09680850bde 0x250432680f300f2) (w 0x9fc4b18907005a 0xb600b800700aa 0x89450c81930fe5 0x235c09d88e714b2)))) (q (q (q (w 0xb43678619000e 0x8844004055802e 0x13c39e40878446 0x126c006843d0113) (w 0x20c43f6883d014b 0x46e0c78b76821f 0x186412d80d30d92 0x224c14685fc825b)) (q (w 0x296447f83010606 0x186412d812d1432 0x4b632086c90d82 0xa7423c86090101) (w 0x23d442b890b0283 0x304064899f1076 0x3bc07586c9025a 0x2a0c08d8a18825b))) (q (q (w 0x243c52d899f157e 0x1c0778055025a 0x5c36486c104c2 0x4da08dc02d0c32) (w 0x235c09d88e70e1e 0x4b600b86cf000e 0x10f4027873d0d49 0x201449089330b1e)) (q (w 0x104c4ac835312de 0x29440041378c62 0x21c3188865123a 0x20421e8858814b) (w 0x182414e84790212 0x21c31880a5021e 0xa7401a40a58cce 0x30c42d892f1252))))) (q (q (q (q (w 0x17f41ed8137014a 0xa440cf855509ee 0x1c4c17182590362 0x49c4d881770046) (w 0x1c3c01981c3010e 0x197c2958243133e 0x2a4097826d0c32 0x1fc06480c50182)) (q (w 0x224a052c6310c82 0x23fc1808303155a 0x248c3b78410821f 0x6c43a585550fa6) (w 0x8c38982e904b2 0x60c304829d08f2 0x25dc503884f1362 0x29401988070642))) (q (q (w 0x4b4087899f0e1e 0x9b405480c1018a 0x1c121811b00fe 0x1b3c36486c10d5e) (w 0x1864320865f002e 0x15b453340a5805a 0x24dc0bb82e90c0e 0x286433382230526)) (q (w 0x24fc0628abf01ce 0x4e402a8943128a 0x1b0430c86af01e6 0x5c01686cf0d92) (w 0x60c5274055814a 0x1fec14e86671272 0x251449f81c3010e 0x267c38788411286)))) (q (q (q (w 0x4b408780c100f2 0x29402a807f04da 0x1b0436486cf0c82 0x1abc003802d0c32) (w 0x9d445c402d802e 0x9c4467405591d2 0x238202ac05504fe 0x16d446c80798656)) (q (w 0x34c09481b100b6 0x1fe30c8a1904ba 0xfd404c83d711b1 0x4444cf88db006e) (w 0x1794212807f0192 0x1f0c3a0877d04ca 0x28d43f487e30ea2 0x186455388550936))) (q (q (w 0x20c46e863301ae 0x8943f9819311ae 0x23ac4738217039a 0x4ec45c812d11da) (w 0x1b3c36486c10d5e 0x5c003802d00aa 0x16c1b288be80ff 0x4a43f8858f0a62)) (q (w 0x16d40bb8181118e 0x34c14981b105d2 0x88c30c825d04b6 0x20da041c49b0c62) (w 0x20c0608a010282 0x1f0c3a4877d0f42 0x343ee87e30fbe 0x90c5538ad5000a)))))) (q (q (q (q (q (w 0x233445e86190d5e 0x1b2446886670d9e 0x1b0403f827111a6 0xb400b800700aa) (w 0x5fa002c41301ae 0x3b434140838656 0x2a640bb82930c0e 0x39c50c825b118a)) (q (w 0x3b653982e8814b 0x63c41b829d08f2 0x292087c60902ee 0x230c0788a57133e) (w 0x22f430c86af000a 0x234c36488d10cce 0x9c446682230d82 0x1c01680550d9e))) (q (q (w 0x1d3a002c07f002e 0x2963f482e90ea2 0x2b5441b800d053a 0x199c0bb8187031e) (w 0x22fc21e810881e3 0x20dc4c183dd053a 0x2a406080b71402 0x90c0788123024e)) (q (w 0x43c46040b7917a 0x1abc261843307ca 0x60c07640f18cce 0x20dc3048479053a) (w 0x3c409180c11402 0x1fc405b88c30c7e 0x199c11180050e1e 0x22f446988d1119a)))) (q (q (q (w 0x1b24367807f04e2 0x1abc01680550d82 0x160038243002e 0x2e341fc8149019d) (w 0x2a443ef88390eda 0x2a5c20f88eb0ef2 0x39c24d807711be 0x3bc0898a5910aa)) (q (w 0x235c21d80d701d6 0x5e31683dd0c0a 0xb624d82db10a9 0xe342d089970b91) (w 0x1a34244847f098a 0x1abc35b88e70266 0x1de43ef87bd0ca2 0x2384195802d0836))) (q (q (w 0xab409785f10c96 0x187c12e825b14fe 0x181447288d70876 0x150c00b862d07ba) (w 0x115c46d845111ba 0x117c02a88e913d2 0x1fe003800508ba 0xb432580790835)) (q (w 0x1ccc55d402d825e 0x6340b040798526 0x20e442a818f05ae 0xc3423684790936) (w 0x95c3118a9707f2 0x1de4016807904b6 0x1ef43e987df0ede 0x23ac35886510f7e))))) (q (q (q (q (w 0x1814472843b00fe 0x150c00b862d07ba 0x115c46d845111ba 0x117c02a88e913d2) (w 0x1e6003800508ba 0x58c0f08a7f0255 0x173203fc61f0d32 0x6ac349855d098a)) (q (w 0x29fc0f482590b02 0x9b409782d70386 0x270c0f440b78c3e 0x4bc05b82d714fe) (w 0x192c01740b78c3e 0x215405b85f10be6 0x1abc35b88e700fe 0x150c00b862d11ca))) (q (q (w 0x115c46d845111ba 0x117c02a88e913d2 0x47c06280a908ba 0x235c03c899f000a) (w 0x1702017c61f000e 0x26c3f982250786 0x1614473823500ea 0x1a5426886cb0ad6)) (q (w 0x6ac0f486730d22 0xb42368a7f04b2 0x1dbc3bc83fd171a 0x1f0c3e987df0f5a) (w 0x19443e087bf0f7a 0x239421d861f005e 0x5c31683dd0c0a 0x236c22888dd0a86)))) (q (q (q (w 0x15447489e908ae 0x2a4003845d08be 0x47c06280c1023a 0x49200bc00500f2) (w 0x20e400b88eb0d62 0x236c03c80a90182 0x150c22888dd08ae 0x117c00388e913d2)) (q (w 0x68412c4017800a 0x1afc30f82dd14fe 0x1fcc1ec809a805b 0x95c0fe806103e2) (w 0x40c042897b0352 0x237435786bb11ce 0xb447588e908a2 0x35c472801711da))) (q (q (w 0x296408b811901d6 0x117c02a811311ae 0x212017c007000a 0xfe423c883912f6) (w 0x19443df87d30ede 0x29640738a97005e 0x235c22e843b0226 0xf7430289e90a86)) (q (w 0x2374316845711b6 0xb447588e908a2 0x154472801711da 0xbe003800508be) (w 0x167428b84b90d59 0xcac272850e80c3 0x1e7c03088e100eb 0x11e41fc876f0fa6))))))) (q (q (q (q (q (q (w 0x10ec55d81f103fe 0x1d203cc1b507ba 0x1843ef88e10f3a 0x67c4cb81fb0cfa) (w 0x1aec473807904ae 0x1814472843b0d5e 0x1e60da862d07ba 0x63c0b081f904ad)) (q (w 0x11b423c88391576 0x1efc3e9876f07f2 0x237c54b80790ca2 0x10ec06985eb0c46) (w 0xf7430289e908ba 0x2374316845711b6 0x1e622f88e908a2 0x237c1498623167d))) (q (q (w 0x5940b484e5029e 0x1e7c382841b0a1e 0x173c3e987c30ef6 0x23843b787710656) (w 0x20e40e18479168a 0x1e405480c1133e 0x215416c8085036a 0xbc4ef826d025e)) (q (w 0x23b4323802d11d6 0x18141ee862d002e 0x27a446d88dd0a86 0x10ec46b88e511d2) (w 0x154130845108ae 0x5e003800508be 0x2534017c17d019d 0x2a44073849b1096)))) (q (q (q (w 0x3bc0898a5910ce 0x18c448380d701d6 0x1fe269812080f3 0x6c42ae801d0b96) (w 0x1722076c45d08be 0x3b42bd868d098a 0xd2076c20b0426 0x3c616d886702fa)) (q (w 0x3b2081c6310446 0x255c081896d0d96 0x29fc09785f10c96 0x97412d884b0526) (w 0x1e44d58a2501a6 0x25cc4b1802d12ea 0x115c49884511282 0x3b622f8105136a))) (q (q (w 0xea426e868b0b91 0x84c0208341074e 0x6fc32582110416 0x1063658a7f025e) (w 0x1a3c0fd857b0361 0x96409580b70be2 0x255a020c6cb0082 0x29fc097864b01e2)) (q (w 0x2de31889630526 0x26542b586650d1d 0x1f0c3d487e30b76 0x14443ce87a10fbe) (w 0x70c4ab832b0b1e 0x1ae4318826d036a 0x1e744e0841081e3 0x1ea43d887df0ee6))))) (q (q (q (q (w 0xcac2c785bb0f5e 0x1a3c4ab846d0ad6 0x3c42f8864b0d22 0x1a52078c6b90c62) (w 0x16ec4ca856b0cca 0x1f7c3e187a90fc6 0x163c288879d0f42 0x6d40e189570656)) (q (w 0x40e35c863104da 0x1e7428585db0d41 0x1ea43d887df0fca 0xcac2c785bb0f5e) (w 0x192c34a89570ad6 0x3c426381030be2 0x88c35c8541016e 0x267c425804112da))) (q (q (w 0x47406080c5023e 0x18c403c80ed0152 0x25cc4d5802d12ea 0x26d4483896308ba) (w 0x250422b8931020a 0x107a016c45108be 0x1ad424d8afb14ee 0x192020c6310cce)) (q (w 0x1044ba811312c6 0xb406b80eb10ce 0x24c41ee800700aa 0x10ec228894108ae) (w 0x5c13f800508be 0x172435584dc80cb 0xac18d83d10732 0x95c0fe81f103fe)))) (q (q (q (w 0x39c36180850352 0xcac09f84208057 0xeac1a140798c6a 0x1f205bc5250a42) (w 0xaac425847915fe 0x1f630489630526 0x1e44ab8947016d 0xac4b685610ada)) (q (w 0x25d432380650bda 0x219c073894d0082 0x44c08c811714b2 0x10ec06b80eb01de) (w 0x26d4483896308ba 0x11444a083dd020a 0x1c02a802d0c12 0x117c00b827f1262))) (q (q (w 0x8a015c00508ae 0x19612d812f1512 0x61c0c9899b00e5 0x1ca03cc29302ee) (w 0x7a416d88670302 0x267402988030512 0x25a039c29312c6 0xb0411581550422)) (q (w 0xf64053828b03d2 0x74039805d1436 0x1942fa80790242 0x34c33c89630d32) (w 0x2d5a05bc25b04ba 0x25c43383b70936 0x8444cb82db02aa 0x29c14581e90582)))))) (q (q (q (q (q (w 0x15042c7805d1436 0x255c00e80730446 0x17d4325812112da 0x1943188079016e) (w 0x97412d808512ea 0x1ce33c896301a6 0x212c23c8b0707f1 0x18244b182930556)) (q (w 0x2bec110808880f3 0x64c43388030936 0x25b2044c631030e 0x5cc2b6809707b2) (w 0x1c740f781f9014e 0x6c402e8a1b0e26 0x224090801d0066 0x1ad403c8257033e))) (q (q (w 0x17bc30486990cce 0xc1c2f4812f04da 0x1cc311894d0a7a 0x18d403a407987ba) (w 0x186361806080eb 0x1844b686bd00f9 0x1f4c3cf807512ae 0x212c23c83f90ede)) (q (w 0x10ec15581f103fe 0x17a430483dd12c6 0x253418381b50bd6 0xcc03f407d8c46) (w 0x1842ae81c90b9a 0x18622e845f0d86 0x200c425819302c1 0x14dc1ab846d08f2)))) (q (q (q (w 0x25b411186bd0ada 0x7bc0fc81fb00c2 0x21403e8257033e 0xc1c29e807912ea) (w 0x188c136812f129a 0x10ec03985e90bd6 0x4144da896308ba 0xb430484511282)) (q (w 0x18622b845f1262 0x1ce33386b50d09 0x255c0a7863501c5 0x9b443381c302fa) (w 0x1cc4ba864705be 0x1f0c3bd87d50e0a 0x1dc414e84790fa6 0x267c4db884b0ede))) (q (q (w 0xac03080a90182 0x25041ee802d0c12 0x9fc48389b51262 0x115c2288055002e) (w 0x1c002843b08be 0x7ec3494005820a 0x28406881e9090a 0x64416282cb004a)) (q (w 0xacc151825b04b2 0x1032003c6cd0c3e 0x207c399881d0fae 0x96a00bc5f50c9a) (w 0x202a015c82705a2 0xb63008077059a 0x16aa02ac82705a1 0x1b4c1ea85c90596))))) (q (q (q (q (w 0x13c42b5856d1052 0x13943ce87df0f22 0xcd419d8823108a 0x3fc413881916f6) (w 0x64440440618052 0x20a423c86d302ba 0x13d42f0856d07f2 0x1f4c3b7879309e6)) (q (w 0x111c18386510f7e 0x15412b80611036 0x207c07e80f70022 0x1894410881d005a) (w 0x1ac401585e90c46 0x206432786990c52 0x1c416860101ae 0xae10b86f7104e))) (q (q (w 0x7e40d581471041 0xb1416581e903d6 0xdc018880b103e 0x9400880f901fa) (w 0x35c40c805504b2 0x2844138007105a 0x1a0458181e880c3 0x1f7c3e782c50596)) (q (w 0x208c272850f0f3a 0x20645bd83250676 0x1e64108667104e 0xc1c3288a2f0805) (w 0x11e403c881b088e 0x9c00d80211012 0x207c07e80110196 0x954410881d005a)))) (q (q (q (w 0x184311862504a6 0x206431486b104d6 0x1c416860101ae 0x1bdc05080a9104e) (w 0x72200dc2170056 0x9b406885170012 0x1a4c2f88485099a 0x8940fd88290d1e)) (q (w 0xb1416587eb03d2 0x9640c88197004a 0x187c15982a304b6 0xae41382170d9a) (w 0x2bbc4048017025d 0x97412d82930562 0x5e314882701a6 0x20740db85a90619))) (q (q (w 0x17bc312826d025e 0xbba03cc6010bd2 0x20743c880bd0066 0xc343ee843f0fbe) (w 0x2064327849b12fa 0xcfc35886290c02 0x9640fc81ab0352 0xb14577880b03d2)) (q (w 0x2064136812f059a 0x20b400b8699104e 0x1fac112882880fb 0x11c369815c80ff) (w 0x20242b684171052 0x1e8406684f10a1e 0x207436e87910e22 0x13943ef87510f86))))))))) (q (q (q (q (q (q (q (w 0x1f743f487e3087e 0x6ac4be830d1042 0x202c0f4849b03d6 0x96416582cd058a) (w 0x1934411881f00aa 0x5c054807d0c96 0x209c31486b100f2 0x6c015882d0c02)) (q (w 0x3dc00840178dee 0x6a440f801b81fa 0x207440581e900ee 0x189416682c50596) (w 0x35c40c825b04ae 0x209c003882d0c02 0x13ca023c055042e 0xc1c1af88230a12))) (q (q (w 0x1134214881b0a52 0xb4350881f0b1a 0x1894410881d04ce 0x35c03085ed0c46) (w 0x1f043e187e30cce 0x1d743df87d30f26 0x1ac432887c70f1a 0x1c41686010876)) (q (w 0x11c3148217104e 0x2082016c26b002e 0x96405481ab07d2 0x206c40e81b701a6) (w 0x1934226844b04da 0x202c0f4849b103e 0xb3416282cb061a 0x1f4c3b7879300aa)))) (q (q (q (w 0x180435886510f7e 0x18a4016802b105a 0x5c21d82cf105e 0x9d441388151026) (w 0x75c0e881d50502 0x5e00280bb039a 0x237c195855511b1 0x18c42c785b3078e)) (q (w 0x2b3c05783108057 0x11041ee802b11c2 0xae149861911ae 0x25f447089fd11b1) (w 0x6cc24d85b50aaa 0xa240f482db001e 0x239413084130c62 0x1b0447686af0cbe))) (q (q (w 0x190432e86c911d6 0x34c40a824302ae 0x41c580400f8c32 0x1e5427884e511c2) (w 0x1a0c5ba87d50f86 0xa446f86070ada 0x3f407b801101ce 0x90c0ab800f11ba)) (q (w 0x1b3c47386af11ae 0x23b436488eb0cce 0x1864320865d0d82 0x2f446d400f8526) (w 0x235c06b803b0056 0xb6028800a8057 0x2054318802b1396 0x23ac33386af0cbe))))) (q (q (q (q (w 0xa4c36088ed0d92 0x197436788e7001e 0x5c47486190c82 0x2ec0e881d7039a) (w 0x18bc2d9402b800a 0x155447088df008f 0x43422488d9020e 0x1a143e887d30df2)) (q (w 0x182441c847902f2 0x4442a88db0196 0x237407e80fb017a 0x3c05480a10056) (w 0x75c0e881d50526 0x235c40a80d7039a 0x23ac33386af0cbe 0x239c36088ed0d92))) (q (q (w 0x1864320865d0d9e 0x1405d801711d2 0x1f0c3be8b2a801f 0x25f42aa87e311b2) (w 0x126c31888e10362 0x215446e800b0e26 0xec07c80fd007a 0x96c12c80a10022)) (q (w 0x23b4475800f157e 0x197c35786c10d92 0x1440a80d70cba 0x23a4320861911ae) (w 0x2c8c470400f802e 0x1b245ca802b805a 0xcac1e340518c32 0xb202ac6310b1e)))) (q (q (q (w 0x2aec02a88e10382 0x239c02888eb09c6 0x75c0ea86310ae6 0x205406b80bb039a) (w 0x116c46c843b000a 0x237422a88db07ba 0x5c474800f089e 0xb7453f402d8526)) (q (w 0x1b044a3802a80a3 0x205405d81d703aa 0x237422d8619000a 0x5c474800f089e) (w 0xec01e800a8057 0x28402a801111c2 0x15cc55f825b11ce 0xac4768631005a))) (q (q (w 0x237446d88d907ba 0x10ec227845508b6 0x235c4748619001e 0x2ec0e681d7102a) (w 0x2e06b8017000a 0x3e30c86d11429 0xae12e8029081d 0xb6402822512dd)) (q (w 0xee4aa82250ffd 0x1863fc8225125d 0x2c4a03bc347127d 0x2c00b8005040e) (w 0x1f61b9878080f3 0x2c9c4c080898d5e 0x219c0f4849b1332 0x110416682c50596)))))) (q (q (q (q (q (w 0x258c41580d707de 0x19a40f640a78c62 0x15341bb40b79696 0x65c17e40c587aa) (w 0x3144b682251006 0x31610b80b712ae 0x13c410285771699 0x1c2c3cc816d02d6)) (q (w 0x1f0c3c683270bc2 0x1bec37f841d083e 0x1114071c10d1692 0x253430380c5123e) (w 0x7ac0fc81fb0356 0xb14165849b03d2 0xc4425886702f2 0x33407c8037007a))) (q (q (w 0x96c12c8b6d0152 0x18c405389310c4a 0x24144b0882b01ae 0x1c4b98667111e) (w 0x25b2018c21712c6 0xde3698803044a 0x18bc2728a3d09e1 0x2dec192833b12ae)) (q (w 0x1bfa01ec90712c6 0xc1c08684f50e4a 0x15ac01e891f0892 0x5e401380210402) (w 0x6a44258257015e 0x3fc4a6893112f6 0x442ff86230c4a 0x3ec07b8b6d10ce)))) (q (q (q (w 0x85c018894101fa 0x7a4483882b01ae 0x9e4b182c50596 0x25340bc860701c5) (w 0x7e40d5891f1096 0x96422980a9019a 0x266424d893104b6 0x20ac06b8631014e)) (q (w 0x25cc447890512c2 0x7a40f58217000e 0x219c4b182c50596 0xfea018c43b059a) (w 0x2bc23c817913b2 0x25ec4a6884b060e 0x4448f89310c46 0x3dc226844b16da))) (q (q (w 0x10ec018894101fa 0xb341358867004e 0x25cc16282cb03d2 0x20ac4b18907000e) (w 0x1e410380d7042e 0x7340eb81d103aa 0x2c00b80050176 0x1c10386c6800f)) (q (w 0x1e00b80050016 0x242005c3dd09c5 0x14da013c0330072 0x236430484790892) (w 0x16d408388db11be 0x62401381c9017a 0x1b3c47382250fe6 0x235c10b865d0d5e))))) (q (q (q (q (w 0x15cc47340318c32 0x237446d86310016 0xc421d844f08aa 0xaac16088eb03fa) (w 0x8c1448a7f1576 0x194097826d0526 0x239432086190d32 0xe40fc80948017)) (q (w 0xf5c0e481b10066 0x238201ec1070aaa 0x3640d880550b6a 0x111434c88550e26) (w 0x9c567855a80f3 0x7a40fc81ab0062 0x19446b82d70312 0x1b2447588e50d32))) (q (q (w 0x239c11287f3007a 0x96432f865d0d9e 0x73440a800b157e 0x1c136812f03a2) (w 0x5c47486190c82 0xc600280bb042e 0x10c426184bf0131 0x2a6c01c807911ba)) (q (w 0x17f40e483db0066 0x6c414885b509ee 0x2364018871305c6 0x239c11287f3007a) (w 0x85c32e865f0d9e 0x1904097826d03ae 0x2c12c8abf0d32 0x7440e68007102a)))) (q (q (q (w 0x23a430c80050176 0x28c2fe4031802e 0x23840e184e90022 0x3640d8829100aa) (w 0x235c42a871305c6 0xedc080403d8d32 0x17c3b7809b0fa6 0x6ac0138a97171a)) (q (w 0xb5c0c481e903f2 0x239c11287f3007a 0x236431883dd0ae6 0x115422d88dd11b6) (w 0x964018843b089e 0x194054800b157e 0x7440ea82170d32 0x205405d81cd03ae))) (q (q (w 0x9b430c88e5000a 0x5c4748641025e 0x276459a400b800e 0x29fc55d88eb02f2) (w 0x70c470403191ca 0x20e43cf8a8b00ea 0x18343b78b6b0fa6 0x6ac46f8a97171a)) (q (w 0x23641ee803104b2 0x116c054875311b6 0x34c46e843b08aa 0x21442a8a0f0cba) (w 0x2c47689df0d82 0x1864320826d025e 0x205446b88e511d2 0x2ec0e681d703aa))))))) (q (q (q (q (q (q (w 0x1c1308017000a 0x1f0c4d381348017 0x1de43be81770fbe 0x11041ee898116c2) (w 0x96c054849b0c62 0x3644cc825903f2 0x101433285fc8063 0x114c4a68b59018a)) (q (w 0x1b7c222891e807b 0x255c2758179007a 0x2a6c01c81c31096 0x24c405e80cd0066) (w 0x7ec0d5894d0062 0x96c12c80a903f2 0x18c406c849b1332 0xb344338907042e))) (q (q (w 0x258c16582c503d2 0x96401280708063 0x147421a85ef04b6 0x1a4a01ec26d089a) (w 0x146c33b86cd0912 0x2a6c215838d068a 0x8c40af849f094a 0x17e136890712c6)) (q (w 0x178437f872509e5 0x5e43068b6b021a 0xbcc264869280e3 0x2e0a03cc13512e6) (w 0x1e641b184f5076e 0x1dd43e9878d0eae 0x183422489d50ede 0x9c01b4091860e)))) (q (q (q (w 0x2406881911116 0x253402f80790122 0x940fc81fb0356 0x20ac10b825b04b2) (w 0x258c16281e9059a 0xb2c01e891f04da 0x1b4c4b6402587de 0x1dcc27a89f30ada)) (q (w 0x1d6c3c687b10f32 0x12cc192835f0eba 0x17fc41584490352 0x188c4a683071356) (w 0xd7c54289d4804f 0xa8a01bc3251536 0x10d421c84bb097a 0xc1c0138257006e))) (q (q (w 0x17bc4d58623129a 0x20ac10b8449004a 0x9b44b182c503d2 0x96165803d123e) (w 0x96c21a8a9b0179 0x24c4312844b07ca 0x9b40188941004a 0x9634c89071056)) (q (w 0x247c2228b491655 0x25cc0bc8667016e 0x2f4066887b1096 0x36424d894d1262) (w 0x7e40fd81ab167a 0x9644ab89410152 0x192c326826904b6 0x942f485f10c4e))))) (q (q (q (q (w 0xb14165886703d2 0x20ac10b8b13059a 0xb3c4ba890712c6 0x2bc06c89d8804b) (w 0x246c4318b3502f2 0x209c423893d125a 0x9e1588aef1716 0xc648e82250fed)) (q (w 0x13d406c856d10c9 0x1e3437c8799021a 0xffc3b787750fa6 0xde1ee8609060e) (w 0xf64a582250ff9 0xc401e803700ed 0x7ec349802d00fe 0x149c2a380610362))) (q (q (w 0x132406880090392 0x2a40bb8191032e 0x2afc12d825905ee 0x115422d82cd004e) (w 0x283c57e812f0876 0x1b4455a8641001e 0x1c00580250c32 0x75c0e881d5042e)) (q (w 0x5c00280bb039a 0x2e5668814800f 0x964158273119d 0x154441189871041) (w 0x20ba013c3dd0a4e 0x1fc41482d31376 0x26d440e8609004e 0x197432d843b08aa)))) (q (q (q (w 0x384159882d0c72 0x209c15782c71016 0x18643688a0f103e 0x1d445d8b20806f) (w 0x154440d88210656 0x97a02fc6390aae 0xf740ba40618c72 0x11544da881d0656)) (q (w 0x17e02f86630876 0x20bc41180611052 0x38401b863b0c7a 0xabc41682c71016) (w 0x283c40f88270566 0x9a01bc6190da2 0x154440e88210c1a 0x196c21d8455136a))) (q (q (w 0x9e507881f0cba 0x9c31d805f105d 0x1fc07085271046 0xbdc0c581971016) (w 0x207c4098639006e 0x18643688a0f042e 0x3640bc8b64806f 0x2bc59a88530ede)) (q (w 0xabc4688837058e 0x17e46582b30562 0x126c31880ad1199 0x1fc446980d9044a) (w 0x65c373883710a6 0xbdc0bb81910316 0x116c46088bf00be 0x197432d843b08aa)))))) (q (q (q (w 0x17e3688619042e 0x155c46285b31199 0x214c4e988bf0aaa 0xac41578837058e) (w 0x234c31388cb0526 0xd44468863d118e 0x18631d8ac90caa 0x214c41b89d30061)) (q (w 0x6440cb85510aaa 0x18417b81bd1666 0x2b2432a835111a2 0x232c02f863b11a6) (w 0x1b4401b827316d2 0x1c00580250c32 0x7440eb81cd002e 0x90c05d821703aa))) (w 0x7800a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,12148031641),(3,12148031552),(6,14093889002893577216031),(7,1121515067424563381),(10,16710631472),(13,7932973750639003885700),(17,76775866208408262279413910),(19,2854834347528083391888678103832210580198064150),(21,73752444949314403682123909),(22,1135039057157390385),(23,19608161693956502602547373716730519574),(26,21103888037224352307835217475864363039),(29,1080990364070625329),(30,1080989264558981169),(32,314474552157368362210888507414),(35,314474553079782138637319634982),(36,4295360537),(38,8486452634043955724422),(40,77078356106880135856562338),(42,21103786602893413379338832226950627350),(50,42207978943119045691707177698162032788),(52,5050929128237009706763019394654281),(56,1159776239023060589320208366464030165522612232),(57,114852638899398225093468220),(58,108202698242202935518371878),(62,12655042965144433770590),(63,1080947483116707864),(64,314474553190408551085539557407),(65,174245675650123386706627137832342794674184),(66,1148546560122257570),(67,131951059542065),(68,12655623929496364564574),(73,534848735851001328216241750161),(82,14130782456951974789152),(85,9187514482734792679526),(88,810733700538114069),(94,7859186773244654035078),(97,689132662241525788),(103,19608161693956502602547355574788661270),(105,134152566710420),(109,287233524986002394716131893301),(115,125906229297285),(116,7158066371160383348868),(131,1121531563521925321),(132,2576175538828984902831325090914324),(133,2596457949340068839245044148207648),(138,12581255954760372453408),(146,316950433453500795569303691284),(151,135252212572310),(157,136899465838640),(158,31832390789346433026672343200603647886294971482509904481049839123184067845632036375543861),(162,9187528003976283455560),(166,12212221990245149016098),(168,22747373690169431895738923896060196833087988359220),(172,348491019074397274453832431691427554205841),(173,616563962151469591880184266777),(174,633898146528692006746655572128),(183,1108012514208301191),(184,75264709172568109462503476),(194,77379886400854259230040221),(215,810742502000967817),(217,616563056231787055120546717844),(220,1107986123714535559),(249,20771540443743821547885328405765726237),(263,927833343063613574),(280,40878264100173257654875696869592440964),(285,5050929128237009706763019998781512),(286,3022393505497178603239286843605021),(291,139650192015486),(305,188591260407552451993748741722603333215346862487838773),(327,5192893616363044923772202074243229),(333,4949388312993354419131753360236568),(339,8633945525139679756445),(341,8633927506343123763357),(348,136905640820860),(355,1053948427220828319),(356,1148546560793346210),(376,30144898690526792523277696647416416507262356963364),(380,869293692115804212),(390,38388007003782237251158104),(400,1144046256412147761),(404,6896583820305423996690734640431124),(408,174245343525695840494371702726625738588196),(409,125356540854372),(427,2596428236361126758926598617301009),(435,314474553264290112320951853104),(438,140754200477909),(446,2576175539736601708340870654853168),(456,9335106449725394968738),(483,19608344260406572067310777442180055062),(496,38388006967746843095375920),(497,348491351604552250574702488166928143990944),(501,9076843046387410583663),(502,316949224343213744051458842646),(504,968374536138596406),(506,314474553079705567546170597407),(517,990910679573102740),(520,102762974726247580644745236),(531,4990042280206198702152404425711766),(534,1085482418356404356),(556,1121531562716471449),(560,616554895244715960418088231065),(562,856691382891383663476418535453),(565,42540407629089816906005962753448312968),(569,103065206253218178898886692),(573,2596462903820604200297235719905309),(576,844312890004645893682804326436),(581,2596462903820604200297235250143261),(593,348490188530050985199251304043447451910303),(599,314474553374993094760607711292),(630,70452735001556638727354469094143721510),(651,77380144848956314797605031),(659,136905574195431),(667,21270183520995355420532925860942520356),(677,633896029395856649952718749853),(727,3481957),(729,2576175540341064600133237580726310),(730,136904701681880),(737,7969925795479599743112),(744,2353017036685331617514552470061109),(751,972865490711134341),(763,21270102396309607776087469480242389014),(765,1144046259633791134),(782,139104663273524),(795,20771662175345689966629207121901092900),(811,174243847961639086270327252896857440419888),(816,389300641935207676465297750378285868654596),(817,140754200363224),(821,191585055379655418440487651780004507847837010369101877),(823,42540306217045425720328154327501258912),(841,1153060608667254972),(846,1049810936525892898732061786141),(867,1116998822741917816),(881,3498365),(884,2141079816627085029638756684478533048453300277),(885,161645005798252416460733495209807007296067009734213661),(888,609136927780768305184714973337),(894,136905372786904),(896,3137895),(905,139650863046814),(921,314474553374930035019505696797),(922,135252212498455),(924,609136020532996765651328770102),(926,4270927573776148520485260674749342556163964936),(947,9445872513898734067869),(949,186345205998677482027993281093512049576382557606617110),(963,609131788702188161412631806096),(988,21270183535851543029116124291243049008),(1005,40545916536407216920318025102206861446),(1072,3205006993057227969405073270415380),(1163,134152566505509),(1212,7158066367861378654345),(1214,14093889002893778796638),(1216,103367511432038939215175702),(1217,7416464905029660328073),(1219,1315901875013611364281224367501917269960982550),(1226,115457101795695841719935041),(1227,1053944579265700002),(1233,316951038064038601418009444383),(1238,9187577525978253492276),(1240,972864940955320456),(1241,119307280253000),(1242,119305065267224),(1246,2810197),(1251,1148557009576755388),(1255,869295345477074996),(1261,8596867351469420511256),(1262,716155912091779096),(1264,4990007616071304140185846294429748),(1270,9445881522748867313852),(1274,1153058409979510985),(1276,7379386762146062336052),(1279,136905640345652),(1287,140754200461527),(1297,107900909441594256414769172),(1300,8633945525140283736221),(1302,810736453880905780),(1305,1053963823135441090),(1308,633896029395829624506663829661),(1309,116010759012502),(1312,37887054807484913966684463877904039944),(1324,7158160948401825570948),(1328,115759370157600644539449404),(1329,7158066370060871704710),(1332,73752887558569537643495556),(1333,534850852651880862274746032281),(1335,73753035317191154666643620),(1338,127243796369427865415598150),(1340,2150158270771006118228631549427716),(1343,9335106447525834768546),(1347,96718788498638894392410141),(1351,59488003708292296752517968932548952088),(1354,107598678045244540498509877),(1356,8855464076159572877366),(1357,135253286379655),(1359,2721006734310974264158116904353992429816946708),(1364,8412616116498780954676),(1365,8412616117598292582454),(1367,4990076947968166051012011911119015),(1370,9187347844052901216408),(1375,134153036537989),(1377,9371950413671753638046),(1385,62871263842383875168911500),(1387,3367241),(1388,117660629778485),(1389,116561118134325),(1391,62870046267194771252543621),(1392,5050924164385860316578415332605977),(1397,125732639067887431091535894),(1404,6641476447009623318580),(1405,115457138711704186634559519),(1406,1153058410315186357),(1412,316950433490317721422740758557),(1424,1049811541062598690640387948575),(1434,102763306745121808962527257),(1435,9445872513350589128900),(1437,7822122132367738052740),(1441,963857191877664901),(1442,841837009925962532695685963796),(1446,17613853160286055090968586459025743899),(1451,2576175540341064627155384631164976),(1463,7281672281235861884105234573738052),(1468,21103746043025966306876933333882077218),(1471,972895730301067411),(1476,338961948711845626390972220994290364653590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s118094 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1c3ce8ad706bd 0x208440e832b00ea 0x154421d8455136a 0x2bf432e8823103e) (w 0x20a43678527141e 0x7540eb8223039a 0x9fc41586410c32 0x9f400282711026)) (q (w 0x18345b7400b800e 0xcac2728075060e 0x149c2a888231042 0xbc41040178a56) (w 0x208c15f85471012 0x35c0208055105a 0x1a64318849b0046 0xf74295864105ce))) (q (q (w 0x59417440259016 0x1d343bf841b0842 0x1c6438d87c30f62 0x76c098809e805f) (w 0x1e2c36b87270002 0x1d8c3b283f70f76 0x15d42d8837b06b2 0x1a14341847508de)) (q (w 0x1bd428785e30bb6 0x1d443e787550f4a 0x1e043c187df0f1a 0x10842c885930ef2) (w 0x18d430483dd078e 0xc06840318656 0x72415580d30012 0x35c097826d010a)))) (q (q (q (w 0x76402580450062 0x208c31a832b005e 0x20344138825102e 0x1af4149881d07ba) (w 0xbe16e82aa8007 0x208429b84791012 0x186441380030a8e 0x2074304852b0c82)) (q (w 0x4545a240038d7a 0x2a4017880902fa 0x1af4001819f04ba 0x20bc028882d0c12) (w 0x209c00b8829004a 0x26d421d8afd0016 0x197422a881d07ba 0x9c440986410c32))) (q (q (w 0x202c149827f1056 0xe002800704fa 0x149c01386351045 0x151c41040259056) (w 0x126c01a80cf1046 0x2024417817d0c62 0x2bf441382bf00a2 0x2cea013c2930c82)) (q (w 0x20bc04280d30576 0x20a4013882d0082 0x9b406b8b43004a 0x202c00181b50396) (w 0x14ac209800b104e 0xf744da843b15fa 0x186432e8455103a 0x20ac13888130c82))))) (q (q (q (q (w 0x14003827d04fe 0x183439a89868007 0x20840da81cb0c6a 0x149c2a880171046) (w 0x961ee852b0c82 0x2652013c6090661 0x2a3c3d087c30fc6 0x151c017c8230656)) (q (w 0x18c433380271042 0x34a018c6bd0a56 0x7a44168809047a 0xa2416d8a7f0556) (w 0x277401ac293104e 0x9441483dd0006 0x10ec4da8455103a 0x18643208afd0cba))) (q (q (w 0x9fc41582711026 0xe003827d000a 0x163c28887010d49 0x6c201bc6310656) (w 0xdc41185470e26 0xb9c34c849b0d72 0x2afc3208afd0a56 0x116405861904b2)) (q (w 0x7ec27d839d0b11 0x11441789ed138e 0x20a43208afd104e 0x208a022c61904b2) (w 0xdc06b829b02de 0x206424d80410062 0xf7429586410c32 0x288c27a40318d7a)))) (q (q (q (w 0x6ac410856d060e 0x1824018882f010a 0x14ac4138045105a 0x20741ee843b15fa) (w 0x20a4320865d08aa 0x96c0548259033e 0x1d9a018c80b0c32 0x20b4006848d0cca)) (q (w 0x126c35c80410e7a 0x12041ff40378c62 0x27b4183860d105a 0x2140d581fb1042) (w 0x2840688037105e 0x6d40e7826d01ae 0x2c413880b0062 0x9441483dd0a56))) (q (q (w 0x10ec4da8455103a 0x2afc3208afd0cba 0x96c0548259033e 0x186413888130006) (w 0x1c13f827d1056 0x3e40084031800a 0x12c000403781ea 0x6d40ec832d0dae)) (q (w 0xdec1ac87630f76 0x15bc2d88493092e 0x199427a86a30d42 0x1c5c3ab87e10f32) (w 0x28c3e9878d0bfa 0x443b78775013a 0x18340e1851307fe 0x6ac410855b060e)))))) (q (q (q (q (q (w 0x4bc13682d703d2 0x277431886b9006e 0x96c0cf80a90062 0x20a40018abf04b2) (w 0x26d440e83dd004a 0x14ac21d845508b6 0x205c40c8afd0cba 0x18644068827104a)) (q (w 0x204c13f882b0c82 0x1c13e800504e2 0xf844ed40038016 0x41c32f88230a56) (w 0x1b04417881b136a 0x1b3c41486c9105a 0x10f44c040259056 0x6cc27e840a8063))) (q (q (w 0x334243865f04ba 0x2024018881d08aa 0x8c17480d702fa 0x190430c82e70526) (w 0x202c24d86310826 0xd3c1ff4045905e 0x10f4304841b0e7a 0x1f743ef876d07ba)) (q (w 0x12e3f187c30efa 0x334404817d150d 0x67c054804b103a 0x1df4022825904b6) (w 0x1f8c3ef87c30e92 0x202c24d8afb0fba 0x199c31886410c32 0x10f401a4045905e)))) (q (q (q (w 0xd6409861907ba 0x1f441a687d315d5 0xf6c03986370f72 0x103c23686070ada) (w 0x39c01487db1042 0x3e401b80bd04ba 0x18c430c881901ae 0x70c01740298cce)) (q (w 0xb9c1368065017a 0x190430c88271032 0x245a017c82f0c62 0x206407c8029017a) (w 0x6d401740298c32 0x1ee2017c64104da 0x181c2b6863706aa 0x67c3ed882108da))) (q (q (w 0xa405e825d01ce 0x197c01780f9006e 0xa4c01a881d08aa 0x204c32086191032) (w 0x2072014c82f0cce 0x70c05e829b004e 0x6ac41083e11046 0x4bc13682d703d2)) (q (w 0x96412d8037033e 0x15040228029157e 0x20b44148667004a 0x1b0436486cf105e) (w 0x209c40c80030d5e 0x9fc41586410c32 0x9f400282711026 0x292001c00b000e))))) (q (q (q (q (w 0x18bc40486a102fa 0x39c41180cb0b1e 0x5f417440298b6a 0x1f4c065874b1012) (w 0x1a0c0cf87d104ba 0x15b430c8609004e 0xf9405e802a805f 0xa4410802f103a)) (q (w 0x8c07e80f70022 0x14ac40c82e70526 0x199c30c86410cbe 0x1faa011c82f1016) (w 0xe45ab80990786 0x7242c7862f0066 0x12fc53485b51046 0xb8c2fd84910986))) (q (q (w 0x6c097826d0462 0xb9c0118abf04b6 0x197c29586af1032 0x1b044178641089e) (w 0x1b3c41486c9105a 0x13200dc619141e 0x10dc2198a9b0a32 0x6c07d84a904da)) (q (w 0x113c507865f004a 0x19040058003103e 0x9c441588130c32 0x14003827f04fa) (w 0x1613083f08007 0x14ac29d8a9f110d 0x2204092843f08f2 0x66412e80a90192)))) (q (q (q (w 0x14ec3994007833a 0x188c31288871102 0x20cc3588667000e 0xa4c15982b1112a) (w 0x1444282cf1132 0x14ec0758860800f 0x9b444a88871102 0x188c31280a90182)) (q (w 0x96412b85e90c3e 0xb3c44c8199000e 0x1e00288850336 0x1c448845f001d) (w 0x15542d98886800f 0x198c43c887d02a2 0x2264313845f0da2 0x1d4443400b8c76))) (q (q (w 0x1f4c446879f0aa2 0x104421e876f0212 0x18241ee84790016 0x20cc44088990156) (w 0x221431d863d112a 0xacc15880a90192 0x198c0eb81cd0526 0x96412e8a0f0cba)) (q (w 0x186422f86d10276 0x1c43982751122 0xc43b81990486 0x224455a8872800f) (w 0x1c407828104e6 0x1e001819b10ee 0x197406086c90581 0x117c320825904ba))))))) (q (q (q (q (q (q (w 0x224440788730c32 0xb9c13f827d04e2 0x77c0cc81e7000e 0x18141f640038006) (w 0x9fc1c8889c800f 0x2e001827b115e 0x22bc399854b1069 0xc4c27f400f8526)) (q (w 0x137c233848f0afa 0xf542748a6b09c2 0x22c445588a908ba 0x14fc299853b1146) (w 0x9fc516852b0a86 0x6e001827b1142 0x227400d800f139d 0x2c45a827f145a))) (q (q (w 0xbb41f7827b0006 0x9ec001827f113a 0x110c23684ae8037 0x260c00f88a30816) (w 0x39452c80c70252 0x136a011c62d1142 0x11b418680258922 0x260c4fc8443095e)) (q (w 0x8c09181270172 0x115c300862d1142 0x6bc1bc4023914a 0x13a4537831703ee) (w 0x22c445588a907aa 0x14fc299853b1146 0x42014c52b0a86 0x8c4e7402b8066)))) (q (q (q (w 0x115c01482ed0526 0x28b444e801b114a 0xc00588b504fe 0xbb4011400b84f6) (w 0xadc15481e88037 0x1a7c19283ea8047 0x1dec3f084910836 0x11741ea87d309be)) (q (w 0x228c45888ab0fa2 0x150c29f85330d0a 0x199c00784790a56 0x20d401188b50d62) (w 0x28b444e82cb054e 0xc13d88af04fe 0x17b42f4862d0526 0xf7421f800b0bfe))) (q (q (w 0x9fc13d889d05da 0x14ec00d400f8006 0x187431088b51152 0xb3c45b800f114a) (w 0x9fc516889d0016 0x2e149800304f6 0x278402e83d3012d 0x7a40e481fd0a0e)) (q (w 0x28c1658033115e 0xcc1c6820f0022 0x127c25282c505d6 0x177c118826d0952) (w 0x11440798123024e 0x227400588a70c9a 0x22bc450827f145a 0x2aa2005c00304f6))))) (q (q (q (q (w 0x1a3c091861b08ba 0xfe41fe86650152 0x1f8c3b7846d0d46 0x22d43e187d30d26) (w 0xc3406b87c10f7e 0x10fc1ee80070ca2 0xc32003c62d0c0a 0x110c24288b50c02)) (q (w 0x16400f88a30816 0x3e22b80c70252 0x49c05c89830f0d 0x115c0078a590246) (w 0x8b40fa8007114a 0x7a429f86b70936 0xb2c45888b710a2 0x57416782cd058a))) (q (q (w 0x9fc516889d05ee 0xc13d88af1142 0x126c42840078016 0x3e30082cd061a) (w 0x4609385df0055 0x1b1445b843f001d 0x22c429f86cd116a 0x9fc44e80070da6)) (q (w 0x141200dc00304f6 0xae310802989d2 0xdf42b5856d1152 0x17dc112846d1156) (w 0x228c3f7840b0786 0x7402c8057003e 0x2144063849b0252 0x228406b80eb14b2)))) (q (q (q (w 0xbe29f86010c5a 0x260c4fc8443001d 0xbc09181270172 0x14fc00d88a508ae) (w 0x1b1445a88b1116e 0x1c35786cd0da6 0x228413f8a2d113a 0x1a3a003c00304f6)) (q (w 0x3c0f488b503ea 0x22bc17b82c50596 0x1b3400788b48037 0x17c42f4843f0036) (w 0x260a007c647116e 0x48c09388a30172 0x228400d826b0886 0x191c45b85f10bd2))) (q (q (w 0x89422180828037 0x25e44c187ef13f2 0x48c09380b90086 0x1b4c45a88b1005e) (w 0x115c00d86af0d9a 0x22ac299800f114a 0x1c323864b116e 0x228413f8a2d113a)) (q (w 0x1e005800304f6 0x17403783d315a5 0x7241c6820f0676 0x127c25281e916fe) (w 0xb1416580110066 0x177c1368231059a 0x11440798123024e 0x1c453800b8c9a)))))) (q (q (q (q (q (w 0x227451688a1115e 0x1e001827b04fe 0x23a44b1839112e5 0x1c00188b304ee) (w 0x18440598b44801f 0x7740f182c28037 0x26044de801a805f 0x2b0c235403587ba)) (q (w 0xf544c184e109be 0x212c01a843d123e 0x6544838963051e 0xfbc07280d70826) (w 0x219c24d86310d32 0x28a201bc67901d6 0x11ec425403992c6 0x25b43598039008b))) (q (q (w 0x219c4598611006e 0x212a01bc29301d6 0xdc21d80351452 0x9dc4748963001e) (w 0x18c406b80031166 0x1c07588670936 0xc944c185c2801f 0x109421d891f060a)) (q (w 0x1df41fe84110802 0x1c2c3ef87c30eda 0xe3405986610e0e 0x1234244847f1096) (w 0x258c4b0869308da 0x18444478905120e 0x29ac48f403587ba 0x107c018884b0876)))) (q (q (q (w 0x1f0c388877d0cc2 0x25f43f487e30ea2 0x200c01a89730d66 0x7a40f5822d03ea) (w 0x57416282cb12da 0x18c424d800f05ee 0x223c482896312c2 0x22cc13b88e9032a)) (q (w 0x219c07280d70006 0x241c52c801301d6 0x23a436383dd000e 0x1c00188b304ee) (w 0x1b340448972801f 0x11201ac6c512ea 0xc421d891f14d6 0x35c0ca8035083e))) (q (q (w 0x1abc1ee8611120e 0x126c31886cd12e6 0x3ac43386c512ea 0x1f7c3b68410806b) (w 0xc40b0877908da 0x29ac094891f0032 0x3bc5318a5901ae 0x1f44c04031920e)) (q (w 0x92c42580310876 0x126c01a82930542 0x1b144b989750c62 0x184400786af0d9a) (w 0x22cc13b88e9032a 0x3ac43380d70006 0x7fc0f4400f800e 0xbac018c5c9058a))))) (q (q (q (q (w 0x258c1e584df075e 0xbc459827711d2 0xac4a6402f8006 0x163c2b5856d12ae) (w 0x8941e18b5706fa 0xbc0ae402b8a82 0x22cc13b88e912c6 0xac4b686d30006)) (q (w 0x9dc47486310936 0xc45989730c16 0x120c23e838d0d8e 0x102c2368485090e) (w 0x15c00f891f1006 0x31c094801d00b2 0x219c007893108ae 0x241c4b180eb14b2))) (q (q (w 0x22cc13b88e9032a 0x1e1a007c0070006 0x25b428b83d907aa 0x7a44d181ff0d66) (w 0xb3416282eb10ce 0xfbc23c826d084e 0x182c153884b0526 0x258c165802312e6)) (q (w 0x93200ec1951166 0x1c2c39b86610346 0x1d643ae87c30f1a 0xcac2a289568057) (w 0xc1418f835d0a02 0x138420483b707a2 0xc2017c91f120e 0xc61e584df075e)))) (q (q (q (w 0x19c0b3828716f1 0x9340e8808f011a 0x1d1c3f187370d4e 0xac3e1878d0dde) (w 0xbc4ab87590eba 0xc7c280852b0a8a 0x12c41db83d108c6 0x28cc26d84e10812)) (q (w 0x241448389610062 0x18c434c8413111e 0x25cc333860b0526 0x219c0bd849b0046) (w 0x23a44b182a71096 0xae00188b304ee 0x24c405c801104d9 0x241c091801d006b))) (q (q (w 0x9dc4748195001e 0x7600380031166 0x13a428f858d0d4d 0xc9419589570a8a) (w 0xf74318849b0836 0xe61668866806f 0x1f4c3bd87e1006e 0x1acc4a6876f12da)) (q (w 0xf7405981f3168a 0x115c4d989311612 0x182c333801d0876 0xa9c011884b12e6) (w 0x23a416589630526 0x1c00188b304ee 0x54c0318660803b 0xde0bd87050e16)))))))) (q (q (q (q (q (q (q (w 0xc144a6854906dd 0x1dc40ec8401034a 0x2d32022c6110e32 0x50c03d808f0782) (w 0x1c2c01b816b02da 0xdba01bc17b0dde 0x114200852b060a 0x822022c6110ee2)) (q (w 0x59c0338b4d0b2e 0x12e0bd814f02a6 0x29e2026c66d08c9 0x15244a6830f0616) (w 0x24144b0830506de 0x13a44a64051911e 0x76429585390a3e 0x10043b787d30e2e))) (q (q (w 0x12c124804d00a2 0x1cbc3c4803701be 0xebc02287c30e0a 0xcdc1e481b509be) (w 0xe8c02e826d084e 0x18441ee8009013a 0x24c406a884b071a 0x1214246848908fe)) (q (w 0x241c4b0869308da 0x25b410b888f120a 0xb34433849b02ba 0x8b440181f503d6) (w 0x258c16582c503d2 0x2a42ef801d05ee 0x65409380430246 0xc459827711d2)))) (q (q (q (w 0x122a01bc00f000e 0x29ac3c340458c16 0x8b448380451096 0xbdc16582c503d2) (w 0x5744b686b3001e 0x219c01b897312c6 0x23a40ca801d059a 0x1c00188b304ee)) (q (w 0x3c4838123006a 0x22cc13b88e9032a 0xa201bc0070006 0xc1c4ab894d0c36) (w 0xd841b1832b060a 0x10443b787d30eae 0x11b4246884b0166 0x179a014c6110d26))) (q (q (w 0x1e3c39e84e7048a 0x37400086d90f16 0x107c19683070612 0x1ed43be836106c6) (w 0x1f7c3e987c30eaa 0x163c3ee87e10fc6 0x199c3598b570d46 0x18441ee802912e6)) (q (w 0x24c42a0804f0786 0xdc21d84571366 0x126c11681f51006 0x265c4b6886703d2) (w 0x57410b82cd058a 0x2584318801d05ee 0xb2c447890512c6 0x22cc13b88e9032a))))) (q (q (q (q (w 0x23a436380070006 0x1c00188b304ee 0x212c0dc8a628003 0x241c0938123008a) (w 0x48c1668867006a 0x17200ec6af120e 0x4840b0801900da 0xcac4ab816f14c6)) (q (w 0x1f8c3e1877d0836 0xb1416586a303d2 0x241c4b1849b05da 0x25cc33386af032a) (w 0x1b144ba86310d9a 0x131c4d9845d0876 0xe422b893107ba 0x26cc4988b091096))) (q (q (w 0x25d4333801d08ae 0x1abc36686c512e6 0x23a40ca800f0002 0x1c00188b304ee) (w 0x4a400f840e8003 0x762fa85e9018e 0x1acc4b6842d07c5 0x219c0f489a303fe)) (q (w 0x11e416682c505d6 0x212c06a89730012 0x258c14982a70046 0x18441f782cb12ea) (w 0xdac48f40099166 0x25341e185010a0a 0x1a3c4b9836716ae 0x126c11681f51006)))) (q (q (q (w 0x7a44cb85310b1e 0xb34162896d10ce 0x258c17b815d042e 0x734033808e803f) (w 0x1e94353850f16f2 0x1f0c3c686ef0fc6 0xbc23187590eba 0x28cc1c685e30472)) (q (w 0xc401583b707a2 0x2414483896107c6 0x8c4b98667111e 0x255c48f832b0a6a) (w 0x219c0bd89750936 0x23a44b182a71096 0xa600188b304ee 0xae11283c316ad))) (q (q (w 0x7fc014896d0b1e 0x7a424d81eb03ee 0xb14175853510ce 0x260c401891f059a) (w 0x25cc49880b912f2 0xb2c00f80230012 0x17c42f4890712c6 0x25d431385f50be6)) (q (w 0x432589570c8e 0x10c09180a90bbe 0x23a40ca800f024e 0x1c00188b304ee) (w 0x10f4195841a8013 0x1144258a6b123e 0x7e24d890707ba 0x260c401802b123d)))))) (q (q (q (q (q (w 0x7c49880b912f2 0x1f8c24d87c30efa 0x163c16686a110ce 0x25cc4b686670a62) (w 0x2435786cd0da6 0x241c0078123024e 0x22cc13b88e9032a 0x191c4ba86270006)) (q (w 0x1c000864b12ae 0x106c24d80388013 0x6c3b787d30ef6 0xa9c011884b12e6) (w 0x3e1ee832b12c6 0x7a44cb81f50a01 0xbdc0ae82c50abe 0x17a44b182cb001e))) (q (q (w 0x191c4ba86270be6 0x29d2007c64b12ae 0x1a8443387e30936 0x25b4333858f059a) (w 0x1abc36686d312e6 0xf742e8894d001e 0x24c429a832b0c22 0x10ec22b845d1366)) (q (w 0x192c4ba89570012 0x65400086270c8e 0xc459827711d2 0x2c4a04001800e) (w 0x9dc47481950002 0xc4b189071166 0x15b40854001800e 0xcac52040078d7a)))) (q (q (q (w 0x26451843d0c6a 0x13c00486fd1155 0x1c45885571146 0x229414e822108f2) (w 0x20d43f789ff1152 0x17fc3318003113a 0x190432e86170c2a 0x239c37e88e08017)) (q (w 0x237c0e882250ed6 0x4ec41c87f311d6 0x35c005827715b6 0x6540c9818f02ee) (w 0x185430985ff0cc6 0x117c320865d0c2e 0x894473400f8002 0x6e13b813b0fe6))) (q (q (w 0x3c21386fd0016 0x117c001865d0c2e 0x63c0bb80010c82 0x2bea005c1950326) (w 0xa743188667014a 0x20d445a88b7010e 0x1b3c00d889d10a2 0x2c35786c10d92)) (q (w 0x61c0c78193032a 0x2e000800302ee 0x2421e81d3130d 0x155c45588a30c6a) (w 0xc454852b0dfa 0x11e4003400f87ba 0x20d4003c17d053a 0x198c2ff855b08c2))))) (q (q (q (q (w 0x22a430988b51142 0x197430b88a50c2a 0x88c000845f0c82 0x2b7a00dc0031162) (w 0xb7403584ab0116 0x22dc3f784df010a 0x195c0208357076e 0x153c4518aa9087a)) (q (w 0x88c35e856d0036 0x2964428800f1162 0x2c06b80eb01de 0x2284331852b0bfe) (w 0x22a430988b5115e 0x185c45283dd0c2a 0x422f86410cba 0x1b8c344400f8006))) (q (q (w 0xca414e84790eea 0x228c41a86bd0ada 0x1bf42a78a631162 0x9b421380a90066) (w 0x22940078123024e 0x227445088b51152 0x17fc331800b0006 0x197430b86150c26)) (q (w 0x3e000845f0c82 0x155c47080db11b1 0x6e13b852b0dfa 0xf5c46c843d03e5) (w 0x8441c809b0542 0xf7402b8129017e 0xa615081f2803f 0x298c46c8839087a)))) (q (q (q (w 0x49c136803300b6 0x1fcc00f8a590246 0x85c00d88e7044a 0x235c47588df07ba) (w 0x3c13b8adb0276 0x184c2ff86630016 0x190432e86170c2a 0x2aa007c00108be)) (q (w 0x22c437e85570012 0x20d423c89a30d66 0x229445b88511472 0x198c00188af116a) (w 0x185c30a86130bfe 0x75422f86410cba 0xbdc14982cd059e 0x4173813b042e))) (q (q (w 0x256200dc00b001e 0x8ea00fc92104c6 0x155c00f80ab00d2 0x14ac22f85ad0dfa) (w 0x18d42d9823a803f 0xec016803d0642 0xc1a5854f02b2 0x197430b86150c26)) (q (w 0x73422f86630a56 0x4ec10b82f70526 0x16dc27a402b85ce 0x1e343ab879906c6) (w 0xffc3b787750fa6 0x10f4183884d0166 0x253c4b789211472 0xb61ee821712ce))))))) (q (q (q (q (q (q (w 0x28e421e81f31091 0xa4c4af891d1296 0x20f2017c3dd05ee 0x216451c86b3008a) (w 0xb34167891b1246 0x7cc08489508063 0x1acc01340358166 0x213c42180378cce)) (q (w 0x25ac01b89488073 0x10f401a80391472 0xac016802f0062 0x17fc2f783dd003e) (w 0x190432e86150c26 0x75422f86630a56 0xbdc14982cf03a2 0x4173813b042e))) (q (q (w 0x6e00d800b001e 0x4c33087510e21 0x35c52c87f90f4e 0x109c49483d900ea) (w 0x16b437e83e3028a 0x24b447a86630a56 0x249c43f88f31256 0x185c49a849b0c2a)) (q (w 0x4e22f86410cba 0x1acc2b68a6112f9 0x7ac0ff8013125e 0x18c424d8667107e) (w 0x216c4938a3903d2 0x6c4968933126a 0xb3c16682c50526 0x4ec10b81cd05ee)))) (q (q (q (w 0x185c00782e70596 0x19742ff86130c2a 0x4320845f0006 0x60c174400f8016) (w 0x1f4c02d874b0fde 0x21443e880eb1362 0xa7423c808100e6 0x228422f8461106a)) (q (w 0x3ac09140138c12 0x42404080a910a2 0x18241ee829d08f2 0x3ac02088508037) (w 0x15b432b402d81ae 0x150430488a91552 0x20c455402f9146 0x1fbc1e1802f0b6a))) (q (q (w 0x49c05a804312f2 0x6c41a802d0246 0x4c451843d0a82 0x22d445b88b10446) (w 0x117c001889d1142 0x1b0436886af0016 0x400786cf0d92 0x8452c401387ba)) (q (w 0xf5c09381290136 0xa5c0a6401b80b6 0x86333802705e2 0x48c09380b512f1) (w 0x16d4470805501ae 0x2c2441c802111be 0x1fcc00d88d9087a 0x199c10d8225043e))))) (q (q (q (q (w 0x85c0e881d7039a 0x238c47588ed11ce 0x4ec46b887511aa 0x117c1ee801304ee) (w 0x1b0436886af0016 0x400786cf0d92 0x22ac1f088a88027 0x14ac00181070aaa)) (q (w 0xb605c89788043 0x1fbc07589b10246 0x170400683c310a2 0x3645087ab0fc2) (w 0x4a40b0801914b1 0x11b441a80c30246 0x1a0c3408293053a 0x15b400687d30fa2))) (q (q (w 0x199c45288a10c0e 0x2d5c02b8af8801b 0x2144063849b0252 0x18c445080eb14b2) (w 0x26540c180a48033 0x2e44bc829d0fde 0x6409181270186 0x22a42da88ab0b1e)) (q (w 0x14ac01088a3001a 0x116431886670446 0x229445b88b10c2e 0xc44e88a1116a) (w 0x1abc005864108be 0x1b3c36486c10da2 0x360098001001e 0x39452c86e90125)))) (q (q (q (w 0x49a00cc8d701de 0x64010c123005a 0x8943f9801b11b2 0x23b447382170cce) (w 0x2b6c09d88d711d6 0x1b3c009800d04ee 0x1abc36886c10d92 0x422f800b001e)) (q (w 0x17bc37887388017 0x117c1308a0f0cc6 0x1464213400d8c82 0x17bc51d83e50cbe) (w 0x190422f84370866 0x17fc003400f81e6 0x2abc41a88a51152 0x28c5bf85b50a36))) (q (q (w 0xcc0e480b50172 0x1c4c136820d0022 0x130c4288123024e 0x22c400782230952) (w 0x1b0436486cf116a 0x22bc45380f3001a 0x117c001889d1142 0x1e00580010c82)) (q (w 0x16d4150802711bd 0x2e40e4883915b6 0x14c10688d9016a 0x1fcc136801b12f2) (w 0x48c0938667044a 0x130c47688eb11ce 0x1abc36086c90d9e 0x3c10b81d103ae)))))) (q (q (q (q (q (w 0x4ec46b80f3001a 0xc003827715b2 0x2c000864108be 0x9c00d8912800f) (w 0x199c11286b30ff6 0xa4c00f8945127e 0xbdc49b8925059e 0x185c453894311f2)) (q (w 0x17bc2ff86130c2a 0x3410b81d103ae 0x1b4409d865d0cc6 0x2c00382e7032a) (w 0xc000845f0c82 0x22cc13a889a8003 0x9ec13788ce800f 0x13b445b4007800e))) (q (q (w 0x1ec432e863b0946 0x1d445287a30c2e 0x228c19980090656 0x1bf42ab85511156) (w 0x1b4433188af1142 0x18e40038271113a 0x8a005c0031136 0xf5c0ac80990422)) (q (w 0x198c17b854f00b6 0x152006c45f0da2 0x214445b88ab01c2 0x197416382c90c7a) (w 0x1b444578613056e 0x11e419586ea801f 0x6142da88351156 0x199c01388511152)))) (q (q (q (w 0xa4c45786b307ea 0x4621e863905ee 0x11e42b6847307f1 0x185441a83331552) (w 0x18ec164865d056a 0x22d43048011048e 0x34451843d001e 0x74445783ef07ba)) (q (w 0x2274368821705ee 0x2c45882250fde 0x28b40ea81d7039a 0x226c138813b08be) (w 0x3e0018001000e 0x137c04c83b11465 0x4602d83d709c2 0x2c8442880e90041))) (q (q (w 0xcac28887a30f62 0x22ac2c780111146 0x18ec31e801d116e 0x3c45286170cba) (w 0x2c45882250fde 0x22bc450845f0c72 0x75c0ea8217145a 0x2274368813b039a)) (q (w 0x4003889b04e2 0x1a4451400b8006 0x198c37e85571156 0x117c001889d0da2) (w 0x10bc28a86ac801f 0x156c01b8247094e 0x8943f7800d1146 0xccc452800f1162))))) (q (q (q (q (w 0x17bc15c86150c2e 0x229c4d6863f0bd6 0xbdc33182930016 0x85c0e881d70da2) (w 0x9c409d8a2d113a 0x1c22f88af1136 0x103a005c0030002 0xc1446988d1027a)) (q (w 0x17d431d866b0cde 0x185c3c8865d152a 0x36c3ce88c10fbe 0x22f431a832b00ea) (w 0x231c2728557117e 0x1544199860f0dfa 0x9bc45c86d10cc6 0x3e001800704ee))) (q (q (w 0x283c03486171181 0x22fc00788c30c7e 0x75c37e8557118e 0x4ec10b82f7039a) (w 0x22e43688663032a 0x1c22f827704de 0xad4164400f8006 0x7cc01b8837048e)) (q (w 0x1c15c86150666 0x9bc46582771172 0x92009c6110526 0x1dfc208841b08da) (w 0x1f7c3d880a90eda 0x35c3ce87a30246 0x163c19580550a22 0x18ec31e88d3118e)))) (q (q (q (w 0x10f4009865d0c4e 0xf74308800d117e 0x744465845f07de 0x85c17b81cd03ae) (w 0x1fc445c81950da2 0x4ec00788cd044a 0x4001800704ee 0x1a32009c00b04de)) (q (w 0x185c2428b3709f2 0x1acc33386a08033 0x1f0c3f1801911a2 0x163c19585110f42) (w 0x18f446988c70ab6 0x22fc2f886270c76 0x230430b80110cba 0x75c46588bd0026))) (q (q (w 0x85c22f8663039a 0x1fc445c86d1032a 0x4ec00788cd044a 0x4001800704ee) (w 0x20da008c00b04de 0x1ec4164869d056a 0x13d401b8797048e 0x23040068aab117e)) (q (w 0x185430b83331532 0x230c50785ff0572 0x233411287f10022 0x1b4417b8293001e) (w 0x85c0e881d7032a 0x9bc09d88b91196 0x4003800b04ee 0xa0445940018006))))))))) (q (q (q (q (q (w 0x9e441540079022 0x27d2003c00704f6 0x24455400b88b6 0x27fc32d85270aa2) (w 0x1dbc00588a3166a 0x43445886f90fa6 0x20d405880d9044a 0x65c0c888510fde)) (q (w 0x1240ea81770316 0x190413e889d0da2 0x110400182731136 0x3645c488b48013) (w 0x8c17c8ae10936 0xb2c45588b710a2 0x28e40ad82cf059a 0x9cc44d88af05ee))) (q (q (w 0x1b4402481cd042e 0x1c408827d113a 0x229400480030002 0x9cc44d864106da) (w 0x204413e889d0da2 0x260018001000e 0x35c52083250869 0x22ac224807105f2)) (q (w 0x2c37e88a31552 0x20d405882251162 0x65c0c888510fde 0x75c0e881d50316) (w 0x19041b688a50092 0x227436882731136 0xc454844f04fa 0x22ac17c85b2801b)))) (q (q (q (w 0x22742ab854f1162 0x10d401f81c8801f 0x22c406b86fd02e2 0x2aa401b844900e2) (w 0x2c4428800f1146 0xb2c1668293106a 0x22a400682f71472 0x18544ff88b70cc6)) (q (w 0x26b4167844f0bde 0xdb44528009114e 0x75c0e686d10c82 0x226c10b81d503a2) (w 0x9f41398049113a 0x40038811115e 0x36c41040098006 0x198c37e85511046))) (q (q (w 0x2074308801503ae 0x9bc409864106da 0x2054368800b1036 0x4001800704ee) (w 0x196a006c00904f2 0x10f400a81cd002e 0xdb440e800b1036 0x1b4413788130c82)) (q (w 0xc0038277102a 0x3e000800904f2 0x185441680291041 0x206c21e800f0c26) (w 0x64403f88090016 0xf743088015032e 0x204c320836d103a 0x9dc40a86d104de))))) (q (q (q (q (w 0x2413c8003000e 0x7cc41040118002 0x3c40d843b0c2a 0x1acc414800b001a) (w 0x202c011882d008a 0xb2c1498809105e 0xbdc51c82cf059a 0x85c41383dd0022)) (q (w 0xdb440e8611002a 0x1b4413788130c82 0xc0038277102a 0x36004800104f2) (w 0x139434e85af1529 0x1bf440d8823060e 0x1fc404800b8016 0x184436881970322))) (q (q (w 0x2e308800a801f 0x206c2a780471045 0x20240058829006e 0x3c17b8a390526) (w 0xb3c4168821105e 0x283c33186130c2a 0x2074006881f089e 0x75c0e6864106da)) (q (w 0x204c368821703a2 0x9bc40a8015104e 0x1c004827704f2 0x21f2000c0030002) (w 0x7c446802b006e 0xa4c4408895110e 0x17bc2ff86130c2a 0xbdc442836d1132)))) (q (w 0x190416786630cba 0x85c0e881d7000a 0x21cc22f81950da2 0x224443b8015101e) (w 0x9ec13b827904de 0x1800110de 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h20 h28 h89 h95 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s118094 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3914,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,Z2142,(R u57 Z2947 57)⟩,⟨⟨Z332,Z3996,Z332,Z332⟩,(R u28 (R u20 Z1414 20) 28),(R u112 Z2359 112),Z3179⟩,⟨⟨Z561,Z4095,Z561,Z561⟩,(R u101 (R u65 Z1703 65) 101),Z2589,Z3439⟩,⟨Z785,(R u101 Z1892 101),Z2794,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3932,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1199 20),Z2194,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z434 65),Z4037,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1519,(R u112 Z2411 112),(R Z3233 u31 31)⟩,⟨⟨(R Z612 u92 92),Z4112,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1762,Z2642,Z3517⟩,⟨(R u20 Z896 20),Z1957,Z2842,Z3787⟩⟩,⟨⟨⟨Z139,Z3951,Z139,Z139⟩,Z1256,Z2227,(R u121 Z3029 121)⟩,⟨⟨Z497,Z4054,Z497,Z497⟩,Z1550,(R u112 Z2470 112),(R u112 Z3296 112)⟩,⟨⟨Z678,Z4130,Z678,Z678⟩,Z1812,(R u20 Z2666 20),Z3579⟩,⟨Z980,Z2027,Z2885,Z3860⟩⟩,⟨⟨⟨Z247,Z3974,Z247,Z247⟩,Z1341,Z2269,(R Z3103 u92 92)⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,(R u95 Z1600 95),(R u112 Z2487 112),Z3335⟩,⟨⟨Z723,Z4156,Z723,Z723⟩,Z1843,(R Z2699 u84 84),Z3663⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),(R u57 Z2926 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1154 u31 31),Z2164,(R u57 Z2952 57)⟩,⟨⟨(R Z348 u69 69),Z4004,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u95 (R u85 Z1475 85) 95),(R u112 Z2369 112),Z3184⟩,⟨⟨(R u28 Z579 28),Z4099,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1727,Z2606,Z3462⟩,⟨(R u112 Z812 112),(R u101 Z1898 101),Z2802,Z3737⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3936,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1217,Z2205,(R u57 Z3000 57)⟩,⟨⟨Z459,Z4042,Z459,Z459⟩,Z1530,(R u112 Z2415 112),(R u95 Z3247 95)⟩,⟨⟨(R Z617 u92 92),Z4117,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1771,Z2646,Z3525⟩,⟨Z926,(R u101 Z1995 101),Z2856,Z3826⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3957,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u28 Z1299 28),Z2238,(R u121 Z3039 121)⟩,⟨⟨Z501,Z4059,Z501,Z501⟩,(R u95 Z1583 95),(R u112 Z2474 112),(R u112 Z3302 112)⟩,⟨⟨Z684,Z4143,Z684,Z684⟩,Z1817,Z2676,Z3614⟩,⟨(R Z985 u84 84),(R u112 Z2042 112),Z2909,Z3864⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3979,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u95 Z1385 95),(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨⟨Z543,Z4076,Z543,Z543⟩,(R Z1630 u31 31),(R u121 Z2516 121),Z3341⟩,⟨⟨Z737,Z4160,Z737,Z737⟩,Z1856,(R u101 (R u85 Z2746 85) 101),Z3689⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2102 121),(R u121 Z2930 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u95 (R u85 Z1169 85) 95),Z2169,(R u57 Z2956 57)⟩,⟨⟨Z400,Z4012,Z400,Z400⟩,(R u95 (R u85 Z1488 85) 95),Z2382,Z3207⟩,⟨⟨Z593,Z4103,Z593,Z593⟩,Z1735,Z2619,Z3467⟩,⟨(R u112 Z819 112),(R u37 Z1911 37),Z2812,Z3775⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3940,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1228,Z2218,(R u57 Z3011 57)⟩,⟨⟨Z475,Z4046,Z475,Z475⟩,Z1538,Z2434,Z3265⟩,⟨⟨Z630,Z4121,Z630,Z630⟩,Z1782,(R u20 Z2654 20),Z3560⟩,⟨(R Z932 u84 84),(R u101 Z1999 101),Z2862,Z3830⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3964,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1332,(R u112 Z2256 112),Z3073⟩,⟨⟨Z507,Z4063,Z507,Z507⟩,(R u95 Z1587 95),(R u112 Z2478 112),(R u112 Z3309 112)⟩,⟨⟨Z696,Z4147,Z696,Z696⟩,Z1823,Z2684,Z3620⟩,⟨(R u28 (R u20 Z1000 20) 28),(R u112 Z2051 112),(R u57 Z2916 57),Z3874⟩⟩,⟨⟨⟨Z293,Z3985,Z293,Z293⟩,(R u28 (R u20 Z1399 20) 28),Z2336,(R u121 Z3132 121)⟩,⟨⟨Z547,Z4080,Z547,Z547⟩,(R u95 Z1641 95),Z2563,Z3403⟩,⟨⟨(R u95 Z756 95),Z4164,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1866,Z2766,Z3710⟩,⟨(R u85 Z1104 85),Z2121,(R u121 Z2935 121),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3927,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1188 20),Z2185,(R u121 Z2976 121)⟩,⟨⟨Z404,Z4016,Z404,Z404⟩,Z1510,Z2400,Z3211⟩,⟨⟨Z600,Z4108,Z600,Z600⟩,Z1755,Z2630,Z3510⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),Z2823,Z3782⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3946,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1242 57),Z2222,(R u57 Z3015 57)⟩,⟨⟨Z489,Z4050,Z489,Z489⟩,Z1542,(R u112 Z2466 112),Z3273⟩,⟨⟨(R Z669 u69 69),Z4126,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1798,(R u20 Z2660 20),Z3572⟩,⟨(R u20 Z945 20),Z2017,Z2880,Z3840⟩⟩,⟨⟨⟨Z182,Z3969,Z182,Z182⟩,(R (R Z1336 u89 89) u92 92),Z2265,Z3092⟩,⟨⟨Z519,Z4067,Z519,Z519⟩,(R u95 Z1592 95),(R u112 Z2483 112),Z3325⟩,⟨⟨Z716,Z4152,Z716,Z716⟩,Z1839,(R Z2695 u84 84),Z3654⟩,⟨(R u20 Z1012 20),(R u112 Z2057 112),(R u57 Z2921 57),Z3878⟩⟩,⟨⟨⟨Z305,Z3991,Z305,Z305⟩,(R u28 (R u20 Z1408 20) 28),Z2348,Z3158⟩,⟨⟨Z555,Z4084,Z555,Z555⟩,(R u37 (R u1 Z1672 1) 37),Z2579,Z3433⟩,⟨Z778,Z1870,Z2771,Z3716⟩,⟨(R u85 Z1108 85),Z2138,(R u121 Z2940 121),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3915,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,Z2143,(R u57 Z2948 57)⟩,⟨⟨Z333,Z3997,Z333,Z333⟩,(R u28 Z1417 28),(R u112 Z2366 112),Z3180⟩,⟨⟨Z564,Z4096,Z564,Z564⟩,(R u101 (R u65 Z1704 65) 101),Z2591,Z3451⟩,⟨Z791,(R u101 Z1894 101),Z2795,Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3933,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1200 20),Z2195,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z441 65),Z4038,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1520,(R u112 Z2412 112),(R Z3234 u31 31)⟩,⟨⟨(R Z614 u92 92),Z4113,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1763,Z2643,Z3519⟩,⟨(R u20 Z897 20),Z1958,Z2850,Z3789⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,Z1288,Z2231,(R u121 Z3036 121)⟩,⟨⟨Z498,Z4055,Z498,Z498⟩,Z1551,(R u112 Z2471 112),(R u112 Z3298 112)⟩,⟨⟨Z679,Z4131,Z679,Z679⟩,Z1813,(R u20 Z2667 20),Z3582⟩,⟨Z982,Z2030,Z2886,Z3861⟩⟩,⟨⟨⟨Z258,Z3976,Z258,Z258⟩,(R u28 Z1344 28),Z2276,(R Z3104 u92 92)⟩,⟨⟨Z539,Z4073,Z539,Z539⟩,(R u95 Z1603 95),Z2488,Z3337⟩,⟨⟨Z724,Z4157,Z724,Z724⟩,Z1844,(R u101 (R u85 Z2736 85) 101),Z3665⟩,⟨(R u85 Z1066 85),(R u57 Z2080 57),(R u57 Z2927 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u95 (R u85 Z1157 85) 95),Z2165,(R u57 Z2953 57)⟩,⟨⟨(R Z352 u69 69),Z4009,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1481 85),(R u112 Z2370 112),Z3204⟩,⟨⟨(R u28 Z585 28),Z4100,(R u28 Z585 28),(R u28 Z585 28)⟩,Z1729,Z2615,Z3463⟩,⟨(R u112 Z813 112),(R u101 Z1901 101),Z2804,Z3756⟩⟩,⟨⟨⟨Z87,Z3937,Z87,Z87⟩,Z1218,Z2207,(R u57 Z3001 57)⟩,⟨⟨Z465,Z4043,Z465,Z465⟩,Z1532,(R u112 Z2416 112),(R u95 Z3257 95)⟩,⟨⟨Z619,Z4118,Z619,Z619⟩,Z1773,Z2647,Z3527⟩,⟨Z927,(R u101 Z1996 101),Z2858,Z3827⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3958,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u28 Z1300 28),(R u112 Z2250 112),(R u121 Z3040 121)⟩,⟨⟨Z502,Z4060,Z502,Z502⟩,(R u95 Z1584 95),(R u112 Z2475 112),(R u112 Z3304 112)⟩,⟨⟨Z692,Z4144,Z692,Z692⟩,Z1818,Z2678,Z3615⟩,⟨(R u28 (R u20 Z991 20) 28),(R u112 Z2045 112),Z2910,Z3866⟩⟩,⟨⟨⟨Z285,Z3980,Z285,Z285⟩,(R u95 Z1386 95),Z2325,(R u57 Z3112 57)⟩,⟨⟨Z544,Z4077,Z544,Z544⟩,(R u95 Z1634 95),Z2537,Z3372⟩,⟨⟨(R Z747 u31 31),Z4161,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1860,Z2753,Z3690⟩,⟨Z1076,(R u121 Z2106 121),(R u121 Z2931 121),Z3895⟩⟩⟩,⟨⟨⟨⟨Z35,Z3924,Z35,Z35⟩,(R u95 (R u85 Z1170 85) 95),Z2170,(R u121 Z2973 121)⟩,⟨⟨Z401,Z4013,Z401,Z401⟩,Z1500,Z2394,Z3208⟩,⟨⟨Z595,Z4104,Z595,Z595⟩,Z1750,Z2624,Z3500⟩,⟨(R u112 Z821 112),(R u101 Z1932 101),Z2813,Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1229 u84 84),Z2219,(R u57 Z3012 57)⟩,⟨⟨Z478,Z4047,Z478,Z478⟩,Z1539,(R u112 Z2462 112),Z3266⟩,⟨⟨Z645,Z4122,Z645,Z645⟩,Z1785,(R u20 Z2656 20),Z3563⟩,⟨(R Z933 u84 84),(R u101 Z2000 101),Z2867,Z3833⟩⟩,⟨⟨⟨Z172,Z3965,Z172,Z172⟩,Z1333,(R u112 Z2260 112),Z3083⟩,⟨⟨Z509,Z4064,Z509,Z509⟩,(R u95 Z1588 95),(R u112 Z2479 112),(R u112 Z3310 112)⟩,⟨⟨Z697,Z4149,Z697,Z697⟩,Z1825,Z2685,Z3633⟩,⟨(R u28 (R u20 Z1003 20) 28),(R u112 Z2052 112),(R u57 Z2917 57),Z3875⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3986,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u28 (R u20 Z1402 20) 28),Z2339,(R u121 Z3138 121)⟩,⟨⟨Z548,Z4081,Z548,Z548⟩,(R u95 Z1642 95),Z2565,Z3407⟩,⟨⟨(R u95 Z764 95),Z4165,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1867,Z2767,Z3712⟩,⟨(R u85 Z1105 85),Z2128,(R u121 Z2936 121),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3928,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z1189 20),Z2191,(R u121 Z2977 121)⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,Z1513,Z2401,Z3213⟩,⟨⟨Z602,Z4109,Z602,Z602⟩,Z1759,Z2636,Z3512⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),Z2824,Z3783⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3948,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1245 57),Z2223,(R u121 Z3026 121)⟩,⟨⟨Z491,Z4051,Z491,Z491⟩,Z1543,(R u112 Z2467 112),Z3275⟩,⟨⟨(R Z670 u69 69),Z4127,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1799,(R u20 Z2662 20),Z3575⟩,⟨(R u20 Z946 20),Z2018,Z2881,Z3854⟩⟩,⟨⟨⟨Z185,Z3970,Z185,Z185⟩,(R (R Z1337 u89 89) u92 92),(R u112 Z2266 112),(R Z3100 u92 92)⟩,⟨⟨Z524,Z4068,Z524,Z524⟩,(R u95 Z1596 95),(R u112 Z2484 112),Z3328⟩,⟨⟨Z718,Z4153,Z718,Z718⟩,Z1840,(R Z2696 u84 84),Z3656⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2064,(R u57 Z2923 57),Z3879⟩⟩,⟨⟨⟨Z308,Z3993,Z308,Z308⟩,(R u28 (R u20 Z1409 20) 28),Z2349,Z3160⟩,⟨⟨Z557,Z4088,Z557,Z557⟩,(R u37 (R u1 Z1678 1) 37),Z2580,Z3434⟩,⟨Z779,(R u37 (R Z1888 u5 5) 37),Z2790,Z3718⟩,⟨(R u85 Z1109 85),Z2139,(R u121 Z2942 121),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1132 21),Z2152,(R u57 Z2949 57)⟩,⟨⟨Z334,Z3998,Z334,Z334⟩,Z1447,(R u112 Z2367 112),Z3181⟩,⟨⟨Z565,Z4097,Z565,Z565⟩,Z1712,Z2592,Z3454⟩,⟨Z806,(R u101 Z1895 101),Z2796,Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3934,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1201 20),Z2196,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z447 65),Z4039,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1527,(R u112 Z2413 112),(R Z3236 u31 31)⟩,⟨⟨(R Z615 u92 92),Z4114,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1765,Z2644,Z3521⟩,⟨(R u20 Z898 20),(R u37 Z1970 37),Z2854,Z3791⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3954,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u28 Z1290 28),Z2232,(R u121 Z3037 121)⟩,⟨⟨Z499,Z4057,Z499,Z499⟩,(R u95 Z1580 95),(R u112 Z2472 112),(R u112 Z3300 112)⟩,⟨⟨Z680,Z4132,Z680,Z680⟩,Z1814,Z2674,Z3589⟩,⟨(R Z983 u84 84),(R Z2032 u48 48),Z2892,Z3862⟩⟩,⟨⟨⟨Z261,Z3977,Z261,Z261⟩,(R Z1367 u31 31),Z2299,Z3105⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,(R u95 Z1605 95),(R u57 Z2490 57),Z3338⟩,⟨⟨Z731,Z4158,Z731,Z731⟩,Z1852,(R u101 (R u85 Z2742 85) 101),Z3668⟩,⟨(R u85 Z1068 85),(R u121 Z2093 121),(R u57 Z2928 57),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u95 (R u85 Z1166 85) 95),Z2166,(R u57 Z2954 57)⟩,⟨⟨Z378,Z4010,Z378,Z378⟩,(R u85 Z1482 85),(R u112 Z2371 112),Z3205⟩,⟨⟨Z587,Z4101,Z587,Z587⟩,Z1731,Z2616,Z3464⟩,⟨Z815,(R u101 (R Z1904 u69 69) 101),Z2806,Z3763⟩⟩,⟨⟨⟨Z88,Z3938,Z88,Z88⟩,Z1222,Z2214,(R u57 Z3002 57)⟩,⟨⟨Z466,Z4044,Z466,Z466⟩,Z1533,(R u112 Z2417 112),Z3258⟩,⟨⟨Z621,Z4119,Z621,Z621⟩,Z1774,(R u20 Z2651 20),Z3528⟩,⟨Z929,(R u101 Z1997 101),Z2859,Z3828⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3959,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1313,(R u112 Z2254 112),(R u121 Z3041 121)⟩,⟨⟨Z504,Z4061,Z504,Z504⟩,(R u95 Z1585 95),(R u112 Z2476 112),(R u112 Z3306 112)⟩,⟨⟨Z693,Z4145,Z693,Z693⟩,Z1819,Z2679,Z3616⟩,⟨(R u28 (R u20 Z994 20) 28),(R u112 Z2046 112),Z2911,Z3868⟩⟩,⟨⟨⟨Z287,Z3983,Z287,Z287⟩,(R (R Z1391 u89 89) u92 92),Z2329,(R u57 Z3117 57)⟩,⟨⟨Z545,Z4078,Z545,Z545⟩,(R u95 Z1636 95),Z2541,Z3392⟩,⟨⟨(R Z749 u31 31),Z4162,(R Z749 u31 31),(R Z749 u31 31)⟩,Z1861,Z2764,Z3707⟩,⟨Z1102,Z2112,(R u121 Z2932 121),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3925,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1171 85),Z2175,(R u121 Z2974 121)⟩,⟨⟨Z402,Z4014,Z402,Z402⟩,Z1506,Z2398,Z3209⟩,⟨⟨Z596,Z4106,Z596,Z596⟩,Z1751,Z2626,Z3508⟩,⟨(R u112 Z822 112),(R u101 Z1933 101),Z2814,Z3778⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1230 u84 84),Z2220,(R u57 Z3013 57)⟩,⟨⟨Z486,Z4048,Z486,Z486⟩,Z1540,(R u112 Z2464 112),Z3268⟩,⟨⟨(R Z665 u69 69),Z4123,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1796,(R u20 Z2657 20),Z3568⟩,⟨Z936,Z2009,Z2873,Z3835⟩⟩,⟨⟨⟨Z176,Z3966,Z176,Z176⟩,Z1334,(R u112 Z2261 112),Z3086⟩,⟨⟨Z510,Z4065,Z510,Z510⟩,(R u95 Z1589 95),(R u112 Z2481 112),Z3312⟩,⟨⟨Z705,Z4150,Z705,Z705⟩,Z1829,Z2687,Z3652⟩,⟨(R u28 (R u20 Z1006 20) 28),(R u112 Z2054 112),(R u57 Z2918 57),Z3876⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3987,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 (R u20 Z1403 20) 28),Z2346,(R u121 Z3143 121)⟩,⟨⟨Z550,Z4082,Z550,Z550⟩,Z1647,Z2567,Z3410⟩,⟨⟨Z772,Z4166,Z772,Z772⟩,Z1868,Z2768,Z3713⟩,⟨(R u85 Z1106 85),Z2132,(R u121 Z2937 121),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3929,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z1194 20),Z2192,(R u121 Z2978 121)⟩,⟨⟨Z406,Z4035,Z406,Z406⟩,Z1516,Z2402,Z3219⟩,⟨⟨Z604,Z4110,Z604,Z604⟩,Z1760,Z2639,Z3514⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),Z2837,Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1248 57),Z2225,(R u121 Z3027 121)⟩,⟨⟨Z495,Z4052,Z495,Z495⟩,Z1544,(R u112 Z2468 112),Z3279⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,Z1801,(R u20 Z2663 20),Z3577⟩,⟨Z962,Z2023,Z2882,Z3858⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3971,(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z1338 u89 89) u92 92),(R u112 Z2267 112),(R Z3101 u92 92)⟩,⟨⟨Z525,Z4069,Z525,Z525⟩,(R u95 Z1597 95),(R u112 Z2485 112),Z3329⟩,⟨⟨Z720,Z4154,Z720,Z720⟩,Z1841,(R Z2697 u84 84),Z3658⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),(R u57 Z2924 57),Z3880⟩⟩,⟨⟨⟨Z309,Z3994,Z309,Z309⟩,(R u28 (R u20 Z1411 20) 28),(R u112 Z2356 112),Z3172⟩,⟨⟨Z558,Z4090,Z558,Z558⟩,(R u101 (R u65 Z1692 65) 101),Z2583,Z3436⟩,⟨Z780,(R u101 Z1889 101),Z2791,Z3719⟩,⟨(R u85 Z1110 85),Z2140,(R u121 (R Z2945 u89 89) 121),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3917,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1145 21),Z2161,(R u57 Z2951 57)⟩,⟨⟨Z336,Z4002,Z336,Z336⟩,(R Z1470 u31 31),(R u112 Z2368 112),Z3183⟩,⟨⟨(R u28 Z568 28),Z4098,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1726,Z2594,Z3460⟩,⟨(R u112 Z810 112),(R u101 Z1896 101),Z2797,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1216,Z2201,Z2999⟩,⟨⟨(R Z455 u89 89),Z4040,(R Z455 u89 89),(R Z455 u89 89)⟩,Z1529,(R u112 Z2414 112),(R Z3237 u31 31)⟩,⟨⟨(R Z616 u92 92),Z4116,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1770,Z2645,Z3524⟩,⟨(R u20 Z899 20),(R u101 Z1985 101),Z2855,Z3792⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3956,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u28 Z1291 28),Z2237,(R u121 Z3038 121)⟩,⟨⟨Z500,Z4058,Z500,Z500⟩,(R u95 Z1582 95),(R u112 Z2473 112),Z3301⟩,⟨⟨Z681,Z4141,Z681,Z681⟩,Z1815,Z2675,Z3593⟩,⟨(R Z984 u84 84),(R Z2033 u48 48),Z2907,Z3863⟩⟩,⟨⟨⟨Z262,Z3978,Z262,Z262⟩,(R u95 Z1384 95),(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨⟨Z542,Z4075,Z542,Z542⟩,Z1606,Z2511,Z3339⟩,⟨⟨Z735,Z4159,Z735,Z735⟩,Z1854,(R u101 (R u85 Z2745 85) 101),Z3670⟩,⟨(R u85 Z1069 85),(R u121 Z2100 121),(R u57 Z2929 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1167 85),Z2167,(R u57 Z2955 57)⟩,⟨⟨Z379,Z4011,Z379,Z379⟩,(R u95 (R u85 Z1487 85) 95),Z2380,Z3206⟩,⟨⟨Z592,Z4102,Z592,Z592⟩,Z1732,Z2618,Z3465⟩,⟨(R u112 Z816 112),Z1905,Z2811,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3939,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1223,Z2217,(R u57 Z3010 57)⟩,⟨⟨Z472,Z4045,Z472,Z472⟩,Z1537,(R u112 Z2418 112),Z3264⟩,⟨⟨Z622,Z4120,Z622,Z622⟩,Z1775,Z2652,Z3539⟩,⟨(R Z930 u84 84),(R u101 Z1998 101),Z2861,Z3829⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3960,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1331,(R u112 Z2255 112),Z3052⟩,⟨⟨Z505,Z4062,Z505,Z505⟩,(R u95 Z1586 95),(R u112 Z2477 112),(R u112 Z3307 112)⟩,⟨⟨Z694,Z4146,Z694,Z694⟩,Z1822,Z2681,Z3619⟩,⟨(R u28 (R u20 Z997 20) 28),(R u112 Z2048 112),(R u57 Z2914 57),Z3873⟩⟩,⟨⟨⟨Z289,Z3984,Z289,Z289⟩,(R u28 (R u20 Z1396 20) 28),Z2335,(R u57 Z3118 57)⟩,⟨⟨Z546,Z4079,Z546,Z546⟩,(R u95 Z1640 95),Z2562,Z3394⟩,⟨⟨(R Z750 u31 31),Z4163,(R Z750 u31 31),(R Z750 u31 31)⟩,Z1865,Z2765,Z3708⟩,⟨(R u85 Z1103 85),Z2117,(R u121 Z2933 121),Z3901⟩⟩⟩,⟨⟨⟨⟨Z61,Z3926,Z61,Z61⟩,Z1182,Z2179,(R u121 Z2975 121)⟩,⟨⟨Z403,Z4015,Z403,Z403⟩,Z1507,Z2399,Z3210⟩,⟨⟨Z598,Z4107,Z598,Z598⟩,Z1752,Z2627,Z3509⟩,⟨(R u112 Z823 112),(R u101 Z1934 101),Z2815,Z3780⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3945,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1231 u84 84),Z2221,(R u57 Z3014 57)⟩,⟨⟨Z488,Z4049,Z488,Z488⟩,Z1541,(R u112 Z2465 112),Z3269⟩,⟨⟨(R Z668 u69 69),Z4125,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1797,Z2659,Z3569⟩,⟨(R u20 Z943 20),Z2011,Z2875,Z3839⟩⟩,⟨⟨⟨Z178,Z3968,Z178,Z178⟩,(R (R Z1335 u89 89) u92 92),(R u112 Z2262 112),Z3089⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,(R u95 Z1591 95),(R u112 Z2482 112),Z3321⟩,⟨⟨Z714,Z4151,Z714,Z714⟩,Z1831,Z2690,Z3653⟩,⟨(R u28 (R u20 Z1007 20) 28),(R u112 Z2055 112),(R u57 Z2920 57),Z3877⟩⟩,⟨⟨⟨Z300,Z3988,Z300,Z300⟩,(R u28 (R u20 Z1405 20) 28),Z2347,Z3155⟩,⟨⟨Z554,Z4083,Z554,Z554⟩,(R Z1658 u92 92),Z2571,Z3432⟩,⟨⟨Z777,Z4167,Z777,Z777⟩,Z1869,Z2770,Z3715⟩,⟨(R u85 Z1107 85),Z2135,(R u121 Z2939 121),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3930,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1195 20),Z2193,(R u121 Z2979 121)⟩,⟨⟨Z429,Z4036,Z429,Z429⟩,Z1517,(R u112 Z2409 112),Z3232⟩,⟨⟨Z606,Z4111,Z606,Z606⟩,Z1761,Z2641,Z3515⟩,⟨Z883,(R u101 Z1941 101),Z2840,Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1251 57),Z2226,(R u121 Z3028 121)⟩,⟨⟨Z496,Z4053,Z496,Z496⟩,Z1545,(R u112 Z2469 112),(R u112 Z3293 112)⟩,⟨⟨Z675,Z4129,Z675,Z675⟩,Z1808,(R u20 Z2665 20),Z3578⟩,⟨Z979,Z2024,Z2884,Z3859⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3973,(R Z191 u84 84),(R Z191 u84 84)⟩,(R Z1340 u92 92),(R u112 Z2268 112),(R Z3102 u92 92)⟩,⟨⟨Z530,Z4071,Z530,Z530⟩,(R u95 Z1598 95),(R u112 Z2486 112),Z3333⟩,⟨⟨Z721,Z4155,Z721,Z721⟩,Z1842,(R Z2698 u84 84),Z3661⟩,⟨(R u85 Z1061 85),(R u57 Z2070 57),(R u57 Z2925 57),Z3881⟩⟩,⟨⟨⟨Z331,Z3995,Z331,Z331⟩,(R u28 (R u20 Z1412 20) 28),(R u112 Z2358 112),Z3173⟩,⟨⟨Z560,Z4094,Z560,Z560⟩,(R u101 (R u65 Z1698 65) 101),Z2588,Z3437⟩,⟨Z782,(R u101 Z1890 101),Z2793,Z3721⟩,⟨(R u85 Z1111 85),Z2141,Z2946,Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
