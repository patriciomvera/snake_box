import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2040740 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449485359) (lf 6510288921) (lf 3211591)) (node (lf 1204243) (lf 532505) (lf 4722803383716721393744) (lf 131951999451166)) (node (lf 972865490711134356) (lf 1153027620231151776) (lf 16175194319) (lf 972865490711134356)) (node (lf 123705863938201) (lf 14027448463) (lf 68726792364093) (lf 123705863938201))) (node (node (lf 1105927) (lf 106114751783081) (lf 16846119067) (lf 3252619)) (node (lf 3556941829) (lf 106115557187765) (lf 23757373539) (lf 126455917625396)) (node (lf 33537319477269) (lf 56630687948871) (lf 132507057660081) (lf 33537319477269)) (node (lf 98967590576260) (lf 101553901283135817486237712) (lf 1153058960070918334) (lf 98967590576260))) (node (node (lf 40133315338247) (lf 12550840499) (lf 123709890863261) (lf 92369177608216)) (node (lf 47830836371463) (lf 9298023808194401632412) (lf 1908841) (lf 131954281152576)) (node (lf 8191210140627843072142) (lf 40136939708425) (lf 2007219) (lf 8191210140627843072142)) (node (lf 3837138962656239321096) (lf 1728595) (lf 17248821441) (lf 3837138962656239321096))) (node (node (lf 95117487743109) (lf 105015642742935) (lf 123710025195735) (lf 109961632350236)) (node (lf 118209782210711) (lf 12819292335) (lf 1941613) (lf 1884262)) (node (lf 53330676293661) (lf 7315497029) (lf 2023655) (lf 53330676293661)) (node (lf 4094042157) (lf 4353827965996922093590) (lf 3326229) (lf 4094042157)))) (node (node (node (lf 1204359) (lf 11879702671) (lf 123709622509721) (lf 3195211)) (node (lf 10403094675) (lf 12685107355) (lf 4722803382616941264928) (lf 105564391079976)) (node (lf 87421711769747) (lf 5167980613) (lf 16040714415) (lf 87421711769747)) (node (lf 123705863905425) (lf 16040845519) (lf 576529479028670524) (lf 123705863905425))) (node (node (lf 4764917767) (lf 132504104607919) (lf 8389369947) (lf 85771570872336)) (node (lf 99516339626131) (lf 139100906021045) (lf 4353927054535982596134) (lf 109963377180726)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 9445818464106941382832) (lf 6936696433977169445004)) (node (lf 96218610196615) (lf 123709085573265) (lf 2105473) (lf 96218610196615))) (node (node (lf 110511187370119) (lf 12550824083) (lf 1135030266232520860) (lf 109961363914776)) (node (lf 87421443301523) (lf 106115691405471) (lf 7047274537) (lf 1638472)) (node (lf 35736342749213) (lf 7969930299079227113608) (lf 2056419) (lf 35736342749213)) (node (lf 792726454291169416) (lf 14698602707) (lf 1157563658807279808) (lf 792726454291169416))) (node (node (lf 918828891648401540) (lf 1107986125593821334) (lf 15101321423) (lf 126454307012636)) (node (lf 1253401) (lf 1581121) (lf 1639378441399271468) (lf 138554572243056)) (node (lf 53330676293649) (lf 15906513101) (lf 16577781943) (lf 53330676293649)) (node (lf 4094009357) (lf 9076798002144061571270) (lf 3326245) (lf 4094009357)))) (node (node (node (lf 9463472261) (lf 16040452263) (lf 119311374549144) (lf 3178833)) (node (lf 1220629) (lf 9224227824150620029082) (lf 141302345474265) (lf 126455112319016)) (node (lf 120407060603027) (lf 13423386756) (lf 4722875450107926216784) (lf 120407060603027)) (node (lf 8264866511433774596240) (lf 62127843434569) (lf 9445872513899808129212) (lf 8264866511433774596240))) (node (node (lf 11208351879) (lf 106114751766673) (lf 6510321693) (lf 109960827043856)) (node (lf 99516339626117) (lf 139101174472885) (lf 131407277777063) (lf 126456051843126)) (node (lf 88521357615255) (lf 118211393151111) (lf 1007715) (lf 88521357615255)) (node (lf 127004935774343) (lf 123709085556881) (lf 8657969249) (lf 127004935774343))) (node (node (lf 110510650499205) (lf 846776247694688404) (lf 53332690034775) (lf 126454038577176)) (node (lf 100615985504407) (lf 12953575607) (lf 7047028777) (lf 123159664394326)) (node (lf 35736342749201) (lf 8560262142083443753096) (lf 1859763) (lf 35736342749201)) (node (lf 1044931881915941000) (lf 50583441129540) (lf 3252619) (lf 1044931881915941000))) (node (node (lf 927837191354310790) (lf 450613) (lf 14967038159) (lf 98966650126366)) (node (lf 88520954929301) (lf 106115691421857) (lf 138554573168812) (lf 88520954929301)) (node (lf 123705863954589) (lf 8707854109071898083468) (lf 8389615675) (lf 123705863954589)) (node (lf 12684992677) (lf 9076798002144061472918) (lf 3326251) (lf 12684992677)))) (node (node (node (lf 11074183301) (lf 1450033) (lf 14967087323) (lf 3178861)) (node (lf 1946361877) (lf 68723839311901) (lf 9445746397716005191840) (lf 105565196386356)) (node (lf 981871590655615122) (lf 56630151028807) (lf 132507192107241) (lf 981871590655615122)) (node (lf 95119098552453) (lf 62128917192777) (lf 17248805055) (lf 95119098552453))) (node (node (lf 13356032135) (lf 132503030800529) (lf 8389369885) (lf 131951059927056)) (node (lf 47830836387863) (lf 103915996946589) (lf 9076870068535266394278) (lf 117660629778496)) (node (lf 122606352326807) (lf 1035941177416278150) (lf 2023669) (lf 122606352326807)) (node (lf 819750800968704134) (lf 8265082710607389065360) (lf 17249050849) (lf 819750800968704134))) (node (node (lf 92919001391241) (lf 9002857884217955877012) (lf 53332689936415) (lf 92369446043676)) (node (lf 118209782161559) (lf 105015911309471) (lf 132506789159081) (lf 1835104)) (node (lf 35736342732825) (lf 1794255) (lf 974951) (lf 35736342732825)) (node (lf 1532077) (lf 1761367) (lf 3326223) (lf 1532077))) (node (node (lf 7674566190327676371080) (lf 532533) (lf 1843297) (lf 117658348077086)) (node (lf 88520954912905) (lf 141300197728433) (lf 62129856897103) (lf 88520954912905)) (node (lf 123705863954577) (lf 7449862223) (lf 2056411) (lf 123705863954577)) (node (lf 15906349229) (lf 6510288983) (lf 3326269) (lf 15906349229))))) (node (node (node (node (lf 155655) (lf 7449468967) (lf 729161) (lf 3227975)) (node (lf 1543675923) (lf 335897) (lf 3579091739248066953248) (lf 138549069316126)) (node (lf 972861642219094152) (lf 1153027620231053472) (lf 16175194287) (lf 972861642219094152)) (node (lf 123705863938193) (lf 14966972615) (lf 576529479968325724) (lf 123705863938193))) (node (node (lf 2617319431) (lf 97318524493969) (lf 9224371956933029675162) (lf 3187075)) (node (lf 83417800140907063963435012) (lf 106115557187741) (lf 1884387) (lf 131953475846196)) (node (lf 88521223397525) (lf 12027736546106405347334) (lf 9445818464107210014928) (lf 88521223397525)) (node (lf 1368103) (lf 123709085573321) (lf 1153058959534047422) (lf 1368103))) (node (node (lf 40134925950983) (lf 12148170899) (lf 139103322218653) (lf 98966247473176)) (node (lf 47832447049751) (lf 9298010295745849426076) (lf 7584161895) (lf 138551351017536)) (node (lf 1318945) (lf 3837319128084159971336) (lf 2056439) (lf 1318945)) (node (lf 97318121824421) (lf 712787) (lf 141304224686273) (lf 97318121824421))) (node (node (lf 95118293082253) (lf 855784546461073558) (lf 15101321435) (lf 117658213859356)) (node (lf 118209782145159) (lf 12819292319) (lf 68727060930637) (lf 1966192)) (node (lf 35736342700049) (lf 5167947789) (lf 2023639) (lf 35736342700049)) (node (lf 7315267629) (lf 4353854988144777674774) (lf 3277079) (lf 7315267629)))) (node (node (node (lf 9798992004) (lf 16040468655) (lf 119311441666201) (lf 3244363)) (node (lf 14161191059) (lf 12819325083) (lf 123710025212121) (lf 109962437656616)) (node (lf 102815008792731) (lf 4899512325) (lf 1080995317645164718) (lf 102815008792731)) (node (lf 123708011454617) (lf 16040714383) (lf 9445872513900345131228) (lf 123708011454617))) (node (node (lf 10134560903) (lf 106114751766697) (lf 6241869853) (lf 86871082516496)) (node (lf 86321931657349) (lf 139100906021021) (lf 4353900032388126785574) (lf 117659958689846)) (node (lf 8117414157133615939732) (lf 118210990497927) (lf 9445818463007429755056) (lf 8117414157133615939732)) (node (lf 127005338443943) (lf 123709085556937) (lf 8658067569) (lf 127005338443943))) (node (node (lf 110512261111943) (lf 1482805) (lf 1135028616763637916) (lf 117657945423896)) (node (lf 100615582834835) (lf 12953575611) (lf 7584161865) (lf 126457259802696)) (node (lf 53328528793629) (lf 8560226109437932765320) (lf 2056403) (lf 53328528793629)) (node (lf 1044931881915957412) (lf 14430134419) (lf 3162371) (lf 1044931881915957412))) (node (node (lf 9961593105864873598982) (lf 1107989974220062870) (lf 15101321375) (lf 131951865233436)) (node (lf 18143619768341) (lf 4362592317) (lf 139104396091597) (lf 18143619768341)) (node (lf 87045020344130017658339344) (lf 14832738501) (lf 16577650871) (lf 87045020344130017658339344)) (node (lf 11879686309) (lf 8191327264458147414166) (lf 3326247) (lf 11879686309)))) (node (node (node (lf 10000343173) (lf 16040583343) (lf 123159866572952) (lf 3211615)) (node (lf 1677893651) (lf 1548349) (lf 123709890961569) (lf 131952670539816)) (node (lf 120409073885339) (lf 13691822212) (lf 4722875450107926216752) (lf 120409073885339)) (node (lf 8265006124671624773776) (lf 62128917192783) (lf 9335178535360133824700) (lf 8265006124671624773776))) (node (node (lf 13355835527) (lf 132504104607917) (lf 68725987057693) (lf 117657408552976)) (node (lf 702645114753925252) (lf 106115557073053) (lf 131407143526599) (lf 131953610063926)) (node (lf 88521357615247) (lf 127007486173319) (lf 1007699) (lf 88521357615247)) (node (lf 100617059360903) (lf 132506252353737) (lf 8657969217) (lf 100617059360903))) (node (node (lf 92919001325701) (lf 1098981675319574692) (lf 53332690034719) (lf 131951596797976)) (node (lf 118208171548823) (lf 106115691307167) (lf 132506789404873) (lf 1753174)) (node (lf 53328528793617) (lf 181425459019852) (lf 1728691) (lf 53328528793617)) (node (lf 385069) (lf 50583441129492) (lf 3260675) (lf 385069))) (node (node (lf 1187857) (lf 532535) (lf 14967038111) (lf 100066161770526)) (node (lf 119307280507029) (lf 141300197744829) (lf 131957301805228) (lf 119307280507029)) (node (lf 88521357598865) (lf 5436465223) (lf 2072827) (lf 88521357598865)) (node (lf 11611185293) (lf 9076798001593970114710) (lf 3178813) (lf 11611185293)))) (node (node (node (lf 13221666949) (lf 62125695688745) (lf 14832853147) (lf 3309933)) (node (lf 3556974613) (lf 68723570810909) (lf 9445746397716005126304) (lf 109963242962996)) (node (lf 981886983952629915) (lf 56630687899719) (lf 132507192107217) (lf 981886983952629915)) (node (lf 99517145063557) (lf 53331750363153) (lf 16040845503) (lf 99517145063557))) (node (node (lf 7305658333200028598407) (lf 8855301943827497320616) (lf 139103322218715) (lf 138548129792016)) (node (lf 47830433718279) (lf 139100905971885) (lf 9076843046387410583718) (lf 123158187999296)) (node (lf 87421577519247) (lf 1035945575865442438) (lf 2056437) (lf 87421577519247)) (node (lf 1035923583082487942) (lf 8855378520966094717072) (lf 17249050817) (lf 1035923583082487942))) (node (node (lf 110512261243017) (lf 1098981675319459988) (lf 52232909938719) (lf 98966515908636)) (node (lf 100615985488019) (lf 12819325111) (lf 131957033582792) (lf 126458870415456)) (node (lf 53328528777241) (lf 14631420108) (lf 974935) (lf 53328528777241)) (node (lf 1532079) (lf 4353854988144777773126) (lf 3178773) (lf 1532079))) (node (node (lf 7674638247921714299016) (lf 434217) (lf 53332690051153) (lf 123155906297886)) (node (lf 119307817394325) (lf 141300197728417) (lf 62129856897071) (lf 119307817394325)) (node (lf 123708011454623) (lf 14027448519) (lf 2056379) (lf 123708011454623)) (node (lf 15906218125) (lf 5973401673) (lf 3350935) (lf 15906218125))))) (node (node (node (node (lf 141838207991812) (lf 11879702695) (lf 729113) (lf 3342663)) (node (lf 3422724115) (lf 8254890043) (lf 4722803383716721393696) (lf 98967321215016)) (node (lf 972865490711134344) (lf 1153027620096835744) (lf 16040911055) (lf 972865490711134344)) (node (lf 123708011454621) (lf 16040714439) (lf 576529479968194620) (lf 123708011454621))) (node (node (lf 2617368583) (lf 132503030849705) (lf 1810525) (lf 3219847)) (node (lf 86321931657363) (lf 139101174472891) (lf 1892455) (lf 138550545711156)) (node (lf 103914654638235) (lf 118211393167559) (lf 9445818464107210014896) (lf 103914654638235)) (node (lf 10847144912193109417990) (lf 132505178595529) (lf 1153056760510791870) (lf 10847144912193109417990))) (node (node (lf 40133852274697) (lf 12550856883) (lf 1135030266232520908) (lf 100065759117336)) (node (lf 47832446984199) (lf 1564735) (lf 62129454243913) (lf 117661166649416)) (node (lf 18144022470681) (lf 114912455614661) (lf 2023635) (lf 18144022470681)) (node (lf 97318121808009) (lf 745555) (lf 141304224555201) (lf 97318121808009))) (node (node (lf 95118293049477) (lf 1107989974220161190) (lf 123710025162959) (lf 123155772080156)) (node (lf 6715326495144419672198) (lf 12819226783) (lf 68727060930605) (lf 2064508)) (node (lf 53328528744465) (lf 14027432133) (lf 2023607) (lf 53328528744465)) (node (lf 4094009381) (lf 119311441748167) (lf 3244321) (lf 4094009381)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 123709622395033) (lf 3293515)) (node (lf 10403111059) (lf 12550824091) (lf 123710025212065) (lf 123156577386536)) (node (lf 120407194837147) (lf 1459208065542299652) (lf 1974385) (lf 120407194837147)) (node (lf 123708011454609) (lf 1712209) (lf 9445872513900345131196) (lf 123708011454609))) (node (node (lf 11208302727) (lf 97318390276241) (lf 6510321741) (lf 98965710602256)) (node (lf 99516339658901) (lf 106115557138605) (lf 4353927054535982366758) (lf 123157516910646)) (node (lf 8117414157133615890572) (lf 127007083520135) (lf 1007735) (lf 8117414157133615890572)) (node (lf 100616656707719) (lf 132505178579145) (lf 8658067553) (lf 100616656707719))) (node (node (lf 84122371432581) (lf 4094074901) (lf 1135030266232406172) (lf 123155503644696)) (node (lf 118207768879251) (lf 106115691372719) (lf 7584161833) (lf 131954818023496)) (node (lf 35736342749209) (lf 8560262138234951729288) (lf 2056371) (lf 35736342749209)) (node (lf 1044928033423917192) (lf 14698569875) (lf 3187075) (lf 1044928033423917192))) (node (node (lf 113811198828687) (lf 9076653868811560468630) (lf 14967070935) (lf 138548935098396)) (node (lf 18143619751945) (lf 4722659250934311682080) (lf 139104396091565) (lf 18143619751945)) (node (lf 88521357631641) (lf 15906611405) (lf 2056315) (lf 88521357631641)) (node (lf 12685025453) (lf 9076798002144061571222) (lf 3162411) (lf 12685025453)))) (node (node (node (lf 11074084997) (lf 16040452239) (lf 6376104027) (lf 3318163)) (node (lf 1946329107) (lf 68723839311931) (lf 141302345474257) (lf 138549740404776)) (node (lf 120409073901723) (lf 1630279) (lf 4722875450107657584688) (lf 120409073901723)) (node (lf 1315079681447600132) (lf 53331750395977) (lf 9445872510601273245884) (lf 1315079681447600132))) (node (node (lf 11208417415) (lf 106114751733905) (lf 8389369933) (lf 123154966773776)) (node (lf 1237015) (lf 139101174472877) (lf 131407143297191) (lf 138550679928886)) (node (lf 105014166282395) (lf 127008023044231) (lf 811091) (lf 105014166282395)) (node (lf 127005875364007) (lf 132505178546321) (lf 8657838145) (lf 127005875364007))) (node (node (lf 110511187370117) (lf 1098981675319574676) (lf 53332690001999) (lf 138548666662936)) (node (lf 100615582834823) (lf 12953575599) (lf 132506789404841) (lf 126458199326806)) (node (lf 53330676293663) (lf 1695949) (lf 9224480056518695862450) (lf 53330676293663)) (node (lf 163831125229612) (lf 48384015106068) (lf 3326211) (lf 163831125229612))) (node (node (lf 2951695233922430500872) (lf 450601) (lf 14966972575) (lf 105563719991326)) (node (lf 119307817394327) (lf 141300197744817) (lf 138554371571884) (lf 119307817394327)) (node (lf 106113677910169) (lf 6376005711) (lf 16980599003) (lf 106113677910169)) (node (lf 15906218149) (lf 5973401673) (lf 3195197) (lf 15906218149)))) (node (node (node (lf 13221798021) (lf 62125695688721) (lf 14967070931) (lf 3342701)) (node (lf 1946329093) (lf 68723570745373) (lf 9445746397715736690848) (lf 123157382692916)) (node (lf 981886983952621714) (lf 47833655336967) (lf 132507192107185) (lf 981886983952621714)) (node (lf 99517413499013) (lf 62127843385361) (lf 1153058960071049438) (lf 99517413499013))) (node (node (lf 1122313) (lf 8855234388183685070992) (lf 123709890977949) (lf 85772107743256)) (node (lf 47832447000599) (lf 139100905971869) (lf 9076870068535266164902) (lf 1572928)) (node (lf 8191210140627843104918) (lf 1646665) (lf 2007267) (lf 8191210140627843104918)) (node (lf 1035927981531652230) (lf 8855446076609906933904) (lf 17248952545) (lf 1035927981531652230))) (node (node (lf 7379382255801213173892) (lf 1499191) (lf 52232641437727) (lf 100066027552796)) (node (lf 118209782145171) (lf 12819325087) (lf 128108541313192) (lf 131956428636256)) (node (lf 35736342732817) (lf 5436448837) (lf 7986798679) (lf 35736342732817)) (node (lf 12483674284) (lf 3468384250458863616022) (lf 3227925) (lf 12483674284))) (node (node (lf 7674638256168252850316) (lf 434201) (lf 70925010329693) (lf 1294366)) (node (lf 119307817394313) (lf 869299194305052832) (lf 16175194343) (lf 119307817394313)) (node (lf 88521223381137) (lf 14966989007) (lf 16846119099) (lf 88521223381137)) (node (lf 1433647) (lf 6510288969) (lf 3178821) (lf 1433647))))) (node (node (node (node (lf 1106053) (lf 12819243183) (lf 123709622509769) (lf 3162443)) (node (lf 10134659219) (lf 12819341499) (lf 4722803383716452892704) (lf 100066832859176)) (node (lf 972865490711117960) (lf 1613893) (lf 16040911023) (lf 972865490711117960)) (node (lf 106113677861009) (lf 13893165199) (lf 563017030879117372) (lf 106113677861009))) (node (node (lf 2617434119) (lf 106114751783057) (lf 6510321755) (lf 83572547584016)) (node (lf 99516071190675) (lf 103916399665309) (lf 4353927054535982596166) (lf 105565330604086)) (node (lf 103914386186381) (lf 127007486189767) (lf 9445818464107209818288) (lf 103914386186381)) (node (lf 100617059377319) (lf 132506252353743) (lf 1126035162746568894) (lf 100617059377319))) (node (node (lf 92919001325703) (lf 12282388627) (lf 1008927827197264028) (lf 105563317338136)) (node (lf 84022336846697872777953286) (lf 106115691405495) (lf 7047274569) (lf 123158724870216)) (node (lf 18144022470673) (lf 114912455614601) (lf 2023603) (lf 18144022470673)) (node (lf 128104984289445) (lf 679955) (lf 141303419248833) (lf 128104984289445))) (node (node (lf 774704907479523460) (lf 1107989974220161174) (lf 15101321431) (lf 1277980)) (node (lf 7895918115861830975622) (lf 7084410014100092207262) (lf 1639371844329504812) (lf 131956831289446)) (node (lf 53330676293657) (lf 14832771277) (lf 16577781975) (lf 53330676293657)) (node (lf 7315234853) (lf 122610110881943) (lf 3326241) (lf 7315234853)))) (node (node (node (lf 4630683653) (lf 11745419407) (lf 123159866687688) (lf 3342667)) (node (lf 7748434236364146507923) (lf 16845856923) (lf 123710025113761) (lf 1376296)) (node (lf 102814874558611) (lf 112713432342661) (lf 70926084202605) (lf 102814874558611)) (node (lf 7084274890716363292816) (lf 53331750412361) (lf 9445872513900345000124) (lf 7084274890716363292816))) (node (node (lf 13355786375) (lf 132503030833321) (lf 8389402717) (lf 100065222246416)) (node (lf 99516071190661) (lf 106115557138589) (lf 131407277777095) (lf 1490998)) (node (lf 1302559) (lf 127008023109831) (lf 974931) (lf 1302559)) (node (lf 127005875314855) (lf 132506252353741) (lf 8658067521) (lf 127005875314855))) (node (node (lf 92918464454789) (lf 103915996881045) (lf 1826911) (lf 1245208)) (node (lf 87421443301511) (lf 106115691372703) (lf 62129453998121) (lf 138551887888456)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 1859795) (lf 53328528793625)) (node (lf 1044931881915957384) (lf 6241689621) (lf 3227907) (lf 1044931881915957384))) (node (node (lf 927837190414786694) (lf 3691421721) (lf 14967070879) (lf 92369580261406)) (node (lf 3246771085906328846344) (lf 106115691421873) (lf 132507057627309) (lf 3246771085906328846344)) (node (lf 106113677910173) (lf 15906480269) (lf 8389615707) (lf 106113677910173)) (node (lf 15906250925) (lf 9076770979996205891734) (lf 3309867) (lf 15906250925)))) (node (node (node (lf 11074117765) (lf 8781505959783715618958) (lf 8255168603) (lf 3228003)) (node (lf 3556941843) (lf 68723839311925) (lf 9445746397716005191888) (lf 100067638165556)) (node (lf 837756402579759250) (lf 47834058006599) (lf 4722875449008145956912) (lf 837756402579759250)) (node (lf 99517413531813) (lf 62128917192781) (lf 17248936127) (lf 99517413531813))) (node (node (lf 13355901063) (lf 132504104607913) (lf 6241755165) (lf 126453501706256)) (node (lf 47830433718291) (lf 139101174472861) (lf 9076870068535266394310) (lf 109964048269376)) (node (lf 105014166282391) (lf 963883583378350214) (lf 549504032302579762) (lf 105014166282391)) (node (lf 127005875298439) (lf 132506252353681) (lf 17249050865) (lf 127005875298439))) (node (node (lf 110512261111941) (lf 1098977826827436180) (lf 53332690001951) (lf 86871887822876)) (node (lf 118207768879239) (lf 12953575583) (lf 128108608430249) (lf 131955757547606)) (node (lf 18143888220177) (lf 1794253) (lf 16980549813) (lf 18143888220177)) (node (lf 1433773) (lf 50583441014804) (lf 3350935) (lf 1433773))) (node (node (lf 6493974569610265067656) (lf 450585) (lf 8265145767599913156766) (lf 109961766567966)) (node (lf 119307280507017) (lf 106115557105825) (lf 1957999) (lf 119307280507017)) (node (lf 123705863954585) (lf 6375989319) (lf 16980598971) (lf 123705863954585)) (node (lf 12684992653) (lf 729175) (lf 3309885) (lf 12684992653)))) (node (node (node (lf 7231862348606289805445) (lf 62125695639569) (lf 14967070875) (lf 3285391)) (node (lf 3557007381) (lf 95507501207548606221221916) (lf 9445746396616225063072) (lf 1474612)) (node (lf 1286173) (lf 56629748359175) (lf 132507057856721) (lf 1286173)) (node (lf 94569275629700) (lf 62128917192721) (lf 1153058960071049406) (lf 94569275629700))) (node (node (lf 22541129293831) (lf 12282405043) (lf 139103322218701) (lf 86871619387416)) (node (lf 47832446984211) (lf 139100905906333) (lf 9076870067985174806694) (lf 126456722931776)) (node (lf 8191210140627843104910) (lf 44535120453701) (lf 2007251) (lf 8191210140627843104910)) (node (lf 1384489) (lf 8855446076609772716176) (lf 17248952513) (lf 1384489))) (node (node (lf 86321394720901) (lf 100617327796375) (lf 12913153249393756454942) (lf 105563585773596)) (node (lf 100615985488007) (lf 105015642808479) (lf 131957033337000) (lf 138553498501216)) (node (lf 53328528777233) (lf 7315529805) (lf 7986667575) (lf 53328528777233)) (node (lf 1417261) (lf 4353854988144777773078) (lf 3293461) (lf 1417261))) (node (node (lf 7674638256168252833928) (lf 532521) (lf 53332689952801) (lf 126454441230366)) (node (lf 720660063086346376) (lf 1153027620231151792) (lf 132507192058031) (lf 720660063086346376)) (node (lf 106113677893785) (lf 16040730831) (lf 2072701) (lf 106113677893785)) (node (lf 3288719399) (lf 794713) (lf 3227973) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bae1ff83f70da1 0x98e131854704d5 0x946128854104b5 0x9ae058819d0572) (w 0x942376c23f04cd 0xf7a377c0b10336 0x7cc09446f18786 0x14cc1e846f383e2)) (q (w 0xb540ee46f58b06 0x14bc1ee46f78596 0x14ec2c843dd87c6 0x11c41f443e38b2a) (w 0x854037452f8ac6 0x151c2a884b88b23 0x15142a5859c8b2b 0x48c04481168df3))) (q (q (w 0x48e231835a8113 0x1bee1e183f507a5 0x2a37ec56307d9 0xf8237fc0a7015e) (w 0xf0c2af83f50186 0xfac2a283f087eb 0xb2416981dc87d7 0xb4e0ba81048593)) (q (w 0xfc62b985bb0b1d 0x157e0c581750cf5 0xfc2380c5730b1d 0x1262381c2b10aae) (w 0xfe424347058b82 0xaec2c747078b6a 0x98a384c5b90ae6 0xb8c133470b85c6)))) (q (q (q (w 0x15ac133470d8aca 0x1c4638686a68e1f 0x19ea389c32907dd 0x163238ac677081a) (w 0xcac1f547178ae6 0x16e4380471988ce 0x1c760bf86568e37 0x77238fc54704a9)) (q (w 0x8dc18247218456 0x198420686648e47 0x17bc30a860c8e4b 0xbfa2f7c1d506a6) (w 0xcac0054727846e 0x1cae0cb82508e53 0x1cb60ba82d70605 0x17c60ea85d70be1))) (q (q (w 0x98a397c56504cd 0x1cce1678731835a 0xac40cb86f705fd 0x1cde16883008e6b) (w 0x1ce615e85570b1d 0xd3a39dc57703b9 0x7721b2c34d06ca 0xaf412a473d83d6)) (q (w 0x1d0616d81dc8e7f 0x1d0e34e818b0d31 0x1aea3a2c23703a1 0x19ea3a3c18102fe) (w 0x9a23a4c18102da 0x108a3a5c5450aa6 0x1594134474d8aea 0x1d4622187388e9f))))) (q (q (q (q (w 0xe0c20c836b06b5 0x108a1b5c49d093e 0x742088c3cd0222 0x2a1e6c22b032e) (w 0x9a224fc0d7019a 0x155c39f47538ad6 0x32c005473f847e 0xadc182475581aa)) (q (w 0x2ac083475782fe 0x15f62be85548eb3 0x16723adc1550c7d 0x18842e7475d8ae6) (w 0xaa415d81dc8ebf 0x143af860a8ec3 0x1884305475f86a6 0xaac15f81dc8ec7))) (q (q (w 0xafe2eb85d48557 0x1cfa2eac2450aa9 0x9140ee45d78152 0x1d9e058873e8ecb) (w 0xf4a3b4c5750aa9 0x1db6218876b813e 0xf4a3b7c2c70601 0x7bc29147718786)) (q (w 0x1dce29184f50a52 0xb223bac57b03b9 0x5bc18283030566 0x1dde04c865a8593) (w 0x173e2e885cf0009 0x1746106820505fd 0x1494294836909e9 0x1dee085813c8ef3)))) (q (q (q (w 0x160a2bec3c90af9 0x8fc129477d86c2 0x1e060d581dc8eff 0x133e1cc84cf0685) (w 0x772305c60b06a5 0xa9c0ee47838542 0x14cc2c242a78572 0x9523c2c3d10a67)) (q (w 0x26c3bb478783e2 0xe641cf86308eef 0x17342e580048c63 0x173621884848b97) (w 0xf723c4c2d10b3d 0x15cc2cf478b816a 0x1e3e218865c8f1b 0x1f23c8c2e30b4d))) (q (q (w 0xa342aa407d80c6 0x83c03b428d851e 0x1be107806e8f27 0x1e0a3cac05b020d) (w 0x7c41604783855a 0x14a41b485248583 0x1e6610780708f2f 0x1e6e1f08535094d)) (q (w 0xc0c18082270f05 0x1e7e04c865c8f3b 0xc0418282310ded 0x7ac12947a1855e) (w 0x1e8e0f7858d0a9a 0xf4a036c06d027d 0x141c0ee47a58872 0x82c0f6823c8f4f)))))) (q (q (q (q (q (w 0xfa23d4c3030602 0x9423d5c3c908c2 0x16823d6c30503d6 0x1ebe2b582d108ce) (w 0x1ec615182b303b9 0x19d23d9c46b0b41 0x1ed605a80b90e22 0x764120819f04a5)) (q (w 0x1ee60c283048f6f 0x1eee01b803904d1 0x6ea3dec44b092d 0x9a413387bb041a) (w 0x95a3dfc0d907de 0x1f060578107002a 0x1ec23e1c2290605 0x1f161818305059a))) (q (q (w 0x8a40ee87b10edd 0x161a3b7c7c50466 0x6ea287c5850a1e 0x994133820501aa) (w 0x41400981008b0f 0x95414382c08f8f 0x81418142c184ae 0x1e0c11883048f93)) (q (w 0x1e763ce82d50dee 0x124c27981ef0609 0x124e2c6858f06da 0x1bc23e5c1b504c9) (w 0xb1c0ee47cd87ee 0x159416882648f9f 0x1f4e3dd800a8fa3 0x1f56009801504a1)))) (q (q (q (w 0x1bb23d7c5c10f5d 0xa0c32747d78aca 0x62c2e083008fb3 0xc0c10287828fb7) (w 0x1f6e3ed818b0b82 0x3fc11f802d0371 0xd40dc47dd84aa 0x1bea3efc20d04c2)) (q (w 0x8cc24946fb8872 0x1ad418286f70ae6 0x1aac35485c10df6 0x2b4204840d0cba) (w 0xb43ee81050122 0x8340c581b90f06 0x412249c1bf0fbe 0xb4424946fb8812))) (q (q (w 0x1f42249c7db04ea 0x1cf2249c493047e 0x96c120873d840e 0x1f3212dc30504aa) (w 0x154412947cd8ab6 0x82c2cf47db8a7a 0x1f8637b83030fbb 0xfaa15fc2bf0009)) (q (w 0x9d435747e388ce 0xb343e482648fcb 0x124e24987e48f93 0x14e43e487830e6d) (w 0x62c3f2823f0926 0x14ec29c87888927 0x1e2626686e28e6f 0x9a2249c5c10925))))) (q (q (q (q (w 0x30c34047e5836e 0xb843a047e78d66 0x1fa610882648e83 0x15942b982e10b3e) (w 0x1bb410682688fd7 0x15a43e547ed847e 0x1fbe13f86bc8f97 0x15a437644938926)) (q (w 0x1e1e3c382568fe3 0x1a9a37ec4670df9 0x1bb23f9c27f04ea 0x1f5a3fac5650e82) (w 0x124c3ec47d785a2 0x8fc3f587608927 0x1fde3ba859e8fd7 0x2ce00480070165))) (q (q (w 0x1fe61fb83c30f49 0x1a7a3fdc5650f19 0x1dd2249c49304f6 0xa940ee47fd8416) (w 0x27c3d247ff856a 0x75c0ed82c29003 0x1ffc105878c8587 0x20162a6859e9007)) (q (w 0x201e13d82750d2d 0x202613d82830c85 0x202e35a82990cb9 0x16942d085030ee9) (w 0xd4c3b185fe901b 0x1d8e27185ff861a 0x203e26884cd0d99 0x204611f80d10e19)))) (q (q (q (w 0x204e34180c30d69 0x205615682330609 0x1dd40ee82dd0b41 0xac412d8300902f) (w 0x168c2a185a484b7 0x169639d858e8b47 0x206600b81f3033d 0x1e622c8c38b0b21)) (q (w 0xc403747998062 0x1c262ab870880df 0x1cca38cc4070e31 0xaec3d1473381be) (w 0x1ed605e87b48f47 0x12401c2f91005 0x17b40ea40058ba6 0x174e303835283ab))) (q (q (w 0xd4a2f6c60906a5 0x183c1a946078c1a 0x128630b84a086a7 0x174a0eac62303a9) (w 0x18942fa45d38c46 0x17b631285ec8beb 0x180a2eec6210bb9 0x188425046038c42)) (q (w 0x1630f80048943 0x181a2efc6150bbd 0x17ec2ec46078c2a 0x17a62fd85e88bb3) (w 0x17822f5c5fb0bd5 0x17ec2fc45e18bf6 0x179e2fd85e68bf3 0x200a2fdc5570f45))))))) (q (q (q (q (q (q (w 0x15ac3df42ef85de 0x183626886c88c13 0x95c3c38015033d 0x13cc0fc858e833f) (w 0x18563a0872e8c1f 0x185e1d984d9069d 0x187e13982790d2d 0x188634d831b0d41)) (q (w 0x1d742d0821305cd 0x35400546238ae6 0x8fc0cd82568c4b 0x1b223dfc5570f47) (w 0xa6432d48038996 0x6b40054297852e 0x183e307858a9037 0x207623483a7092d))) (q (q (w 0xe76265839d0a2d 0x207e27e81af0971 0x16842d181ed0ff9 0x11cc16b83030602) (w 0xb5418147fd8ac6 0xbbe3ff82ef1043 0xc0411382310f9d 0xb3418147cf860a)) (q (w 0xbbe17783009047 0x904412c01904a5 0x206409647b78f6e 0x7d4279482784a2) (w 0x163c129882986da 0x20ae2a185470b1a 0xf8c2c781ef0e75 0x20b62b985a08e77)))) (q (q (q (w 0x1ede12087b704a9 0x20be118822703b9 0x20c61c9839706a5 0x1672419c4530909) (w 0x13a241ac4f7089e 0x99a274c6070c36 0x15ac11f80e1059e 0x20e62b1882c906f)) (q (w 0x20ee16882d70ce5 0x13ca213c4271065 0xb5c41c483386da 0x163a41ec5bb08e6) (w 0xc94297483f86da 0x210e2dd882c9083 0x1222422c4e10a21 0x17cc14f4397872e))) (q (q (w 0x160c14281d583aa 0x15c42c242858b12 0x211e2dd87168be7 0x1842424c4ed0ded) (w 0x9521d0c3a10ba6 0x16dc3ae4611847e 0x2136171882c9097 0xb4417f82ad1019)) (q (w 0x374005484f8b7e 0x1622429c0e310a3 0xa542f941e183c2 0x215601484aa8be7) (w 0x215e15882af0cd9 0x21662ab82b10c21 0x14a2013c02710a9 0xb4417f485589fa))))) (q (q (q (q (w 0x16dc2dd86c090b7 0x1ba42df86c290bb 0x13f42d1485d90ba 0x7600e800a90bf) (w 0x782430c0990ccd 0x13f42e441e183c6 0x1bb2431c5a10b4e 0x14043ae48658ad6)) (q (w 0xaec276871690cf 0x16dc38048698aae 0xd7c37a47018aae 0x10bc242435f86ba) (w 0x13fc0da84b890d7 0x21be2db886890db 0xb4442782331019 0x1682427c5bf0aca))) (q (q (w 0x16dc43488718e82 0x1bdc40648738ae6 0x1bdc3fb48758b7e 0x1fde2df82330452) (w 0x20e43ae8213102d 0x384386487790d2 0x8cc11481dc90f3 0x21a643486f690f7)) (q (w 0x1ad243ec54d04ad 0x1e84315487f885e 0xc941ad47a18cae 0x220e18783509103) (w 0x22161b283130699 0x142a412c82504a9 0x20e43ae88878426 0x22261e5800a9073)))) (q (q (q (w 0x21e2445c3130691 0x14043b9488d847e 0x140c172859e8ee7 0x8bc11281dc911f) (w 0x224e22c84869123 0xfa244ac1a704c9 0x135440f489788da 0x169c27b84a8903f)) (q (w 0x15642c2856d0a62 0x226e1c283389133 0x23408e44af895e 0x11341ab8448913b) (w 0x142f180c68893 0x31e1ff85cc800b 0x41a226c3f70ee1 0x1eb22e6c055015e))) (q (q (w 0x178e2e086f7055a 0x1e0a12dc55704b5 0xbba3b8c3030416 0x1714177c2d10aca) (w 0x15a43f247ad8316 0x158427e87f68fcb 0x227e06c83ec8fef 0x1ffc17f851d108d)) (q (w 0xbba28ec78d0a06 0x16ec3c642ef8b76 0x3643a583ee9143 0xacc3f087b08e97) (w 0x13e418c84a68fc3 0x228e37b83008633 0x30c3e648a5902a 0x4040158106914f)))))) (q (q (q (q (q (w 0x172c2fe830c9153 0x17f62c885a6861b 0xc02455c2d104cd 0xadc0bf88ad8b76) (w 0x1a5432c88af85a2 0x17f62a685fc9163 0x1a4a459c2b305f9 0x100443548b58996)) (q (w 0x1fa610987e8916f 0x22e606d80df0015 0x147245dc0a90015 0x20143e848bd90d2) (w 0x6ea45fc1b50a0e 0x82c3d848c1806a 0x5bc16b83010b46 0x1fa43ba42c98592))) (q (q (w 0x230e3a085a30b42 0x14aa462c2050375 0x2c445d48c78766 0x101c1d9849c9177) (w 0x232e02987589193 0x233604c843107ad 0x502467c5030b45 0x1212468c5a3042a)) (q (w 0x125a469c4570296 0x12da46ac3b3080e 0xc9e2b08505064e 0x235e2b084fd0b39) (w 0x236628084690b45 0x1cb246dc2370ead 0x5d408048dd846e 0x238602d810291bf)))) (q (q (q (w 0x1c4a471c505097d 0x15cc44747138ace 0xfb41c183ee91cb 0x5cc02c80fe8707) (w 0x100620088cc82e7 0x129a466c1550909 0xa2c2d044a789ee 0xdc1f6428b851e)) (q (w 0x221c2d0428f87d2 0x152c14748878b3a 0xf2c04748e78a86 0x23e06680a70486) (w 0x149a474c467092d 0x11843a648eb840e 0xdf41bf85a288c3 0x1d361e4828e86fb))) (q (q (w 0x14a2389c3cb0e25 0x16dc47243a5874a 0x21de2db887691cb 0xfa226ec1bf09b9) (w 0x6c40e648ed8672 0x23c61e483ec91df 0xd42479c5730f5d 0x12408243518766)) (q (w 0x23de0d7826891eb 0x219a47cc05b0209 0x15943c8486788d2 0x1594171826c8f23) (w 0x43e087829091f7 0x16f41aa83a70ee5 0xfb419a88888ee7 0x1c82444c56707d6))))) (q (q (q (q (w 0x8940e747218442 0x15a413241ab8356 0x23fe1e183e091fb 0x1752480c561096d) (w 0x158425e45d58ad2 0x197a481c4fd097b 0x131418c4905857a 0x5a40aa862a8633)) (q (w 0x13160b3875a82d3 0x1d6e2e0817b0ff9 0x1ff604b80a1057d 0x1182483c42f0f09) (w 0x1eca230c43b0792 0x1ece2a585450b72 0xeae1d183ab06b5 0x1b9e26384cb0dcd))) (q (q (w 0x7723fdc7410ff5 0x163c2c581f9050e 0x242e1fc84849213 0x440e4490d8b6a) (w 0xf2444b4011802e 0x54c24348978ac6 0x10241f5490f8736 0xe2c285491181b2)) (q (w 0x15343e44215842a 0xc043d887e10f93 0x1f862b282d10b82 0x22521b9c3730645) (w 0x119c4884913859a 0x1efe05787be922b 0x245e0cd80130399 0x24660d6808d01cd)))) (q (q (q (w 0x156c2d3844f07bd 0x10fc279858c9237 0x247e0ba8300923b 0x1e3627e85610f19) (w 0x12ce2aa84b307e5 0xfca490c1970395 0x1bda491c5a70a96 0x1bdc3e14925855a)) (q (w 0x1f0e45288150f06 0x205606a804701fd 0x12ea1d2c5010749 0x742452c1b1065a) (w 0x7ec27949278332 0x24a61f1812d06de 0x103a3cac40d0f29 0x24ae08080ff00b6))) (q (q (w 0x1ffa1cbc42d072d 0xb44450492d8a06 0x14c083492f8aca 0x1c4e06687129263) (w 0x1e32499c56d0b41 0x102c389478d8b6e 0x20762de881c8e27 0x6aa40fc561103d)) (q (w 0x15ac3a541ab89aa 0x1cd62dd87348e97 0x21ca415c5391055 0x158c41c48738aca) (w 0x1f0e2df87c29073 0x22fa434c5bf10d1 0x15743cd48bf8ad2 0x1f860bf87e08f37)))))))) (q (q (q (q (q (q (q (w 0x230a47fc55b11fd 0x159c25948c38aca 0x218e2b088628967 0x147245ec5bf1179) (w 0xd541de451d8b76 0x9fc34743bd877e 0xefe17088be84ff 0xd7a45fc3f711fd)) (q (w 0x158c43b435f886a 0x23fe2d6848490ef 0x221245ec5571179 0x1b8200dc34d0036) (w 0x11a42ce49358992 0x24de29d85390a0a 0x197a49cc5b90eb9 0xecc208493b8886))) (q (q (w 0x213249ec4990936 0x15942aa484d8aca 0xaec1f1493f8ae6 0x10fc1ad494189da) (w 0xf4a4a2c43b1287 0x1a0a4a3c5350806 0x1a9432a86b51022 0x11c0d681cc9293)) (q (w 0x25361b484f29297 0x253e2f6861308bd 0x15762ae831b07c1 0x25462b183c907e5) (w 0xc341a9842907a1 0x1df41e84953857e 0x176c051477d886a 0x29c08045cb8b96)))) (q (q (q (w 0x8440e445db819a 0x200e40186e292ab 0x1ba24abc0c90015 0x195a4acc5ad0b62) (w 0x18a20afc62b02be 0x57e0af814b02a6 0x256e1cf839b0d99 0x25762b1846707e5)) (q (w 0x257e1d784410935 0x14524b0c2cf04c5 0x1f42101c1ff0406 0x78c2744963835e) (w 0x1b20f1c5110a2a 0xe41f5406d85ca 0xbc1f544e9806a 0xca43d549658056))) (q (q (w 0xea41ad47ab8ace 0x16e442643a98762 0x259e20c84768763 0x9a24b4c3990d89) (w 0xe6c31d496b8b2a 0xeb4291496d8d9e 0x1ec43dc452389d6 0x25be1cc85fe8f73)) (q (w 0xf2c2b580dd07d9 0x24b649688a092e3 0x25ce0e780150395 0x4b2404c8090d1d) (w 0x12f24bac1fb03f2 0x36413344bd8f02 0x1da4bbc5530a8a 0x1de026882f00c2))))) (q (q (q (q (w 0x159c0d883350975 0x25ee04185ca92f3 0x25f622a84510c15 0x98c30a81a70ec9) (w 0x26063a085a692ff 0x1b161fb84030d89 0x2544c1c3090ebd 0xfec3fc83d1013a)) (q (w 0x261618e83170786 0xcda47bc56911ed 0x180c191402f805e 0x36413446038c16) (w 0x4140438106930f 0x139627285ee9313 0x230613288c104cd 0x1e2a4c5c5610b3d))) (q (q (w 0x15a425f826d062a 0x263605580fe8f17 0x4124c7c4930d1d 0x294005499181b2) (w 0x8fc13249938156 0x14c0cd81cc932b 0x26662a08264932f 0x160a4cdc28f11d9)) (q (w 0x98a4cec56f0852 0xe419c499f81b2 0x242e217890a9343 0x1132019c0330671) (w 0x1df24d1c7cd01d6 0x2b4495477d8786 0x238620588e0934b 0x173a47cc40b11f1)))) (q (q (q (w 0xdd428a49a78142 0xa44bd451586f2 0x156c3e683db1353 0xec24d5c3f70786) (w 0x16e441643b188d6 0xd7c2718516935b 0xc410781ba935f 0x5c447d82e30282)) (q (w 0xdcc1ed48fb88d6 0x10a42b7858486e7 0x241615889048853 0x26c632e87d70cbd) (w 0x164c36085a91089 0x155c2b987010e72 0x26ce220835a908b 0x24f449449b5887a))) (q (q (w 0x110e0c285c50886 0x24f6353884d0ce9 0x26de0b781850cf5 0x1b924dcc8590d5d) (w 0x110c37249bb8aae 0xa12221c6670db2 0x16ac28b821b03c2 0xa0e141868e8437)) (q (w 0x1a724dec70d0ce1 0x1a5c33886a50762 0x26fe2b2826c8763 0x12224e0c09b0d3d) (w 0x19ea4e1c1670b6a 0x209a4e2c6ad1022 0xabc41349c78572 0x2b439f49c9815a)))))) (q (q (q (q (q (w 0xc2c18b875e8e7f 0xac42e283049397 0xc144928302939b 0x197c39f86a6924b) (w 0x204434049cf8d86 0x211432f49d18d66 0x2722422c6c3120a 0x274e33689c982fe)) (q (w 0x27264e487030cd9 0x193a4e7c9cf0c8d 0x201a4e4c9cf1392 0x1a64352865b115e) (w 0x1ad2404c9c91012 0xa0c4e448af8fae 0x1b64218842f084a 0x2726249827f04ea))) (q (q (w 0xb3616382cd03b9 0x272434f49d584ce 0x10dc3af49c9889a 0x1d3a3afc09d0856) (w 0x276635a89d7847e 0x124edc4d31205 0x20c063809d0296 0x273e4e78698818f)) (q (w 0x274e35289d30ca9 0x22aa4eec3af06b5 0x24ec35d48ab8aca 0x199c3f086bc9277) (w 0x277e35786d90c9e 0x1a724f0c4930db1 0x124c35686bb0fae 0x1f3405a827b04fe)))) (q (q (q (w 0x11d41ad49e384ea 0x279e381869e93cb 0x9fc13a89cf13a6 0xa0c212842f0862) (w 0x26aa4e9c27b13c6 0xf44486800f02c2 0x26ae14183f70786 0x1a7a4d8c9b10cb5)) (q (w 0x26a24dcc6e51372 0x1f341e883db001e 0x26a61fb83c30ab6 0x31a4dcc9b90d79) (w 0x156c3e683db0052 0x26e2063c3f70786 0x9d44d480c70b5a 0x272404889d31356))) (q (q (w 0x26ae4f1828304f6 0x2022002c1550009 0x26a2404c4250862 0xc40dd40c7818e) (w 0x153428184fd137e 0xc62b285a10b46 0x26e6184831d1395 0x26fe0a0838b0b4d)) (q (w 0xd4c1f080c10ff9 0x25c1e183091372 0x274e22e845b1393 0x34417180310281) (w 0x278e0c586bc8063 0x20c41a983610a2d 0x159416888428a2f 0x210e35786bd1063))))) (q (q (q (q (w 0x19b2060c0c107c1 0x195435a86df0fc2 0x1e4433a49e98d86 0x27ae2b985bb0d4e) (w 0x16824c5c4fd1315 0x20224f6c56505a2 0x202613f827b0506 0x184c18e80c108bd)) (q (w 0x600085ed0bfe 0x3064f088090899 0x27b222fc9c50c99 0x17b634b86990ae6) (w 0x1aea309c0950ebd 0x1b7c356869d10b2 0x24413d849304fe 0x274432946bb8182))) (q (q (w 0x191c40886748ebf 0x22b242cc8591013 0x22b641d82b102ea 0x17b634c85bb0bd9) (w 0x1fcc32288ad0ce5 0x252413f85ed10b2 0x30404886bb08ae 0x9ec4d5844f0506)) (q (w 0x62c2f183008183 0x216613a80c08d77 0x218a456c1bf0afe 0x1afe3f986bf0e82) (w 0x1a8a3afc7c30ebd 0x20ec180875f0b7e 0x17d414f81df0d7e 0x25ec1f083230c02)))) (q (q (q (w 0x115422b8479089e 0x9403a43238526 0x7840f2803f0382 0x17dc2f2829f02d6) (w 0xc05185df0bba 0x50c090821b0646 0x12242c4856d0ae2 0xc241b083630efa)) (q (w 0x9ec14183c306ba 0xf3c0df89ab08ae 0xfdc2d68275001e 0x1ac03a40038ab6) (w 0xa7c0e981e103d2 0xfe0f38194804b 0x1ae10f81e109cd 0x6940e9820309cd))) (q (q (w 0x162401f806b0382 0x15c4244816b004a 0xf8429b833f0682 0xafc0418095010a) (w 0x17fc22b827b0786 0x17ac2f485d9001e 0x12841a985e70bf2 0xc303861b12fa)) (q (w 0xfdc13a80c10b5a 0x114445683cf0ab6 0x6fc14189ab08aa 0x19d411f8710804b) (w 0x61c080403f8fe6 0x190c34c862d00d7 0x1914035862e80eb 0xe6c03a803f0fae))))))) (q (q (q (q (q (q (w 0x10c1f08343016a 0xcf42078025063a 0x9d406080030bfe 0x156c1e183d9001e) (w 0x22b4141827b07ee 0x115422b84790122 0xe0df89ab08a2 0x1b94012c42f07a1)) (q (w 0x22b41fb83c30006 0x1dc435d400393c2 0x1fca01fc5c10316 0xa74273406b9012) (w 0x133c29885830b0a 0xc6c0218619004e 0x17fc2e982bf0aba 0x4842c4404386a6))) (q (q (w 0x10c1ae83610912 0x26ac2288455012a 0x94007842f037e 0x156c1fb85ad0786) (w 0x157404180a28087 0x3c1a985ff0bc2 0x1ae3af806a80eb 0x1a6435185bf0061)) (q (w 0x1ac32188070ce2 0xd84244821b0286 0x94021807506ba 0x9d4060842f0b5a) (w 0x9ec14183f70786 0x115422b8003089e 0x27840df89ab08a2 0xc640486a68007)))) (q (q (q (w 0x157c326817b0c7d 0x5fc0c586648087 0x178c01f85a280d7 0x216217844c807f) (w 0x277a051c45f0d39 0x2140df82830ff2 0x170416440038006 0x216413a80028183)) (q (w 0x204432b4003837e 0x6fc13f41958cba 0x1fa44c040038006 0x7062f686a4834b) (w 0x19ca0e9c61307a9 0x13ca0f2c73f02da 0x1c042c9836f12ea 0x1fa43b041e7825a))) (q (q (w 0x15cc3c382551302 0x159443841e98aca 0x80e2dc85730e12 0xaf42b9855703cd) (w 0x86e056816d03cf 0x87e00182830c81 0x1c8213fc5030f05 0xc0c18082838542)) (q (w 0x193402182d70b82 0x1b72021c6470c7e 0x1dfa14ec5c10b7e 0x27b40cb82ad0a76) (w 0x1c8a14fc23f1186 0x240a15fc2af030a 0x26c1e9431d89aa 0xd0634c86470647))))) (q (q (q (q (w 0xc0c18082210f61 0x6141b1c2d10b82 0x1cb4141891e8737 0x19aa141c68105ae) (w 0x1a8c340809f0592 0x19c446e86a2879f 0x9fe13f82fe88bf 0x13641e686f70ef2)) (q (w 0x228a250c23700b6 0x2494110822b0f06 0x16c26c8350899f 0x12241cb896e8a6f) (w 0x80409082848abb 0x26bc2c4851103c2 0x48600785ff0ec6 0x24c07689b90685))) (q (q (w 0x157423f81210c9e 0x3c22884550496 0xfdc2d683c3004a 0x133c0b7866681db) (w 0x16fc327867d0132 0x115c10f80ed0dc6 0xfdc1e183d30dca 0x19940bd865681db)) (q (w 0x1704267416f936e 0x2640b786d9050b 0x15c40ea40438086 0x162428881e10402) (w 0x1d8c1ae89af0efa 0x24c1f089b90bfe 0x3c32780b90132 0x156c1e185ab07a2)))) (q (q (q (w 0x193a049c24b07ee 0x24c37182bf10c2 0x10c22e845b0b82 0x3b4372821f0db2) (w 0x10e1fb83c307a6 0x7f42b8836109c9 0xa4c3d885850b12 0xc1411586f68127)) (q (w 0x270432740ed8602 0xf0c1e9804302df 0x1041a1404387ee 0x179c3fe89b902d6) (w 0x3c4d785170bfe 0x1a3a020c097013e 0x115c33e41d58006 0x1f0c0c586d883fb))) (q (q (w 0x103c4658666857f 0x33c19e89850016 0x1b9433e81210192 0xf840a183d107b2) (w 0xf0c2ad83f7016a 0x15740a1847f1256 0x11442d883d1001e 0xf6423c845708aa)) (q (w 0x24412583f70786 0x17040c5803e89cb 0xfc27286d8807f 0x7f201fc44f0122) (w 0x16fc11b82bf0e5a 0x246a01fc03f0dc6 0x2d406785470b22 0x42c09e813f0522)))))) (q (q (q (q (q (w 0x8d411587210eea 0xb5c0bf82fd0442 0xf8405a81008217 0x17fc19e89b9081e) (w 0x42c149858906c2 0x11444ac80250d02 0xf6423c845708aa 0x113c1fb855b0786)) (q (w 0xf42012c17f0dd2 0xf3c3ca86cd13a6 0x5fc012829d0dba 0x27c05080970cd6) (w 0xfdc2ad83c30d46 0x20ea012c091089e 0x5fc181823584e2 0x115c22f809f0cae))) (q (q (w 0x27c03542bf8e5a 0x1ec4333406b8e86 0xc0c34f809f05aa 0x8dc15f806b060a) (w 0x75401f80250b7e 0x14c00540258086 0x41c45480c9057f 0x48419e840f0202)) (q (w 0x50c04886a50ce2 0x19b410c80408243 0xf0c16b810b05fa 0x50c1fb85b101d2) (w 0x8d417e43cf813e 0xf3c34180410432 0x3c2ae814301d2 0xfdc1e185b107a2)))) (q (q (q (w 0x179c10e816a846b 0x15c41b083530bde 0x1042c2858903c2 0x16c41e8800f0aba) (w 0x10604f83f70786 0xb5c35a80d112fd 0x1a0c33682b304e2 0x3a411a82930082)) (q (w 0x157423f8121013e 0x11442d883d1001e 0xf6423c845708aa 0xfc22783f70786) (w 0x106012804303aa 0x253c39682190a29 0x48634e85c10ce2 0xfd404989850cb5))) (q (q (w 0x27b434b812108ba 0x1614184856d082e 0x3b434d82930f0a 0x1a742d585c10f2a) (w 0x24e22783f70d4a 0x170433d810b0cc9 0x304392410b81da 0x16c1a1840f0e2a)) (q (w 0x2d408080ff007a 0x253c1bb837507c2 0x16142c4841706c2 0x156c1ec85ab07a2) (w 0xfdc227810b0526 0x304336410b8786 0x113c08586df0d06 0x1d8c12685888183))))) (q (q (q (q (w 0xf0c2d583d11392 0x117405083f70ab6 0x27241e840a188b6 0x28436f87950d9e) (w 0xf0c060845d08b6 0x24c04f83f70ab6 0xfc012804100d6 0x9602181d50122)) (q (w 0x113201fc2d10d5d 0x1d044064025804a 0x17f40a040418aca 0x344171870d02e6) (w 0x1af2021c565102a 0xb243334025804a 0x193c04c85bb0cfa 0xf0c1e98457089e))) (q (q (w 0x110a049c02507ee 0x193c04c89c10562 0x1aba050c57f0122 0x42e32780c184ee) (w 0xf6404980a107a5 0x9422783f70786 0x1cd412087208127 0x155c158825104aa)) (q (w 0x3b415287208143 0x19c4090c1750e5a 0x21a4393416b8b76 0x16ec158828302e7) (w 0x1bdc390830283c3 0x3b415a82a5043b 0x16ec0b942358b76 0x12c40e441738562)))) (q (q (q (w 0x8ac0cb83cd0a16 0x20ac279859d03ae 0x3e4223835902e6 0x2b4076836d0316) (w 0xac438180a1108e 0x3e62dd85730aae 0x1132141c18b0469 0xf3e05082c98122)) (q (w 0x8d41fac1750e39 0xf3c0b5876d0887 0xfdc1e1845703aa 0x8d21e7c0250126) (w 0x75407c83d300d6 0x113c1fb83c3079e 0x2472012c093004a 0x17ec390873b0aee))) (q (q (w 0xac44e687230442 0xb1c390406b8aae 0x208a049c3050602 0x24c15287ff0e42) (w 0x9601286bc879f 0x233a23fc88f102d 0x954258c76105ca 0x15cc437847f0a8e)) (q (w 0x1fac308447f8aae 0x90431144e58aae 0x239440b45158a8e 0x14540cb836d09e6) (w 0x94438b858f0a8e 0x13942ab857304aa 0x24e428d89288a2f 0x15cc2c783e30a72))))))))) (q (q (q (q (q (q (q (q (w 0x23dc285455d8936 0xf8c1bf851b01e6 0x1c7a079c49b0932 0x26c322449b8a72) (w 0x4c448c409b8d2e 0x774122829104ca 0x193a2afc56512fe 0xcfc2ff45719386)) (q (w 0x11322bbc0b507c2 0x15dc133416f82de 0x15de2b2823f06ba 0x15dc17182810c7d) (w 0x5bc2b882730d5e 0x3c228845508ae 0xfdc1e1855b07a2 0x9cc357416f889a))) (q (q (w 0x114440881fc88a3 0x1a820fec02502de 0xa5c0d181af1132 0x344171816d0e16) (w 0x159435286710086 0x115c227861f04f2 0x16d4226868f0122 0x940b781fd0006)) (q (w 0xa04139864481a3 0x7f6228802482df 0x9214bc8110cf9 0x1d022b8c64f0502) (w 0x6bc005826504d6 0x1d40c086e1102a 0x173c04080950cce 0x19f422e860b0002)))) (q (q (q (w 0x75436c85651022 0xf44007809101a2 0x11341fb83c30ab6 0x3a40fe823f0496) (w 0x6043ca40018ae2 0x1b6434786c90cce 0xc241b085890532 0x34400185710002)) (q (w 0x16bc1e8844d0122 0x61fb83c3004a 0x66c33e88b90e19 0x16141498251043e) (w 0x8fc2d7844d0122 0x422d8417052e 0x193a000c02503fa 0x434f40758502))) (q (q (w 0x1bba000c02504f2 0x2060d3800b054e 0x1c3413280df01b6 0x8fc2b2809585c6) (w 0x103402d861681a3 0x600086e4852f 0x50220bc40d0a6d 0x158416e85a3042a)) (q (w 0x234216ec81703ba 0x2440f4445b85ca 0x8fc2ab844f089a 0x190a000c00103fa) (w 0x7a63bb863d013e 0x1a7a0fec45b05b9 0xaac2ae40018002 0x9413c800085bb))))) (q (q (q (q (w 0x1ad413b86548003 0x1a9c13b8646804b 0x1094012870302de 0x1b0a22dc001085e) (w 0x2c37782af04e6 0x5b449580c9019e 0x1a0c34a866d0d6a 0x197a29bc09107b2)) (q (w 0x157638186750436 0x19720f2c27303c9 0x15740f2857184e6 0x15c422b809103ce) (w 0xc22d85370aba 0x10bc22b8479084a 0x4229bc0010862 0x1b409f820900de))) (q (q (w 0xa9c093805f05ca 0x14c0cd86ef003e 0x24ac06480cf0016 0x1a5433680ad02da) (w 0x7940f340118d06 0x442ae8667015a 0x10bc1e183d5060e 0x115c1ec844f08f2)) (q (w 0x421883f7084a 0x1c02008c45b0006 0x42036c5b70962 0x34433640118a6e) (w 0x13dc4f5406f8d06 0x3463818845127a 0x1d0400581ad04c9 0x175c3b3877f032e)))) (q (q (q (w 0x155c2b2823f057a 0x49c140863c824f 0x113c10f806f01a2 0x10c42178457084a) (w 0x34612e800108f6 0x3a40ca873f1291 0x10c4008825d01a2 0x460008457085e)) (q (w 0x1a9c2e08185099d 0x34610f86ad02de 0x6560c2816f0c8d 0x191c15785c101d9) (w 0x9dc326819504e6 0x18f2068c21f01a2 0x346068865d04ee 0x406884390049))) (q (q (w 0x1c0c0b786a6804b 0x960008425004a 0x94068c2770c9d 0x4436c40258022) (w 0x79e13989e2832b 0x79c13982850d79 0x940ca86af03aa 0x66c3aa87f4804b)) (q (w 0x12b433f41e7832e 0x2d413488f70346 0x253c1bb8379117e 0x421a84150ab6) (w 0x253c1bb88be857b 0xaf21bbc70d016a 0x8fc0ea8565012a 0x2541bb8656812b)))))) (q (q (q (q (q (w 0x10e421a823f082a 0x6942af40958002 0x94429d81970e82 0x6962b2823f0c22) (w 0xae415387411129 0x6962b2823f034a 0xaf60ca81850d79 0x144c2f784fb0c05)) (q (w 0xa543298627073a 0x8bc17682810b02 0x77c0cb81c90432 0xac13282c50e82) (w 0x15940738021035a 0xf84010c5af047e 0x2c0d68269016a 0x69405480b1057a))) (q (q (w 0xfdc2ad83c30306 0x40ea8435082a 0x254097845d089e 0x8fc2b28011032a) (w 0x6960a183d9004a 0x197a10cc5c1053d 0x1af214ac63d0502 0x65401281d50432)) (q (w 0xa9c395429f889e 0x4aa15ec2e10e82 0x69c07382a7011a 0xaf43768265035a) (w 0x189a095c23f0aca 0x724116802102a2 0xac3a083e1032e 0x6b41348265016a)))) (q (q (q (w 0x2a405882810016 0xa540d2829f0256 0x254097845d0432 0xfdc2ad83c307b2) (w 0x159411f8011082a 0x65421c81d5086a 0x113c0008425004a 0x99406580808023)) (q (w 0x159411f82bd0dda 0x2b40c08815015a 0x2060d6874e8043 0x75400880210ccd) (w 0x65401280010872 0x16c20681028023 0x4410186e4812b 0x113c0008425032a))) (q (q (w 0x872008c69f004a 0x170407682a30566 0x3cc2dc82dc804b 0x24242a089390556) (w 0x16e42b985a105c2 0x35439840f38aca 0x421786d88257 0x69613e8644832b)) (q (w 0x169c32984f703c5 0x213417185730b6e 0x113c13e86550c7e 0x6942b2845508ae) (w 0x11f423d842d04e2 0x1b640088001082a 0x5b433a41a5832a 0x10c34141e387ea))))) (q (q (q (q (w 0x10c33a42038d2a 0x78c10182ef0d12 0x80e13886ae8087 0x1ccc00542198022) (w 0x87634a86830d86 0x19d400582e30255 0x2ac10e82ef0d12 0x10e02181e3014a)) (q (w 0x196433684430cbd 0xc10c82790086 0x69422b80010862 0x1b64008844f032a) (w 0x4ae1b186bc8087 0x18f4322839b0c8d 0x193c13e8010832b 0x5ee0bd8672834b))) (q (q (w 0x1a9a0f1c27d0c9d 0x866343865d004a 0x87632c87e10d11 0x11e432e87470431) (w 0x62c0c0865e852b 0xa54095821c853f 0xa8e14f80030257 0xc0c161822b0ee9)) (q (w 0x1704168809313da 0x15fc151865f0127 0x87422780110496 0x69414f8003052a) (w 0x3cc32f42a38086 0xa7c15189e91062 0x113c0018295043a 0x10c23c8001084a)))) (q (q (q (w 0x4413c81a501d2 0x113c42186c281e7 0x62c00080f30872 0x4413c81a50086) (w 0x1a9c11a86b4834b 0x1a1c41886888547 0x24c36142ab8d2a 0xc15582a31086)) (q (w 0x47c021824b089e 0x407984390022 0x9c40088279034a 0xb640ee40018022) (w 0x16b4485401185be 0x1be03786b48087 0x155c05086110d4d 0x1bc48282c90127))) (q (q (w 0x69605a87cc81e7 0x87c07980990899 0x3ce0a180430c9e 0x75c0d7851d0a15) (w 0x99c4bf89610a82 0x159416881391142 0xd0433886a508ea 0xf0c07981c10d2e)) (q (w 0x50c021821f07ee 0xaf442b872681e7 0x1ad433686c312b2 0x241404942678b52) (w 0x2e43e6409384ce 0x243432780f304cf 0x268c06340f38286 0xb262d680850086))))))) (q (q (q (q (q (q (w 0x1ed2037c26700dd 0x1f3405a82678fae 0x1a9216cc2a3047e 0xb641a082dd846a) (w 0x87c1fb83c30c9e 0x12079c2c901e6 0x243400780291346 0x113404183d107b6)) (q (w 0x156c1e180f30f9a 0x49c32f400587ee 0x87c03787030d4e 0x1be218842f084a) (w 0x88411b89630a15 0xfc417f83890a82 0xb442dd82b71142 0x1a64352865b0aca))) (q (q (w 0x87c03781c10d2e 0x10bc3278431084a 0x49c31e406f800a 0x87c32186550c8a) (w 0x10bc218806f0502 0x22ca002c001000a 0xb444bf806f8456 0x7a404d8143016a)) (q (w 0x87c04280430f9a 0x8ac2af40438496 0x21616882ff0442 0x21415a81a512fd) (w 0x195416885730b76 0x195411a83d90c8a 0xf0c1a080430646 0x10e125821f07ee)))) (q (q (q (w 0xbbc2dd82b70109 0x191c32a863d0ae6 0x87c1ec827d0c8a 0x140218431085e) (w 0x1f32002c0750002 0x14021c64f017a 0x236c32d40058002 0x273c04986a50d46)) (q (w 0x24e2d885a901d2 0xc607481e10061 0x2524018816b0d31 0x12844b6403181d2) (w 0x26e2d486a512b2 0xb4411b892d05fd 0x1a5c35180f38aca 0x16a40c3809b0142))) (q (q (w 0x139434c409b8b62 0xb720b5c6c30d4e 0x26e241809b099e 0x26a063c0c70899) (w 0x244049816b0296 0x16a416481d507ee 0x26c2049c0e9018e 0x26e07489cf02fe)) (q (w 0xf4a0b5c8af0d49 0x31c2d880310126 0x3a41fb83c30592 0x8d40b5403183aa) (w 0x273c3e680b50136 0x754018842f0862 0x3cc335403181d2 0x2562049c65d0cda))))) (q (q (q (q (w 0x5fc11a82a30ede 0x16c42d685a90126 0x31e1c2859c8137 0x24424281431255) (w 0x11e41fb83d9089a 0xf0c3b6809a81e7 0x1d044bf416b87ee 0x3cc0b586bc8383)) (q (w 0x5ae3e680b503aa 0xb2634388b10d11 0xb440e0817f00dd 0x18a2037c6b50cda) (w 0x61c2438093073e 0x16ec11a814302fe 0x26c3e680b500de 0x1af400182c907ee))) (q (q (w 0xc40b5842f0862 0x1f3405a80f28063 0x256446e881280df 0x117a049c5ad0b52) (w 0x24c0f084430eda 0x16a42d887cd0186 0x9741fb83c300de 0x269413886a480df)) (q (w 0x30c22183f50cda 0x11e41ec87cd016a 0x7540378431085e 0xc600080050062) (w 0x1af2037c46f13c9 0x140c29340318062 0xd9c15487611122 0x15cc275858b0b1a)))) (q (q (q (w 0xcfc18640938aae 0xf44041800f06ba 0xf6c014844d0902 0x1f341e1855b07ee) (w 0xaf4376409b8b6a 0x1a942b280ad01e7 0x5ae34a86b50cda 0x1a1c32c873f0d09)) (q (w 0x1c1c1cf862e83c3 0x16dc0a1817d0d66 0xf640938739134a 0x2d434f857308f2) (w 0xaec0cb877e824f 0x197432d87f50aae 0x2d40b581e1024e 0x1a940b689a4824f))) (q (q (w 0xf6434a88130cda 0x86c337416b816a 0x26920f0c6590d0a 0x78434f847903ca) (w 0x2d423c825d02d6 0x10c409380c307b2 0xc04d8425085e 0x1400080310f9a)) (q (w 0x24c037806c800b 0x14333406f8b6e 0x4018809b0862 0x862002c03104f2) (w 0x47c35686a7030a 0x26e0ca864c8063 0x1912093c39b0d31 0x43e6416b8f3e)))))) (q (q (q (q (q (w 0x2d411f8266832b 0x784093869c83c3 0xc608f80310136 0x1a5c14280b902f5) (w 0x26e35686450d4e 0x7a404c87d70c8d 0x1f5c0f08646823f 0x47c2264127816a)) (q (w 0x2d401889b10136 0x87c0028003032a 0x190c05c83b0823f 0x26c4d881270872) (w 0x47c3e680b50062 0x87c00280010006 0xa12018c0010086 0x75435e86d90316))) (q (q (w 0xc634f80050062 0x2e411f870d0cf5 0x26e05a864d0d5a 0x195c079c56501e5) (w 0x2d44d480b90ce6 0x47e22680910f9a 0x1c3408f80990c9d 0x113410f86af047e)) (q (w 0x47e00087cd016a 0x11fa04dc09b0f99 0x2e432a412788d6 0x2441e941958d06) (w 0x18f405c865683c3 0x8fc38686ed057a 0x2d410f86af0aca 0x22ec31e41e58f9a)))) (q (q (q (w 0x2e445d865683d3 0x1c3413481ad03d2 0x7943578565047e 0x10e43e680b5043e) (w 0x1c34384819483cb 0x7940b7823f0382 0x26c10f87cd016a 0x14000811f084a)) (q (w 0x14c43be409b8062 0xcf419084a912a6 0x188435084f7001a 0x6b40d785a70016) (w 0x11ac38582e30346 0xf6c2d7854d048e 0x2dc1d889bd0ce2 0x1f3405a80b90176))) (q (q (w 0x190c34e86970aca 0xfdc2ad83c30136 0x87c01880050002 0xc32021c0010086) (w 0x16141b0856f1396 0x26a404e82990b12 0x3a41e983d10106 0x156c1fb83db0052)) (q (w 0x26e2d787cd0786 0x1d2445380f30d59 0x1a3433280ad134a 0xc6c334409d87b2) (w 0x8fc01088f70cc2 0x2b40c089c68043 0x2de34386590fea 0x2dc04a80210d5d))))) (q (q (q (q (w 0x8fc04040218006 0x2bc32e800b0103 0x2dc01080ad014e 0x10e421280b50006) (w 0x2d4001809d04e6 0xf0c2ad83f707b6 0x1a7c04d84390f9a 0x79c15d82528043)) (q (w 0x26e2ab823f0fea 0x2d404d82730d59 0xc34686df0f9a 0x1fd44dd87868137) (w 0x78405a86af047e 0x2763e683f70786 0x5dc28b82bb03f9 0x11fc05bc5b908d6))) (q (q (w 0x1b942dc867d08d6 0x30c1e980910d1e 0x26c3e680b5013a 0xba400183f70786) (w 0x1401880430042 0x14a204dc69f0002 0x1aba04ec3b309b2 0x1b6437285b909ca)) (q (w 0x400280310042 0x206c4ec40bb8086 0xc541ed40f38d6a 0x6a40e482090076) (w 0x93c3b0800b008e 0x2bc07985570e36 0x1f3405a80bb014e 0xfdc2ad83c303aa)))) (q (q (q (w 0x8404d86d9084a 0x400280310086 0x5dc03681fc8177 0x19bc2dc870908d6) (w 0x16e4093406d8d2a 0x272c0e940f38cfa 0x19dc21b842b062e 0x25407980b70cae)) (q (w 0x15cc3a883f70786 0x109403740958b72 0x19dc21589b880df 0x105c03780b78cae) (w 0xc1c2dc85730ea2 0x10344a6834880df 0x5dc0fe40f380b6 0x1bc07980b708d6))) (q (q (w 0x25404883d5060e 0x16e4384858b0ea2 0x1b437285730aae 0x2fc06283db062a) (w 0x2ec3e680b50186 0xfdc2ad83c30db2 0x10c01082e90006 0x109400080050062)) (q (w 0x1b62010c69f0136 0xc3c1b84005800a 0x123418d835b0c92 0x7dc247846908c6) (w 0x27b4005865103f2 0x6b40d782ff0606 0x98c115854d048e 0x170416881c10e5e)))))))) (q (q (q (q (q (q (q (w 0x2d413e86470c8a 0x1410f80010f9a 0x156c1e183db0042 0x84138800107ee) (w 0x23da018c02104f2 0xa7c0954043848e 0xb44115830280db 0x1b432f406f8b82)) (q (w 0x8740d281c100de 0x2004001829f052a 0x8400083f70786 0x841388031000a) (w 0x1a1c3d6869480db 0x1bc35e40958d12 0xa8c3e680b50382 0x9c4001809513c6))) (q (q (w 0x14010800100da 0x8bc29240018062 0x2001c4d509fa 0x23da000c02104f2) (w 0x5ec3564005847e 0xc62e2806a8043 0x1ae02380cf01fd 0x1b60d480470391)) (q (w 0x260a037c5690fd9 0x171c3b740958616 0x443bd81dc8137 0x25cc0d081ca8023) (w 0x7240f68740816f 0x1e0a05dc56504ca 0x233205fc23f1226 0x9fc2d140c388ae)))) (q (q (q (w 0x23ba062c5bf046e 0x62c01840cf89ae 0x135c196801a8063 0x2b4153825081e7) (w 0x33e02580ce823f 0xdb4093c419088d 0x28407d80ec8257 0x140c3bc41778562)) (q (w 0x656282833682f7 0x6860a082150b4d 0x105a0d1c2050379 0x6961d9829706d6) (w 0x9b20d4c3730901 0xeb429541c185be 0x960c2802483a7 0xc12076c7b101d9))) (q (q (w 0x3b20eac17f0f62 0x88418140ed82fe 0x3b60bf80ed05aa 0x23f412287a70b29) (w 0xf3c2b9808483cb 0x167c1c4882c810b 0x174446041e78ae6 0x7bc37b41e984ca)) (q (w 0x5fc3ab87170602 0xc4c1a541ef856e 0x5fc056825a83ef 0x1e34424852483fb) (w 0x1812102c7f709fa 0xf0c1e981a90ffa 0x183434541a98ab6 0x86e15b86668433))))) (q (q (q (q (w 0x1a2a10ec7890d1d 0x1c840e7421f901e 0x96e2608204845f 0x1db43334267843a) (w 0x8d40c586d90786 0xa0c36e427f81da 0xa5e28384b8852b 0x1b6a13fc27f04cd)) (q (w 0x8d4334818b0eda 0x9fc49a869101da 0x9fe00083c30c9e 0xa8e13389350d21) (w 0x1c0c07c812b0e2d 0x1a7c2ab803103fa 0x1a6c02d81ce8063 0xa9415887210f02))) (q (q (w 0xa8c3708031056a 0x4260827f0c9e 0x1b8412d88028063 0xc60008031067a) (w 0xc207cc781045d 0x16c07c40318b76 0xb44101869e81f3 0x1b8c11b82ff10d2)) (q (w 0x1324261885d0d1e 0x4ae018857f0002 0x8bc108809d0db1 0xf0c3b6409d80b6) (w 0x27414186c683fb 0x130443d868f03fa 0x1f3204ec0010992 0x1a040d384570fce)))) (q (q (q (w 0x16c0908295045e 0x1ffc04e86cd0d26 0x130c26484c1054a 0x4ac327821b0002) (w 0x4ac158869f0062 0x15fc00084c310ba 0x131c000409d8062 0x24d2018c031013a)) (q (w 0x27600081bf04ce 0x8605e80b90041 0x21435780bd0de1 0x1a3c2ad80e907b2) (w 0x21604286ae8173 0xaaa05cc09d0171 0x2742bf868504de 0x2e601880b9089e))) (q (q (w 0xf6404282770061 0x21605c803101d2 0x1c0c050842503c1 0x27404283c30d1e) (w 0x1abc0d380b6810b 0xac4137869e816f 0x1fec28186928173 0x2f615186870986)) (q (w 0x2e405e8721016d 0x27400084c10ffe 0x21415882a5056a 0x130c37040318062) (w 0x16ec01840858dc6 0x13b400140318d7a 0x7743c082968007 0x12c079409d8ac2)))))) (q (q (q (q (q (w 0x2e62b4896a816f 0x8ea05ec1590cc9 0x3ce03f80790412 0x4862c583690c1d) (w 0x4ae2b481b50381 0x1eaa0e0c41f0239 0x11b44a841e1880e 0x8262dc886683fb)) (q (w 0x21da10dc56910d9 0x61404d422f88e6 0x24e2db80928137 0x8120d2c40d0349) (w 0x135c07c42058b7e 0x8ee2e086ba81f3 0x7ba12dc23f0a29 0x61c03b41ef8b76))) (q (q (w 0x5de2dd817680ef 0x99e2a1854d04d9 0x4f2137c83f0e2d 0x59c31e427f821a) (w 0x24d4347428382c2 0x1a3426486da852b 0xa8e268868e852f 0x87e40788b5043d)) (q (w 0x20c0b080eb0b95 0xf4c0d4890d001e 0x14f4484842507a2 0xa44ed8901041a) (w 0x16d41ef83db062a 0xc4260855b0786 0xa8c10c84a507ee 0x235c22784fd0f1a)))) (q (q (q (w 0x414a85730b6e 0x1b6410481228053 0x235c2b085230052 0x13042b985b709fa) (w 0x41518219052a 0x1d02014c001043a 0xe2db878d0006 0xfdc01882790d3d)) (q (w 0xe2420e835a8107 0x16dc43980930ff6 0xc251893f10de 0xc42288557047e) (w 0xe041802907ee 0x24e2ab87610b49 0x3ae36484c70dc1 0x13fc0d5802f0979))) (q (q (w 0x14f42c7402f83b6 0x1d401841238a92 0x1efc3aa41a987ee 0x2140148083000a) (w 0x11440d480010006 0x1b2a001c3f70062 0x79a014c6cd0986 0xea403c403185a2)) (q (w 0x77203cc10d0276 0x5c403c4083840e 0xd5c23b407980be 0x32c021410d86aa) (w 0xc62b280308087 0x4ee2a2855304c9 0x6a615a86f71259 0x6ae0eb81d905cd))))) (q (q (q (q (w 0x76e2b982e51211 0xa20f3c46311ad 0xe8c24b40298dce 0x24e4a08092840f) (w 0x1aa20d2c18b0349 0x1eca10cc6b30996 0x9b20edc5b903b6 0x265214ac1b701be)) (q (w 0x142a151c1af0ad2 0xfcc10884b5070a 0x16842d1854b04ce 0x1e4c0e442678aca) (w 0x17c0cd811f0446 0xfa2111c05902fa 0x152c152c467080e 0xfa2154c56b0f5e))) (q (q (w 0x104c1f542ab8a7e 0xb262dc8838856b 0x2341448125022d 0x22400f42d98262) (w 0x2c0ec81fb03ea 0xa3c2798345068e 0x163c1f1853907d2 0x7e046813105b2)) (q (w 0x10ec24b83b30241 0x85c0ee40898aea 0x23c41f585671342 0x148428d86d306b2) (w 0x4d409980890776 0xd5c1ac81150262 0x125c24c81790006 0x10ec2c5858f03f2)))) (q (q (q (w 0x76c21140898aea 0x22621d85750112 0x108c09883ed0da5 0xc04485390a7e) (w 0x22621d84990aea 0x108c369801f11e1 0xd5c30785390a7e 0x125c1d985750006)) (q (w 0x1b4a00fc43b0932 0x76427941158006 0x23416c811707c6 0x9f413886448243) (w 0xfac00483388263 0x4ce14482d9022e 0x266a09ac28f0671 0x4ce099858f0a72))) (q (q (w 0x2241e4846111ae 0x12640c483bb0302 0x10ec2ba8359092e 0xc369801f06ae) (w 0xce410d81dc82f3 0x23c41f4828f01ca 0xf8c29c84ed0a3e 0x44c09281230b1e)) (q (w 0x12641ac83c908c2 0x15d40888089092e 0x12640c781150876 0xedc0bc801f0112) (w 0x1922088c43b092e 0xbfa089c4050806 0x45c1f182c70a42 0xa3c04682d901ca))))))) (q (q (q (q (q (q (w 0x1184099856711e2 0x125c2ba83590792 0x10ec24c81850112 0x5e400181110da6) (w 0xa043254111803e 0x23c208bc0030d72 0x118409985670242 0x6340c181170792)) (q (w 0x7c0bc81110776 0x125c2ba835706b2 0x7e044843b0932 0x2260b1814d0c55) (w 0x2662088c03904d9 0x118c4f641178a72 0x48e23282068243 0x12fa092c8f30229))) (q (q (w 0x4ce2b383e90a9e 0xdfc0bcc5631271 0x17141ad8465093a 0x10ec21f84090316) (w 0x60c23384988307 0x60e2e284090316 0xa920c4c5390555 0x119c4d641db8ac6)) (q (w 0xb3c38742078ac6 0x86e00086b8842f 0xf72136c24510f5 0x39a144c79b106a) (w 0x252c15f40e7810e 0xa9602181af039a 0x76e23386f903b5 0x5e2155c4090939)))) (q (q (q (w 0xe2c491417988ce 0xafe0a08563070e 0xf4a04bc097134d 0x116424042cf8a66) (w 0x170423382aa85b3 0xc2427186f48557 0x169c25783f285bb 0xb9623983f285bf)) (q (w 0xc1216ec43505b9 0x1202177c3010e7a 0x13340004307885e 0xc2e26080008613) (w 0x12fc25b81af09bd 0xc4e0c58704861b 0x1f4200fc5b9003d 0xc5e11f87d7006a))) (q (q (w 0x1ec2040c0d50101 0x1d944ea4227844e 0xe141c483ea8643 0xcde2e387268647) (w 0xd06043808d0251 0x24c208ec41b0239 0x16f442a40198032 0x74e27781d2868b)) (q (w 0x167a1a3c0cd07dd 0x84c0ee43498f52 0xd5e09b849c8697 0x14ac29481f90695) (w 0x9b417f41f9850e 0x5fc41081d484db 0x1f1411387ce8697 0x225c3a68338844f))))) (q (q (q (q (w 0xd862b5889e86bb 0xd6422243638816 0xdae2df88d686d3 0xdfc1bd86f90a5d) (w 0x154c12f83f286e7 0xb2623382c884bf 0x140423885631095 0xde62b1887486ef)) (q (w 0x15ac12380dd04d1 0xe262bc888686f7 0x1d721c5c5bf10bd 0x15cc2d089090426) (w 0xd3c3b9833a8737 0x5d4495439d8766 0xb4e06982d28753 0x20e14381ed0105))) (q (q (w 0xfa43f183cb01c9 0x1da21d6c56308ce 0x15a414a43b18792 0xede0a68656852b) (w 0x18521e7c0d50fc9 0x238a1eac23f0f0e 0x6de0db85690666 0x73c199c2450e79)) (q (w 0xa9402d88f704c6 0x2721edc1af09ae 0x169a1eec5490af6 0xf7e2b68531094e) (w 0x7a018c5bb0061 0x76403b401f88c6 0x1ae0ba806a80ef 0xaaa0d2c5c70349)))) (q (q (q (w 0x15e409042ab8316 0x48e20381228243 0xd1a10bc0e1042d 0x11c41b943478796) (w 0xafe23a82be86e7 0xba0fcc08303f1 0x15a4186402f83ae 0x2c06a8004861b)) (q (w 0x6bc021869f132e 0x1d435780eb0982 0x1a7a021c27904e6 0xf6c0d78755132e) (w 0x2041ce43db8982 0x13041ed869f010a 0x1144206805b04f2 0x4001898f0086))) (q (q (w 0x10e140864f07b2 0xb1c16687211241 0x3ba163c1af0546 0x193c0a183f70042) (w 0xf34128803d0122 0xa1437b82f1032e 0x10c35e847905a2 0x864c780010982)) (q (w 0x21419b8565017d 0x1af4010810b058e 0x10c4c780010982 0x193c13e869e8043) (w 0x10c35e40218042 0x10e1528202807b 0x2c2e680190d3e 0x1e540428989016e)))))) (q (q (q (q (q (w 0x62c0d2805b081a 0x10a00cc98f0982 0x1e0c0ee869f03e2 0x7e414383a7005e) (w 0x171c11b8303060a 0x62c00c80eb1006 0x8401e898f0982 0x1b9200cc00107b2)) (q (w 0x15e40f340218006 0x1fdc1a2402f8b7a 0x10e0758000807b 0x99205bc3a706b5) (w 0x6435c410b859a 0x79e0578930834b 0x9420fcc0d70015 0x119c1474285815e))) (q (q (w 0x4d40c4428f8ac6 0xa9602b8926826b 0x7b41a487c90479 0x8f616883030602) (w 0xb1e2bc846f0b41 0x1f4a166c5bf10a9 0xc0611f80af014e 0x25219bc53b10f9)) (q (w 0xf5c1e983c5078e 0x35c20588f4812b 0xd2611f8752868b 0x2a1cec0150015) (w 0x102c2e683450bb6 0xf1e1e586fc878b 0x13d21ebc409019a 0x12220fdc1fb06de)))) (q (q (q (w 0x23020a9c39f02a6 0x14fc09a436f8fd2 0xf6e02b8882826b 0x26721b4c35506d1) (w 0xd4e30e835309ce 0x1752090c5c10241 0x12b21f0c1dd0eea 0xd8a0ffc1ff0402)) (q (w 0x89c11e420192ee 0x3b2012c5c1004a 0xb5c15f40ed8b7e 0xd641c4422781a6) (w 0xce1c38032847b 0xac42ab87b710f5 0x1f0c34f42bf846e 0xe263c1869e870f))) (q (q (w 0xf61d984d30079 0x16821f7c2b10d3d 0xf521f8c5610af2 0x6436943f58a7e) (w 0x1036236823c880b 0x23c2106c20d0379 0x1bf220ac56308da 0x1ac4ab4417810e)) (q (w 0x1066128819b0752 0x77437b87750521 0x29c06688e0883b 0x1c0c4148250883f) (w 0x1822211c2b1108e 0x2c12387130796 0x102c1a288f90f8e 0x101c1e3434581b2))))) (q (q (q (w 0xf1c38c800a878f 0xa9427a43c790a6 0x8dc26c88c707b6 0xa961d985c7131e) (w 0x7a2020c4670081 0x112c09141e984da 0xa92091c35506b2 0x74a136c125080e)) (q (w 0x9b420241d38466 0x64331426d8dc6 0xf6e00c86d4854b 0x1012215c84f0d3d) (w 0x9b6364826d078e 0xa1214dc29b059d 0x1fdc4624285833a 0x21421e3c2ff0e4e))) (q (q (w 0x13d403d810d00a2 0x1461da852703f6 0x36403dc0010da1 0x83c14b80510322) (w 0x2fc17b8503077e 0xf1c15782ad0f06 0x1f5c18b87d10272 0xb4414e87c3109e)) (q (w 0x21aa05fc23f0aca 0x1b9406c85ad0dd6 0x1440c841fb8286 0x1f5c227813903f6) (w 0xabc2df87c3109e 0x6cc150887b055a 0x2fc3c18211041e 0x28c23f0fa2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,852055),(1,2072663),(2,1040432131384615062),(8,549700692219197856098387468438),(12,1843287),(13,8560262138234951344264),(14,108312969494662),(15,139103322202328),(16,1015895),(18,74357793356871106141880477),(19,4353900032388126400519),(20,131956832010345),(23,132506655138011),(24,139102114029751),(25,126457260597391),(30,1085494518890438849),(31,12953575478),(32,9445818456958974746796),(33,15436677207),(40,5111763974926418858962717938983024),(53,7121204408210355814535),(54,6494042136800291659911),(55,1040432131384664214),(58,1245249),(59,7121222419309793493125),(60,557121078272726585324201902213),(61,123159664459872),(62,62870636653085369849487502),(64,824258248953766023),(65,12819341489),(66,16108011625),(68,711647910324084761),(71,968373436022988947),(73,9445872508950931742894),(74,3394597269215618695174),(75,218256615055366),(77,1085491218207924381),(78,8560329705972452130985),(80,1139516820744904852),(81,8264573720276410548248),(89,85772108734599),(91,1085491219885859020),(92,8781695141205171814550),(93,57128497286855859746668680),(94,8264843959344669401113),(96,1490969),(97,38689205310397983312322591),(98,8892330548760904376489),(99,9445859000900963131591),(103,1040442026183917703),(104,1245239),(115,7895918115861831000198),(117,15436677225),(118,1085473624411054233),(121,4868293345967529398097962876371080),(124,69822882543159460287029401),(133,9076667379610442629286),(134,1008928926440464542),(135,75564874335441879278264467),(136,74356280566225577106915463),(137,13423018073),(138,2072790),(139,134702926586022),(142,995397782834733202),(143,815247201072816281),(144,123709756547255),(145,77380550627777544346738844),(146,139103321989303),(147,1008928926910218396),(149,8523220018653901873302),(152,12215058485),(153,71939609662750368669941926),(154,609140554521360683072675758280),(157,116011228913830),(169,38689795628728539244912657),(175,711654512695975969),(180,711647912471830561),(181,819740904289386517),(183,12215058497),(185,1139543209829376169),(187,9335029888531192684697),(188,139104194666711),(189,77380550699844482152915116),(193,1139534415212847257),(196,1103503968993730758),(202,8818584116408255832198),(207,9002826357370625622153),(208,5071211539956281692137301686345878),(209,1035927981732978822),(210,123709420994624),(212,1139545961829769405),(213,864796144030818462),(219,1040455772629557383),(224,1004404982089474194),(233,77380144830927622167339181),(234,9445602257236074406041),(237,9445804946160092782790),(240,1040455223679312073),(241,1245237),(242,8560329686181041504422),(243,7969808684294551576709),(244,5192905997880423038980255173238952),(247,1139544859096621209),(251,70125372302027993497272452),(252,968358042658816132),(254,120410953269398),(255,4353900032386247565359),(256,8191322753160596349081),(257,1490997),(258,1139543212447031489),(259,139103322169534),(260,1139545961830031567),(262,1035932929870848134),(266,131957436235919),(267,968380035039117471),(268,1080973873946370102),(269,117660629925952),(270,16107503721),(271,131954818482281),(273,6678482549341814923397),(275,7933032302931583688857),(279,1139543211305771167),(282,139101174309024),(285,8301904131263621701780),(286,9445840983204455760091),(296,103366241058964),(301,77380587507742246755000478),(303,74357129229051205103542439),(305,104465886920854),(307,77380107892408975294390422),(309,99517413433477),(310,1013416031312281672),(311,9445872513900344877244),(319,67103463518288104782012566),(321,702645111263600673),(322,846776247359053957),(324,5192915902907245611654117692325910),(325,1153056759436763291),(326,9076897086833086128283),(327,1013428677844287623),(330,8523251546600273862791),(331,1035951070872674400),(333,38690238328066108765216788),(335,1013398437112578076),(337,1040435979809628329),(338,123709420699676),(339,103915996954781),(340,8302003217603390611639),(341,1013428127618572441),(346,67708037221171845160698006),(350,7047480494406002516116),(351,1139543209829376177),(352,623995531359238162279860240532),(353,1135011022027219100),(355,1153056759235461279),(356,9335133491666540486862),(358,8892375605649107067056),(359,4722929483406507474964),(361,7969961819875954598024),(364,38689205310397982842675231),(366,4722929494951379705929),(367,41543364917988280962189899260534898822),(370,9076766473646993825942),(375,9445602263833949544608),(384,9076694401208408023189),(387,4722929486155689427024),(388,7584014377),(389,1908823),(390,72544330867512608388858039),(393,8302034753247350628505),(395,106115154485383),(396,4353940564784773193801),(398,1085494517078237350),(400,9076667379610174193814),(401,1076479072627450006),(403,1044962122311262409),(409,860288146155643045),(411,138000857333908),(416,6936696433976968110220),(418,968384433085481113),(419,9076770979995400216723),(420,968374537346662550),(421,1153027619291373721),(424,72846340934460285912645768),(425,123315156530186576772825132),(427,633893310382795284248010154135),(430,609136020754375712235035672776),(431,576529477686403149),(432,8191327264458147291289),(433,8191322758109136871577),(434,8560262140434176327816),(436,138553499295951),(437,1126032413497737409),(439,74357756485899307592335528),(441,1153040266292764879),(443,139104395911375),(444,1085489570416959660),(445,118209782268051),(446,140751515803838),(449,9076770979996205965462),(451,132504104468532),(452,106115557081140),(453,1085494518689046718),(459,4722875442959758237728),(461,9445872511701321760988),(462,90719508308102),(464,33853243727977340482420752),(466,9445818460806728720560),(468,554661822252404154026010263700),(469,123709689569481),(470,557138307605672078167529160838),(472,76473634987712128990503090),(475,5829873724570430832665),(478,1080987069898621072),(482,968384432951263385),(483,77380144655278989490053254),(486,8560158544446727987336),(487,1040432131183157383),(490,1098978926540275860),(491,123709487784083),(493,126458938441830),(494,1130531065322373289),(495,609133601721712462811527700550),(496,73752998410183410258919596),(497,1153060608667254972),(501,999917878962077846),(503,139101174472756),(504,1153048513099817150),(506,950360138837049492),(512,53330877587481),(514,1843414),(518,9445840983204455735511),(522,120411020517526),(523,8302007728900404322451),(524,4543789647892395905143865542385812),(526,7121289987050045800602),(527,7933005274737353629843),(529,9335151511560460345492),(531,4722803382067185057823),(532,70377133531196),(533,1085489568940482612),(548,138553499295900),(552,1491009),(585,1843241),(589,135802303979668),(591,118207768879236),(599,1076488417469587590),(601,5071206587893929989214439466221718),(610,711652310518341665),(615,1153027619627016352),(622,128108541313065),(628,999917878961823879),(647,4612235519711783911484),(663,972895731106570438),(665,576529477954854972),(702,74357940935341591244529842),(707,609136019573621941037767655577),(714,1071984270166614182),(721,140753462083774),(749,7969961813278951940243),(753,8301904132912889200788),(760,224854020571180),(761,576529477954707515),(767,3320765255824928448516),(773,217709342736460),(778,100617260728470),(785,633901773749003314991627419806),(786,824242854582960260),(792,900799097895395409),(866,14362935385),(885,15034138713),(886,1107989974220185750),(887,846776247090651269),(889,6383316631413488566420),(891,12953575596),(892,140753462083795),(893,8302003195060381991048),(894,1013428677844287638),(895,99516071190662),(901,100616455315606),(905,1040449724912705683),(912,106115355779241),(915,9445818439365111021737),(916,968384434159108228),(918,1153027619291390105),(919,104465887019158),(923,1153056210754740407),(926,105015844151461),(927,1139511323186667673),(928,12819292332),(930,8892375584755768656008),(933,7969961822626344386713),(940,7969714102104837128325),(941,123709488111775),(942,1153060609338491102),(944,139100905971886),(945,309519165997544756919897989124),(949,414379549733068829),(950,436897547869921309),(959,1098981675453816996),(963,1098977826827509908),(964,16106987561),(965,39549218670826019240489833975731912791),(967,819740900598718518),(968,1126030763625996447),(969,53199193175658590463164552),(971,9445818464106941358256),(972,113260906135695),(974,1153027619626942609),(976,633883637463353124092700229648),(977,9002835366219214913669),(978,562998337436098580),(983,1126023616330735799),(984,106115557081245),(988,9445746381770133455005),(989,1107994922022486151),(990,5192920848324896149784143588851868),(992,73752444805181622010978437),(997,1040435979809603759),(1000,106115154460838),(1001,9076694401208206639236),(1002,103366240837765),(1003,106115154485398),(1004,1245225),(1005,124807187701924),(1006,9445859000898815402159),(1007,105014636109975),(1009,1013428677844189334),(1012,1108016912255041711),(1013,1153060605512835253),(1014,1107986125795221654),(1015,1572905),(1016,1040435979809628310),(1018,100617462055062),(1019,132506654875825),(1024,562998337436295197),(1025,16107765865),(1026,1153056760510529715),(1029,9297978754048064987190),(1032,100617461948569),(1036,11275640973),(1038,1085491220020134095),(1039,1085494518957400233),(1042,1098981675319574661),(1043,66497856869820221669744788),(1047,106115355779217),(1049,131957301944492),(1051,968380035039142047),(1052,77380587588827933520355534),(1053,106115690315806),(1054,139102650900639),(1056,972895731106570441),(1057,139103119605814),(1059,1139544861982597308),(1065,118209782145156),(1069,1153027620096893104),(1073,76171551048213166906933438),(1074,968378385771700374),(1079,139104395632813),(1081,1139543211775549621),(1084,118209782366367),(1085,132504104681649),(1087,1135007168165814326),(1088,981902929958609095),(1090,8560262138234951237764),(1091,77380476935390587122335950),(1092,8523395679932774531204),(1093,65289669023569476798447748),(1094,118209782390943),(1097,38689205292379186219188255),(1099,120411020517574),(1101,1076486768202145926),(1102,981886983952621719),(1105,1153027620096802976),(1106,74357498236005667703169159),(1108,972865490711117959),(1109,106115154460822),(1115,4722929486155688968217),(1116,100615985488004),(1117,99516339626118),(1118,1139545961829769397),(1120,74357424264358147099312296),(1121,1153043562679910572),(1123,77380144848956865694474416),(1124,77380144799411771564171424),(1127,1153054010657718447),(1129,38689205310397983312044061),(1130,77380144799411771899830473),(1131,1153058959735447774),(1132,1153054010859184318),(1135,7969862721992052097172),(1136,7933005268139210096788),(1139,1130525566757953671),(1140,9445746396616225120464),(1141,77380144857966262831538351),(1142,4990042282019735149658621567631494),(1144,9076798003793396162710),(1149,569520426900938313425690534038),(1150,1040435979809603750),(1151,4612122919274464084000),(1153,1085495069048881318),(1155,4722929486155286609980),(1159,38689205319405181627260945),(1160,8302034750497363517593),(1162,1013428126947401881),(1163,8560104494653659848837),(1175,139104194404535),(1176,7969754636150751002757),(1177,1153056759436787835),(1179,1153056210285240527),(1181,9335047902374241239068),(1185,1139534415615705294),(1186,139103322218702),(1187,54432000188436),(1194,8818336396986193051784),(1195,716156463525970052),(1196,138554572284001),(1197,1080973868241920017),(1198,1013428127752831126),(1199,77380144799411770892746909),(1202,999917878961578119),(1203,8265145769249180598430),(1204,7896107245602079424593),(1208,999917878961954963),(1211,968389931113570457),(1212,8560329705974398263431),(1219,9076766458802244731033),(1220,972865490711109768),(1221,1153058959735447742),(1222,5903665252851260653701),(1224,7969961814378463568008),(1225,86321931657350),(1231,968378385771577497),(1241,1013431426824650909),(1242,123709890871453),(1247,619044376771883155458056511638),(1251,66497598579374392717058196),(1259,100617462005910),(1262,1085491219885859022),(1267,139102986444852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2040740,get4 s2040740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2040740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc18b83c70fa1 0x9b4371805105a2 0x14634f823f0d92 0x170c15882bf10b5) (w 0x146371869f00a2 0xfc205fc46f04fd 0x614012413988c6 0x64617087ca804b)) (q (w 0x22220d9c11d0251 0x26d424c41fb83f2 0x7ec066888884ff 0xa764ad863883f7) (w 0x5e41b983570645 0x4d2158c4670592 0x31e29d8189018e 0x16741aa837f0f79))) (q (q (w 0x112a09ac23d110e 0xd5424b849d0302 0x158c11e42bf86b2 0xabe157869e8647) (w 0x11c429783850eb9 0x115c47f43578ac6 0xdfe1fc84330296 0x26fa1dac8250d3d)) (q (w 0x23ac2cf43bf88ea 0x2b434f43f98a06 0xd64236835c815b 0x90e121869e86bb) (w 0xdce15585c106e5 0x1a7a045c08b082d 0x67434f42b98572 0x65e0cb869e833b)))) (q (q (q (w 0x1a7a129c2530d3d 0x9ac34f425784ae 0x105e376869e84d7 0x1a7a12ac2550d3d) (w 0xab434f42a18542 0x96612c869e855b 0x1a7a128c2510d3d 0x2c434f442d8dde)) (q (w 0x2a6054869e8163 0x1a7a053c0a70d3d 0x155c34f40af815e 0x66e0cd869e8867) (w 0x1a7a11fc23f0d3d 0x93c34f42418482 0xaee15d869e849f 0x1a7a1e6c3cd0d3d))) (q (q (w 0xa9c34f44358efe 0x10de3eb869e854f 0x1a7a221c7d50d3d 0x1e1c34f444d9022) (w 0xb06160869e88ab 0x1a7a22bc7610d3d 0x1fd434f44598fd6 0x11763e0869e88b7)) (q (w 0xb0a22fc7db0d3d 0x67c34f424b8496 0xb0e432869e833f 0x1a7a230c8730d3d) (w 0x8bc34f446390de 0x119641b869e845f 0x1a7a234c5e30d3d 0x1e8434f446f917a))))) (q (q (q (q (w 0x11de413869e88eb 0x1a7a23dc88d0d3d 0x245c34f408f811e 0x11fe2ed869e88fb) (w 0x1a7a241c7ed0d3d 0x8ec34f44878e7e 0x12364eb869e8477 0x1a7a247c8bb0d3d)) (q (w 0x31434f44998fe2 0x96e12d869e818b 0x1a7a002c0050d3d 0x133c34f406f80de) (w 0x12964e3869e8943 0x1a7a15ec2bd0d3d 0x28434f449b8936 0x5ce0b9869e8143))) (q (q (w 0x1a7a0bbc1770d3d 0xa8c34f411f823e 0x24e049869e8547 0x1a7a111c2230d3d) (w 0xc5c34f40818102 0xf561ea869e862f 0x1a7a0f3c1e70d3d 0xcdc34f43498692)) (q (w 0x129e3d1869e866f 0x1a7a180c3010d3d 0xf1434f44198832 0x12a637f869e878b) (w 0x1a7a1fac3f50d3d 0x107c34f4285850a 0x108e211869e883f 0xd72258c79d0d3d)))) (q (q (q (w 0x10e414d44b58812 0x12f621c82ce8537 0xeb400389651115 0xe8c1aa82b108ce) (w 0x16e420382c9070a 0x1552158c20702f2 0xa8a1d1c57b0482 0x1fa428543ad857a)) (q (w 0xeac0f083228993 0x786233849d1192 0x135c09987df0b4d 0x152c1f583270a0a) (w 0xca42b383e90a9e 0x10ec21f88808267 0x5c60b8895e8647 0xe1a193c0af04a1))) (q (q (w 0x11b42ce443b830e 0xfd221fc5630af2 0x95a1fac36101b2 0x4b2265c5390a8e) (w 0x76415981b38366 0xaac1b383128567 0x34c44e431388ce 0x1a2146c28d07e6)) (q (w 0x8a417f4069802e 0x25a424442298b7e 0x7a639381e8899b 0xb0a088c0370221) (w 0x16f446c44cf90a6 0x134e1d5849689a3 0x1442183c399060d 0x10241b043918722)))))) (q (q (q (q (q (w 0x25e04b809486c3 0xe6c251857d1285 0x10cc12d84fd0c46 0x8240bc8461045e) (w 0x134a104c4670ac6 0x101c23385b9003e 0x193c0c18114803f 0x66c128418384ee)) (q (w 0x1634419858e88c3 0xf74124810e89a7 0x19b204ec6f7013a 0x12ea087c42f0862) (w 0x111a0cac4b9032a 0x108a124c35506b2 0x1a3a1aac43308de 0x11a42d0435983a2))) (q (q (w 0xcdc26584670b82 0x62c2048107002a 0x5636980af0db2 0x10240c5847f0015) (w 0x10cc1f7825487bb 0x541ee86d88863 0xfc411e40158da6 0x211a11ec56306f2)) (q (w 0x10cc1f789e706da 0x14f42a8825486db 0xfc608c841c87bb 0x1024082846712c9) (w 0x5406b86d90316 0xabc12840158da6 0x9d4347441d815a 0x36416882c284eb)))) (q (q (q (w 0x1b4c13a86af0587 0xa16156828484eb 0x23c214ec6310539 0x3c4124835b024e) (w 0x5dc4f3836d03de 0x158c21980a1046a 0x3fc04681f88143 0x714120857b0522)) (q (w 0x65c37b82fd0e42 0xabc0bf841d08c2 0x25542d3408d815a 0xcdc1f3838905f2) (w 0x14c49884610dee 0x35c00582850336 0x49e2508563019a 0xfcc28385090671))) (q (q (w 0x23fa0bbc5630b4e 0x7be227847302be 0x108408d822706b5 0x13c41b881ef02ee) (w 0xa841c482f300ce 0x11e41de86e5055a 0xf14005808f0796 0x71437b82fc80cf)) (q (w 0xc440338251032e 0x3fc023805300b2 0x2342178449024e 0xffc25080a10dca) (w 0x128a033c479078a 0x9042b183a30966 0x85401d41278af6 0x49c2a783e512f2))))) (q (q (q (q (w 0xee2bd85630b4e 0x466239846d0231 0x94c0e181c70075 0xcd4285403b8482) (w 0xec29f83f30662 0x15ec14881190b4e 0xbf439082210482 0x6c426d403b8ac6)) (q (w 0xbd40cb83cd0392 0xbe403641198dee 0x46401d8389049e 0x2c06b8047020a) (w 0x128403380af014e 0x121201dc08d078a 0x1ca41f5844f07fe 0xffc14e848880cf))) (q (q (w 0x3c4033406d8286 0x65c142825100cf 0x107c0a186f705e2 0xec0c3806d0816) (w 0x2843728959085e 0x2bc033408d88f2 0x19e205841f0286 0xbec17b89550b3d)) (q (w 0x66c23083370712 0x19c47080d70016 0x1b420f805b011a 0x2564217803b030e) (w 0x158c23c80a10dca 0x66c39488848077 0x102c02d84d90e8a 0x10bc0f74067883e)))) (q (q (q (w 0x1b621d80ed06f2 0xffc0b986e5032e 0x3ec274408d8076 0x314178820d04a2) (w 0xe1c0a18485089e 0x1d140e484d5085e 0x16b411b82c3011a 0xec1ff81730dca)) (q (w 0x23600a82750da6 0xce4165857b1315 0xd1c20a83830236 0x23c1c380ed01fa) (w 0x11c00580cd0796 0x8dc3968563011a 0x5401d80670b7e 0x1b2033c6d304ea))) (q (q (w 0x1b941ff8067050a 0x9d4369803b02e6 0x3642414015802a 0x541ec84188077) (w 0x14ec2a6825480cf 0x236469867c80db 0x1bac36c8667021e 0x229400540a187b2)) (q (w 0x8740cb8461013a 0x426080851006 0xf7424d817f070e 0x23204ec01504a2) (w 0x1b8c333838702ea 0x1b9400a810f0b5a 0x541ec86eb0db2 0x4033821c811b))))))) (q (q (q (q (q (q (w 0x23428685ab0142 0x1b9411d8015013a 0x1f7417f409d8862 0x19f2062c6f703ba) (w 0x3b636c866706fe 0x11bc1c3817f0119 0x23611d849b0a1a 0x3ee00a823b01d9)) (q (w 0x4a4379882f00d1 0x166408681c105fa 0x7cc159406985de 0x5fc03485a70dee) (w 0x1b424d801507b2 0x90c12082510476 0x108c37280fb013a 0x1a604e8541011a))) (q (q (w 0x1a3c00a87890001 0x19e046823b00ce 0x5fc07d406980d2 0x82c2dd82fd0dca) (w 0x1b424d81dd018a 0x19c034809d0482 0x1b940bf80ec811b 0x2340f5835505fa)) (q (w 0x94411d849b002a 0x3b4372408d80ce 0x1cf42cb81d506aa 0x1a4033808d05aa) (w 0x5411d809d0482 0x41a033c2510936 0x52034c8a9073a 0x5ec401408d8032)))) (q (q (q (w 0xfbc00a80010982 0xbdc1c48067055a 0xee204ec0670942 0x140c3cb852906fa) (w 0x130410f843b10f6 0x27400086f70712 0x19c15082ad002a 0x214000409d811a)) (q (w 0xa84156801501f2 0x314184868e818b 0xe22062c0150dc6 0x13041f780ed82f6) (w 0x314000887b055a 0x19c1508015013a 0x19940a38634813b 0x52062c15f0cf6))) (q (q (w 0x19c1f782af0142 0x28604e85a9011a 0xbec46f81e712ad 0x2840358067013a) (w 0x2c0cd81d081f3 0x3e418580c901ee 0x1ac033809d05f2 0x541ec80a10752)) (q (w 0x16fc3c44067811a 0x4033868f013a 0x130c0004067802a 0x2443d2866680d7) (w 0xfdc1e18067015a 0x1a3a00ac0150042 0xe040384021808e 0x75c118807700fe))))) (q (q (q (q (w 0x1a3a023c04d030e 0xd9c2934067839a 0x1de1b2835a80e3 0xdca03fc0d908b5) (w 0x26425e408d8812 0x9940d382a68133 0x113433e409d847e 0x3260aa864f0143)) (q (w 0xae403183410365 0x36437d406383b2 0x1994000866301ef 0x407b867881f3) (w 0x130407c81490cf6 0x8b40cb81d1023e 0x16602c814303ae 0x193c22681490cf9))) (q (q (w 0x88c152866481ef 0x116c06580f70016 0x1134064805900fe 0x31202cc64f0102) (w 0x364130809d054a 0x14c19380ff0176 0x50c11f80af0336 0x103a05dc44d0aca)) (q (w 0x40402d82bd054a 0x3e62b2841701fe 0xaf407c84090189 0x32c20b80a70202) (w 0x15940a180bb0016 0x18aa040c081089a 0x164040815d0292 0x19e202cc64f089a)))) (q (q (q (w 0x36436940818032 0x230205dc0190c9e 0x1d042c382650f26 0x2b402f8063009a) (w 0x2ec33286350016 0x159411f80d50196 0x3dc0508151089a 0x50c064864f00b2)) (q (w 0x199448a82a4809b 0xb401c80ff015a 0x134241848d0376 0x324327805901ee) (w 0x105a016c5650286 0x159432b803985c6 0x1360168159029a 0x53411f88fb0cf9))) (q (q (w 0x2a02cc04d005a 0xaf40d6826b0152 0x16420b826908b6 0x1362b2823f009a) (w 0x16636882970001 0x159402680390cf5 0xe6016814d02ce 0x10b2026c0e100b1)) (q (w 0x22e4171804d013a 0x1362b286650cf6 0x159404e842d0015 0xb1c1ad405985c6) (w 0x11ac2de84d102e2 0x18cc0358638813b 0x4fc0cf80790c6e 0x23043c8820f0a76)))))) (q (q (q (q (q (w 0x2c404e826506de 0x37c06d80590016 0x8fc23582e301c2 0x56401c804d0aca) (w 0xb40b18167029a 0xb40a6867d0286 0x195c07082a480b3 0x56401c804d00b2)) (q (w 0xb60168167029a 0xe632781590ccd 0x19f2026c0e10809 0x166327804d029a) (w 0x77424584910515 0x1a400b84770252 0x2c08f82a704d6 0x1641e780ad0322))) (q (q (w 0xb42b28143047e 0x1f4c23e84a6802f 0x207c18e84d50a7a 0x1660d78565047e) (w 0x6dc2cd859704fd 0x33c22f830d0822 0x123c05681970fa6 0xaf43a082a70162)) (q (w 0x5c151819100b2 0xb42b28143047e 0xd0440c8250802f 0xeb411f8191054e) (w 0xb40a18017010e 0x5640a4863e802f 0x1641db863c80b3 0x5c0a482a480b3)))) (q (q (q (w 0x3ca00bc04d0102 0x16f423b8443092a 0x8fc0c888c3054e 0x193a02fc05f075a) (w 0x1a600b80d9029a 0x224058806300bd 0x164034863f0016 0x36423380dd01c6)) (q (w 0x50c174804d002e 0x5343264017805a 0x36407084c50cf6 0x1660b386d8809b) (w 0x47202fc64f002e 0x259c094886305b6 0x1b423b83691032 0x6441d682a7023e))) (q (q (w 0x11340658487015a 0x50c174823f00be 0x13600b804d005a 0x17e0b081550cad) (w 0x17c05181490cc9 0x974074844d00bf 0x1932031c04d002e 0x1340318283017a)) (q (w 0x14ec1df4017802e 0x6740968259136a 0x123c084800b00ca 0x11ac09e8011054e) (w 0x8fc17182950256 0x50c00b867d0aca 0xe4327802d029a 0x4402c864e8023))))) (q (q (q (q (w 0x18d40a880a28023 0x11141b3807d02d2 0x1bcc1b4841b0f32 0x2b408f84a50e7a) (w 0x50c12e805f090e 0x1bc22680e9000a 0x116c0ec8499091a 0xe601680170022)) (q (w 0x40424889371369 0x1405684a507aa 0x524040400588b6 0x11340808409054a) (w 0x5c0088039000a 0xf3c2548143005a 0x1611f802d0022 0x23a2008c57304dd))) (q (q (w 0x136434740178b7a 0x158c06982e4805b 0x13600a864e8073 0x89a02cc54704bd) (w 0x158c206405f82ea 0x1962b1835c80c7 0x782034c4710265 0x1024189406b880e)) (q (w 0x1e616a822880df 0x10203ec23f0215 0x158c25a40418b7a 0x11e00380468103) (w 0xc1a044c539018d 0x15840ca409d87fa 0x28e37b823c8143 0x822054c52d07bd)))) (q (q (q (w 0x8ac34740bb8b72 0x3160cc868e817b 0x1a3a063c1970d1d 0x135434740cf846e) (w 0x37e26b868e81b7 0x1a3a079c2390d1d 0x16c34740f7844a 0x14e029868e80b7)) (q (w 0x1a3a027c04f0d1d 0x66c347404b8096 0x3ee0d3868e81f3 0x1a3a07ec1af0d1d) (w 0x6b4347405780ae 0x41e0e5868e81ff 0x1a3a084c1c90d1d 0x6fc0dc410b839e))) (q (q (w 0x4660df81ba821b 0x12ea08ec0cf0215 0x3fc005412781fa 0x16c016834c8253) (w 0x4b616881e88257 0x4ce2b2880504c9 0x19a093c569024d 0x15ac4c3413f80b6)) (q (w 0x12fc08680da828f 0x235c27e8549096e 0x152c019828c821b 0x50409e853b0a92) (w 0x158c23980bf0342 0x1d2a019c16d01a6 0xb41a740bf81fe 0x3f43e840d380b6)))))))) (q (q (q (q (q (q (q (w 0x50627c8390827b 0x5264c486250209 0x5260a480210015 0x53607f80e304c5) (w 0x462092c1250c89 0x91c1bd872f05c2 0x16c024800b0e26 0x12606c810300aa)) (q (w 0x156034889700ed 0xd62034c0fd028d 0x29c094407781e6 0x3640248349015e) (w 0x46616884ce81e7 0x94205fc729017d 0x264a0a3c0af01f2 0x40608081050042))) (q (q (w 0x4161ac81a300cd 0x98c13483330215 0x98c07d81dc82a3 0x55630a8741048a) (w 0x22aa023c061008d 0x2e2030c0cb048e 0x2e606d84fd01fa 0x20e1328083020d)) (q (w 0x6a2027c04f00ed 0xf1c13240778ac6 0x566168823f062e 0xab41c480fb00f9) (w 0x115c1b383f880fb 0x15cc27580110b16 0x128c2aa40118866 0xd6c1e4846d04b6)))) (q (q (q (w 0xce415a415d8022 0x36419c81fc82bf 0x58623683c906c6 0x1af40b1c0770259) (w 0xc36985630406 0x59e2d486d90b6a 0x11b41d8837904b5 0x10cc231801106b6)) (q (w 0x158c2518167045e 0x16a400186d306ee 0x1fdc03883e282cf 0xd6c27586bd00ee) (w 0xddc0b384fd087e 0x1b642da80030da6 0x31c37b40718b52 0x16b403886e482cf))) (q (q (w 0xac0fb40718db2 0x1c394835b03fa 0x1e28d85190012 0x532004c4dd0f2d) (w 0x3fc08e402b85a2 0x4ca08ec04b005a 0x942099c50301f6 0x5520b4c2ff02ce)) (q (w 0x16c437140f581ea 0x1b8a038c6d900e2 0xa1c269416d8b66 0x24a0b8c2e70356) (w 0x25140bc850304f2 0x1b4c03883770b52 0xfd2049c16d0006 0x60c421416d8602))))) (q (q (q (q (w 0x14d401341738d7a 0x24c2338172804f 0xe03880030da6 0x15cc046891502e1) (w 0x6240bc89450426 0x101c3f1813708ce 0x1ac103801f0646 0xf4c0138094803f)) (q (w 0x5c40e89dc804f 0x1b9200bc4090102 0x24e35e85af0006 0x23b204ac3a7057d) (w 0x4de2b18467051e 0xc3c22581610209 0xcac3948351003a 0x101c01680d300b6))) (q (q (w 0x34e0c083d70766 0xd6c440850103b5 0x58646a8441087a 0xd6a009c01300b9) (w 0x1c20b8c06300de 0x16ac3714175880a 0x12c20bbc0030dca 0xb5c0234179831a)) (q (w 0xd6c1dd81390146 0x1024155806f03f6 0x5c2051c467011a 0x2041ad4139811a) (w 0x1c2037c06f011a 0xe2417f408d8926 0x110c02e4171919e 0x94405981bd0212)))) (q (q (q (w 0x31c15681790f72 0x1c42d486f705aa 0x24c0bb80cf002a 0x16a406781710406) (w 0x119c049820302ee 0x1c4202808d00e2 0xb343cb80b680bb 0x13f401780db019e)) (q (w 0xe2c2338404811b 0x1c4049817700ba 0x12fc01a895c816f 0x13f437c8561021a) (w 0xd623388d70a92 0x4361d784ef0a4d 0x5d401a832f06b6 0x2dc37b82d50466))) (q (q (w 0x1c401780930b52 0xbe0bb805d09fa 0x15ec19080b50511 0x21ec11984c70636) (w 0x1b4c1ed86c50496 0xaac096809b0606 0x9b400185a90316 0xd6c1d785650a1a)) (q (w 0xbc09082d109a2 0x78c0bb80710126 0x21ec28180088007 0x564150807d0712) (w 0xd6c2d480030aca 0xbc09082d109a2 0xe0bb80710126 0x4341f081b50f15)))))) (q (q (q (q (q (w 0x153436987f707f6 0x113c23385490a96 0x13f41c5898b0e6e 0x484268835b0006) (w 0x16a4017826d05a2 0x5dc286809300e2 0xca42a684c88007 0xb4415487af0b46)) (q (w 0x41a004c56308ce 0x74c0fa8007037a 0x231c01e846706f2 0x33c2948503074a) (w 0x9b4202802d0766 0xcf42d481770a1a 0x124c03880930006 0x14c005400380e2))) (q (q (w 0x9e435e40078042 0xbe1ff86d88043 0x1e440a684af00b1 0x11cc171870b10f2) (w 0x5440628128806b 0x1660638434807b 0x364241845b08ae 0xf5202ec4330ac6)) (q (w 0x522038c0cb014e 0x4a2049c23f08ba 0x1c41ea848d015e 0x2c07c82568137) (w 0x24c04d80d501e2 0x8fc02e840f00e2 0x172401084330d5e 0x1c60a7848880bb)))) (q (q (q (w 0x57a049c5590dc1 0xfac2a983850222 0x11cc17183ed0f22 0x1740f140a78aca) (w 0x3fc071834880bb 0x10cc15d8058815f 0x954043800a80b3 0x3ec22b80ff076a)) (q (w 0x1640aa874104ca 0x159402e823f0866 0x1b4a02ec5c90d5e 0x16426940878002) (w 0x10cc35780b588b2 0x2de010805d0ae6 0x14c0a381ed06b1 0x136c08d808f0016))) (q (q (w 0x2bc0ec80c7023e 0x158c226807f0076 0x17403186af00a7 0x4355408f8042) (w 0x10bc26686d681c7 0x1b64078c0030002 0x23c10d80e3000a 0xbc01080b70dca)) (q (w 0x384133408f8052 0x78a05bc47305c6 0x10cc05a40ff811e 0xe6403840b58ae6) (w 0x1b043238675085e 0xc03a86c30d6e 0xbc36c847b016a 0x17404786af01fe))))) (q (q (q (q (w 0x1ec01480f080e3 0x1c4372821b000a 0x17435780ff016a 0x47a02ec029005e) (w 0x9cc02e4071818e 0x226c1f4405d8d7a 0x16842d1854b11ce 0x8bc0ae407b8ac6)) (q (w 0x15cc1bb84330b6e 0x2a4370408f8ac6 0x113c244833f0b0a 0xc29983d111fe) (w 0x158c16282eb085e 0xbb2054c0010da6 0x17c418a829903fe 0xd4c1f986e10cce))) (q (q (w 0x77c063811f0a7e 0x36403f803b0136 0x17cc242844f0d5e 0xc2448395071e) (w 0x2a421785630a1a 0x4369808f0dca 0xbc364809304f2 0x324357403b80ba)) (q (w 0x3ac01d80e904f2 0x441ad403b84e6 0x16dc2b1837700ca 0x1af401d80748023) (w 0x1761c782d88077 0x1b9201dc03b0db1 0xf043b5407f822a 0xe6c1ab84251276)))) (q (q (q (w 0x10242dc82c90112 0x69436184670ac6 0x100c01d847904f2 0xf04400829e8127) (w 0x26e20483611322 0x1c04d82710d4d 0x9e40d2846707ae 0x24e201803b0126)) (q (w 0xc640a08581128d 0x78a04dc5590006 0x9e435b40938126 0x14c22840938126) (w 0x1d401d80930102 0x1af401d80190da6 0x5c04a89b280a7 0x119c2de84090102))) (q (q (w 0x154c3dd8338802f 0x10241b08911012a 0x23e04786e48103 0x14c01d80bb0dc9) (w 0x100c25e409384f2 0xc32e880b0d52 0xb0404882730afe 0x1ec04a81370aa6)) (q (w 0x102400b80810112 0x119c13c80530b7a 0x24c2bf85630076 0x1af401d840500ea) (w 0xee05e88a2802f 0x16ec1a582b702fe 0x19740a5848880a7 0x1acc33983990f1e))))))) (q (q (q (q (q (q (w 0x267a040c0030d5a 0x24bc168850b0422 0x14c04080318062 0x113c16f4053907a) (w 0x1a0c023863b121e 0x2f42a68359006a 0x1c0aa872f018a 0x18406c89770016)) (q (w 0x1b7c35a82d10056 0xc00b856300a6 0xc43544035805e 0x9c400b80350d9e) (w 0x52018c017002a 0x934287403584e2 0x12ac2568531128e 0x25c18f83430046))) (q (q (w 0xb7402e84530c16 0x1acc2178399013a 0x8e00185590d5a 0x36400580071319) (w 0x1e0bf802b00c2 0x19ac314842f02a5 0x27c14d40538cca 0x11c029405d8006)) (q (w 0x364003800b02aa 0x4bc011802b00c2 0x8e001801500ba 0x20ec01980070ce5) (w 0x17c19c80388067 0x197432b802b12ee 0x1982019c83b0066 0x19a201cc6a9000e)))) (q (q (q (w 0xe401186b1000e 0xa400a805d0066 0xbc00b8031006a 0x3842a680a68047) (w 0x2f41f84031842e 0x136c1288359091e 0x37407c844301f6 0x1f421b81190fa2)) (q (w 0xae0158563047e 0x5c357803103c6 0x344011841300ca 0x4b435740238046) (w 0x1dc37240318b7e 0x5c01185630062 0xc600b801504e2 0xce0aa803d06b1))) (q (q (w 0xd2c00a805d0ccd 0x8c01785bf019e 0x1912018c031002e 0x16fc2b1865502c6) (w 0x9f400886e4806b 0x11cc03d4011806a 0x344008403985ae 0xf613b86a88023)) (q (w 0xb4409681330f61 0x11e2df86450c7a 0x14e2b1805d04fa 0x22dc227803f00f5) (w 0x11d201fc5bf0006 0x50c0b2814f02b6 0xe4029864f007e 0x104c00880d10b7e))))) (q (q (q (q (w 0x5c01780230062 0x49432a40118db2 0xc60b986b48047 0x170409c827d0045) (w 0x1a0c05b86b48047 0xe62e0883b040e 0x9f432280250c79 0x4e42b1802300ba)) (q (w 0xac01840238b82 0x119c1748039025e 0xc12012c5c100c6 0x17040c282af0076) (w 0x3bc04d80268063 0x11404c843902ae 0x1acc317865d02d6 0xaa013c0030ab2))) (q (q (w 0x1912015c063016e 0xc401586b1004e 0xa40118179004a 0x24ca011c5c10272) (w 0xa4c15685850dee 0x4e432740258006 0x9dc00b80110b82 0x170409c81130046)) (q (w 0xf2011c0170022 0x8c324827d0056 0x4400b85c10272 0xd402e80468047) (w 0x100c011827d0ac6 0x9c400b801100de 0x8340098108804f 0x5e417f81690166)))) (q (q (q (w 0x10ac01882ad018e 0x5c06785c1002a 0x9c13681308027 0x14341bc801300de) (w 0x5c00884670046 0x4e0bf87588023 0x4600880430da5 0x29405580bf0015)) (q (w 0x224a00bc40b0092 0x16e400f40238726 0x9e1bb8944803f 0xecc24e82bf01a5) (w 0x16f446a8027080e 0x214043402788ce 0xed407d84568053 0x18543a0885304ca))) (q (q (w 0x10cc2b1823f00b2 0x1b9401086af0057 0x16240078762806b 0x19744838429097a) (w 0xe7c317817d1016 0x21fc242848906ea 0x50c2bf80030d5a 0xcf420583c501e6)) (q (w 0x4401a8075005e 0xac359400f8042 0x3c010808f0dd2 0x5c0c983c4806b) (w 0x114c1d0807500e6 0x1214340837506be 0x10bc23d80050912 0xc19e86dd0d66)))))) (q (q (q (q (q (w 0x3e40054005805e 0x5e06b80cd020a 0x244056880b059d 0x16c20580170206) (w 0x21fc03a857f0006 0x6a00bc57f0d5a 0x16c20580490602 0xb400b80750ac6)) (q (w 0x840088035000a 0x9cc35e802f001e 0x3e04380058d7a 0x4400f802b0561) (w 0x1abc0b68914802f 0x101c23385630c9e 0x84007801104e6 0x582007c6bd0502))) (q (q (w 0x2a00dc4670b7a 0x25c40c780c7009e 0x119c057847b0082 0x3e0078086803f) (w 0x7c0b7402b810a 0x9c2de801b00d6 0x3c2608021010a 0x1af40028011080e)) (q (w 0x120c038845a800b 0x3dc1ac401b8aca 0x32c00580f9023e 0x1d402d801b01aa) (w 0x1304010801108a2 0x1b4a007c02b001e 0xc226867d0186 0x114436c810f00ea)))) (q (q (q (w 0x14010800f022a 0x1420286bd005e 0x4c24f8100800b 0x3e205805b02fe) (w 0x16ec420844f1071 0x52c35a83c1090a 0x1e3c339805d0eda 0xbc001865d0d5a)) (q (w 0x16c20582d304e2 0x1b4c0088005001e 0x1b4a000c0850002 0x42e080190272) (w 0x13040434001800a 0x60008130801f 0x1b64001810f0909 0x50c227850b125e))) (q (q (w 0xd14100838301f6 0x102c4bb899f01b2 0xb442b28011000e 0x40f1802f000a) (w 0xaa41928008800f 0x1400880070b82 0x604280870002 0x4003c0c10099)) (q (w 0x17fc2004013800a 0x5140118427072e 0x134001867d0cce 0x1b640028011067a) (w 0x3407c82510162 0x4c03e84650232 0x1400086e3005e 0x94372400d8ac6))))) (q (q (q (q (w 0x1094072808b00da 0x239c00484970dfa 0x4d409183ab0a96 0x101c00b875b00c6) (w 0x342e0803108ce 0x400a80110ac6 0x6f2000c029000a 0x1e41ac81070096)) (q (w 0xca004c0cf005a 0x159402d806101b2 0x36067802d0c9e 0x740f880f50255) (w 0xb402d806106b2 0x16fc1688303023a 0x3419d864f019e 0x4408e802d074a))) (q (q (w 0x33c2df8565025a 0x9f400282030002 0xbfc0b38008801b 0x143402885bf019e) (w 0x16fc0764009867a 0x33c00482ad07de 0x14000800d005a 0x86407140018022)) (q (w 0x264018086800b 0x37c02d840b00a9 0x1d040f2400d8652 0x16c09f810b03d6) (w 0x78a008c0fd01be 0x1abc16880fd133e 0x4e13880210002 0x5e09e8551024d)))) (q (q (q (w 0x98c00b80370141 0x4f42a880fd05a2 0x840008005001e 0x15c05e810a800b) (w 0xcb4283800b07c2 0x4ec2a882470b2a 0x3f409e8017022e 0x1406f86af05a2)) (q (w 0x9c400980210002 0x15b4227836a800b 0x1b9421785830902 0x1494102838d09c2) (w 0x13f406d86d9059a 0xbc00280cf0b7e 0x1601080010006 0x1704046800d0145))) (q (q (w 0x4f42a687ae8017 0x14202800b0262 0x1a2002c0010042 0x1af2005c6af047e) (w 0x14000800b00ea 0x3613986bc8017 0x3e03f800b8016 0x19c128804b01cd)) (q (w 0x1d0417180c70106 0x3f4008826911fa 0x4606f8561047e 0x24008800d0d5d) (w 0x2600580050002 0x1abc22680c30cf9 0x1421786d30006 0x14f407384548007))))))))) (q (q (w 0x12e43a082e3006e 0x3f405c88fd1206 0x158400186af047e 0x406d84fd000a) (w 0x3c004800b005e 0xe36c86bd04e6 0x1e003823f0279 0xe00080050006)) (q (w 0xc00c800b0da5 0x60008005000e 0x1fbc000400384f6 0x43ec8003002a) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h50 h63 h106 h114 h124 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have u60 := (R (R (R Z4145 u50 50) u114 114) u124 124)
  have u127 := (R (R (R Z4147 u50 50) u63 63) u114 114)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2040740 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1133 21),(R u42 Z2236 42),Z3644⟩,⟨Z406,(R u60 (R u28 Z1413 28) 60),(R Z2456 u176 176),Z3977⟩,⟨(R Z614 u92 92),(R Z1655 u92 92),(R u127 Z2840 127),(R Z614 u92 92)⟩,⟨Z816,(R u101 Z1988 101),Z3178,Z816⟩⟩,⟨⟨Z88,Z1213,(R u101 Z2322 101),Z3854⟩,⟨(R u42 Z479 42),Z1527,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4043⟩,⟨Z683,Z1782,Z2901,Z683⟩,⟨(R (R Z934 u81 81) u114 114),Z2034,(R u127 Z3260 127),(R (R Z934 u81 81) u114 114)⟩⟩,⟨⟨Z148,(R u121 Z1268 121),Z2370,Z3922⟩,⟨Z530,Z1550,Z2647,Z4075⟩,⟨Z775,Z1822,(R u121 Z2934 121),Z775⟩,⟨(R Z1012 u148 148),Z2064,(R u127 Z3300 127),(R Z1012 u148 148)⟩⟩,⟨⟨Z285,Z1384,Z2409,Z3949⟩,⟨Z557,(R u127 Z1597 127),Z2753,(R (R Z4141 u50 50) u114 114)⟩,⟨Z793,(R u37 Z1911 37),(R u127 (R u121 Z3036 121) 127),Z793⟩,⟨(R u21 Z1078 21),(R Z2194 u171 171),Z3420,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1158 85),Z2256,Z3663⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),(R Z2461 u176 176),Z4019⟩,⟨Z645,(R u42 Z1723 42),(R u127 Z2852 127),Z645⟩,⟨Z821,(R u101 Z1998 101),(R (R Z3184 u58 58) u190 190),Z821⟩⟩,⟨⟨(R u1 Z103 1),Z1217,(R u42 Z2335 42),Z3896⟩,⟨Z491,Z1533,(R Z2616 u179 179),Z4053⟩,⟨Z718,Z1799,Z2910,Z718⟩,⟨Z968,Z2046,Z3264,Z968⟩⟩,⟨⟨Z176,(R u121 Z1280 121),(R Z2378 u106 106),Z3928⟩,⟨Z539,Z1582,(R u60 Z2656 60),(R (R Z4106 u50 50) u114 114)⟩,⟨Z780,Z1866,(R u121 Z2939 121),Z780⟩,⟨(R Z1036 u92 92),(R u121 Z2102 121),(R Z3316 u124 124),(R Z1036 u92 92)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1391 u92 92),(R u127 Z2416 127),Z3954⟩,⟨Z565,Z1606,(R (R Z2778 u50 50) u53 53),Z4163⟩,⟨Z797,(R u101 Z1934 101),(R u121 Z3040 121),Z797⟩,⟨(R u21 Z1084 21),Z2217,Z3496,(R u21 Z1084 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1168 85),(R (R Z2273 u106 106) u124 124),Z3689⟩,⟨Z459,Z1496,Z2473,Z4027⟩,⟨Z651,(R (R (R Z1762 u97 97) u106 106) u114 114),(R Z2880 u184 184),Z651⟩,⟨Z825,Z2017,Z3208,Z825⟩⟩,⟨⟨(R u65 Z126 65),Z1222,(R u42 Z2342 42),Z3906⟩,⟨Z502,Z1539,Z2627,Z4058⟩,⟨Z751,Z1809,(R u57 Z2923 57),Z751⟩,⟨Z972,Z2052,(R u60 Z3281 60),Z972⟩⟩,⟨⟨Z180,(R Z1335 u92 92),Z2383,Z3933⟩,⟨Z544,(R u127 Z1586 127),(R u60 Z2667 60),Z4124⟩,⟨Z785,Z1870,(R u121 Z2943 121),Z785⟩,⟨(R Z1041 u92 92),(R (R (R u42 Z2138 42) u58 58) u170 170),Z3322,(R Z1041 u92 92)⟩⟩,⟨⟨(R Z352 u69 69),(R u60 (R u28 Z1398 28) 60),(R u127 Z2425 127),Z3964⟩,⟨Z592,Z1635,(R (R Z2801 u114 114) u117 117),Z592⟩,⟨Z807,Z1957,(R u57 Z3112 57),Z807⟩,⟨(R u85 Z1107 85),Z2221,Z3525,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1182,(R u101 Z2304 101),Z3810⟩,⟨(R u42 Z472 42),Z1516,Z2484,Z4035⟩,⟨(R Z666 u69 69),Z1771,Z2886,(R Z666 u69 69)⟩,⟨Z921,Z2028,(R u127 Z3247 127),Z921⟩⟩,⟨⟨(R u65 Z130 65),Z1227,(R u42 Z2348 42),Z3914⟩,⟨Z519,Z1543,Z2642,Z4069⟩,⟨Z757,(R Z1814 u97 97),(R u121 Z2930 121),Z757⟩,⟨(R Z983 u81 81),Z2059,(R u127 Z3293 127),(R Z983 u81 81)⟩⟩,⟨⟨Z184,Z1339,Z2391,Z3943⟩,⟨Z548,Z1591,Z2692,(R (R Z4133 u50 50) u114 114)⟩,⟨Z789,(R u101 Z1895 101),(R u60 (R u57 Z3001 57) 60),Z789⟩,⟨(R u85 Z1062 85),Z2170,Z3390,(R u85 Z1062 85)⟩⟩,⟨⟨Z401,(R u60 (R u28 Z1407 28) 60),Z2435,Z3971⟩,⟨Z602,Z1647,Z2812,Z602⟩,⟨Z812,(R u37 Z1972 37),(R u127 (R u121 Z3143 121) 127),Z812⟩,⟨(R u85 Z1111 85),(R u60 Z2229 60),Z3604,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1142 21),(R u60 (R u42 Z2237 42) 60),Z3645⟩,⟨(R u1 Z408 1),(R u60 (R u28 Z1414 28) 60),(R Z2457 u176 176),Z3979⟩,⟨(R Z615 u92 92),(R Z1657 u92 92),(R u127 Z2841 127),(R Z615 u92 92)⟩,⟨Z818,(R u101 Z1995 101),(R (R Z3179 u58 58) u190 190),Z818⟩⟩,⟨⟨(R u1 Z91 1),Z1214,Z2325,Z3866⟩,⟨Z480,Z1529,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4046⟩,⟨Z698,(R Z1788 u33 33),Z2906,Z698⟩,⟨Z936,Z2042,(R u127 Z3261 127),Z936⟩⟩,⟨⟨Z151,(R u121 Z1271 121),Z2371,Z3923⟩,⟨Z531,Z1551,(R u60 Z2652 60),Z4077⟩,⟨Z777,(R Z1843 u164 164),(R u121 Z2935 121),Z777⟩,⟨Z1016,(R u57 (R u42 Z2067 42) 57),Z3305,Z1016⟩⟩,⟨⟨Z287,(R Z1388 u92 92),(R u127 Z2411 127),Z3951⟩,⟨Z558,(R u127 Z1598 127),Z2767,(R (R Z4144 u50 50) u114 114)⟩,⟨Z794,(R u37 Z1912 37),(R u127 (R u121 Z3037 121) 127),Z794⟩,⟨(R u21 Z1080 21),(R Z2195 u171 171),Z3427,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1159 85),Z2258,Z3665⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),Z2462,Z4022⟩,⟨Z647,(R u42 Z1727 42),(R Z2855 u117 117),Z647⟩,⟨Z822,(R u101 Z2000 101),Z3205,Z822⟩⟩,⟨⟨(R u65 Z116 65),Z1219,(R u42 Z2336 42),Z3897⟩,⟨Z496,Z1536,(R Z2618 u179 179),Z4055⟩,⟨Z720,Z1800,Z2911,Z720⟩,⟨Z969,Z2048,(R u60 Z3275 60),Z969⟩⟩,⟨⟨Z177,Z1288,(R Z2380 u106 106),Z3930⟩,⟨Z541,(R u127 Z1583 127),(R u60 Z2664 60),Z4107⟩,⟨Z781,Z1867,(R u121 Z2940 121),Z781⟩,⟨(R Z1037 u92 92),(R u121 Z2106 121),Z3317,(R Z1037 u92 92)⟩⟩,⟨⟨(R Z326 u5 5),(R Z1392 u92 92),(R u127 Z2418 127),Z3957⟩,⟨Z566,(R u28 Z1607 28),Z2793,Z566⟩,⟨Z798,(R u101 Z1936 101),(R u121 Z3041 121),Z798⟩,⟨(R u85 Z1103 85),Z2218,Z3506,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1170 85),(R (R Z2275 u106 106) u124 124),Z3752⟩,⟨(R u42 Z463 42),Z1500,Z2474,Z4030⟩,⟨Z654,(R (R (R Z1763 u97 97) u106 106) u114 114),(R Z2881 u184 184),Z654⟩,⟨Z827,Z2019,Z3209,Z827⟩⟩,⟨⟨(R u65 Z127 65),Z1223,Z2345,Z3908⟩,⟨(R Z507 u106 106),Z1540,Z2632,Z4061⟩,⟨Z752,Z1810,(R u57 Z2924 57),Z752⟩,⟨Z979,Z2054,(R u60 Z3282 60),Z979⟩⟩,⟨⟨Z181,(R Z1336 u92 92),Z2386,Z3936⟩,⟨Z545,Z1587,Z2679,(R (R Z4125 u50 50) u114 114)⟩,⟨Z786,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2944 121),Z786⟩,⟨(R u21 Z1044 21),(R (R (R u42 Z2140 42) u58 58) u170 170),Z3323,(R u21 Z1044 21)⟩⟩,⟨⟨Z353,(R u60 (R u28 Z1401 28) 60),(R u127 Z2427 127),Z3965⟩,⟨Z595,Z1636,(R (R Z2802 u114 114) u117 117),Z595⟩,⟨Z808,(R u37 Z1959 37),(R u127 (R u121 Z3132 121) 127),Z808⟩,⟨(R u85 Z1108 85),Z2222,Z3598,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1189,(R u101 Z2311 101),Z3816⟩,⟨(R u42 Z475 42),Z1519,Z2485,Z4038⟩,⟨(R Z668 u69 69),Z1773,Z2888,(R Z668 u69 69)⟩,⟨Z923,Z2029,(R u127 Z3257 127),Z923⟩⟩,⟨⟨Z139,Z1230,Z2358,Z3916⟩,⟨Z521,Z1544,Z2644,Z4070⟩,⟨Z761,(R Z1817 u97 97),(R u121 Z2931 121),Z761⟩,⟨(R Z985 u81 81),Z2060,(R u127 Z3294 127),(R Z985 u81 81)⟩⟩,⟨⟨Z187,(R Z1340 u92 92),Z2395,Z3944⟩,⟨Z550,(R u127 Z1592 127),(R (R Z2694 u114 114) u124 124),Z4134⟩,⟨Z790,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u60 (R u57 Z3002 57) 60),Z790⟩,⟨(R u85 Z1066 85),(R Z2191 u171 171),Z3412,(R u85 Z1066 85)⟩⟩,⟨⟨Z402,(R u60 (R u28 Z1409 28) 60),Z2437,Z3972⟩,⟨Z604,Z1648,Z2813,Z604⟩,⟨Z813,(R u101 Z1985 101),(R u127 (R u121 Z3144 121) 127),Z813⟩,⟨(R u85 Z1112 85),(R u60 Z2231 60),Z3613,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1156 85),(R u60 (R u42 Z2239 42) 60),Z3651⟩,⟨(R u1 Z414 1),(R u21 Z1456 21),(R Z2458 u176 176),Z4017⟩,⟨(R Z616 u92 92),(R Z1658 u92 92),(R u127 Z2849 127),(R Z616 u92 92)⟩,⟨Z819,(R u101 Z1996 101),(R (R Z3181 u58 58) u190 190),Z819⟩⟩,⟨⟨(R u1 Z100 1),Z1215,Z2329,Z3868⟩,⟨Z486,Z1530,Z2594,Z4048⟩,⟨Z700,Z1796,Z2907,Z700⟩,⟨(R Z962 u17 17),Z2043,(R u127 Z3262 127),(R Z962 u17 17)⟩⟩,⟨⟨Z159,(R u121 Z1274 121),(R Z2376 u106 106),Z3924⟩,⟨Z532,Z1553,Z2653,Z4104⟩,⟨Z778,Z1845,(R u121 Z2937 121),Z778⟩,⟨Z1027,(R u57 (R u42 Z2070 42) 57),Z3306,Z1027⟩⟩,⟨⟨Z290,(R Z1389 u92 92),Z2413,Z3952⟩,⟨Z559,(R u127 Z1599 127),Z2768,(R (R Z4146 u50 50) u114 114)⟩,⟨Z795,(R u101 Z1932 101),(R u127 (R u121 Z3038 121) 127),Z795⟩,⟨(R u21 Z1081 21),Z2198,Z3471,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1166 85),Z2267,Z3668⟩,⟨(R u65 Z443 65),(R u85 Z1490 85),Z2465,Z4025⟩,⟨Z648,(R (R Z1735 u33 33) u50 50),Z2859,Z648⟩,⟨Z823,Z2011,Z3206,Z823⟩⟩,⟨⟨(R u65 Z117 65),Z1220,(R u42 Z2340 42),Z3901⟩,⟨Z497,Z1537,(R Z2619 u179 179),Z4056⟩,⟨Z723,Z1801,(R u57 Z2919 57),Z723⟩,⟨Z970,Z2049,(R u60 Z3276 60),Z970⟩⟩,⟨⟨Z178,(R u28 Z1300 28),(R Z2381 u106 106),Z3931⟩,⟨Z542,Z1584,(R u60 Z2665 60),Z4110⟩,⟨Z783,Z1868,(R u121 Z2941 121),Z783⟩,⟨(R Z1039 u92 92),(R u121 Z2109 121),Z3318,(R Z1039 u92 92)⟩⟩,⟨⟨Z346,Z1393,(R u127 Z2420 127),Z3959⟩,⟨Z576,(R Z1630 u160 160),Z2794,Z576⟩,⟨Z804,(R u101 Z1939 101),Z3105,Z804⟩,⟨(R u85 Z1104 85),Z2219,Z3517,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1171 85),(R u37 Z2278 37),Z3756⟩,⟨(R u42 Z466 42),Z1504,Z2475,Z4032⟩,⟨Z660,Z1765,(R Z2884 u184 184),Z660⟩,⟨(R (R Z908 u17 17) u50 50),Z2022,Z3210,(R (R Z908 u17 17) u50 50)⟩⟩,⟨⟨(R u65 Z128 65),Z1225,(R u42 Z2346 42),Z3909⟩,⟨Z512,Z1541,Z2639,Z4063⟩,⟨Z753,Z1811,(R u57 Z2926 57),Z753⟩,⟨Z980,Z2056,(R u60 Z3283 60),Z980⟩⟩,⟨⟨Z182,(R Z1337 u92 92),Z2387,Z3938⟩,⟨Z546,(R u127 Z1588 127),Z2680,Z4126⟩,⟨Z787,(R u101 Z1889 101),(R u121 Z2945 121),Z787⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R u42 Z2141 42) u58 58) u170 170),Z3327,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z376 u136 136),(R u60 (R u28 Z1403 28) 60),(R u127 Z2428 127),Z3966⟩,⟨Z598,Z1641,(R (R Z2804 u114 114) u117 117),Z598⟩,⟨Z809,(R u37 Z1960 37),(R u121 Z3137 121),Z809⟩,⟨(R u85 Z1109 85),(R u42 Z2225 42),Z3599,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1192,(R u101 Z2313 101),Z3817⟩,⟨(R u42 Z477 42),Z1520,Z2486,Z4041⟩,⟨(R Z670 u69 69),Z1774,Z2889,(R Z670 u69 69)⟩,⟨Z926,Z2030,(R u127 Z3258 127),Z926⟩⟩,⟨⟨Z141,Z1231,Z2359,Z3918⟩,⟨Z522,Z1545,Z2645,(R (R Z4071 u50 50) u114 114)⟩,⟨Z773,Z1818,(R u121 Z2932 121),Z773⟩,⟨(R Z988 u81 81),Z2062,(R u127 Z3298 127),(R Z988 u81 81)⟩⟩,⟨⟨Z189,Z1341,Z2400,Z3945⟩,⟨Z554,(R u127 Z1595 127),(R (R Z2697 u114 114) u124 124),Z4137⟩,⟨Z791,(R u37 Z1906 37),(R u57 Z3013 57),Z791⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2192 u171 171),Z3415,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z403,(R u60 (R u28 Z1410 28) 60),Z2438,(R (R Z3973 u50 50) u114 114)⟩,⟨Z609,(R Z1653 u92 92),(R u127 Z2837 127),Z609⟩,⟨Z814,(R u101 Z1986 101),(R u121 Z3150 121),Z814⟩,⟨Z1129,(R u42 Z2234 42),Z3632,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),Z2254,Z3661⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),(R Z2460 u176 176),Z4018⟩,⟨(R Z617 u92 92),Z1712,(R u127 Z2850 127),(R Z617 u92 92)⟩,⟨Z820,(R u101 Z1997 101),(R (R Z3183 u58 58) u190 190),Z820⟩⟩,⟨⟨(R u1 Z102 1),Z1216,(R u42 Z2330 42),Z3895⟩,⟨Z488,Z1532,(R Z2615 u179 179),Z4050⟩,⟨Z705,Z1797,Z2909,Z705⟩,⟨Z967,Z2045,(R u127 Z3263 127),Z967⟩⟩,⟨⟨Z175,(R u121 Z1277 121),(R Z2377 u106 106),Z3925⟩,⟨Z533,Z1580,(R u60 Z2655 60),Z4105⟩,⟨Z779,Z1851,(R u121 Z2938 121),Z779⟩,⟨Z1028,(R u57 (R u42 Z2074 42) 57),Z3310,Z1028⟩⟩,⟨⟨(R Z294 u69 69),(R Z1390 u92 92),(R u127 Z2414 127),(R (R Z3953 u50 50) u114 114)⟩,⟨Z560,Z1600,(R (R Z2776 u50 50) u53 53),Z4150⟩,⟨Z796,(R u101 Z1933 101),(R u121 Z3039 121),Z796⟩,⟨(R u21 Z1083 21),Z2203,Z3475,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1167 85),(R (R Z2270 u106 106) u124 124),Z3670⟩,⟨Z455,(R u85 Z1493 85),Z2470,(R (R Z4026 u50 50) u114 114)⟩,⟨Z650,Z1751,Z2861,Z650⟩,⟨Z824,Z2016,Z3207,Z824⟩⟩,⟨⟨(R u65 Z118 65),Z1221,(R u42 Z2341 42),Z3902⟩,⟨Z499,Z1538,Z2626,(R (R Z4057 u50 50) u114 114)⟩,⟨Z724,Z1808,(R u57 Z2921 57),Z724⟩,⟨Z971,Z2051,(R u60 Z3277 60),Z971⟩⟩,⟨⟨Z179,Z1331,Z2382,(R (R Z3932 u50 50) u114 114)⟩,⟨Z543,Z1585,Z2666,Z4112⟩,⟨Z784,Z1869,(R u121 Z2942 121),Z784⟩,⟨(R Z1040 u92 92),(R u42 Z2135 42),Z3321,(R Z1040 u92 92)⟩⟩,⟨⟨(R Z349 u69 69),(R u28 Z1397 28),(R u127 Z2424 127),Z3963⟩,⟨(R Z587 u140 140),Z1634,Z2795,(R Z587 u140 140)⟩,⟨Z806,(R u101 Z1941 101),(R u57 Z3111 57),Z806⟩,⟨(R u85 Z1106 85),Z2220,Z3524,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1180,(R u37 Z2290 37),Z3769⟩,⟨(R u42 Z469 42),Z1513,Z2482,Z4034⟩,⟨(R Z665 u69 69),Z1770,(R Z2885 u184 184),(R Z665 u69 69)⟩,⟨Z920,Z2025,(R u127 Z3246 127),Z920⟩⟩,⟨⟨(R u65 Z129 65),Z1226,(R u42 Z2347 42),Z3911⟩,⟨Z516,Z1542,Z2641,Z4067⟩,⟨Z756,(R Z1813 u97 97),(R (R (R u57 Z2929 57) u58 58) u185 185),Z756⟩,⟨Z982,Z2057,(R u127 Z3292 127),Z982⟩⟩,⟨⟨Z183,(R Z1338 u92 92),Z2389,Z3940⟩,⟨Z547,(R u127 Z1589 127),Z2683,Z4129⟩,⟨Z788,(R u101 Z1891 101),(R u121 Z2979 121),Z788⟩,⟨(R u85 Z1060 85),(R (R (R u42 Z2143 42) u58 58) u170 170),Z3328,(R u85 Z1060 85)⟩⟩,⟨⟨Z400,(R u60 (R u28 Z1404 28) 60),Z2430,Z3969⟩,⟨Z600,Z1646,Z2806,Z600⟩,⟨Z810,(R u37 Z1969 37),(R u121 Z3138 121),Z810⟩,⟨(R u85 Z1110 85),(R u60 (R u42 Z2226 42) 60),Z3603,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨Z87,Z1201,(R u101 Z2317 101),Z3823⟩,⟨(R u42 Z478 42),Z1521,Z2487,(R (R Z4042 u50 50) u114 114)⟩,⟨Z671,Z1775,Z2897,Z671⟩,⟨(R (R Z932 u81 81) u114 114),Z2031,(R u127 Z3259 127),(R (R Z932 u81 81) u114 114)⟩⟩,⟨⟨Z147,(R u121 Z1265 121),Z2369,Z3919⟩,⟨Z528,Z1546,Z2646,Z4072⟩,⟨Z774,Z1819,(R u121 Z2933 121),Z774⟩,⟨Z989,Z2063,(R u127 Z3299 127),Z989⟩⟩,⟨⟨Z284,Z1381,(R Z2406 u63 63),Z3946⟩,⟨Z555,Z1596,(R (R Z2699 u114 114) u124 124),Z4139⟩,⟨Z792,(R u37 Z1908 37),(R u57 Z3015 57),Z792⟩,⟨Z1076,(R Z2193 u171 171),Z3418,Z1076⟩⟩,⟨⟨Z405,(R u60 (R u28 Z1412 28) 60),Z2444,Z3974⟩,⟨(R Z612 u92 92),(R Z1654 u92 92),Z2839,(R Z612 u92 92)⟩,⟨Z815,(R u101 Z1987 101),Z3158,Z815⟩,⟨(R u21 Z1130 21),(R u60 (R u42 Z2235 42) 60),Z3635,(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
