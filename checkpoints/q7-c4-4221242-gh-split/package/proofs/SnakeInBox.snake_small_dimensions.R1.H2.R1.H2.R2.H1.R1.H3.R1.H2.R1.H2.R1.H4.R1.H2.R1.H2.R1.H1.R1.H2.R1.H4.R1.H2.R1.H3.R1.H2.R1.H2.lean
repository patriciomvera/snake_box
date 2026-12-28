import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2065550 : Store4 := (node (node (node (node (node (lf 155655) (lf 450601) (lf 4722803383716721393744) (lf 1179664)) (node (lf 1946329107) (lf 106115691421873) (lf 132506789388489) (lf 1946329107)) (node (lf 123708011454621) (lf 1695949) (lf 2007267) (lf 123708011454621)) (node (lf 11879686309) (lf 4353854988144777773078) (lf 8658067553) (lf 11879686309))) (node (node (lf 7231862348606289805445) (lf 68723839311901) (lf 15436906723) (lf 105563719991326)) (node (lf 118208171532423) (lf 6778560517) (lf 139104396091597) (lf 118208171532423)) (node (lf 125905692565637) (lf 1695823) (lf 2023543) (lf 125905692565637)) (node (lf 16040468655) (lf 6510288969) (lf 1157563658807279808) (lf 16040468655))) (node (node (lf 22541129293831) (lf 139101174472861) (lf 4353927054535982596134) (lf 123157516910646)) (node (lf 33537319477269) (lf 118211393167559) (lf 16175194319) (lf 33537319477269)) (node (lf 100616656707719) (lf 62128917192777) (lf 16980599003) (lf 100616656707719)) (node (lf 132503030833321) (lf 8389369933) (lf 3227941) (lf 132503030833321))) (node (node (lf 927837191354310790) (lf 106115691372719) (lf 7047274569) (lf 138554572243056)) (node (lf 35736342749213) (lf 3837319128084159971336) (lf 141303419347121) (lf 35736342749213)) (node (lf 1044931881915957384) (lf 712787) (lf 9445872513900345131196) (lf 1044931881915957384)) (node (lf 103915996881045) (lf 53332689936415) (lf 3227975) (lf 103915996881045)))) (node (node (node (lf 1204359) (lf 8254890043) (lf 123710025179297) (lf 1474612)) (node (lf 3556941829) (lf 141300197728433) (lf 1080992019110461640) (lf 3556941829)) (node (lf 1008911880453079196) (lf 5436448837) (lf 2023651) (lf 1008911880453079196)) (node (lf 15906218149) (lf 122609976533143) (lf 8657969217) (lf 15906218149))) (node (node (lf 1543626759) (lf 95507501207548606221221916) (lf 486445941139456036) (lf 125355600674856)) (node (lf 963857191810515078) (lf 125907571875973) (lf 139104127590573) (lf 963857191810515078)) (node (lf 1026919682362613892) (lf 7449862223) (lf 7986798647) (lf 1026919682362613892)) (node (lf 16040583343) (lf 15034163414) (lf 3252619) (lf 16040583343))) (node (node (lf 92918464454789) (lf 139100905906333) (lf 128108608413863) (lf 131954281152576)) (node (lf 8117414157133615939732) (lf 118210990497927) (lf 16040911023) (lf 8117414157133615939732)) (node (lf 127005875298439) (lf 123709085573321) (lf 16846119099) (lf 127005875298439)) (node (lf 132504104607913) (lf 139103053766813) (lf 3162411) (lf 132504104607913))) (node (node (lf 7674566190327676371080) (lf 12953575599) (lf 7047258185) (lf 7674566190327676371080)) (node (lf 53330676293663) (lf 128107132035271) (lf 8892402629997261095088) (lf 53330676293663)) (node (lf 163831125229612) (lf 14430134419) (lf 16846282943) (lf 163831125229612)) (node (lf 1098977826827436180) (lf 15101321435) (lf 3293515) (lf 1098977826827436180)))) (node (node (node (lf 4630814725) (lf 12819325107) (lf 9445746397716005191840) (lf 1753174)) (node (lf 85771907383428) (lf 9445602264933595480224) (lf 68727060930637) (lf 85771907383428)) (node (lf 10773348927599370608644) (lf 14027432133) (lf 2056403) (lf 10773348927599370608644)) (node (lf 1433647) (lf 9076770979996205891734) (lf 17249050817) (lf 1433647))) (node (node (lf 4765048839) (lf 103916399665309) (lf 9003074085041039229124) (lf 105565196386356)) (node (lf 120407060603027) (lf 1630279) (lf 1135037413527748780) (lf 120407060603027)) (node (lf 56628540153895) (lf 14966972615) (lf 16577781975) (lf 56628540153895)) (node (lf 62125695688745) (lf 14967087323) (lf 3326223) (lf 62125695688745))) (node (node (lf 756683911430455428) (lf 9298023808193998979228) (lf 9076843046387410583718) (lf 131954818023496)) (node (lf 3468267126628559273998) (lf 963883583378350214) (lf 4722875450107926216752) (lf 3468267126628559273998)) (node (lf 1384489) (lf 132505178579145) (lf 576529479968325692) (lf 1384489)) (node (lf 12282405043) (lf 139103053652125) (lf 3195197) (lf 12282405043))) (node (node (lf 3422724115) (lf 12819325087) (lf 62129453998121) (lf 3422724115)) (node (lf 10625612834976808796176) (lf 119311039013001) (lf 1007735) (lf 10625612834976808796176)) (node (lf 12483674284) (lf 50583441129540) (lf 1153058960071049438) (lf 12483674284)) (node (lf 855784546461073558) (lf 15101321423) (lf 3228003) (lf 855784546461073558)))) (node (node (node (lf 10000375941) (lf 68723839311931) (lf 1859683) (lf 1966192)) (node (lf 10256632915856606773254) (lf 5167980613) (lf 13429734148748914294828) (lf 10256632915856606773254)) (node (lf 99517145063557) (lf 15906480325) (lf 9224480056518695862450) (lf 99517145063557)) (node (lf 4058562945784431820814) (lf 5973401673) (lf 141304224686305) (lf 4058562945784431820814))) (node (node (lf 10134610055) (lf 106115557138589) (lf 9003074083391570215076) (lf 131953475846196)) (node (lf 837756402579759250) (lf 56630687948871) (lf 1648379043718676558) (lf 837756402579759250)) (node (lf 10846928735012546469894) (lf 1712209) (lf 2056315) (lf 10846928735012546469894)) (node (lf 106114751783057) (lf 6510321755) (lf 3326229) (lf 106114751783057))) (node (node (lf 918820095555379332) (lf 11732417495893667069982) (lf 62129454243941) (lf 131956428636256)) (node (lf 105014166282391) (lf 44535120453701) (lf 132507192107217) (lf 105014166282391)) (node (lf 792726454291169416) (lf 123709085524113) (lf 141304224653501) (lf 792726454291169416)) (node (lf 12282388627) (lf 53332690034775) (lf 3350935) (lf 12282388627))) (node (node (lf 14161207443) (lf 12819226783) (lf 128108608659625) (lf 14161207443)) (node (lf 123705863954577) (lf 8560262138234951729288) (lf 811091) (lf 123705863954577)) (node (lf 4094009381) (lf 50583441014804) (lf 1153056760510791870) (lf 4094009381)) (node (lf 1107989974220062870) (lf 14967038159) (lf 3309935) (lf 1107989974220062870))))) (node (node (node (node (lf 141838207991812) (lf 532533) (lf 4722803383716721393696) (lf 1277980)) (node (lf 3556941843) (lf 106115691421857) (lf 132506789388457) (lf 3556941843)) (node (lf 123708011454609) (lf 1794253) (lf 2007251) (lf 123708011454609)) (node (lf 12685025453) (lf 4353827965996922093590) (lf 8658067521) (lf 12685025453))) (node (node (lf 1105927) (lf 68723570810925) (lf 1876069) (lf 138549069316126)) (node (lf 118209782210711) (lf 11953940561512800755716) (lf 139104396091565) (lf 118209782210711)) (node (lf 125906229436549) (lf 5436465223) (lf 974951) (lf 125906229436549)) (node (lf 12819226791) (lf 794713) (lf 3162371) (lf 12819226791))) (node (node (lf 40134925950983) (lf 103915996946589) (lf 4353900032388126785574) (lf 131953610063926)) (node (lf 103914654638235) (lf 127007486189767) (lf 16175194287) (lf 103914654638235)) (node (lf 127005875314855) (lf 62127843385361) (lf 16980598971) (lf 127005875314855)) (node (lf 106114751766673) (lf 8389369885) (lf 3326245) (lf 106114751766673))) (node (node (lf 2951695233922430500872) (lf 106115691372703) (lf 7047274537) (lf 2951695233922430500872)) (node (lf 53328528793629) (lf 3837319128084159954952) (lf 132507057660081) (lf 53328528793629)) (node (lf 1044931881915941000) (lf 745555) (lf 9445872513900345000124) (lf 1044931881915941000)) (node (lf 846776247694688404) (lf 52232909938719) (lf 3342663) (lf 846776247694688404)))) (node (node (node (lf 9798992004) (lf 12819341499) (lf 123710025113761) (lf 1490998)) (node (lf 10182836931262867980292) (lf 869299194305052832) (lf 1049465172316979368) (lf 10182836931262867980292)) (node (lf 1351717) (lf 6241755205) (lf 2023635) (lf 1351717)) (node (lf 15906349229) (lf 9076798002144061571270) (lf 8657838145) (lf 15906349229))) (node (node (lf 2617368583) (lf 106115557187765) (lf 468429893160960036) (lf 126455112319016)) (node (lf 32437673631771) (lf 125907840311429) (lf 130307497500845) (lf 32437673631771)) (node (lf 1368103) (lf 14027448519) (lf 2023655) (lf 1368103)) (node (lf 8781505959783715618958) (lf 14564376776) (lf 3260675) (lf 8781505959783715618958))) (node (node (lf 110510650499205) (lf 7084401006900703232156) (lf 131407143297191) (lf 138551351017536)) (node (lf 8117414157133615890572) (lf 127007083520135) (lf 131407143362735) (lf 8117414157133615890572)) (node (lf 819750800968704134) (lf 132505178595529) (lf 2072701) (lf 819750800968704134)) (node (lf 132503030800529) (lf 139103322218701) (lf 3244331) (lf 132503030800529))) (node (node (lf 7674638247921714299016) (lf 12953575583) (lf 7047258153) (lf 7674638247921714299016)) (node (lf 53328528777233) (lf 128106595147913) (lf 9445818464107209818288) (lf 53328528777233)) (node (lf 1433773) (lf 14698569875) (lf 16846151871) (lf 1433773)) (node (lf 9002857884217955877012) (lf 123710025162959) (lf 3342667) (lf 9002857884217955877012)))) (node (node (node (lf 10000343173) (lf 12819325083) (lf 9445746397716005126304) (lf 1835104)) (node (lf 1237015) (lf 1153027620231053472) (lf 68727060930605) (lf 1237015)) (node (lf 99517413531813) (lf 14832771277) (lf 2056371) (lf 99517413531813)) (node (lf 3288719399) (lf 9076798002144061472918) (lf 17248952545) (lf 3288719399))) (node (node (lf 10134560903) (lf 139100906021045) (lf 9003074085041039229092) (lf 109963242962996)) (node (lf 120409073885339) (lf 47834058006599) (lf 1957999) (lf 120409073885339)) (node (lf 56627600613383) (lf 16040714439) (lf 16577781943) (lf 56627600613383)) (node (lf 62125695639569) (lf 14698569883) (lf 3178773) (lf 62125695639569))) (node (node (lf 900799099506311300) (lf 1564735) (lf 9076870068535266164902) (lf 123159664394326)) (node (lf 88521357615255) (lf 1035941177416278150) (lf 4722875450107657584688) (lf 88521357615255)) (node (lf 3837138962656239321096) (lf 114912724066449) (lf 576529479968194620) (lf 3837138962656239321096)) (node (lf 12550840499) (lf 1008927827197264028) (lf 3309885) (lf 12550840499))) (node (node (lf 10134659219) (lf 105015642808479) (lf 7047028777) (lf 10134659219)) (node (lf 106113677910173) (lf 8560262142083443769540) (lf 974931) (lf 106113677910173)) (node (lf 1417261) (lf 50583441129492) (lf 1153058960071049406) (lf 1417261)) (node (lf 1107989974220161190) (lf 15101321375) (lf 3178861) (lf 1107989974220161190)))) (node (node (node (lf 11074183301) (lf 68723570860085) (lf 6913040483) (lf 2064508)) (node (lf 100615985488019) (lf 6778593349) (lf 139104396091621) (lf 100615985488019)) (node (lf 125906229469349) (lf 15906611405) (lf 16980549861) (lf 125906229469349)) (node (lf 11879702695) (lf 729175) (lf 141304224686273) (lf 11879702695))) (node (node (lf 11208417415) (lf 139101174472885) (lf 9003074085041038983332) (lf 105565330604086)) (node (lf 981871590655615122) (lf 56630151012359) (lf 16175194343) (lf 981871590655615122)) (node (lf 10847144912193109417990) (lf 53331750412361) (lf 8389615707) (lf 10847144912193109417990)) (node (lf 132504104607919) (lf 8389369947) (lf 3277079) (lf 132504104607919))) (node (node (lf 25840603766799) (lf 106115691405495) (lf 7047274597) (lf 126459138850916)) (node (lf 122606352326807) (lf 57729259987013) (lf 132507192107185) (lf 122606352326807)) (node (lf 1044931881915957412) (lf 132505178546321) (lf 139104664527069) (lf 1044931881915957412)) (node (lf 1482805) (lf 53332690034719) (lf 3178821) (lf 1482805))) (node (node (lf 14161240211) (lf 7084410014100092207262) (lf 132506789404873) (lf 14161240211)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 549504032302579762) (lf 123708011454623)) (node (lf 7315234853) (lf 1761367) (lf 1126035162746568894) (lf 7315234853)) (node (lf 9076653868811560468630) (lf 14967038111) (lf 3252619) (lf 9076653868811560468630))))) (node (node (node (node (lf 1106053) (lf 434217) (lf 4722803382616941264928) (lf 1294366)) (node (lf 1946329093) (lf 106115691323553) (lf 128108474212521) (lf 1946329093)) (node (lf 864779649745649808) (lf 1794255) (lf 2007219) (lf 864779649745649808)) (node (lf 15906250925) (lf 4353854988144777674774) (lf 70926889525345) (lf 15906250925))) (node (node (lf 1543577607) (lf 68723570810909) (lf 59930162274341) (lf 109962437656616)) (node (lf 118209782145159) (lf 125907840344261) (lf 132507057627309) (lf 118209782145159)) (node (lf 810742502202318980) (lf 6376005711) (lf 974935) (lf 810742502202318980)) (node (lf 11745419407) (lf 729161) (lf 3187075) (lf 11745419407))) (node (node (lf 40134926016521) (lf 139100905971885) (lf 131407277777095) (lf 123158187999296)) (node (lf 121506840682645) (lf 113812943986823) (lf 132507191861423) (lf 121506840682645)) (node (lf 100617059360903) (lf 62128917192721) (lf 2056411) (lf 100617059360903)) (node (lf 132504104607917) (lf 139103322218715) (lf 3227943) (lf 132504104607917))) (node (node (lf 88520417992841) (lf 12953575607) (lf 7584161893) (lf 88520417992841)) (node (lf 35736342749201) (lf 114912455614661) (lf 9445818464107210014928) (lf 35736342749201)) (node (lf 385069) (lf 679955) (lf 9445872513899808129212) (lf 385069)) (node (lf 1098981675319574692) (lf 52232641437727) (lf 3162443) (lf 1098981675319574692)))) (node (node (node (lf 1089541) (lf 12685107355) (lf 123709890961569) (lf 1572928)) (node (lf 99516339626131) (lf 1153027620231151792) (lf 1941613) (lf 99516339626131)) (node (lf 55528088969221) (lf 7315497029) (lf 2023603) (lf 55528088969221)) (node (lf 15906218125) (lf 8191327264458147414166) (lf 17249050865) (lf 15906218125))) (node (node (lf 2617434119) (lf 106115557187741) (lf 486445941139210276) (lf 131952670539816)) (node (lf 50029859676187) (lf 112163609419908) (lf 1080994217999302828) (lf 50029859676187)) (node (lf 25841275035655) (lf 14966989007) (lf 2023639) (lf 25841275035655)) (node (lf 1450033) (lf 15034163400) (lf 3326211) (lf 1450033))) (node (node (lf 110512261111941) (lf 9298023808194401697948) (lf 9076870068535266394310) (lf 125357748158536)) (node (lf 1302559) (lf 127008023109831) (lf 1080995317645164718) (lf 1302559)) (node (lf 1035923583082487942) (lf 132506252353743) (lf 68726792364093) (lf 1035923583082487942)) (node (lf 8855234388183685070992) (lf 123709890863261) (lf 3309867) (lf 8855234388183685070992))) (node (node (lf 7674638256168252833928) (lf 105015911309471) (lf 7584161865) (lf 7674638256168252833928)) (node (lf 53330676293661) (lf 119310502109321) (lf 9445818464106941382832) (lf 53330676293661)) (node (lf 1532077) (lf 119861130453138) (lf 16577847487) (lf 1532077)) (node (lf 1098981675319459988) (lf 15101321431) (lf 3178833) (lf 1098981675319459988)))) (node (node (node (lf 11074084997) (lf 9224227824150620029082) (lf 9445746397715736690848) (lf 1867876)) (node (lf 47830836371463) (lf 1153027620096835744) (lf 68726792429645) (lf 47830836371463)) (node (lf 95119098552453) (lf 15906513101) (lf 1859763) (lf 95119098552453)) (node (lf 7449485359) (lf 9076798001593970114710) (lf 17248952513) (lf 7449485359))) (node (node (lf 11208302727) (lf 139100906021021) (lf 8707908163813707907236) (lf 123157382692916)) (node (lf 120407194820755) (lf 56630687899719) (lf 62129856897103) (lf 120407194820755)) (node (lf 56628540203047) (lf 16040845519) (lf 16577650871) (lf 56628540203047)) (node (lf 106114751783081) (lf 9224371956933029675162) (lf 3227925) (lf 106114751783081))) (node (node (lf 112710479126669) (lf 35738356146207) (lf 9076870067985174806694) (lf 125359358771296)) (node (lf 88521357615247) (lf 1035945575865442438) (lf 4722875449008145956912) (lf 88521357615247)) (node (lf 92919941079177) (lf 132506252353741) (lf 576529479028670524) (lf 92919941079177)) (node (lf 12148170899) (lf 1135028616763637916) (lf 3326269) (lf 12148170899))) (node (node (lf 14161191059) (lf 12819292335) (lf 132506789404901) (lf 14161191059)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 1007715) (lf 123705863954589)) (node (lf 4094042157) (lf 48384015106068) (lf 1153058960070918334) (lf 4094042157)) (node (lf 1107989974220161174) (lf 14967070935) (lf 3309933) (lf 1107989974220161174)))) (node (node (node (lf 13221666949) (lf 68723570860061) (lf 194620404039779) (lf 138548935098396)) (node (lf 118209782145171) (lf 4899512325) (lf 132507057823949) (lf 118209782145171)) (node (lf 125905424130181) (lf 14832738445) (lf 16980549813) (lf 125905424130181)) (node (lf 12819243183) (lf 6510288983) (lf 141304224555201) (lf 12819243183))) (node (node (lf 13355901063) (lf 106115557073053) (lf 1892455) (lf 109963377180726)) (node (lf 981886983952629915) (lf 56630687883271) (lf 132507192058063) (lf 981886983952629915)) (node (lf 100617059377319) (lf 62128917192783) (lf 8389615675) (lf 100617059377319)) (node (lf 106114751766697) (lf 8389402717) (lf 3244321) (lf 106114751766697))) (node (node (lf 43432789811215) (lf 106115691405471) (lf 57731273498665) (lf 131956697071716)) (node (lf 1318945) (lf 40136939708425) (lf 141303419363561) (lf 1318945)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 139104127525053) (lf 8560081976655523119240)) (node (lf 4094074917) (lf 53332690001999) (lf 3227973) (lf 4094074917))) (node (node (lf 7748434236364146507923) (lf 1581121) (lf 132506789404841) (lf 7748434236364146507923)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 2023669) (lf 106113677893777)) (node (lf 4094009357) (lf 4353854988144777773126) (lf 2105473) (lf 4094009357)) (node (lf 450613) (lf 8265145767599913156766) (lf 3187075) (lf 450613))))) (node (node (node (node (lf 1204357) (lf 532521) (lf 123710025179345) (lf 1376296)) (node (lf 3557007381) (lf 141300197744801) (lf 132506789159081) (lf 3557007381)) (node (lf 1008894837821505680) (lf 14631420108) (lf 2056439) (lf 1008894837821505680)) (node (lf 12684992677) (lf 122610110881943) (lf 8657969249) (lf 12684992677))) (node (node (lf 4764803079) (lf 68723570745373) (lf 486445941139456068) (lf 123156577386536)) (node (lf 819742003734659206) (lf 112713432342661) (lf 139104127590605) (lf 819742003734659206)) (node (lf 1026915284316102788) (lf 7449731143) (lf 7986798679) (lf 1026915284316102788)) (node (lf 16040452263) (lf 123709622509769) (lf 3227907) (lf 16040452263))) (node (node (lf 110512261111943) (lf 139100905971869) (lf 131407277777063) (lf 126456722931776)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 16040911055) (lf 8117288054694580748428)) (node (lf 127005875364007) (lf 101553901283135817486237712) (lf 2056379) (lf 127005875364007)) (node (lf 106114751733905) (lf 123709890977949) (lf 3326247) (lf 106114751733905))) (node (node (lf 97317584773257) (lf 106115691307167) (lf 62129454227529) (lf 97317584773257)) (node (lf 53328528793617) (lf 110514274869385) (lf 9445818464107210014896) (lf 53328528793617)) (node (lf 483375) (lf 14698602707) (lf 9445872510601273245884) (lf 483375)) (node (lf 1098981675319574676) (lf 123710025195735) (lf 3244363) (lf 1098981675319574676)))) (node (node (node (lf 4630683653) (lf 16845873339) (lf 9445746397716005191888) (lf 1638472)) (node (lf 99516339626117) (lf 1153027620231151776) (lf 68727060930661) (lf 99516339626117)) (node (lf 10773132750418941878276) (lf 5167947789) (lf 2056419) (lf 10773132750418941878276)) (node (lf 8707709976289488437388) (lf 9076798002144061571222) (lf 17249050849) (lf 8707709976289488437388))) (node (node (lf 4764917767) (lf 139101174472891) (lf 130307766132933) (lf 100067638165556)) (node (lf 102815008792731) (lf 125358017388676) (lf 1135039063399170220) (lf 102815008792731)) (node (lf 56628003282983) (lf 16040730831) (lf 2023607) (lf 56628003282983)) (node (lf 26941189333009) (lf 6376104027) (lf 3350935) (lf 26941189333009))) (node (node (lf 110512261177481) (lf 9298023808194401632412) (lf 9076870068535266394278) (lf 126457259802696)) (node (lf 3468267126628559306774) (lf 127008023044231) (lf 1974385) (lf 3468267126628559306774)) (node (lf 1035927981531652230) (lf 123709085556937) (lf 576529479968325724) (lf 1035927981531652230)) (node (lf 8855301943827497320592) (lf 139103322218653) (lf 3178813) (lf 8855301943827497320592))) (node (node (lf 1543675923) (lf 12819325111) (lf 7584161833) (lf 1543675923)) (node (lf 53330676293649) (lf 128107668971721) (lf 9445818463007429755056) (lf 53330676293649)) (node (lf 1532079) (lf 6241689621) (lf 16040845503) (lf 1532079)) (node (lf 1499191) (lf 123710025162911) (lf 3318163) (lf 1499191)))) (node (node (node (lf 13221568645) (lf 1548349) (lf 9445746396616225063072) (lf 1884262)) (node (lf 47832447049751) (lf 1613893) (lf 68726792429613) (lf 47832447049751)) (node (lf 125905692598437) (lf 14832738501) (lf 1728691) (lf 125905692598437)) (node (lf 7449468967) (lf 1777753) (lf 17248821441) (lf 7449468967))) (node (node (lf 13355786375) (lf 106115557138605) (lf 9003056068993060733092) (lf 125356405981236)) (node (lf 120409073901723) (lf 47833655336967) (lf 62129856897071) (lf 120409073901723)) (node (lf 56628540137479) (lf 14966972559) (lf 1056873) (lf 56628540137479)) (node (lf 132503030849705) (lf 1810525) (lf 3293461) (lf 132503030849705))) (node (node (lf 112711552835717) (lf 11732417495893935570974) (lf 1908841) (lf 126458870415456)) (node (lf 105014166282395) (lf 1646665) (lf 132507192107241) (lf 105014166282395)) (node (lf 128104447402149) (lf 132506252353737) (lf 139105067180221) (lf 128104447402149)) (node (lf 12550856883) (lf 1826911) (lf 3326271) (lf 12550856883))) (node (node (lf 10403111059) (lf 12819292319) (lf 128108608659657) (lf 10403111059)) (node (lf 106113677910161) (lf 8560226109437932765320) (lf 1007699) (lf 106113677910161)) (node (lf 7315267629) (lf 50583038361620) (lf 1153058959534047422) (lf 7315267629)) (node (lf 1107986125593821334) (lf 14967070879) (lf 3285391) (lf 1107986125593821334)))) (node (node (node (lf 13221798021) (lf 68723839311925) (lf 15504023779) (lf 100066161770526)) (node (lf 100615985488007) (lf 6778626117) (lf 132507057823917) (lf 100615985488007)) (node (lf 125906229502117) (lf 15906480269) (lf 16443547829) (lf 125906229502117)) (node (lf 11879702671) (lf 5973401673) (lf 141303419248833) (lf 11879702671))) (node (node (lf 13356032135) (lf 139101174472877) (lf 4353927054535982596166) (lf 117659958689846)) (node (lf 981886983952621714) (lf 12027736546106405347334) (lf 132507192058031) (lf 981886983952621714)) (node (lf 127005338443943) (lf 62128917192781) (lf 2072827) (lf 127005338443943)) (node (lf 97318390276241) (lf 6510321693) (lf 3326241) (lf 97318390276241))) (node (node (lf 9961593105864873598982) (lf 12953575611) (lf 7584161895) (lf 131956831289446)) (node (lf 18144022470673) (lf 3837319128084159971396) (lf 132507057856721) (lf 18144022470673)) (node (lf 1044928033423917192) (lf 8855378520966094717072) (lf 9445872513900345131228) (lf 1044928033423917192)) (node (lf 33538661720085) (lf 53332690001951) (lf 3211591) (lf 33538661720085))) (node (node (lf 1220629) (lf 4722659250934311682080) (lf 128108608430249) (lf 1220629)) (node (lf 123705863938193) (lf 181425459019852) (lf 2056437) (lf 123705863938193)) (node (lf 7315365933) (lf 3468384250458863616022) (lf 8658067569) (lf 7315365933)) (node (lf 532535) (lf 1843297) (lf 3219847) (lf 532535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c60f8850d03f1 0x78e0f1850503d9 0x78a0f6c1d103e9 0xe020fcc08f0232) (w 0x9a40b8466386c2 0x13cc1bf466584be 0x13fc2b2437f870a 0xfe41c543858ace)) (q (w 0x140421d44f38a5a 0x14542274435886a 0x14442b8443b8a1a 0x83405f45658a16) (w 0xc1a05fc0c70196 0xe641b940c787d2 0x14b41c740cb86c2 0xe3428583928733))) (q (q (w 0x9741338170871b 0x14fc2c8856284bb 0xe4e29f856284cf 0x159e11d851d04cd) (w 0x163c29f82450ac5 0x19a627c842a8ccf 0x19ae297827703e9 0x182a336c53503e9)) (q (w 0x19ac31d466f8cd6 0x19ce29f85608ce3 0xfb433ac2c90719 0x19e62c783928cef) (w 0x79a33dc11302e1 0x6f40b8467d8a1a 0x1a0624d83848cff 0x1a0e28285130ac1)))) (q (q (q (w 0xbfc2e685ef0bd1 0x130c0b845cd82d2 0x1a1e0a081f68d0b 0xa32344c1d503cd) (w 0xb24005468b8392 0x1a3e08981e28d1b 0x1a4624d84c309cd 0xbea349c52f03e9)) (q (w 0x5c234ac2f90622 0x12841c246978302 0x119430a469987a2 0x764005469b8c32) (w 0x1a7e12381e68d3b 0xdd2350c26f02e1 0xed2351c39b06c2 0x1a740fb46a58a82))) (q (q (w 0x1a760a185330596 0x2c61b580b10769 0x58a1b5c5890c31 0x13ba2c4c1bd0226) (w 0x13fc2ba46a78382 0x1aae29a81f68d53 0x1a7e0e8851d0d3d 0x1462356c3a10c1d)) (q (w 0x14fc2b845498a92 0x1ac602286008d5f 0x172c359c5fb0b4d 0x62425746b58006) (w 0x5c235bc431086e 0x179a35cc233048a 0x1ace17f80030d66 0x179a33dc67b03d1))))) (q (q (q (q (w 0x9240b846bb8bf6 0x16bc2d64235846a 0x1f60ea807c8b5b 0xdc42d7c4f9084d) (w 0x1afe0eb85188d7b 0x1b061b882970861 0x1a7a344c08d0d11 0x75c0b846c3811a)) (q (w 0x1a7e047869e8d8b 0xc1a363c5410a31 0x13b4273832b094a 0x1b2e1b083728d93) (w 0x12c4276818509c9 0x151c0b846cd89ca 0xa4c11e825c8d9f 0xdc212ec0f3052a))) (q (q (w 0x12342a746d18536 0x169c00146d38866 0x66c14645a78b52 0xc5425845a98346) (w 0x152236ac4e709da 0xa6c31b454986ce 0xc342a746338c66 0x1b5e0e881e48c6f)) (q (w 0xb8236cc13f02e1 0x5a2238c34108e2 0x172c0b446b58d6a 0x1b6e27b854e8b97) (w 0xbfa36ec4f5084d 0x8ac0b845e78bce 0x90c11881708dbf 0x144c107867a8463)))) (q (q (q (w 0x1b8627b85528cf7 0x61c0f346e386e2 0x1b9e00981628dcb 0xa374c4a90865) (w 0x100a2d1c5a50b46 0x9942b945a5877e 0xdfe049837e8dd7 0x15ca376c1d70429)) (q (w 0x9dc2bd46ef8a7e 0x1bce03f83728de3 0x1b7a37ac48f0a9d 0x61c12746df846e) (w 0x9340b682508def 0x9461b48518849b 0x1be6276831509cd 0xa4c14781b90dbd))) (q (q (w 0x1bf61e183728df7 0x2ae05580ad0b99 0x2b600380050151 0xa3c0d081830399) (w 0x82c12746ff8526 0x1c0600d808f0dae 0x1c0e1b383e70715 0x14d404e83690721)) (q (w 0x9941f685748723 0x8f40b847058a6a 0xfcc2ba4707845a 0x74c09381e487e7) (w 0x40414a412782da 0xf401f81f68e13 0x1c3608581e28e17 0x113a387c3d5081d)))))) (q (q (q (q (q (w 0x6ec1494711883e 0xa5413087068e27 0x16c05547158526 0x2ae259857080b7) (w 0x9942b9844703e5 0x79c10586f6888f 0xd0c17146f783d2 0x66c1494045808a)) (q (w 0x1b7c0e1829485c7 0x1bee37d82690cca 0x61414a47178206 0x158c18d840d095a) (w 0x7140b8440d8ac2 0xa3c14a825b04c2 0x1c6e1cd86628e33 0x148c1eb83ed0c22))) (q (q (w 0x51c0d386170af2 0x165c0f681f30126 0x74436f82610a5e 0x81430482010c16) (w 0x16a62cb85a88e3b 0x9842d4852f03e5 0x1824100860b03a2 0xf3c04845a9840a)) (q (w 0x14004859d0ac6 0x1c8612d81708e3f 0x7ca057c0af0429 0x744391c52f04ca) (w 0x81430482010c16 0x804132860a8e4b 0x4c00a81e28e4f 0x1ca603f870c802b)))) (q (q (q (w 0x13fc382c5970e09 0x1862395c2010c16 0x15cc30084bb008a 0x183c14d85970e2e) (w 0xbea022c61508d6 0x102c056840900a2 0x111c14783f30aea 0x7b40e885970e2e)) (q (w 0x165c2b9844b008a 0x53439586110736 0x13fc28f81ed0076 0x814304815109fa) (w 0x1c942d482010c16 0x7b2022c7270e3a 0x534005853300e6 0x2b629781ec80a3))) (q (q (w 0x79c00d80510076 0x1c9439380450dae 0x182c0e8871d0b52 0x183410282010c12) (w 0x118c327404582a2 0x126c2b0405188e6 0x111e0ce86968817 0x7922d4c5250e35)) (q (w 0x7a234bc5010a2a 0x15ca38bc5010a2a 0xd5c276471b8342 0x16b4001471d8902) (w 0x1c961f6838c8b5b 0x7ca393c1bb0dbd 0x1baa171c26105c6 0x1972375c4ff09fa))))) (q (q (q (q (w 0x1b7a395c46f08d6 0x1cb614a829304c2 0x7a2350c2750d41 0x7ca397c51f0246) (w 0x9d42b98731834e 0x7da399c52f0a7e 0x1cd60e881ed0346 0x1cde283854302e2)) (q (w 0x7b239cc41b0881 0xe6c37e473b8a66 0x1b940f4473d86c2 0x1cfe1f683988dcb) (w 0x15ea386c2170e19 0x83c28c47418966 0x81c100863a841f 0x1d1635081ec8e87))) (q (q (w 0x1d123a3c41b0885 0x6cc30c47458a5e 0x99405647498c02 0x74439986b8815b) (w 0x1d2e36785728e67 0x1d3600480050121 0x1b3a022c2070089 0x8bc0b8474f8342)) (q (w 0x21c37e4751847e 0x1d440d086ee8ea7 0x1d5e28985728eab 0x15e42ba84c30d9d) (w 0xbfc35d85dc8eb3 0x123c24885dd8546 0x1cb439387188d77 0x8dc0e282948e33)))) (q (q (q (w 0x1cb628784388e4f 0x1b3c0b882710ae9 0x15dc28385788eb7 0x15e628e86668aef) (w 0x1ba2333c3a70ced 0x13fc33d46778a36 0xa2614487548cf7 0xa206c59d0819)) (q (w 0x17240b440038b56 0x16ae2f282fe82d3 0xbfa2e4c5e905fd 0x17c420e42ff8bd6) (w 0x5a62fe8168883b 0x17422d5c5fd0b55 0x17ec2da45d18bfe 0x17062fd85c08b6b))) (q (q (w 0x17822e2c5fb0b89 0x17ec20e45e18bf6 0xe2fb8002883b 0x17222dbc5ef0b6d) (w 0x17642eb45c98bde 0x16c62ec85b08baf 0x171a2e1c5d90b85 0x17642dc45c78bb2)) (q (w 0x17562ec85d48b73 0xa222dfc5d90b7d 0x11ac32642898502 0x14cc22845d988e6) (w 0xc1a2f4c1430bcb 0x62c2b145eb87e2 0x1a8434945ef895a 0x7fc101862e8be3))))))) (q (q (q (q (q (q (w 0x17ee25d84e68bef 0x6a413d45fd88fa 0x17fe29f86af0aea 0x14740e8811903d1) (w 0x1194236864c8d27 0x116c232865e8c9b 0x17be2f7855e8dd3 0x57c0f9826f088d)) (q (w 0x12ec23e843b02c2 0x3423aac1430a5e 0x34402e80cf00b6 0x11b41a184d480b7) (w 0x12ec0a1844e80bb 0x14bc241841f019f 0x15dc0c1874e81a3 0x9ac149828f0aea))) (q (q (w 0xa4a3a7c52d07f6 0xa263a8828904d2 0xa3c0dc81c30e41 0xa241474721852a) (w 0x1d7600d81e48513 0x153a093c12703a6 0x1aca3afc42909ea 0x10aa3b0c36506c6)) (q (w 0x1fc27c81e30216 0x15d2215c37906e2 0x49c0f347638a7e 0x6e40b8412783a6) (w 0xcfc17f47658386 0x4c439c4767867a 0xf6e1ed84028ed3 0x744051826303e9)))) (q (q (q (w 0x14b43b1476b8a6a 0x95c0b382588edb 0x994135861e82cf 0x9661dc83da84af) (w 0x1db21dcc5430ac5 0xf6e2c883fb04d6 0x13ca30fc31b0ac5 0x16443b1476f8582)) (q (w 0x1dce13582908ee3 0x109a050c0a10ce9 0x173c1144427891e 0xa2a0b4c20902d2) (w 0xef43af420984ca 0x5a42a745cf891e 0x14f42a941698aaa 0x19ca10ec21d0ceb))) (q (q (w 0x19943b647758b22 0x1dce2ca87728eef 0xd1e1a385ab0bd9 0x1aba2f6c1d103cd) (w 0x9dc3b147798b1a 0xa3411b87588ef7 0x15523bec59504ca 0xa7c35e417582ea)) (q (w 0x86433a477f892a 0x1dce07987728ceb 0x1ce23c0c02f0885 0x10a20cac1950326) (w 0xa7c3b047838836 0x1e023b0c37306f2 0x12ec276402d805a 0x1e161fc83068f03))))) (q (q (q (q (w 0x19223c3c2650519 0x192a324c58d0b22 0x192632486610b2a 0xb2325c4bb0aed) (w 0x1d1a330c5230836 0x1b742a847478a46 0x1b7600f800a8aa3 0x16820bac17702e9)) (q (w 0x5de2ba857b0976 0x7b23c4c5230e71 0x28c0fd478b8a6a 0x1e3e26086ae8f1b) (w 0x147412284a30ce5 0x14742c683928f23 0x11ec25d844e8727 0x12fc0a3844e8f27))) (q (q (w 0x1e5e2c687908f2b 0x9943be81c50eb1 0x15d23bec5950a5e 0x19943ac47998d42) (w 0x19943a5479b8b2a 0x1d2e2ca81c50376 0x11743b483270885 0x1da609885290836)) (q (w 0x1d6a2a1c5430ac1 0x1e443b686af0352 0x1e7e25f84528f3b 0x1e861c5803d014d) (w 0x19aa3d1c2790eb1 0x6ec0b847a58146 0x1e4433247a7838a 0x1ea606280908f23)))) (q (q (q (w 0x10ae21582170dc5 0x1af61de848f0d79 0x10123d5c2c1060d 0xa9c17e47678ece) (w 0xbec00b82f28f5b 0x1d763ae81e68f5f 0x1abc3d8c1a90999 0x1e841cc47b38eda)) (q (w 0xa9c1a982f48733 0x2941c642a78096 0x7443d242c98592 0x1b3626086cc86a7) (w 0x15ca3d0c4c30ae5 0x43a3d2c4c304f2 0xac416f47b58b86 0x1ede09e81f285bf))) (q (q (w 0x33a3dcc3f50715 0x12cc22040cf88fa 0x154c29c84f50af6 0xccc16947bb8a46) (w 0xe2416847bd888a 0x262198c03d0662 0x1692001c0030b76 0xe403040998746)) (q (w 0xe6c3654039866e 0x169629786ee866f 0xa222ddc49b0abd 0x1d2a144c2650a5e) (w 0x18b2365c52b0976 0x1dd2316c62908ca 0x130c3a8828d09b6 0x1644144474b8dde)))))) (q (q (q (q (q (w 0x1efe2c886ee8513 0xa3a2e7c5850b9d 0x1f0e39387c18cca 0x18aa3e2c0970b51) (w 0x10da3e3c62508c2 0x176c15147178e2e 0x8f414542a38b46 0x1f2620f84328bb7)) (q (w 0x2a398c1a90e61 0xcc03547cb811a 0xe1c08380390152 0x1e443a5403981b6) (w 0x1d2e0c2828c870f 0xa3c2bb81a10e0d 0x97612e80f304d6 0x15dc2ba87310d9d))) (q (q (w 0x96c22347cd8d42 0x1f460cd814c8f9f 0x13ba3e7c7cf0dad 0x23c39747d386ae) (w 0xe8414d83788e5f 0x106c22c84288fab 0x1f2e04787ca88b3 0x11323ebc4c30aed)) (q (w 0xb0e29584c70586 0x1f6629584bb0ae1 0x1f6e26083f10aed 0x15823eec11b03c5) (w 0x12a428d853f047e 0x1e9629f87a48953 0xe3a3efc0e90805 0x15d23f0c38b007a)))) (q (q (q (w 0x16ea3d8c5710f62 0x14443f045bb8a36 0xfbc05047e38a0e 0xfbe24d85428143) (w 0x10da2a1c19d09d5 0xf9c35247e5883e 0x102e28d840a8d4b 0x1f823f3c18b095d)) (q (w 0x91c20547e986ce 0xd2c27647eb8a7e 0x1e962c687a48fdb 0x122a3cec58d0f39) (w 0xb4c1c5448b82a2 0x1fc61b3838e8fdf 0xbf23f9c53f0e09 0x50c0af47f586ae))) (q (q (w 0x1fe629a81fa8fef 0x14fc24d858d0abd 0x50c0fb47fb8a36 0x1d2e3a586728ffb) (w 0x1ffe0e8851f03d1 0x1bc23c7c3f10f1d 0x46c3ff46f18a5e 0x11fc026815e9003)) (q (w 0xc041a686cc9007 0x6d433f46cd8b26 0x201629981f28cff 0xb52403c3610705) (w 0xbcc17e8333006e 0x202e00e82ae9013 0x1afa406c52b0899 0x14ac22946bf8a66))))) (q (q (q (q (w 0x492407c4bb08a7 0x107c2f4401f803e 0x165c07d874e824b 0x20c04485ac8e9f) (w 0x1b8e1de86e29023 0x1a961e283670d49 0x1444285858f07e5 0xd241a783069027)) (q (w 0x1184236865e902b 0x169635085a48cbf 0x157c0c5820b02e1 0x31414a48178ac6) (w 0xe7420140c583c6 0x56240cc58b073b 0x1ee200dc01b0026 0x4923dcc52d06ce))) (q (q (w 0x144c171412588f2 0xc8e19182be85c7 0x1eda40dc33900d5 0x294343481d84c2) (w 0x464009815e8d0f 0x20860ce815a903f 0x208e0a080770151 0x19da388c1470e21)) (q (w 0x14ac3774677823e 0x44c0ad48258976 0x20a618c82ac904f 0x10ae14d84690855) (w 0x1c4a09fc13f0f3d 0x1f0c39386df0cca 0x1c9e26087ec8e27 0x7ca3cfc11502c5)))) (q (q (q (w 0x130c3a847c383ae 0x1c4629987108fdb 0x1a62057c1d7015d 0x14e42ba482b8482) (w 0x202e18b880a905b 0x12a2050c3a70141 0x163441244a98b22 0x20ae2cd882a904b)) (q (w 0x1e223a3c45b0e8d 0x116c330478988b6 0x33e29580ce8cc3 0x1a1a1f7c51b07dd) (w 0x16343f546878a6a 0x4fe23e813e8fd7 0x1eca3c1c45b0f05 0x149433147b38a5a))) (q (q (w 0x1c4e2ca87128cc7 0x109a3c8c5950f21 0x1494403442788ca 0x31611c80c4900f) (w 0x5da3e6c52f0f99 0x16541c341778a56 0x10ae1d2842a870f 0x181a01cc4090071)) (q (w 0xf043bf4409840e 0x201e1cd88068eff 0x100a3cec52d0f39 0x14741c344038b02) (w 0x118c235865a870f 0x1400487a8905f 0x14602887c68f53 0x1aba358c6b10c1d)))))))) (q (q (q (q (q (q (q (w 0xc641c247c78b1e 0x104c1ab83aa9063 0x14bc3bd48338822 0x14fc29785188ef7) (w 0x128c1228384906b 0xf141e58306906f 0x149c15a83829073 0x14b41b383948a4f)) (q (w 0xf0431b83709077 0x168c2d9808a907b 0x197423486508b47 0xfb41ca45b38c9a) (w 0xf34209464d8a5a 0x65c26943cd86aa 0xfc420941938326 0x9ac1f941978692))) (q (q (w 0x20fe0a1872287e7 0xde01980370719 0x1c0e29882c70e05 0x4e2420c5e3057d) (w 0x139209cc5cb0b8a 0xc1a2e2c4a106a2 0x2a421c3d10792 0x21160f2801503aa)) (q (w 0x1822384c7070e11 0x1a2c30348478476 0x110c15e87609093 0xcd418344438ed2) (w 0x1fc22147618762 0x1e0c085810d03d6 0x182c30881310736 0x1434290852f0a5a)))) (q (q (q (w 0x185c22e841b070e 0x16443c888251092 0x1dd42468567076e 0x43630a823b0a3a) (w 0x16443df87610ec5 0x14743ba85670636 0x102c08641318476 0x43611d853f0b22)) (q (w 0xedc19b807f03cd 0x1844286823b0a3a 0x4c609885670a5a 0x182c04b83df0b51) (w 0x4c4135860504ca 0x143437981ea8887 0x1aba22ec3610a3a 0x184c22e83c50bd6))) (q (q (w 0xedc2c8839b0886 0x1dd40c485670636 0x4c4332823b0a3a 0x1abc1d8878488bb) (w 0x117430845218a5a 0x159c18d85910a42 0x117611d851d0eea 0x32c42282f50c1d)) (q (w 0x103403f880b0e3e 0xedc11d851d03c6 0xccc19784430c26 0x159c18d853f060e) (w 0x14743ba8189021a 0x117433284a90476 0x110c30940cb8262 0x32e2b380cb078a))))) (q (q (q (q (w 0x184422881b0809 0xf4c3d48587060a 0xe5c2068613020e 0x37428b81d50732) (w 0xa540f280c503c6 0xc6c1db853f0b22 0x18440c682690ace 0x11742b6856f0196)) (q (w 0x14743ba81850312 0x1864132826b0476 0x4c433284a9021a 0x14d404e838e818b) (w 0xc5c41840cb86d2 0x4c63f687be821b 0x123424784390c29 0x10d21ccc5150a0a))) (q (q (w 0x5bc125440d8242 0x1bc2d1444382d6 0xf741ec85e688bb 0x17c409e86c48a43) (w 0x1a842bd456d83e2 0x1c7e14c86b28bd7 0xafa3b0c5330ff9 0x17322f0c5e70bc2)) (q (w 0x14ac2b947698926 0x1e162d688408f07 0x11540fd82b106fd 0x7c218437f8a66) (w 0x14ac3df401f8866 0x1efe02286068f53 0x10a23f6c1d103e5 0x7ca0bfc17902fe)))) (q (q (q (w 0x1f843f745058a0a 0x43c2e085ca8fdf 0x202e01f82d28ffb 0xe7240dc4b70b99) (w 0xef4215439d877a 0x4cc15e87469063 0x106c14d84268267 0x1a8e14b86a29083)) (q (w 0x20f2330c661100d 0xb9c21a480786c2 0xa6c33442eb85d6 0xca419284d28cd3) (w 0xca6017845c864b 0x198241ec58f0ec5 0xc8c1be4661857a 0xeec29d85528647))) (q (q (w 0x6c40ba81688777 0x15ca0b4c57f09aa 0x31430d48458d42 0xacc35940c58c12) (w 0x4bc2e642b3853a 0x314306412f8572 0x1ace0a484508573 0x212e12d826102e1)) (q (w 0x11ec407484d83ea 0x2140718002909f 0x99a428c06f0132 0x120421a42678a36) (w 0x2b430448538936 0x24c306860b10ab 0x102410285a910af 0x216e056860a90b3)))))) (q (q (q (q (q (w 0x99a42ec0450c25 0x2162133c61b0ea2 0x3c19448598402 0x14942d4837106fa) (w 0x2142194c39b06c2 0x14942d4837d005e 0xa428c39b06c2 0x214419440e981d2)) (q (w 0xa6415b82b290a3 0x1abc10586848567 0x10c40c385090eb2 0x126c28d848110a6) (w 0x2042342c53f0816 0xacc17f8383012a 0xf8c04183610532 0xc3426a409587ca))) (q (q (w 0xc9404a85dd0612 0x1dc204ac3e30112 0x1e0a159c52f04ca 0x9942ba43258976) (w 0x1abe2ca84d58a5e 0x1dc630988330c31 0x10243c1c2050571 0x217e0a8854b10a7)) (q (w 0x1d0c32386a102ed 0x218638986188c8f 0xa3c43085950c71 0x8a40b9864704ae) (w 0xe0c15f85df0ba2 0xf7c1ff83d708ba 0x18a15fc21707ba 0x5e402081530056)))) (q (q (q (w 0x16f411480f102ea 0x22c2db85b50ba6 0x3040b482bf0002 0x155429c853d01ba) (w 0xc341878807080a 0x8141b083090532 0xdbc0a8885907be 0xe6c2c08201001e)) (q (w 0x17c031402b8a4a 0x8a40b2817502fa 0x17e0bd81108083 0x18e0d981750931) (w 0x4ec0b281930931 0x155402f806302a6 0x14f420280f10082 0xe0c27d82d905ba))) (q (q (w 0x16b4037808100e2 0x17741ef820506c2 0x171c2e185b1001e 0x107417f85bf0baa) (w 0xac2e485f50a42 0xe6c10088530b02 0xf6442f836f0a4a 0x1060a8885907ba)) (q (w 0x1d0c31081d10ce1 0x2b42ca864280bf 0x182442d805e80c7 0x10415b83830126) (w 0x804429802b0bba 0xe6c2928361001e 0xf741ef885f040a 0xae0a8885907b2))))) (q (q (q (q (w 0x186c020c3bd06e1 0x217c1cd83610056 0xe03780028057 0x1262015c02b10b9) (w 0x13d42a78553044e 0x10c2f9802d08e2 0x16ac2d68527056a 0x1552016c2ff0bba)) (q (w 0xc2418684050182 0xf641ee8081005a 0x3c1de815110b2 0xe6c2c083610082) (w 0x1bc045402d8a4a 0xbfc2ee85b90a4e 0x21843064043801e 0x10140b480dd0c12))) (q (q (w 0xb40218309061a 0x214c1de85810082 0xac102839b06c2 0x54442c83d907ba) (w 0x1df430c402b90ba 0x3ec302402d8c16 0x1df432c40438c26 0xb430640f18c82)) (q (w 0xef419b402d8c12 0x2aa09dc6130223 0x1adc2a284d30a12 0xd6417783070e92) (w 0xce41d58197069e 0x20cc20984110afe 0x165c28f81010ee2 0xdec30986150c06)))) (q (q (q (w 0x217c0a8885907ae 0xedc39e81110c1a 0xd841ba829706e6 0x814304839b0056) (w 0x544204885f0c36 0x6c40d783468057 0x5960f186088157 0x940b4c1530216)) (q (w 0xe0c0138168804b 0x101409680ab004a 0x85c11380c10b9a 0x18c149402580fe) (w 0x374304805f04ae 0x6640d680ab080a 0x175c0b380930052 0x17242fc84b905fe))) (q (q (w 0x1b7c1454029825a 0x18e202fc60d04ae 0x17c31786310d5e 0x6b4055840501ba) (w 0xa41c1802702a6 0x123c2e68191025a 0x155429c8425092e 0x4cc10e80250aa6)) (q (w 0xf741ec85210b4e 0x9629283d707be 0x9e3af870d0aa9 0x19140788029891e) (w 0x9402fc0450c6a 0x54442c83d7040a 0x1dfc042808100fe 0xd841b8802b0da2))))))) (q (q (q (q (q (q (w 0xf5c01640258736 0x15fc0a8820510b2 0x5fc1144025804a 0x15dc2ca861880c7) (w 0x12cc1eb860d04ae 0x125c247812f0e72 0x13ec29e80630aaa 0x1c41c185e10836)) (q (w 0x1754045800100de 0xa7c29082ff0b6a 0x160402082a10536 0xd841ef83dd07b2) (w 0x2164102839b0a4a 0x6012802b02a2 0x21641eb820500bd 0xac000807f02a2))) (q (q (w 0x42bf802c8003 0x54442c83d7040a 0x61cd836106e6 0x5441de87bf0c25) (w 0x1cc42f540018002 0x18642c98770804b 0x54420480008057 0x54420487830402)) (q (w 0x17ac39886b88003 0x15e42978798805b 0x186c305858f0a7e 0x181a02fc6090c26) (w 0x5e408740638002 0x1c624785cf0aaa 0x2124045c4c30dbd 0x1c430c85950aee)))) (q (q (q (w 0xa8414f85e70b82 0x181413585810082 0xf640ed860d0c36 0x41cd836107ba) (w 0x15fc37a400187ae 0xa3c115867e80e3 0x10c13585970526 0x2ae30686050c26)) (q (w 0x1b5a000c0630002 0x1354089823709fe 0x169a060c1d10f9a 0xe0c0428081057a) (w 0xd843bf83730bce 0x3c604b839b0a4a 0x1be4087c545060d 0x11f425d86cd0ae2))) (q (q (w 0x180c07886170a56 0x108c0e487130202 0x165c060860b0c36 0x1fc01340f180c6) (w 0x18642bf848f066e 0x183430d861301e2 0xf8c1f283df07ae 0x77c2aa40018002)) (q (w 0x165430c85cf091e 0x444043860304ba 0x186c30286090b02 0x1822013c00107ae) (w 0x9c30640f183fa 0xa4c2a3867e804f 0x182c021859709aa 0x10e03182570c26))))) (q (q (q (q (w 0xf3426083c7060d 0xae30986190056 0xf5c021c0f10085 0x1ce2013c0270002) (w 0x20fc39186170256 0x13542bb85130966 0x7f42cb860b04ca 0x183403186130c12)) (q (w 0x183401383df0a4a 0xa2000c3d70002 0x22c14640278afe 0xa5411b86648053) (w 0x1b7c3e0408b8526 0x22e04581b5037a 0x85c0f483990aa9 0x18543ee811b0a3e))) (q (q (w 0x120c28f871681e3 0xa5c078412d8236 0xe6c1b0857f06e2 0x1e6a097c07f00c6) (w 0x1f740f482370a1a 0x186430a811b0a3e 0x18c03f83d7025e 0x4be19b80010c36)) (q (w 0x15dc3b984c30e0d 0x4ce13585950392 0x6f433f86cf015d 0x3cc1358209036a) (w 0x14f41868768815f 0x1c1c2a985550322 0x7f43054153842e 0x180c03180af02cf)))) (q (q (q (w 0x4cc30c8153010e 0x160402080870c06 0xd8430d86090c0a 0xf741ec80630736) (w 0x1992057c3d707be 0x120c2bb84e7093e 0x165c30c802b0392 0xa52015c6130202)) (q (w 0xf8c04a8153035a 0x15fc1b8804307ca 0x21c30181010056 0x185430986090b2e) (w 0x18c1eb837b0c36 0xd84292839b015e 0x1992000c001025e 0xae1478295037a))) (q (q (w 0xe6c1b0800106e5 0x45c24f84348003 0x430640438906 0x14bc35087588003) (w 0x59c2a580c4812b 0x164429f84d5015f 0xa4a000c3d70002 0x8bc097c6650cfe)) (q (w 0x4ce2c8802b047e 0x17b2000c0010c19 0x17fa0a9c51d0e66 0x19f20b4c50d03a6) (w 0x34c411417589fa 0x5c40eb821503e6 0x185a0bcc52f0ada 0x5ee40886150cc2)))))) (q (q (q (q (q (w 0x15ec26e88090c66 0x9f42d0829702ee 0xbf20bbc37b0752 0x183c027835b090e) (w 0x185407786d10c02 0x162c1b88297080a 0x193c39c85dc81df 0xbf416c84b302fb)) (q (w 0x5540ab83830af6 0x24c27f812b0286 0x1d142f686a103e6 0xc240ff860b03a2) (w 0x5d408980ef0672 0xf741eb81e3025a 0x3c14b807f07b2 0xe6c1b0852506e2))) (q (q (w 0x18c13e85a1066e 0x5561ff837b0752 0x5dc28987b70d9d 0xe0c16c85dd0846) (w 0x14941b0856d0126 0xce4297800f0736 0x18220abc30905fe 0x5dc28780cf02f6)) (q (w 0xc2417f81570086 0x9f42d082970672 0x149c2ee40cf8a5e 0x15b42aa8093061a) (w 0x344021821f0c2e 0x3bc30d86090846 0x18142fb8277019e 0xf641ee83df07ae)))) (q (q (q (w 0xd841b8800f052e 0x16842c583370736 0xdec1d4806304fa 0x20240be40cf87fe) (w 0x15ec16c84b309ba 0x50c049867b0706 0x7cc0fa812b027a 0xc2419c829706f6)) (q (w 0x1812068c52f03a2 0x7fc30580d104ee 0x33c096815501de 0xf641ee83df07ae) (w 0xdc4007829700fe 0xcdc1cd83610a4a 0xea4031827d0b42 0x33e00083ff06f6))) (q (q (w 0x1b92068c1ff0c15 0x18143e682770d52 0xf5c06881d10a5e 0x419b807f07be) (w 0x42fb80ef819e 0x186c10f8552825b 0x15d429c858b0c12 0x4b4297860504ee)) (q (w 0x41ef83d701de 0x34400040cf819e 0x4b623c87e481df 0x1f4a0aac5830c35) (w 0x44c0e081e30316 0x186424385930f9a 0x185436880270c1e 0x18c40081d10c26))))) (q (q (q (q (w 0xcdc03f80cf07ae 0x33e077839b06c2 0x40abc2030c11 0x7e2067c0cf0003) (w 0x26c09e800b0462 0x9dc33581f3013e 0x5de0e8852f02eb 0x10d2067c0cf0c35)) (q (w 0xc1a0bdc4830936 0x1b94016417d894e 0x14bc19b807f0bda 0x3bc0e8851d0a7e) (w 0x1a12016c0cf07ae 0x21c30440cf8b1a 0xd1430040ef8c06 0xb40004193880a))) (q (q (w 0xb6068860c8003 0xedc30d81978ace 0x18720ccc001077a 0x7ca0bbc62302ee) (w 0x44c350800b0282 0x91c361869f0dae 0x180c28e852f03a2 0xf7c0318177035f)) (q (w 0x66400083bf077a 0x165c080808a82ef 0xb6080802c8333 0x183411c85970055) (w 0x182c309802d03fe 0x186a016c60300c6 0x65c000802d0786 0xb60bb8001076e)))) (q (q (q (w 0x4b20cbc48f0859 0x22a096c51f0236 0x5dc309408b8b2e 0x14bc0ba86048363) (w 0xf0c30181d100c6 0x940bc41758002 0x78c27f81130d42 0x9629781d10bda)) (q (w 0x90c11886a10f6d 0x9629781d1004a 0x6ce0d881010c19 0x13442e684b70bc1) (w 0x86430c860100ba 0x6b40e0827f0a9a 0x1a840b9811302b2 0x50401981f304a6))) (q (q (w 0x74429780a90046 0x24c1c1805d8b06 0x6cc005814103ee 0x3fc012808d011e) (w 0xebc1cd852506c2 0xf5c00080630782 0x6c40ba80cd07ca 0xdec01681d10a5e)) (q (w 0x165c060402581ba 0x6c401680630c1a 0x8c434740c187ae 0x3220d8c2750d42) (w 0x4f4054823100ee 0x6c40f681f30282 0x1802054c1d10a5e 0x5640df805d01ca))))))))) (q (q (q (q (q (q (q (q (w 0xcc35083830226 0x5040fb81f30126 0x2a4046808f0016 0xf9430180250182) (w 0xd841bd8175019a 0x7441d7839b0a4a 0xf0c03183c10a5e 0x9600083b7005a)) (q (w 0xb401281ef00bd 0x41db83d702ee 0x8f409740258c12 0xae2cb802b045a) (w 0xb600083bd0c25 0x1760db81c102e1 0x164402fc2030c19 0xf5c30d86050ef6))) (q (q (w 0x940fe860b07be 0xaa016c02d0c26 0x180c306802b8202 0xb401282030153) (w 0xacc306402d80c6 0xf0c101860b0c36 0x9400083d7005a 0x1b5a000c02503fa)) (q (w 0x5c2012c51f0236 0xe72016c27304da 0x24c2d440c18b02 0x160442881108193) (w 0xbc07440e58572 0xdc41be8819001e 0x3942d4833700de 0x3961cd852506c2)))) (q (q (q (w 0x182430d81af0c15 0x3941de83bf00c6 0x6f42ed40e58002 0x37404982650ada) (w 0x3042d480ef0c16 0x3a60ed80630222 0xa340da81bd02f1 0x3242b6412f84ca)) (q (w 0x14fc2c8812f047e 0xdec305861b04ca 0x1834074861b0266 0x80c00080e500c6) (w 0x9c07840c981ca 0xa5c06e87130c32 0x44402080c100fe 0x183415c83bd0b02))) (q (q (w 0x18c1cd83610c12 0x406481ff03fa 0x30619985708083 0x1ae2064c6a10ad9) (w 0x17142b084ef0342 0x39628e84a106a2 0x198a054c0a90c25 0x3a642b839b0002)) (q (w 0x3a430487c50155 0x3a6020800100c6 0x186a078c329066d 0x1fc088c60b02a6) (w 0x65413f4153866e 0xc30a861701c2 0x3c412985cb0442 0x20040f6876102e6))))) (q (q (q (q (w 0x182c29781d10192 0x1fc03180e90cea 0x1bc1be802f0b4e 0xcdc1b08371001e) (w 0x16a4049839b0a4a 0x163c30d40038002 0x104309800302a6 0x160c37981108007)) (q (w 0xe6c1b080030afa 0x6c4301400381d2 0x18c305852f03da 0x180a070c5a90126) (w 0x7dc0a080f18f96 0x384305852f03a2 0xf0c2d4809300c6 0x3242bc861a81c3))) (q (q (w 0x16a404980e10c16 0xc1db861300c6 0xe30480410002 0xe00181ff01d1) (w 0x2a2070c0410c25 0x18c1b080410ea6 0x4ba020c39b0006 0x165c29f8133047e)) (q (w 0x182c064860d0c36 0x16a4020809306f6 0x7f407080630002 0x11fc40740018006) (w 0x80c00040418286 0x7443b040018006 0x1d8428a85e88007 0xa7438f406388fe)))) (q (q (q (w 0x1ae40ce81588153 0x50c3c486168193 0x1a7403140e18256 0x3a63d3829080c7) (w 0x7cc0ac81830d41 0x4be40e86de8223 0x1d02064c1e10191 0x744097413387ae)) (q (w 0x54e25f844e825f 0x5ce24381b702c5 0x15da0bac3df0fbd 0xa62ca81c90052) (w 0x15740db84c509d5 0x16642dd41778d72 0x126c241843282f3 0x6be07e828a832b))) (q (q (w 0x20a20d9c48f0c31 0x74e21b8433003a 0x11020f0c19102e1 0x7aa09ac4b7026a) (w 0x1e8c3ad41ed8486 0x5de1a681768413 0x86624e82a50869 0xdf210fc3b107a5)) (q (w 0x131c16842298562 0x13f42848436845b 0x91e385800a847b 0x1002129c4790fed) (w 0xd4427742578646 0xf3c11a867884bb 0x5e4287819484db 0x12a433242738a36)))))) (q (q (q (q (q (w 0x15cc19a876284fb 0x8bc3b2427f8a7e 0x98c07b87210526 0xa4615782f681ef) (w 0x209427384a30cc9 0x10da14cc6cb0976 0x19ca14ec2a90246 0x99c3a883b102fa)) (q (w 0x1d8c3d4827f0992 0x185428d84a90cca 0x14ac14c861908ca 0x422b854b0c2e) (w 0x95c40885e282fb 0x95e292836106e6 0xa94183834b09dd 0x99e21885410f4e))) (q (q (w 0xa7e313846b0ca9 0x99a150c72b0c59 0x146c20583ef0a1e 0x13243d442678936) (w 0x196423286548553 0xade264844e856b 0xaf6303846f0c31 0x13320bec59102f9)) (q (w 0x99c30a41a18342 0x422b860f0c32 0x422f845b0c92 0x1a42133c17d0a96) (w 0x186430a87510cfe 0x115c133822f0c0e 0x422d845f08c6 0x422f864902fa)))) (q (q (q (w 0x1b02117c17d0a96 0x1a0420583b70a1e 0x2133c51b0936 0x5f60be822f08c2) (w 0x1d4411f86650551 0x197422f865a845f 0xafe1f787a68553 0xada0bec17d0c19)) (q (w 0xade29581710db2 0x16920cdc19b09cd 0x8d611a82490986 0x10ca0cdc1a70335) (w 0x1f2200fc01f0302 0x1334377418188ea 0x129c1e8855e8493 0xb7618a85ee85b3))) (q (q (w 0x157a124c27f0491 0x132438842dd85ba 0xbde25a881a85df 0x85403d83b306d9) (w 0x1c0a03dc1d70d7e 0xfd441d42ff874e 0x8662408218861b 0xfca187c58f0f1d)) (q (w 0x146c0ca43238b2e 0xa7628f829c832b 0xb62194c5330f29 0xfec3ce42d98a36) (w 0xa0614087ce866f 0x4d21a3c52f0bd5 0x165414c41358a52 0x8d62c682348533))))) (q (q (q (q (w 0x181a0b4c1d102d1 0x160441840ab8156 0x5de2cc817686b3 0x9a02dc0df00b5) (w 0xa6c1ba402788ca 0x141c28981fa81bf 0x139425f86b886df 0x48c1568355021a)) (q (w 0x11d420f81810862 0x43624d85990a3a 0xd1a0c0c61f0ce5 0x11dc0fd84550662) (w 0x5c417781470992 0x1a84297841f00f6 0x6741d8857680f7 0x120407284e707a6))) (q (q (w 0x130c3f585bb0936 0x163429f840b0d72 0x924105827a81cb 0x1764312427b8886) (w 0x18a422d862a8663 0x118c32b4375905e 0x1ae403d43838c4e 0x74428e853f05de)) (q (w 0x18a203dc41f0cee 0x13921ccc46908e6 0x102c1ab86b90986 0x126c29f858d01ca) (w 0xf5c114880c81cb 0x1bc07685a28453 0xdcc12b8819001e 0x140440b83b706e2)))) (q (q (q (w 0xbc427880d0346 0x162c1c0837d0562 0x5f422b852506c2 0xe64198843d0736) (w 0x1f641eb84bb104a 0x41ba853f0b1a 0xa7c18780c681db 0x1f6429585c501da)) (q (w 0x115c29f858d0976 0x41cc833106ea 0x115c00f85fa81db 0x107c24d851b0002) (w 0x54a00fc58d01da 0xedc0cd85bb0a0e 0xa5c13383710d72 0x126c28d841f0862))) (q (q (w 0x115c1b0801f0b1a 0x66e07680010736 0x1bc01783090545 0xf5c1c0837d0802) (w 0xdc40078297019e 0x162c3fd83b706e6 0x66c028838305ae 0x5f4000852506c2)) (q (w 0x33e07684230736 0xf141e584c1060d 0x1441ab87fb09ca 0x1462cc849b08ae) (w 0x14400f80e50219 0x33c076800108ae 0x7c15e8000803f 0x17436482b6803f))))))) (q (q (q (q (q (q (w 0x12ec11487d880a3 0x115c1b0853f0b1a 0x33e1cd85250002 0x1740b884a30bf9) (w 0x163441287a504e2 0x1760678509003e 0xb6c00783210f09 0xdcc1b883fd00de)) (q (w 0x4fc40b83b70762 0xe041be82b1005e 0x163441287d907ae 0x1424287850100ba) (w 0x41b0837b019e 0xe6c292843d003e 0x140441c8816801f 0xdf4158880d027e))) (q (q (w 0x1f64295830f07ae 0x166429f88250976 0xe6c2928361001e 0xbe00f800108ae) (w 0x402ec45b0c2d 0xbe017806f8c2a 0xd841b883b70ff5 0x80c0be40cf8736)) (q (w 0x17430a40e58c12 0x3e000800f00bb 0x46c0bd8297019d 0x3e00f800f01ca) (w 0x147435c83b902e1 0x102c0bb8306819f 0x6541e283cb0a1e 0x1664017811b04e6)))) (q (q (q (w 0x3e00f80e5001e 0x158a017c6e90551 0x1a6a076c50f0a02 0xada086c001001e) (w 0x1a84402851503ae 0x117c30c413f8286 0x117c30b41778c2e 0x5ec007861882f7)) (q (w 0x394351812c801f 0x7ca0bdc01f021a 0x1574067813d1042 0x46c21a823d0ab2) (w 0x656012824503a2 0x3e000817b001d 0x1fc40080d102f9 0x7c08680e5001e))) (q (q (w 0x194422f864e801f 0x396132827e803f 0x180412080eb0c05 0x37413180f7051e) (w 0x1804120872081ef 0x181407180e70c06 0x5c207bc0dd01ee 0x6740b8410d828e)) (q (w 0xb408a87f682f7 0x5f604f809b0016 0xff20cdc2350d31 0xc1a0cec3010606) (w 0x392114c311065e 0x145c0f940e58a5e 0x44c0f242358a16 0x8fc332813084af))))) (q (q (q (q (w 0x14fc13c88168263 0x9c61f487d884cf 0x183200fc65f003d 0xd24207427386d6) (w 0x33e41b80ce84f3 0x3ae30180eb0c01 0x18f214fc1491009 0x183a154c64308da)) (q (w 0x204a15bc61708c2 0xc1a133c58f04ce 0x1bb215ec34b06a2 0x14cc3f642db84b6) (w 0x1332187c1430613 0xe540d3844b0666 0x15d42bb851106de 0xa6c35e43218a5e))) (q (q (w 0xe9c1c5433188ce 0x1c14288834b87da 0x121c3cf43518a6a 0x140c1c5436f809a) (w 0xdf62c787b286eb 0x1dc10680c30171 0x48c005438181a6 0xba43f8823d0707)) (q (w 0x1844050838d05ca 0x103c007835705ba 0x2dc12580d3016a 0x62c20880fb01ea) (w 0x15041e285630abe 0x202c0d581708143 0xc143f8838d0a62 0xd7c27184d90c22)))) (q (q (q (w 0x34c06b80d50142 0x3c1818305016e 0x62c207841101f2 0x15041e2855f0ac6) (w 0x28413383b48143 0x1842050c3c50a82 0x140c1da80d3071e 0x150400780a109fa)) (q (w 0x1842050c3c50822 0xbfc3d940b5801e 0x103c1ab8305016a 0x2416940b7878a) (w 0x8341c080b9071a 0x3563f082d281a7 0x34c2b184fd0fdd 0xb4c194817081a7))) (q (q (w 0x1fc41c587e1014e 0xe1427e84a309be 0x2cc06180ed0ac6 0x104418283670d4a) (w 0x150405880a1081e 0x104408280b5078a 0x103c1ae80b70142 0xe9430740b1878a)) (q (w 0x14c416f838a8167 0x1a94234829b01a6 0x183c308861506ce 0x2842078339060a) (w 0x5e405b80b3001e 0x104405881010a82 0x146c25640b1878a 0x2e42b1838502da)))))) (q (q (q (q (q (w 0x14c43f880770702 0x2d41b386a501a6 0x2dc058835f01fe 0x103c2a08303060a) (w 0x1de05083c50822 0x7ea050c52d0645 0x8fc1c2403f807e 0x13f428240b18946)) (q (w 0x2de1f484d4816b 0x184205cc3eb04f1 0x2a061c00f0fe6 0xb0416480cb0f5e) (w 0x34e1f583a70692 0x35e20f810d08a9 0x1da076c52d0f8d 0x13f41ba407787ce))) (q (q (w 0x3e6296834a81eb 0x3ee26382cd1019 0x29407fc09d0015 0xb405181f4821b) (w 0xfb441e41798a6a 0x98c336420d8a5a 0x3b61f680ec8497 0x102a131c4a70871)) (q (w 0xe52133c53f0b1a 0x1b841b9427985a6 0xb761f084008593 0xb7e247829b0aa1) (w 0x1d9a172c3a10661 0x111c14a42e984b2 0xef42004323851e 0xcc609780248653)))) (q (q (q (w 0xd2e1ed82b3014d 0x20321aec46f0001 0x143c2a2854700a2 0x164c3ec84bb08fa) (w 0x5ac134824e80a3 0xd54063416b8416 0xec39140c7865a 0x10aa127c1d1015a)) (q (w 0x19a41b8432d8786 0xdc60dc870686bf 0xe321bac6c51099 0x1a2a19ac333066a) (w 0x124c2aa43818b3e 0xf9c3f84395844e 0xe8611d87e68733 0x9721d4c5930f01))) (q (q (w 0x1bfc2b9425d894a 0x36606c84148757 0x6862b981a10519 0xdc638a83710e41) (w 0xafe0dd8751057d 0xebe3dc87e905a5 0x13ca1d9c5950fb1 0xcae197832b0aca)) (q (w 0x9fa15fc59b057d 0x164413fc52d04fa 0xdf61f6837c876b 0x13041fc852d0ef1) (w 0xee62ca84ee876f 0x7da1e0c52d0f35 0x7de29a81d9013a 0x1ec20bfc17f0ff9))))) (q (q (q (q (w 0x165432543c58a8a 0x123c2d780de878f 0x136c21a40df8536 0x120c009801d02c6) (w 0x5ea1e5c1191002 0x29a0bdc20b0306 0xfb41c5872506d2 0x13f43c9438b8a5a)) (q (w 0xb2c35943cd8a02 0x6a40fd43cf8a66 0xf4629981470e22 0x79e0e8820b03cd) (w 0x1d40f380790e75 0x1b3c28c40798a3e 0x14cc20f81d100f2 0x1e60b6816f0a3e))) (q (q (w 0x74c28c82c3021d 0xc640c581eb00ea 0x5c408f84370866 0x74420f8533028e) (w 0x1462087c0790a3e 0x1cc03a81fb0ad2 0x43c227851f03a2 0x7aa087c533083e)) (q (w 0x147c08f84330316 0x5b4177817082db 0x74420f8079021e 0x5c41b6820e80f3) (w 0x74c24f830503d6 0x48c14e843305a2 0x5c2087c51f000a 0x5b40f584af0466)))) (q (q (q (w 0x10dc21981d30556 0x2c091829d021e 0x113c22687110292 0x147c0e8841f0a66) (w 0xf3c156410f80f2 0x1adc21981230dba 0x14641b68303095e 0x74420f85330d9e)) (q (w 0x12ec03d80790a3e 0xf3c005407b821e 0x5b421b801d03a6 0x147c0e8841f023e) (w 0x1ee03d816d80f2 0xf4005829d05a1 0x51c26583d10bca 0x1e40e8841f00f6))) (q (q (w 0xb3c359407b821e 0x12f4257410f8a66 0x7ac21983070466 0x2c00e86dd0556) (w 0x10da0b7c51f083e 0x5c42a4816f0706 0x1144226814702da 0x1e428f81d10a66)) (q (w 0x5be20f807b021e 0x51c0a98557095d 0x15241b381710a32 0x74c15581eb060e) (w 0x2c09184370866 0x147c0e8853302da 0xb1c20f810f00f2 0x1e603d816f059a)))))))) (q (q (q (q (q (q (q (w 0x1ee03c84750c31 0x98a087c3670d8d 0x147c09183070556 0x2c1b4883482a7) (w 0x107c299810f02a6 0xb34167851f03a2 0xd0c35882e082a7 0x5b6059860f0c0e)) (q (w 0x1802010c08f0041 0x11e423b845702da 0x7b20b6c0790562 0x2343fc86a1023e) (w 0x23628f81d1013a 0x2fc03280670355 0x8c418d86a10f1a 0x840f584390486))) (q (q (w 0x2c09182ab011e 0x14cc0b68055011a 0x111428f81d1083e 0xc0c16780790892) (w 0x1e422483088043 0x48c155843880ab 0x15c0c740658a3e 0x91c36f811f0956)) (q (w 0x984425828103ee 0x1c0202bc51f03a2 0x1bdc3ae80650316 0x15402b81f7048e) (w 0x74420f85330042 0x1ec03c84490a3e 0x151428c402182a6 0x107c299830706ce)))) (q (q (q (w 0x84166851f03a2 0x15600086108043 0x8403c805788ae 0x19639880d68043) (w 0x17b4372822b0dbe 0x8428f81d10a66 0x1b7c08f86d680cf 0x1832046c51f1096)) (q (w 0x1cc404640bf8812 0x52422a81d1053e 0x35e010841f0a66 0x14cc39d87350119) (w 0x1b7c11b8064811b 0x1cc005875d0456 0x14cc03380d7011a 0x86010851f03a2))) (q (q (w 0x19603c84790811 0x19e0e886e50be1 0x8601080650c19 0x95a032c59101c9) (w 0x151405b4079846e 0x2de1d380b8811b 0xcaa05cc0a30495 0xa6c1af40d787f2)) (q (w 0x52613d824c81cb 0x1b4034819f00c1 0xb543aa869a80c3 0x1a5417e870b054a) (w 0x172034c52f08ae 0xb9c152869b0082 0x1b941e6869a8083 0x50c09f812d00e6))))) (q (q (q (q (w 0x10417982d500c6 0x1a4023804d0016 0x115c1f48307069e 0x3440ab81d10f7e) (w 0x1061f8800106f6 0x8408d821902ed 0xea40e0813e80c7 0xc1c031869b00ba)) (q (w 0x115c020840707d2 0x55c1f887bf0002 0x1ec30a404181a2 0x118423684690c2e) (w 0x34402080638c1e 0x342020c00102ae 0x1a9a031c15700c6 0x1efc2c987cd093e))) (q (q (w 0x115c010817706ae 0x1a6068815703a2 0x1a434d805100b9 0x1efc000804100c6) (w 0x212c33f88268083 0x18e0a1830f04b6 0x14602880c70751 0x1e4028851f0d35)) (q (w 0xd4048814f03aa 0x162400a81e302b6 0x9a414182850226 0x9940cc808b0cca) (w 0x422b80410c1a 0x14e436940358f7e 0x14ac28f811b0aea 0xa40bb869b083e)))) (q (q (q (w 0x422b85a907ae 0x182c30180970786 0x1141ff82b90156 0x66401a81db0a6e) (w 0x10430685970f7e 0x14bc09740298002 0xcc2028c02f0702 0xa403180510a5e)) (q (w 0x422b860d006a 0x180a014c0410f7e 0x186c01580ef0dfa 0xa41cd8361001e) (w 0xa6020860d0f7e 0x186201ac00f0c35 0x151413840418afe 0x1a843e140518b26))) (q (q (w 0x1b636583a880d3 0x9e203cc34d060d 0x1ee29a8009013a 0x3d2045c84b03e5) (w 0x1343cf409781aa 0x31e08e81628157 0x60c1d582e30399 0x3561328293051e)) (q (w 0x1eba077c5950f01 0xd94054412d902a 0x2a61bc837306c6 0xbea097c1d10d55) (w 0x42c22c4153858a 0x1d2a085c48f03d2 0xc7c2584157847e 0x39c202416d831a)))))) (q (q (q (q (q (w 0x4cc26940e7868a 0x140c04b41338802 0x5be02687ac812f 0x10320c6c307057a) (w 0x6141758053002e 0x45c0ad8253037e 0x49423c803d027e 0x165c04640178286)) (q (w 0x5c436786be811b 0x3a62cd80e8824b 0x66616983ad0719 0x352063c04d018d) (w 0xae2cb802b06e2 0x1ad206ac3050789 0x49c3d340818102 0x72411d851d057e))) (q (q (w 0x67e36f8608824f 0x1b61ab847b00d9 0x1d820d5c30b0c6d 0xef42024017802e) (w 0x7361fa80d4837f 0x53a0f1c3bd06e5 0x1b3c10a41a38346 0xba0f3c1710cca)) (q (w 0x18e22b82a100c6 0x31c0b780ab0961 0x1efc0e484870fa6 0x252063c3570b3e) (w 0xf5405b416f87da 0x31a05bc301060a 0x972063c0c3074e 0xa430841ed838a)))) (q (q (q (w 0x105a063c0c7041f 0x186210ac4150762 0x1c6430440c7818e 0xe441cc87aa8433) (w 0x8ce29a83a7013a 0x1cfa11fc0a50ccd 0x8fc005809d06d2 0x1df4304423f874e)) (q (w 0x31c11f820e8487 0x89416440c78c1e 0x1a2c36587d0844b 0x12c07f423f851a) (w 0x5b4258806b033a 0xd6c27684eb0902 0x1df405680db020e 0x8dc11c85950e26))) (q (q (w 0x6940a2822b0f4e 0x74439186df034e 0x93c11f87228097 0x186402582650b2a) (w 0x18240e8860f018e 0x8ec09387868097 0x1864304804b0b36 0x1ae00786528097)) (q (w 0x2b60c1818702b5 0x55a015c1010055 0x8a417d40db84ca 0xcc01d82f908a6) (w 0x65c10b8728824f 0x119c14d82df01be 0x5163dc830681bf 0x3b406b80d90669))))) (q (q (q (q (w 0x25a06bc3ed06fa 0x25e27f80f50182 0x15c4180832f0e1d 0x54a060c0d50f62) (w 0x182206ac307102a 0xfb43d840d98472 0x3d628184ff0ede 0x47e08f823703c9)) (q (w 0x15ca0a9c75d0c11 0x8220abc4c30a86 0x42c304416d87f6 0xc141fa83ae8217) (w 0x61e0ea86088307 0x2c20cbc4ff0e59 0x1cc39f40b18b36 0x44c304407580ea))) (q (q (w 0x6760f286088227 0x18220d2c1e90c11 0x7ac30441d5846e 0x7a60fc860883cb) (w 0x1822047c08f0c11 0x147c30441eb8a3a 0x46608c860883f3 0x18220e8c1d10c11)) (q (w 0x48c304411b8236 0x4a60ed81288247 0x1822104c2450c11 0x8c430442298dae) (w 0x5600a86088457 0x1822118c6b90c11 0x1a5c30442378e6a 0x8ee34986088473)))) (q (q (q (w 0x182211fc78b0c11 0xcdc30442458f2e 0x92e1c98608848f 0x1822126c76b0c11) (w 0xe1c30442538ace 0x96e389860884af 0x182212ec7910c11 0x1f2c304426186a6)) (q (w 0x9c6397860884c7 0x182213cc81f0c11 0x2004304407d80fa 0xa063ff860884f7) (w 0x1822141c3590c11 0x9c30442858e6e 0x5a60b48608804f 0x1822078c0f10c11))) (q (q (w 0x32430440038006 0x9601286088193 0x18220d8c1b10c11 0xa74304428f8d12) (w 0x5260ed8148853b 0x18220cac1950c11 0x33c30441db861e 0xa7e1d08608819f)) (q (w 0x1822127c24f0c11 0x19c30442a18796 0x86010860880cf 0x1822097c12f0c11) (w 0x18c30442ad865a 0xaf637d860880c7 0x182206fc0df0c11 0xf0c112411f823e))))))) (q (q (q (q (q (q (w 0xafe1e182c8844b 0x127427783110869 0xb3e37c8306858b 0x9fc33981490461) (w 0x35417a82af085e 0xfb41c58005006e 0xd2418080d700ee 0x3d4136837d0666)) (q (w 0x6a42c7852d074e 0x133201bc20d01da 0x2b400a40778e62 0x27c016817d0016) (w 0x50c00181db0136 0x15c4143857a805b 0x15141fa85708137 0x164406d409f8a5a))) (q (q (w 0x121408d8434815b 0x16540dd828c81ab 0xfe01e803e81af 0x8fa06dc5950f41) (w 0x164c3ed4149821a 0xc6018813882fb 0x2a209cc3410651 0x8e03f82630046)) (q (w 0x1dda054c07f03c9 0xdda0d4c59d07da 0x9ec06a807f052e 0x13a4178839081ab) (w 0x415884b30c22 0x185c02e87470e72 0x4ac0a081430016 0x704055815b02c6)))) (q (q (q (w 0x185410180d10226 0x95402d40ab890e 0xc9c1a385cd07ae 0x4ac07087470966) (w 0x17c40f986170126 0x121c05586a1027e 0x344297820303a2 0x125424b81b30c2a)) (q (w 0x14ec24680d50c2a 0x155429c84f109ee 0x80c0688553043a 0x16e1e185830442) (w 0x44c005828504a1 0x9411481530842 0x1a1c3b081eb0462 0x24e29a823703a2))) (q (q (w 0xb241cb856b0195 0x186c29a84210a32 0xe4206ac07f06d2 0xb22070c2eb05da) (w 0x10c24f80e10166 0x82c0bd816302e2 0x354012811b0906 0x1fc07882210786)) (q (w 0x7d4343876100ce 0x160c29a823703a2 0x2fc10180930c36 0x184a033c60d01a2) (w 0xe5c1d180cb07da 0x3c411083c30592 0x160c068820300fe 0xab4055860e81ab))))) (q (q (q (q (w 0x594115818b0c06 0x1f410981710226 0x19c0fc861501aa 0x1d8430b852306d2) (w 0x8dc0e881f50d0e 0x24c30d85830a6a 0x183406880bf0406 0xab41b7860e80cf)) (q (w 0x82c0bd860302e2 0x1fd430940ab8456 0xe5c070c3a3090e 0xf0c15682c90c1e) (w 0x1fc00e80f10442 0x18540558165002a 0x1b9a055c1190b06 0x9413d848302f6))) (q (q (w 0x19c00581190156 0x7d411b80930c36 0x74405f85350d0e 0x19e30680d10406) (w 0x1fc01a80290275 0x1bc10180d104f6 0x2fc3b080670c22 0x1834068820303a2)) (q (w 0xb40ba860480cf 0x184c22b805d077a 0xa41cd80010b06 0x3440128029806a) (w 0xb63068203017e 0xb241cb80e10165 0x186c2c182210786 0x180c0f5807f003a)))) (q (q (q (w 0x7a40a9801502ca 0x1a1c04e800b0232 0x74405f802d0c22 0x19c30680d10406) (w 0x4142c98214805b 0xd5c0e5822b031a 0x184c0b1817301a6 0x2cc1d18487009a)) (q (w 0x464051802d072e 0x2740e886870016 0x80c05f806701a2 0x16c301406f8c1a) (w 0x5cc0e5822b0c02 0x183c243804d02c6 0x46410b86e10da2 0x2d202dc5830406))) (q (q (w 0x8ac0d2813d04ea 0x16c1e1860301e2 0x3440e886110d0e 0xb403782030232) (w 0x74405f86870016 0x28c302809d0406 0x19c30680d10c22 0x4f40db801a80b7)) (q (w 0x16c30d82310476 0x1844343809d0016 0x80c0e880bf0052 0xb4033860d01a2) (w 0x1a1c07f40298c2a 0x504019815e805b 0x143c270884480b7 0x10dc11e843502c6)))))) (q (q (q (q (w 0xa8400e80130086 0x120c039805b0016 0xa40fc827b0236 0x80c05f80d100ce) (w 0xfb41a340298c1a 0xc5425980610212 0x73c0bc84410602 0x143c20c87e70316)) (q (w 0x6540b1812b027a 0x4c13c8437086a 0x7e4131801d0032 0x5c30b811b004a) (w 0x35430d401983a2 0x64048802d0126 0x184430b852304c6 0x2fc00b81770002))) (q (q (w 0x344014820303a2 0x5ec0f940198c1a 0x24c09e810d0036 0x2cc15f861b0462) (w 0x184429a8019090a 0x5c10b81770002 0x3440e880bf004a 0x3c403f802904e6)) (q (w 0x7ca00bc60d0406 0x4c118813d0192 0x7ac049810d02a6 0x155200cc53503a2) (w 0x6e24782210786 0x430880190c36 0x3c400b86150d36 0x18340688203017e)))) (q (q (q (w 0x5e01482730c32 0x660bb80210d35 0x186c307821705bd 0x46411d880302ca) (w 0x18640018143021a 0x180a001c27b0c2a 0x44409e822b0036 0x186c420860f009a)) (q (w 0x74408c823b02ca 0x6e13d86150a6a 0xc0c0e682330b41 0x183c33781b1017a) (w 0x1f430d82131082 0x2c04981f506d2 0xc30b801b005a 0x1a1c00b827b0c2a))) (w 0x2fc00086110a6a 0x9cc30c81d103fe 0x34410180290032 0x38c1a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,852055),(1,192),(7,2072663),(10,103363288014900),(15,131956832010345),(17,47455835963987710018396212),(18,1031427681043161140),(19,5460799257900634308660),(21,9076879071883679948957),(23,131956832239721),(24,21460573363691889757585447),(26,1015895),(27,76473413563732299668332726),(28,37056632180424777868648959363538632844),(31,9076694405056833142919),(32,16107184253),(34,1843241),(37,869295340913229876),(40,132506655138011),(42,1753192),(43,1908950),(46,15436906601),(47,1572917),(49,8855464082210779111476),(50,139102114029751),(51,16174809238),(52,1107988324952670374),(53,139103255052384),(54,1085494518890438849),(56,563017031214735452),(58,1013428677843787923),(59,74357793419941843433873586),(60,1085491219885859020),(61,569519521387309359252769267859),(64,17531121683041232244228100),(69,9076667379610442629286),(70,123709756547255),(71,86321663090740),(74,1153054010657661100),(75,633899658091961546534859497672),(76,576514084925866013),(77,9224480053219892404385),(79,140753462059223),(80,1126023616330735775),(84,9002857882567747993621),(86,1139544859096834221),(87,16980123830),(88,1139543211641413805),(89,1638489),(90,134702926586022),(91,77380550627777544346738844),(92,968380035039117471),(96,42540407651381805589938204784939696284),(97,139103321989303),(98,12953026612),(99,1013416031312281672),(101,999917878961954963),(103,9445872508950931685428),(107,1085473625820594351),(108,106115556941876),(109,9224480054867213664431),(111,38690238422648850114748468),(114,3837377681477392212004),(115,38689795628728539244912657),(116,76473450290568017609179296),(117,85771571437601),(118,139104194666711),(119,8892375605649107067056),(120,81922609283100),(122,5192905999089717960128788084482249),(123,9445872482560168960033),(124,1013428127752855750),(125,1044962122311327951),(133,604168541831037683049815646260),(134,118209782145156),(135,76473634987712128990503090),(137,95119098552372),(140,92919806599220),(141,125905424130100),(143,9003042538399747907636),(145,125905155432500),(146,73752998410183410258919596),(147,574474001738252496559116836999),(148,1026913085091250229),(150,70125999554385140944257157),(151,968374536339898420),(152,1139545961829769405),(153,340323244535783621126332601179576820432944),(154,4169432591651031146543),(156,38690238422646651494269001),(162,972895730838110406),(164,968378385771298868),(169,1098981675117879348),(170,16912490561),(171,77380476935391137280688303),(178,103365100077108),(179,1490997),(180,77380587507742246620610612),(181,1135012122142826652),(182,9445840983753204531359),(183,9445818456958974746796),(187,16108011625),(190,132506252337342),(191,17282012711228561125202492453550333956),(192,9445872513900344877244),(193,9076834032590415126728),(195,12013690932),(201,43526052381569610316185632),(203,1130533264211607716),(204,569520126108496101597426925702),(205,9445872508949925126301),(206,1098981675118133300),(207,106115557081140),(208,5192915902912263698064197666980028),(209,1035932929870848134),(212,1139534415212847276),(213,576529479968071749),(215,7121298999746992775313),(223,4722929486155286708256),(230,9445840983204455735511),(232,12282388532),(233,73753035317191153793925269),(234,106115557072948),(240,12483657775),(241,563003285641510932),(243,7121289987050045800602),(245,16980549684),(246,77380144830927622167339181),(248,104465886920854),(251,118209782268051),(252,16443547700),(260,139100905906228),(262,139103322169534),(263,1843414),(268,9445818439364641030196),(270,576529477954658333),(271,1008928926910218396),(274,4722929481205135155220),(276,1098981675453677620),(278,8818584116408255832198),(279,139103724642493),(280,139100905914420),(282,116011228913830),(284,124807187562548),(289,1085489568940482612),(290,139104395567156),(291,1139543211305590836),(292,77380587615855029379383470),(293,1139543211641372724),(294,968380035038961716),(295,106115154108468),(297,139102986444852),(299,1139545961829769268),(300,4722803382067185057823),(301,132504104468532),(302,1139543209829457972),(304,118209782210612),(305,86321663098932),(307,139104396026044),(312,1031422181739896884),(313,16107700353),(318,139103590424767),(320,1031424930988851252),(321,563005485268672564),(324,139101174423712),(327,1098981673708707892),(328,574473094674898860917516206212),(332,1139543212447031489),(334,8560320698774203703348),(335,8855504620655411175476),(337,30225949719762040749342724),(339,7969916788280344584325),(340,1080973873946370102),(345,139103120662711),(346,1080989269927731296),(347,15436677225),(348,8322023476),(350,1153027618217533492),(351,4722929481205604917268),(353,1044962122311262409),(354,77380144830940816575168676),(356,4722929483406507474964),(359,77380144857964064479494320),(364,9445872513899338244253),(365,9224241334949502181530),(366,38689205310397982842675231),(370,563012082607071305),(372,1010197761852499032856930287647),(379,34156250045217882449068076),(383,1040455223679312073),(390,120410953269398),(400,77380107892408975294390422),(401,9445602263833949544608),(402,1153058959735447742),(421,76472749413374055232454790),(424,8302003217603390611639),(430,7584014377),(437,16107184193),(442,9076667379610174193814),(447,39549218670826019240489833975731912791),(450,1153060608667254972),(454,999917878962077846),(458,4722929494951647879197),(462,4722929486155689418784),(473,1126032413497737409),(474,1139536614236217537),(475,139104395911375),(476,8892393620597372362928),(477,70377133531196),(480,1085489570416959660),(483,1085494518689046718),(493,139102650900639),(513,4612122919274464084000),(531,563012082607079492),(538,1062977070777794724),(541,1071984270166614182),(581,1049465172316979241),(618,1153058958460068023),(690,140753462083795),(699,140753462083774),(729,131956697792617),(743,4612194982366664204324),(750,30226466255621554296102916),(760,100617260728470),(767,633901773749003314991627419806),(806,1013428127752831126),(818,12953575596),(825,1153060609204256956),(833,1153060608666992819),(838,968384434159108228),(848,12819292332),(854,13422567513),(861,309519165997544756919897989124),(869,132506654875825),(871,16845750444),(874,633901471333153050184327233708),(877,576529479028670547),(880,576529477954854972),(881,4722929486155286609980),(885,1153056210754740407),(888,1126030763625996447),(892,9445818464106941358256),(898,1126023616330735799),(899,106115557081245),(900,9445746381770133455005),(909,9445859000898815402159),(910,77380144857962415681773744),(913,106115154460838),(914,1013428677844189334),(915,9445818460806728720560),(927,1013428677844287638),(934,10470203527),(935,123709488111775),(939,1153056760510529715),(943,38690238400132502117908516),(950,1153060607727689918),(951,972895731106570441),(954,1139544861982597308),(964,60480052568102),(973,1108018014384038060),(979,132504104681649),(986,15089670863666976956420),(989,40878264035774078929452805408321667110),(990,1076488417469587590),(992,1153027620096802976),(1001,77380144848956865694474416),(1002,454916894852980756),(1003,1153054010657718447),(1004,1153058959735447774),(1009,1130525566757953671),(1026,1040435979809603750),(1034,123709689569481),(1042,139104396042430),(1045,1139543210634780829),(1046,1153056759436787835),(1052,139103322218702),(1056,563012082741321801),(1057,139103053660317),(1059,139101174472756),(1066,106115154231348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2065550,get4 s2065550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2065550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5e30786ad0271 0xa00cc0250c0d 0x1b3c099401b84ca 0x6b40dc81c3003b) (w 0x994015828b0c26 0x180a010c0fd0c32 0x37407e8405077e 0xef41df861c804b)) (q (w 0x113c11684508053 0x10e16380f8805b 0x1dd202dc1630c0d 0x7ac42382530636) (w 0x1be05d81e680c3 0x202039c11b0c0d 0xa3203ec395043a 0x20633281710e36))) (q (q (w 0xeca048c31309d5 0xc1c1fc80fb0a1e 0x2ae0e2818e8127 0x1fc30d82bf01e1) (w 0x2fe29f8180817b 0x1b8c1bc82170151 0x121c30340a9877a 0x34629681cc8193)) (q (w 0x47a069c52d0305 0x9a406b40d583f2 0x36e13480da81af 0x22a01ac39d0069) (w 0xda403d408b83a2 0x3862c9816e80f7 0x25a078c52d02d9 0x14ac016409789fa)))) (q (q (q (w 0x5e2c28016805b 0x181a07cc1bd0c0d 0x45430340fb8382 0x3fe089860681fb) (w 0x181a082c1b50c0d 0x7243034109838e 0x44e24186068223 0x181a08ac4790c0d)) (q (w 0x11f4303411b890a 0x4ce23f8606823f 0x181a09cc1b70c0d 0x124303404f809e) (w 0x11e02386068093 0x181a08cc1190c0d 0x50c303413b827a 0x45e08b8606827b))) (q (q (w 0x181a08ec11d0c0d 0x504303404d809a 0x5060ad8606827f 0x181a0a1c1590c0d) (w 0x574303415982c2 0x52e0a8814a82b7 0x4a20a6c1510299 0x1cc21b412982a2)) (q (w 0x4f4228415183f2 0x14bc3ab81f282bb 0x58627c842882bf 0x39437181df0fa9) (w 0x572072c29b077a 0x52c08f415d8a66 0x12ec287844d08aa 0x5841b9414b8fb2))))) (q (q (q (q (w 0x3ec09c817082c3 0x58e2c6819a8273 0x13ba0b6c13d0e45 0x1274088859f0226) (w 0x2940f8416f86aa 0x30c3054171827e 0x52613281488187 0x1a20b9c0730501)) (q (w 0x14b409840698a5e 0xdd401d814c82eb 0x4443d381c500d2 0x5e6132828d01ae) (w 0x7540cf813b0115 0x8c418981568117 0x14fc25080bf0abe 0x130c04f415783d6))) (q (q (w 0x14b40ab8231060e 0x5d4306417b876e 0xeb4069418184ce 0x14b40bc81668307) (w 0xeb404b418b8976 0x636064828d0ade 0x44427584ef0976 0x63c1028060831f)) (q (w 0x128405f83850626 0xc8a030c60d02ea 0xd6c02c80ab020e 0x60c10280c909de) (w 0x2c40e284a30792 0xecc1e0825d04be 0x18418383f50eda 0x14fc30683db02ea)))) (q (q (q (w 0xc4c0c74059876e 0x12840ba8775070a 0x44407e815a80c3 0x56e02680c90782) (w 0xc320c1c20500c1 0x63e1fa82d30696 0xfd40c7820502b5 0x36c0a78183060e)) (q (w 0x14b429f81fd0c76 0x184402c8007076e 0x15f4309858b001e 0xfd426a860c82b7) (w 0xa9c24541838a7e 0x13bc08380390712 0xc743d380e903f6 0x1a0c16d814d0626))) (q (q (w 0x99403080bb070a 0xf6c06d81750566 0xc1c25081630c1a 0x14b429f815b0306) (w 0x1640038181076e 0x184c2c5800f0c22 0xf040b440078afa 0x55c18383f5021e)) (q (w 0x1c12381eb048a 0x6041db852d0842 0x184c2c5800f0c22 0x4e416740078afa) (w 0x12ec1378205023e 0x18ea01cc157104a 0x27c1db803903fa 0xe629681570976)))))) (q (q (q (q (q (w 0x5d436580910709 0x27c18384a10072 0xedc00380398976 0x184c2c5800f0c22) (w 0xedc01c40078afa 0x13ac0c684ee8073 0x79c05581c50252 0x1a0c05d8313063a)) (q (w 0x55c41580bf070a 0xf6c0c083030942 0x5d4296853f01b6 0x27c0ba818a80b3) (w 0xc1c1fa876d04ba 0x1400483b700b2 0x3c30880070072 0x1662be86130b16))) (q (q (w 0x1db404a82110bfd 0x3c4183821f021e 0x14b425184a10ab6 0x2940334061876e) (w 0x182033c1fd0c76 0x5ec12586731086 0x108402c806703d6 0xedc0c080070072)) (q (w 0x162c2be800f0c22 0x3fc33240078c26 0x1604003861a8073 0x127c14840078c26) (w 0xfd418683c10066 0x24002868d060e 0x5c2002c4d909ae 0x3fc0ce400984ca)))) (q (q (q (w 0xf0404b851303aa 0x14b426083f90136 0x4ec0af403384b6 0xe40b240598986) (w 0x161c30c4061851a 0x33a003c0070c26 0x20e407684c30406 0x184400383b70afa)) (q (w 0x2ba033c36b001e 0x1844106827304ca 0x6a2048c007001e 0xedc41c860d0162) (w 0x19c00786110122 0x3ec277400f800e 0x552033c113093e 0x14a048c60d001e))) (q (q (w 0x3c30d40138026 0x83c003400f8082 0x25608182bc8083 0x12ac09082ab032d) (w 0x26e0228006812f 0x2ae3eb819f0519 0x53c0a1801500a5 0x25438481650e9a)) (q (w 0x199413480ff03aa 0x3c08880070afa 0x44405581670122 0x2440b3800f0afa) (w 0x83c04d800707da 0x1be403c4053800e 0x14408f811101de 0xfb410740798976))))) (q (q (q (q (w 0x2440078053078e 0xec32640ab800e 0x1594295814b08aa 0xfb43ec850f0976) (w 0xd5425284ea8077 0xec1668307015f 0x199413481c50082 0x144048857d0156)) (q (w 0x3c02984bb000e 0x185c3c486148077 0x144c25981f30256 0x15f41f687050aee) (w 0x5f4183816f0a5e 0xec046800f04ca 0x1c1078091000e 0x29401f864c8083))) (q (q (w 0xee424580970016 0x144428980e1094a 0x14bc1f6870500f6 0x9940be830706aa) (w 0xec020820f011a 0x10600780070122 0x1040e280e1041d 0x1c00780910076)) (q (w 0x4940a3837e8083 0x1844365839f015e 0xfb428785110a26 0xf1c19286eb07ae) (w 0x5f418380410976 0xec0638265011a 0x133c04880070afa 0xb14183403b801e)))) (q (q (q (w 0xb1c28980768083 0x9941a887050aee 0x502028c52d07da 0x7b40c48005029e) (w 0x1f4c03683ed0782 0x44427684c30e4e 0x31c10780c906ae 0x15f400784cf000b)) (q (w 0x1c048803b05ae 0x62402d40078136 0xe8c309400f830a 0x14e07f82288077) (w 0x145c199803f0331 0x9dc1c786f1071a 0x4ba01fc52f07f6 0x14a036c13f014a))) (q (q (w 0x18fa029c1eb0412 0x28c19040778002 0xb7203dc3fb04ee 0xaec21f408d8676) (w 0x5cc10b80bc8123 0x1b6003806d0032 0x39a04bc0f90f81 0x21c112409b877a)) (q (w 0x41400e4087800e 0x7614581ad01f2 0x14fc03282410341 0x41a032c2650b22) (w 0x186c1448065004a 0x186406680070682 0x186c1ed8604804b 0x2661eb8098814b))))))) (q (q (q (q (q (q (w 0x2e40518513007d 0x14b401280a4807f 0xc30586130c1e 0x7f406240258076) (w 0x9600180250147 0x474024813b0285 0x424010800b0e0e 0x39c1eb86010196)) (q (w 0x180c30a80170682 0x1c1de80e50c32 0x184c04380090a5a 0x183c01d860b075a) (w 0x98c07c806e802f 0x4ec244816500b6 0x6404e8119002a 0x22c42a81490e46))) (q (q (w 0x56004852d03a2 0xfc00a80170c09 0x34c00f80030c16 0x59a00bc025075a) (w 0x8c0b2402183de 0x1014071860301b2 0x186430a834100e6 0xef41418007011a)) (q (w 0x8e010860f0c26 0x644042813700f9 0x67c16487bb0c06 0x37400e821701b2) (w 0xd0413583fb080a 0x1c29686190c0a 0x183c0118613077a 0x5c30b803b0042)))) (q (q (q (w 0x5e001801f004a 0x186c305817502f1 0x28c00fc5950a5a 0x5e402c87068043) (w 0x1654305860304ca 0x962968023810e 0xa0c305806d0c29 0x840fe80250a96)) (q (w 0x96001803b002e 0xcc08980730081 0x34c2ca81110c2a 0xeb401080250506) (w 0x184c3078003002e 0x86061861a802f 0x21c305802b0c05 0xa52010c52d0042))) (q (q (w 0x165c08080d9012e 0x34403d8014804b 0x562cb80210c16 0x15c405387bd0c99) (w 0x145c0c3874d03a6 0x67411c81650a26 0x860fc83ed0a5a 0x7542a986651059)) (q (w 0x282015c007042e 0xac0ce80210a26 0xf0c30a807303f2 0x186430b86031082) (w 0x28c0fe802503de 0xfb42cb80b3002a 0x183c00180170a5a 0x14b4011801e802b))))) (q (q (q (q (w 0xc1d28015003f 0x4c0a1402183fa 0xa34030874d0346 0x940ea80ff012a) (w 0xc08885970486 0x4c010860e8027 0x5c1f680150782 0xadc00040138006)) (q (w 0x8c2009c0130c22 0x4340f981530276 0x74402985f10d42 0x5fa00ac1eb0a5a) (w 0x106c2138011026a 0x123c03885550a7a 0x5401b40118b9e 0x3c25740178026))) (q (q (w 0x54421982a505da 0x860fc80730236 0x8e1de86e103c5 0x15cc08281a702b1) (w 0x164429f827d0492 0x181404d86008057 0xb6418340338c36 0x164429f83b501a2)) (q (w 0x34405f8306806f 0xfe2c883b50a36 0x782020c11b0861 0x4ac018811700d2) (w 0x1234220843f086a 0xd8c0d5854f05ee 0x88c14b84f709f2 0x8c1bc81e30436)))) (q (q (q (w 0x1c29183bd03de 0xa8c25a80908047 0x154c24886bb09ea 0xef437183bb0aaa) (w 0x12608481ae8063 0xcc1a280f30039 0xc410b80490c02 0xef401180830112)) (q (w 0x1c30b861b0a46 0x108c132852f0c32 0xec16b8613006e 0x13c083401d8236) (w 0x14bc1ed82890056 0x21c30d40238236 0x74011802b8c06 0x4c00181670076))) (q (q (w 0x7742aa401d82ee 0x186c1de848f0ebe 0x19401780070c2a 0x262011c6130a5e) (w 0xac2c882b301ee 0x8c30980070c06 0xc30c803b003a 0xb04028401d82ce)) (q (w 0x4c00e859706a2 0x5dc02a81670006 0x8e423803e803b 0xa94346876f0289) (w 0x54414e80210a2e 0x36411c828f033a 0xae0fc80730236 0xbe084804f00b5)))))) (q (q (q (q (q (w 0xa400380eb0325 0x8c015802f0c26 0x4c30c811b00e6 0x8e01d8003003a) (w 0x185c30a83bd0021 0x186400380c50c16 0x8c3098003003a 0x1ed40b0401182ee)) (q (w 0x123c07182e9044e 0x18543018605017a 0xa403f8007018a 0x59404786130006) (w 0x64006811900c6 0x22c12680150292 0x186401d8011049e 0x462968003003a))) (q (q (w 0x186c30b810b0c29 0xc5c053804100ea 0xc1c207873f0636 0x144428987e300a2) (w 0x3d405b88150a1e 0x5c3a780d10182 0x165c01283ed074e 0x4c30c852d0022)) (q (w 0x152008c003003a 0x53a008c01102ee 0x35c02d8141008e 0x7a00ac1110192) (w 0x19c3cd401783de 0xd40df83d70672 0x402e86130b2a 0x1c00b86110c36)))) (q (q (q (w 0x14bc0bc81310076 0x1654132829301ba 0xc0b380110222 0x133c00982d7000a) (w 0x1600180110b2a 0x44414680390029 0xb5c267804b0b2a 0xd6c1fb8106802b)) (q (w 0x1be4276871d060e 0x5ac26187d70daa 0x1654393825b033e 0x540ea80d9108e) (w 0x4400280c90222 0x1da001c0130006 0x16cc02a40058552 0xda4093800a8023))) (q (q (w 0xb1c0218725025a 0x202009c3a705fe 0x14ac2c8822f015a 0x2d428981d70c36) (w 0x182c132813d02da 0x185200ac05f0006 0x5e307861905ca 0x3f40a04019822a)) (q (w 0x10ec264812501f2 0x8d428a800b0032 0x5b400481f7016a 0xc3058265027a) (w 0x7f4309801500be 0x5b428a815c8013 0x4cc1638167002b 0x26001800900be))))) (q (q (q (q (w 0x7c400a803d0059 0x5b428a813d04ca 0x17c001800500ae 0x13407c8158800b) (w 0xb2c264800b024a 0x8d428a81d90876 0x4f40b68015016a 0x14099860b04ca)) (q (w 0x7f4004805f0006 0x165404f8092800b 0xf5c1d940098976 0xef42a784010a72) (w 0xa6419c848d0c36 0x47c30980ef09ce 0x1408885950976 0x17c00180070076))) (q (q (w 0x5b42898704800b 0x4e0998012802b 0x14107801502cd 0x2012002c00300be) (w 0x182c0e8813d0036 0xae200ac0050006 0x66002801503fe 0x2e023804d0015)) (q (w 0x5600a81ff0c19 0x74c18c829f02c9 0x1cc0fc8433086e 0x5c00dc41f022a) (w 0xc00280150032 0xb0c18c8144802f 0x7e421984370042 0xb1c099841f00e6)))) (q (q (q (w 0x1fc36d81e2803b 0xef4003848f004e 0x152c00e8615003f 0xec00b86190032) (w 0x2200bc003000a 0x165425d811f0df2 0x5c30940098222 0x2600180150012)) (q (w 0x1400a801b0021 0x2a008c0090006 0x12bc06a800f030e 0x7e421984370632) (w 0x2e099841f00e6 0x3142a5801f0c2a 0x5401d80110c32 0x6a007c003000a))) (q (q (w 0x1ac00082b50016 0x14001800f0ca6 0x6fa000c009002a 0x3bc06e861b0672) (w 0x47c309825b04ae 0xec00a80010222 0x14001852b000e 0x185406f860e8003)) (q (w 0x6c05980c50c32 0x165c10780790026 0x1c0028001002a 0xe10280018006) (w 0x2002c35d0c21 0xc15c8009840e 0x48c2ee80a88017 0x3430a825903f2)))))))) (q (q (q (w 0x9840a4801f0c0a 0xd04003860b03a2 0x1c202833f067a 0xec3068201077a) (w 0x38c1388602800f 0x52400f86050c2a 0xec30581d104c2 0x2c004860d000e)) (q (w 0x410080010006 0x11400040078c26 0x1430c8007001b 0x100a002c6190002) (w 0x90c10c83d701ba 0x182c30680050b2a 0xef4004803b0006 0x2001c6130016))) (q (w 0x680030402 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h28 h63 h76 h106 h124 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u42 := (R (R (R Z3929 u12 12) u76 76) u106 106)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u60 := (R (R (R Z3937 u12 12) u76 76) u124 124)
  have u127 := (R (R (R Z3939 u12 12) u63 63) u76 76)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2065550 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u60 (R u28 Z1403 28) 60),(R Z2456 u176 176),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u42 Z466 42),Z1634,Z2685,(R u42 Z466 42)⟩,⟨Z819,(R u101 Z1889 101),(R u121 Z2932 121),Z819⟩,⟨(R u85 Z1103 85),(R Z2193 u171 171),(R u60 Z3276 60),(R u85 Z1103 85)⟩⟩,⟨⟨Z87,Z1516,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3966⟩,⟨Z556,(R u42 Z1732 42),Z2793,Z556⟩,⟨Z928,Z1958,Z2999,Z928⟩,⟨(R u85 Z1159 85),(R u42 Z2234 42),(R Z3316 u124 124),(R u85 Z1159 85)⟩⟩,⟨⟨Z147,Z1542,(R Z2616 u179 179),Z4056⟩,⟨Z683,Z1796,(R u127 Z2840 127),Z683⟩,⟨Z970,Z2028,(R u121 Z3137 121),Z970⟩,⟨Z1221,(R u42 Z2346 42),Z3491,Z1221⟩⟩,⟨⟨(R Z352 u69 69),Z1584,(R u60 Z2655 60),Z4163⟩,⟨Z780,(R Z1843 u164 164),Z2900,Z780⟩,⟨(R Z1040 u92 92),(R u57 (R u42 Z2067 42) 57),Z3206,(R Z1040 u92 92)⟩,⟨Z1331,Z2391,Z3645,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1456 21),Z2468,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u42 Z479 42),Z1647,(R Z2694 u124 124),(R u42 Z479 42)⟩,⟨(R Z826 u76 76),(R u37 Z1906 37),(R u121 Z2936 121),(R Z826 u76 76)⟩,⟨(R u85 Z1109 85),Z2214,(R u60 Z3282 60),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z99 1),Z1521,(R (R Z2563 u58 58) u178 178),Z4026⟩,⟨(R Z560 u76 76),Z1754,Z2797,(R Z560 u76 76)⟩,⟨(R Z933 u81 81),(R u37 Z1972 37),(R u57 Z3014 57),(R Z933 u81 81)⟩,⟨(R u85 Z1170 85),(R (R (R Z2272 u76 76) u106 106) u124 124),Z3322,(R u85 Z1170 85)⟩⟩,⟨⟨Z179,Z1546,Z2630,Z4075⟩,⟨Z720,Z1800,(R u127 Z2850 127),Z720⟩,⟨Z982,Z2042,(R u121 Z3150 121),Z982⟩,⟨Z1226,Z2365,Z3517,Z1226⟩⟩,⟨⟨Z401,(R u127 Z1588 127),(R u60 Z2661 60),Z401⟩,⟨Z787,Z1850,Z2908,Z787⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2106 121),(R u127 Z3252 127),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1338 u92 92),(R u127 Z2411 127),Z3668,(R Z1338 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1484 85),Z2484,(R (R Z3930 u12 12) u76 76)⟩,⟨(R (R Z507 u76 76) u106 106),Z1656,Z2767,(R (R Z507 u76 76) u106 106)⟩,⟨(R Z908 u17 17),(R u101 Z1932 101),(R u121 Z2940 121),(R Z908 u17 17)⟩,⟨Z1129,Z2220,(R u127 Z3294 127),Z1129⟩⟩,⟨⟨(R u1 Z104 1),Z1532,Z2588,Z4035⟩,⟨Z651,Z1765,(R Z2804 u117 117),Z651⟩,⟨Z945,(R u101 Z1995 101),(R u121 Z3039 121),Z945⟩,⟨Z1189,(R u101 Z2304 101),Z3390,Z1189⟩⟩,⟨⟨(R Z188 u76 76),Z1552,Z2644,Z4110⟩,⟨(R Z749 u143 143),(R Z1813 u97 97),(R Z2881 u184 184),(R Z749 u143 143)⟩,⟨Z989,Z2049,(R (R Z3180 u58 58) u190 190),Z989⟩,⟨(R u121 Z1265 121),Z2375,Z3599,(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z414 1),(R u127 Z1595 127),Z2666,(R u1 Z414 1)⟩,⟨(R Z798 u12 12),Z1862,(R u57 Z2919 57),(R Z798 u12 12)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R u42 Z2138 42) u58 58) u170 170),(R u127 Z3258 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1388 u92 92),(R u127 Z2416 127),Z3769,(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1504,Z2488,(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z533 u12 12),(R u42 Z1723 42),(R Z2776 u53 53),(R Z533 u12 12)⟩,⟨Z923,(R u101 Z1937 101),(R u121 Z2945 121),Z923⟩,⟨(R Z1154 u151 151),(R u42 Z2225 42),Z3304,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z125 65),Z1538,Z2592,Z4046⟩,⟨(R Z665 u69 69),Z1782,(R (R Z2827 u53 53) u63 63),(R Z665 u69 69)⟩,⟨(R Z957 u17 17),Z2011,Z3105,(R Z957 u17 17)⟩,⟨Z1216,(R u42 Z2330 42),Z3420,Z1216⟩⟩,⟨⟨(R Z295 u69 69),(R Z1578 u63 63),Z2648,Z4137⟩,⟨Z756,Z1819,Z2888,Z756⟩,⟨(R Z1036 u92 92),Z2055,Z3199,(R Z1036 u92 92)⟩,⟨(R u121 Z1277 121),Z2383,Z3613,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z447 65),(R u127 Z1599 127),Z2677,(R u65 Z447 65)⟩,⟨Z812,Z1868,(R u57 Z2926 57),Z812⟩,⟨(R u21 Z1081 21),(R (R (R u42 Z2143 42) u58 58) u170 170),(R u127 Z3262 127),(R u21 Z1081 21)⟩,⟨(R Z1392 u92 92),(R u127 Z2425 127),Z3824,(R Z1392 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u60 (R u28 Z1407 28) 60),(R Z2458 u176 176),(R (R Z3918 u12 12) u76 76)⟩,⟨(R u42 Z469 42),Z1635,Z2686,(R u42 Z469 42)⟩,⟨Z823,(R u101 Z1891 101),(R u121 Z2933 121),Z823⟩,⟨(R u85 Z1104 85),(R Z2194 u171 171),(R u60 Z3277 60),(R u85 Z1104 85)⟩⟩,⟨⟨Z88,Z1518,Z2541,Z3979⟩,⟨Z557,(R Z1735 u33 33),Z2794,Z557⟩,⟨Z929,(R u37 Z1959 37),(R u60 (R u57 Z3001 57) 60),Z929⟩,⟨(R u85 Z1166 85),(R u60 (R u42 Z2235 42) 60),Z3317,(R u85 Z1166 85)⟩⟩,⟨⟨Z151,Z1543,(R Z2618 u179 179),Z4061⟩,⟨Z700,Z1797,(R u127 Z2841 127),Z700⟩,⟨Z971,Z2030,(R u121 Z3138 121),Z971⟩,⟨Z1222,(R u42 Z2348 42),Z3496,Z1222⟩⟩,⟨⟨(R Z376 u136 136),Z1585,(R u60 Z2656 60),(R Z376 u136 136)⟩,⟨Z781,(R Z1844 u164 164),Z2901,Z781⟩,⟨(R Z1041 u92 92),(R u57 (R u42 Z2070 42) 57),Z3207,(R Z1041 u92 92)⟩,⟨(R Z1335 u92 92),Z2395,Z3651,(R Z1335 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1475 85),Z2470,(R (R Z3924 u12 12) u76 76)⟩,⟨(R Z480 u12 12),(R Z1653 u92 92),(R Z2697 u124 124),(R Z480 u12 12)⟩,⟨Z883,(R u37 Z1910 37),(R u121 Z2937 121),Z883⟩,⟨(R u85 Z1111 85),Z2217,(R u60 Z3283 60),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z100 1),Z1527,(R (R Z2565 u58 58) u178 178),Z4027⟩,⟨Z621,Z1757,Z2798,Z621⟩,⟨Z936,(R u101 Z1985 101),(R u127 (R u121 Z3036 121) 127),Z936⟩,⟨Z1180,(R (R (R Z2273 u76 76) u106 106) u124 124),Z3323,Z1180⟩⟩,⟨⟨Z180,Z1547,Z2639,Z4077⟩,⟨Z723,Z1801,Z2851,Z723⟩,⟨(R Z983 u81 81),Z2043,Z3158,(R Z983 u81 81)⟩,⟨Z1227,Z2369,Z3521,Z1227⟩⟩,⟨⟨Z402,(R u127 Z1589 127),(R u60 Z2662 60),Z402⟩,⟨Z792,Z1854,Z2909,Z792⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),(R u127 Z3253 127),(R u85 Z1060 85)⟩,⟨Z1339,Z2413,Z3670,Z1339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1487 85),Z2485,(R (R Z3931 u12 12) u76 76)⟩,⟨Z512,(R Z1657 u92 92),Z2768,Z512⟩,⟨Z920,(R u101 Z1933 101),(R u121 Z2941 121),Z920⟩,⟨(R u21 Z1130 21),Z2221,(R u127 Z3298 127),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1533,Z2589,Z4038⟩,⟨Z654,Z1770,Z2806,Z654⟩,⟨Z946,(R u101 Z1996 101),(R u121 Z3040 121),Z946⟩,⟨Z1201,(R u101 Z2320 101),Z3412,Z1201⟩⟩,⟨⟨(R Z189 u76 76),Z1553,Z2645,Z4124⟩,⟨Z751,(R Z1814 u97 97),(R Z2884 u184 184),Z751⟩,⟨(R Z1012 u148 148),Z2050,(R (R Z3181 u58 58) u190 190),(R Z1012 u148 148)⟩,⟨(R u121 Z1268 121),(R Z2377 u106 106),Z3603,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1596,(R u60 Z2667 60),(R u65 Z434 65)⟩,⟨Z806,Z1865,(R u57 Z2921 57),Z806⟩,⟨Z1076,(R (R (R u42 Z2140 42) u58 58) u170 170),(R u127 Z3259 127),Z1076⟩,⟨(R Z1389 u92 92),(R u127 Z2418 127),Z3810,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1507,(R u57 Z2490 57),(R (R Z3938 u12 12) u76 76)⟩,⟨Z550,(R u42 Z1726 42),Z2790,Z550⟩,⟨Z924,(R u101 Z1939 101),(R u121 Z2977 121),Z924⟩,⟨(R u85 Z1156 85),(R u60 (R u42 Z2226 42) 60),Z3305,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1539,Z2593,Z4050⟩,⟨(R Z666 u69 69),Z1784,(R u127 Z2837 127),(R Z666 u69 69)⟩,⟨(R Z962 u17 17),Z2016,(R u57 Z3111 57),(R Z962 u17 17)⟩,⟨Z1217,(R u42 Z2335 42),Z3427,Z1217⟩⟩,⟨⟨Z308,Z1580,(R u60 Z2649 60),Z4141⟩,⟨Z757,Z1821,Z2889,Z757⟩,⟨(R Z1037 u92 92),Z2056,Z3201,(R Z1037 u92 92)⟩,⟨Z1288,Z2386,Z3632,Z1288⟩⟩,⟨⟨(R u65 Z450 65),Z1600,Z2679,(R u65 Z450 65)⟩,⟨Z813,Z1869,(R (R (R u57 Z2929 57) u58 58) u185 185),Z813⟩,⟨(R u21 Z1083 21),Z2170,(R u127 Z3263 127),(R u21 Z1083 21)⟩,⟨Z1393,(R u127 Z2427 127),Z3854,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 (R u28 Z1409 28) 60),(R Z2461 u176 176),(R (R Z3919 u12 12) u76 76)⟩,⟨(R u42 Z477 42),Z1640,Z2689,(R u42 Z477 42)⟩,⟨(R Z824 u76 76),(R u101 Z1895 101),(R u121 Z2934 121),(R Z824 u76 76)⟩,⟨(R u85 Z1106 85),(R Z2195 u171 171),Z3278,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1519,Z2560,Z4022⟩,⟨Z558,Z1750,Z2795,Z558⟩,⟨(R Z930 u81 81),(R u37 Z1960 37),(R u60 (R u57 Z3002 57) 60),(R Z930 u81 81)⟩,⟨(R u85 Z1167 85),(R u60 (R u42 Z2237 42) 60),Z3318,(R u85 Z1167 85)⟩⟩,⟨⟨Z160,Z1544,Z2626,Z4070⟩,⟨Z710,Z1798,Z2842,Z710⟩,⟨Z979,Z2031,(R u127 (R u121 Z3143 121) 127),Z979⟩,⟨Z1223,Z2358,Z3501,Z1223⟩⟩,⟨⟨Z384,(R u127 Z1586 127),(R u60 Z2658 60),Z384⟩,⟨Z785,Z1845,Z2906,Z785⟩,⟨(R u21 Z1044 21),(R u57 (R u42 Z2074 42) 57),Z3208,(R u21 Z1044 21)⟩,⟨(R Z1336 u92 92),Z2400,Z3661,(R Z1336 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1481 85),Z2474,(R (R Z3925 u12 12) u76 76)⟩,⟨Z491,(R Z1654 u92 92),Z2753,Z491⟩,⟨Z899,(R u37 Z1911 37),(R u121 Z2938 121),Z899⟩,⟨(R u85 Z1112 85),Z2218,(R u127 Z3292 127),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1529,(R (R Z2567 u58 58) u178 178),Z4030⟩,⟨Z622,(R (R Z1760 u97 97) u106 106),(R Z2802 u117 117),Z622⟩,⟨Z942,(R u101 Z1986 101),(R u127 (R u121 Z3037 121) 127),Z942⟩,⟨Z1182,(R (R (R Z2275 u76 76) u106 106) u124 124),Z3327,Z1182⟩⟩,⟨⟨Z183,Z1549,Z2641,Z4106⟩,⟨Z724,Z1808,(R Z2855 u117 117),Z724⟩,⟨(R Z985 u81 81),Z2045,Z3178,(R Z985 u81 81)⟩,⟨Z1231,Z2370,Z3524,Z1231⟩⟩,⟨⟨Z405,Z1591,(R u60 Z2664 60),Z405⟩,⟨Z793,Z1859,Z2910,Z793⟩,⟨(R u85 Z1062 85),(R (R Z2112 u97 97) u106 106),(R u127 Z3255 127),(R u85 Z1062 85)⟩,⟨(R Z1340 u92 92),(R u127 Z2414 127),Z3689,(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1496,Z2486,(R (R Z3932 u12 12) u76 76)⟩,⟨Z530,(R Z1658 u92 92),Z2770,Z530⟩,⟨Z921,(R u101 Z1934 101),(R u121 Z2943 121),Z921⟩,⟨(R u21 Z1133 21),Z2222,(R u127 Z3299 127),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1536,Z2590,Z4041⟩,⟨Z657,Z1773,Z2812,Z657⟩,⟨Z954,(R u101 Z1998 101),(R u121 Z3041 121),Z954⟩,⟨Z1213,Z2325,Z3415,Z1213⟩⟩,⟨⟨Z288,Z1561,Z2646,Z4133⟩,⟨Z752,(R Z1817 u97 97),(R Z2885 u184 184),Z752⟩,⟨Z1018,Z2051,(R (R Z3184 u58 58) u190 190),Z1018⟩,⟨(R u121 Z1271 121),(R Z2380 u106 106),Z3604,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z441 65),(R u127 Z1597 127),Z2674,(R u65 Z441 65)⟩,⟨Z807,Z1866,(R u57 Z2923 57),Z807⟩,⟨(R u21 Z1078 21),(R (R (R u42 Z2141 42) u58 58) u170 170),(R u127 Z3260 127),(R u21 Z1078 21)⟩,⟨(R Z1390 u92 92),(R u127 Z2420 127),Z3816,(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1510,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3959⟩,⟨Z554,(R u42 Z1727 42),Z2791,Z554⟩,⟨Z925,(R u101 Z1940 101),(R u121 Z2979 121),Z925⟩,⟨(R u85 Z1157 85),(R u60 Z2229 60),Z3306,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1540,Z2594,Z4053⟩,⟨(R Z668 u69 69),Z1785,Z2838,(R Z668 u69 69)⟩,⟨Z967,Z2019,(R u57 Z3112 57),Z967⟩,⟨Z1219,(R u42 Z2341 42),Z3471,Z1219⟩⟩,⟨⟨Z309,Z1582,Z2651,Z4144⟩,⟨Z777,Z1822,Z2890,Z777⟩,⟨Z1038,Z2057,Z3204,Z1038⟩,⟨(R u28 Z1299 28),Z2387,Z3635,(R u28 Z1299 28)⟩⟩,⟨⟨Z455,Z1606,Z2680,Z455⟩,⟨Z817,Z1870,(R u121 Z2930 121),Z817⟩,⟨(R u21 Z1084 21),(R Z2191 u171 171),Z3264,(R u21 Z1084 21)⟩,⟨(R u60 (R u28 Z1398 28) 60),Z2430,Z3866,(R u60 (R u28 Z1398 28) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 (R u28 Z1412 28) 60),Z2466,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u42 Z478 42),Z1642,Z2692,(R u42 Z478 42)⟩,⟨(R Z825 u76 76),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2935 121),(R Z825 u76 76)⟩,⟨(R u85 Z1107 85),Z2203,(R u60 Z3281 60),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1520,(R (R Z2562 u58 58) u178 178),Z4025⟩,⟨(R Z559 u76 76),Z1751,Z2796,(R Z559 u76 76)⟩,⟨(R Z932 u81 81),(R u37 Z1970 37),(R u57 Z3013 57),(R Z932 u81 81)⟩,⟨(R u85 Z1168 85),Z2254,Z3321,(R u85 Z1168 85)⟩⟩,⟨⟨Z177,Z1545,Z2627,Z4072⟩,⟨Z719,Z1799,(R u127 Z2849 127),Z719⟩,⟨Z980,Z2034,(R u127 (R u121 Z3144 121) 127),Z980⟩,⟨Z1225,Z2359,Z3506,Z1225⟩⟩,⟨⟨Z396,Z1587,Z2659,Z396⟩,⟨Z786,Z1848,Z2907,Z786⟩,⟨(R u21 Z1050 21),(R u121 Z2102 121),Z3210,(R u21 Z1050 21)⟩,⟨(R Z1337 u92 92),Z2409,Z3665,(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1482 85),Z2482,(R (R Z3928 u12 12) u76 76)⟩,⟨Z502,(R Z1655 u92 92),Z2764,Z502⟩,⟨(R Z904 u17 17),(R u37 Z1912 37),(R u121 Z2939 121),(R Z904 u17 17)⟩,⟨Z1128,Z2219,(R u127 Z3293 127),Z1128⟩⟩,⟨⟨(R u1 Z103 1),Z1530,Z2579,Z4034⟩,⟨Z647,(R (R Z1763 u97 97) u106 106),(R Z2803 u117 117),Z647⟩,⟨Z943,(R u101 Z1987 101),(R u127 (R u121 Z3038 121) 127),Z943⟩,⟨Z1188,(R u37 Z2278 37),Z3328,Z1188⟩⟩,⟨⟨Z186,Z1550,Z2642,Z4107⟩,⟨(R Z747 u143 143),Z1811,Z2859,(R Z747 u143 143)⟩,⟨(R Z988 u81 81),Z2048,(R (R Z3179 u58 58) u190 190),(R Z988 u81 81)⟩,⟨Z1232,Z2371,Z3598,Z1232⟩⟩,⟨⟨(R u1 Z408 1),(R u127 Z1592 127),(R u60 Z2665 60),(R u1 Z408 1)⟩,⟨Z797,Z1861,Z2911,Z797⟩,⟨(R u85 Z1066 85),(R u42 Z2135 42),(R u127 Z3257 127),(R u85 Z1066 85)⟩,⟨Z1341,Z2415,Z3756,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1500,Z2487,(R (R Z3933 u12 12) u76 76)⟩,⟨Z531,Z1712,Z2771,Z531⟩,⟨Z922,(R u101 Z1936 101),(R u121 Z2944 121),Z922⟩,⟨(R u21 Z1142 21),Z2223,(R u127 Z3300 127),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1537,Z2591,Z4042⟩,⟨Z660,Z1774,Z2813,Z660⟩,⟨Z956,(R u101 Z1999 101),(R u60 (R u28 Z3070 28) 60),Z956⟩,⟨Z1215,Z2329,Z3418,Z1215⟩⟩,⟨⟨Z292,(R Z1576 u63 63),Z2647,Z4134⟩,⟨Z753,Z1818,Z2886,Z753⟩,⟨Z1019,Z2054,Z3193,Z1019⟩,⟨(R u121 Z1274 121),Z2382,Z3612,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z443 65),(R u127 Z1598 127),Z2676,(R u65 Z443 65)⟩,⟨Z811,Z1867,(R u57 Z2924 57),Z811⟩,⟨(R u21 Z1080 21),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u127 Z3261 127),(R u21 Z1080 21)⟩,⟨(R Z1391 u92 92),(R u127 Z2424 127),Z3823,(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1513,(R u121 Z2516 121),Z3965⟩,⟨Z555,(R u42 Z1729 42),Z2792,Z555⟩,⟨Z927,(R u101 Z1941 101),(R u121 Z2981 121),Z927⟩,⟨(R u85 Z1158 85),(R u60 Z2231 60),Z3310,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1541,(R Z2615 u179 179),Z4055⟩,⟨(R Z670 u69 69),(R Z1788 u33 33),Z2839,(R Z670 u69 69)⟩,⟨Z969,Z2025,(R u127 (R u121 Z3132 121) 127),Z969⟩,⟨Z1220,(R u42 Z2342 42),Z3475,Z1220⟩⟩,⟨⟨(R Z326 u5 5),(R u127 Z1583 127),(R u60 Z2652 60),Z4150⟩,⟨Z779,(R Z1839 u164 164),Z2897,Z779⟩,⟨(R Z1039 u92 92),Z2060,Z3205,(R Z1039 u92 92)⟩,⟨Z1305,Z2389,Z3644,Z1305⟩⟩,⟨⟨Z459,(R Z1630 u160 160),Z2683,Z459⟩,⟨Z818,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2931 121),Z818⟩,⟨(R u21 Z1085 21),(R Z2192 u171 171),(R u60 Z3275 60),(R u21 Z1085 21)⟩,⟨(R u60 (R u28 Z1401 28) 60),Z2435,Z3868,(R u60 (R u28 Z1401 28) 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
