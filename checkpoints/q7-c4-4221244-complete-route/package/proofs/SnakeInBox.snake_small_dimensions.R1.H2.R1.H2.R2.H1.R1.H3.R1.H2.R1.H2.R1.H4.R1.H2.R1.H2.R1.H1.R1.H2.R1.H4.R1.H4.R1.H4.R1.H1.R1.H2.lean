import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s2081034 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14167680481138104336448) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1466531) (lf 138550679928886) (lf 1466531) (lf 1466531)) (lf 106115557073053) (lf 141302345474257)) (node (node (lf 7379454317793297612932) (lf 3162439) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560081976655523119240) (lf 131956697071716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 128108608659657)) (node (node (lf 30238650327047) (lf 109960827043856) (lf 30238650327047) (lf 30238650327047)) (lf 97318524493969) (lf 14832738445) (lf 132507192107241)) (node (node (lf 8117288054694580748428) (lf 12886237248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1515577) (lf 712789) (lf 7986798679))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 1597524) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405495) (lf 107598678076773038304280612)) (node (node (lf 87420906365063) (lf 3514795) (lf 87420906365063) (lf 87420906365063)) (lf 7315267629) (lf 118211393167559) (lf 876643)) (node (node (lf 118209782210711) (lf 13087473688) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827497320592) (lf 1712209) (lf 1007733)) (node (node (lf 122608365592719) (lf 1925155) (lf 122608365592719) (lf 122608365592719)) (lf 3825541145) (lf 14967070931) (lf 8389615675))) (node (node (node (lf 10134560903) (lf 3375401) (lf 10134560903) (lf 10134560903)) (node (lf 96218610196615) (lf 13422461000) (lf 96218610196615) (lf 96218610196615)) (lf 96718788228421268288241712) (lf 1892455)) (node (node (lf 1543675923) (lf 3375473) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488437388) (lf 128106595147973) (lf 132507057627309)) (node (node (lf 720660063086346376) (lf 105563585773596) (lf 720660063086346376) (lf 720660063086346376)) (lf 93091568025198314593337364) (lf 132505178546321) (lf 2007251)) (node (node (lf 35736342700049) (lf 125355600674856) (lf 35736342700049) (lf 35736342700049)) (lf 4228358203) (lf 139103053652125) (lf 139105067180221))) (node (node (node (lf 92918464454791) (lf 3506485) (lf 92918464454791) (lf 92918464454791)) (node (lf 89464347826477860678582308) (lf 16912449620) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197728417) (lf 1908841)) (node (node (lf 29138736029701) (lf 3441021) (lf 29138736029701) (lf 29138736029701)) (lf 12819226767) (lf 1695939) (lf 16175194287)) (node (node (lf 837756402579759250) (lf 10603749406) (lf 837756402579759250) (lf 837756402579759250)) (lf 93696104730989123407855654) (lf 5704818709) (lf 958549)) (node (node (lf 123708011454621) (lf 12080472116) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977629) (lf 14967070935) (lf 16040845503)))) (node (node (node (node (lf 1597573) (lf 17248952545) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 12885590080) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 1153045214564942032)) (node (node (lf 42333143965709) (lf 3293515) (lf 42333143965709) (lf 42333143965709)) (node (lf 10994736881380318609442) (lf 131956831289446) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 97926090784102505085681668) (lf 128108608430249)) (node (node (lf 118207768879251) (lf 125353990062096) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766697) (lf 7449731143) (lf 132507191877809)) (node (node (lf 1302559) (lf 13422362659) (lf 1302559) (lf 1302559)) (lf 3825655861) (lf 794709) (lf 2023639))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 15033983072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953575599) (lf 130307497681093)) (node (node (lf 113811198713999) (lf 3457381) (lf 113811198713999) (lf 113811198713999)) (lf 7315365933) (lf 118210990497927) (lf 2056427)) (node (node (lf 7896026205551422750854) (lf 123155503644696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691421747) (lf 132505178595529) (lf 974947)) (node (node (lf 8191210140627843072142) (lf 16107462768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115288719529) (lf 1810525) (lf 16980598971))) (node (node (node (lf 11208351879) (lf 3522857) (lf 11208351879) (lf 11208351879)) (node (lf 127004935774343) (lf 126457259802696) (lf 127004935774343) (lf 127004935774343)) (lf 96718788228420168508112928) (lf 108203214755541699262988326)) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 128106595147913) (lf 139104127393965)) (node (node (lf 828750302635262088) (lf 10469670940) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973740197) (lf 1728595) (lf 2023635)) (node (node (lf 88521357631633) (lf 131952670539816) (lf 88521357631633) (lf 88521357631633)) (lf 12685107355) (lf 1135028616763637916) (lf 9445872513900345131196))) (node (node (node (lf 110512261111943) (lf 3473719) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121824421) (lf 14362173526) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595480224) (lf 7584161895)) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 1925339) (lf 131407143362735)) (node (node (lf 981886983952621714) (lf 117658348077086) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015777091751) (lf 103367511432038389123694614) (lf 8389566517)) (node (node (lf 123708011454609) (lf 105565330604086) (lf 123708011454609) (lf 123708011454609)) (lf 33538661785629) (lf 122609976598687) (lf 1153058959534047422)))) (node (node (node (node (lf 1335443) (lf 141304224686273) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 126456722931776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697964) (lf 1153045214564843680)) (node (node (lf 95118293082253) (lf 3539285) (lf 95118293082253) (lf 95118293082253)) (node (lf 1925293) (lf 16912449643) (lf 1925293) (lf 1925293)) (lf 125907840311429) (lf 132506789159081)) (node (node (lf 100615582834823) (lf 86871619387416) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607917) (lf 14027448463) (lf 141303419117745)) (node (node (lf 86441664369572614550765582) (lf 14362001443) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 3825655849) (lf 696345) (lf 16577650871))) (node (node (node (lf 11074183301) (lf 3358995) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 15436636262) (lf 30239724216359) (lf 30239724216359)) (lf 12819325087) (lf 128108474179749)) (node (node (lf 927837191354310790) (lf 3408231) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686285) (lf 127007486173319) (lf 68726792429613)) (node (node (lf 84122774184073) (lf 15771828248) (lf 84122774184073) (lf 84122774184073)) (lf 12550840499) (lf 123709085556937) (lf 1007667)) (node (node (lf 18144022437905) (lf 100066832859176) (lf 18144022437905) (lf 18144022437905)) (lf 106115288703129) (lf 68725987057693) (lf 2072701))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 138551887888456) (lf 127005875298439) (lf 127005875298439)) (lf 106115691389105) (lf 128108608413863)) (node (node (lf 14161207443) (lf 3539315) (lf 14161207443) (lf 14161207443)) (lf 7449468943) (lf 1044945627757707400) (lf 1957999)) (node (node (lf 87421711769747) (lf 10469859356) (lf 87421711769747) (lf 87421711769747)) (lf 6936804533563976614036) (lf 14698602707) (lf 2056371)) (node (node (lf 123705863954585) (lf 12080144436) (lf 123705863954585) (lf 123705863954585)) (lf 12550824091) (lf 15101321435) (lf 9445872510601273245884))) (node (node (node (lf 92919001325701) (lf 3408193) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716705222821) (lf 125359358771296) (lf 101716705222821) (lf 101716705222821)) (lf 565315) (lf 62129454227529)) (node (node (lf 99516339658901) (lf 86871082516496) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 14027432133) (lf 70926084202605)) (node (node (lf 88521223397525) (lf 138549069316126) (lf 88521223397525) (lf 88521223397525)) (lf 105015642742935) (lf 122609976533143) (lf 16980549861)) (node (node (lf 8265006124671624773776) (lf 12214501430) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187741) (lf 1843297) (lf 8658067569)))) (node (node (node (node (lf 1409359877) (lf 3162371) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 138551351017536) (lf 99517145063557) (lf 99517145063557)) (lf 9298023808193998979228) (lf 15504023779)) (node (node (lf 112711552835717) (lf 3318163) (lf 112711552835717) (lf 112711552835717)) (lf 1532067) (lf 1026932878448541828) (lf 1080992019110232232)) (node (node (lf 118208171532435) (lf 98966247473176) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607889) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 105014166282391) (lf 15301640227) (lf 105014166282391) (lf 105014166282391)) (lf 3825639465) (lf 14967087323) (lf 1056825))) (node (node (node (lf 2617319431) (lf 3490079) (lf 2617319431) (lf 2617319431)) (node (lf 56627600613383) (lf 16107044931) (lf 56627600613383) (lf 56627600613383)) (lf 12819226783) (lf 8707908163813707907236)) (node (node (lf 7674638247921714299016) (lf 3539303) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218149) (lf 8486466157489704943750) (lf 132507057823949)) (node (node (lf 88520954912905) (lf 10469269532) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 123709085556881) (lf 111830139851395718072385586)) (node (node (lf 35736342732825) (lf 109962437656616) (lf 35736342732825) (lf 35736342732825)) (lf 833265998702641304) (lf 139103053766813) (lf 114852675792889672658288700))) (node (node (node (lf 40134926016521) (lf 3375413) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 15435874388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197744801) (lf 8781695141208057757862)) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 1695949) (lf 16175194343)) (node (node (lf 120407060603027) (lf 10940039198) (lf 120407060603027) (lf 120407060603027)) (lf 9002857884217955877012) (lf 5704933445) (lf 9224480056518695862450)) (node (node (lf 106113677893785) (lf 117659824472116) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 123710025162911) (lf 17248805055))) (node (node (node (lf 110511187435657) (lf 3547567) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289417) (lf 131956428636256) (lf 128104984289417) (lf 128104984289417)) (lf 1614019) (lf 7584161865)) (node (node (lf 810733704834072708) (lf 100065222246416) (lf 810733704834072708) (lf 810733704834072708)) (lf 62125695639569) (lf 14832738501) (lf 111225898279995991999184976)) (node (node (lf 103914654638229) (lf 12080930868) (lf 103914654638229) (lf 103914654638229)) (lf 9076653869361651925142) (lf 1108007568553951382) (lf 2023543)) (node (node (lf 417827) (lf 126456051843126) (lf 417827) (lf 417827)) (lf 139100906021021) (lf 141302345490653) (lf 70926889394241))))) (node (node (node (node (node (lf 1106053) (lf 17249050865) (lf 1106053) (lf 1106053)) (node (lf 1859747) (lf 12885450816) (lf 1859747) (lf 1859747)) (lf 139101174472877) (lf 123709890896033)) (node (node (lf 7379454317793767399558) (lf 3162443) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118005452542083208) (lf 138553766936676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 128108608659625)) (node (node (lf 47832447049751) (lf 9664364560) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849705) (lf 15906480269) (lf 132507192107217)) (node (node (lf 8117414157133615939732) (lf 1597475) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558581) (lf 794711) (lf 7986798647))) (node (node (node (lf 9463472261) (lf 3293443) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 14362001475) (lf 125905692565637) (lf 125905692565637)) (lf 12953575611) (lf 107598678058756990325784612)) (node (node (lf 113809185431687) (lf 3375461) (lf 113809185431687) (lf 113809185431687)) (lf 4094009381) (lf 127007486189767) (lf 1941739)) (node (node (lf 118209782145159) (lf 109961363914776) (lf 118209782145159) (lf 118209782145159)) (lf 8855301943827497287824) (lf 62127843385361) (lf 958563)) (node (node (lf 8191075032088930599054) (lf 1335403) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115288719541) (lf 14967070875) (lf 8255135803))) (node (node (node (lf 11208302727) (lf 3408169) (lf 11208302727) (lf 11208302727)) (node (lf 127005338443943) (lf 117661166649416) (lf 127005338443943) (lf 127005338443943)) (lf 96718788228421268288241696) (lf 61029808136231)) (node (node (lf 82814444134824463330082835) (lf 3408241) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 110514274869385) (lf 139104127590605)) (node (node (lf 828750302635278484) (lf 10469531676) (lf 828750302635278484) (lf 828750302635278484)) (lf 93091568007182266614972436) (lf 132506252353681) (lf 2007219)) (node (node (lf 53330676293657) (lf 126455112319016) (lf 53330676293657) (lf 53330676293657)) (lf 8254906427) (lf 1135030266232520908) (lf 141304224653501))) (node (node (node (lf 110510650499207) (lf 3522869) (lf 110510650499207) (lf 110510650499207)) (node (lf 89464347826474012186542088) (lf 123159664394326) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197630113) (lf 62129454243941)) (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (lf 16040583343) (lf 1794255) (lf 132507191861423)) (node (node (lf 981871590655615122) (lf 13087522846) (lf 981871590655615122) (lf 981871590655615122)) (lf 93696104730989123407855638) (lf 102762974726246480931749908) (lf 958517)) (node (node (lf 106113677861009) (lf 15772057652) (lf 106113677861009) (lf 106113677861009)) (lf 68723839311925) (lf 122610245099679) (lf 1153058960071049438)))) (node (node (node (node (lf 1204359) (lf 17248952513) (lf 1204359) (lf 1204359)) (node (lf 55528088969221) (lf 117660629778496) (lf 55528088969221) (lf 55528088969221)) (lf 139100905971869) (lf 1013431976714698912)) (node (node (lf 42333143932933) (lf 3424597) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433773) (lf 138553901154406) (lf 1433773) (lf 1433773)) (lf 125907840344261) (lf 132506789388489)) (node (node (lf 87421443301511) (lf 126453501706256) (lf 87421443301511) (lf 87421443301511)) (lf 97318390276241) (lf 14027448519) (lf 132507057856721)) (node (node (lf 34636831121431) (lf 13423108168) (lf 34636831121431) (lf 34636831121431)) (lf 35737953558569) (lf 6510256153) (lf 2023607))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 15301640259) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12953575583) (lf 130307497681061)) (node (node (lf 113811198828687) (lf 3506533) (lf 113811198828687) (lf 113811198828687)) (lf 90673421238059478307602444) (lf 127007083520135) (lf 1941613)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 114912858284177) (lf 974899)) (node (node (lf 1318945) (lf 16912449571) (lf 1318945) (lf 1318945)) (lf 106115288719513) (lf 68725718605909) (lf 2056411))) (node (node (node (lf 11208417415) (lf 3162411) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 13422649416) (lf 100617059360903) (lf 100617059360903)) (lf 106115691421881) (lf 108203214782563847118569510)) (node (node (lf 14161191059) (lf 3539313) (lf 14161191059) (lf 14161191059)) (lf 4228243495) (lf 1044949476249747652) (lf 8855504637150434525356)) (node (node (lf 17044376608787) (lf 117658213859356) (lf 17044376608787) (lf 17044376608787)) (lf 103916265447589) (lf 6107603027) (lf 2023603)) (node (node (lf 123705863954589) (lf 138549740404776) (lf 123705863954589) (lf 123705863954589)) (lf 16845873339) (lf 1135030266232406172) (lf 9445872513900345000124))) (node (node (node (lf 84122371432581) (lf 3506487) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 15772336214) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933327044768) (lf 7047274569)) (node (node (lf 99516071190675) (lf 3178881) (lf 99516071190675) (lf 99516071190675)) (lf 26941189333009) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 1286173) (lf 123155906297886) (lf 1286173) (lf 1286173)) (lf 105015777091735) (lf 122609976631495) (lf 7852564565)) (node (node (lf 7084274890716363292816) (lf 12214362166) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810925) (lf 14967038111) (lf 1153056760510791870)))) (node (node (node (node (lf 1597587) (lf 141304224555201) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 12885778496) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697948) (lf 1153045214430625952)) (node (node (lf 112710479126669) (lf 3408215) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433763) (lf 16913358972) (lf 1433763) (lf 1433763)) (lf 1026932878649893058) (lf 1080992019110461640)) (node (node (lf 118207768879239) (lf 10200834072) (lf 118207768879239) (lf 118207768879239)) (lf 132503030833297) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 88521357615255) (lf 14362632278) (lf 88521357615255) (lf 88521357615255)) (lf 3825655833) (lf 794697) (lf 1056887))) (node (node (node (lf 13221666949) (lf 3408153) (lf 13221666949) (lf 13221666949)) (node (lf 56628003282983) (lf 1925187) (lf 56628003282983) (lf 56628003282983)) (lf 105015642808479) (lf 130307497435301)) (node (node (lf 26939175837705) (lf 3424615) (lf 26939175837705) (lf 26939175837705)) (lf 15906250925) (lf 127008023044231) (lf 59930162339885)) (node (node (lf 101715094462613) (lf 131951596797976) (lf 101715094462613) (lf 101715094462613)) (lf 12148170899) (lf 132505178579145) (lf 811091)) (node (node (lf 35736342749209) (lf 105564391079976) (lf 35736342749209) (lf 35736342749209)) (lf 101716973658265) (lf 68725718556701) (lf 70926889492541))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (node (lf 6715398561535624495238) (lf 14362001492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691389089) (lf 131407143297191)) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 1044949476249747592) (lf 62129856897103)) (node (node (lf 102815008792731) (lf 15771861020) (lf 102815008792731) (lf 102815008792731)) (lf 9002857885867424759972) (lf 14430134419) (lf 1859795)) (node (node (lf 123705863954577) (lf 13087703092) (lf 123705863954577) (lf 123705863954577)) (lf 16845856923) (lf 123710025195679) (lf 17249034479))) (node (node (node (lf 110511187370117) (lf 3440961) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289445) (lf 126458870415456) (lf 128104984289445) (lf 128104984289445)) (lf 581699) (lf 62129454227497)) (node (node (lf 99516071190661) (lf 9663963152) (lf 99516071190661) (lf 99516071190661)) (lf 62125695672337) (lf 14832771277) (lf 62129856946225)) (node (node (lf 103914654638235) (lf 11274616867) (lf 103914654638235) (lf 103914654638235)) (lf 135801968320663) (lf 135804116066455) (lf 16980549813)) (node (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 6510321745) (lf 8658067553)))) (node (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 13422362691) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 8634112179769926238370)) (node (node (lf 112711552966797) (lf 3408225) (lf 112711552966797) (lf 112711552966797)) (lf 1925307) (lf 1630279) (lf 1080992018976014504)) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 7084346957107568115856) (lf 14966972559) (lf 9445818464106941382832)) (node (node (lf 122606352326807) (lf 15302156388) (lf 122606352326807) (lf 122606352326807)) (lf 3825639449) (lf 14832853203) (lf 576525631274942520))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (node (lf 56628540137479) (lf 16107724912) (lf 56628540137479) (lf 56628540137479)) (lf 7084410014100092207262) (lf 9003056068993060733092)) (node (node (lf 7674638256168252850316) (lf 3178861) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992653) (lf 1646665) (lf 132507057823917)) (node (node (lf 101715631349909) (lf 10940022812) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 132505178579089) (lf 2023669)) (node (node (lf 35736342732817) (lf 11274977320) (lf 35736342732817) (lf 35736342732817)) (lf 864792845495894168) (lf 139103322218701) (lf 114852675792889672121417788))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 876628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557171361) (lf 9076843046387410583718)) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 1679555) (lf 132507192058063)) (node (node (lf 120409073885339) (lf 98966650126366) (lf 120409073885339) (lf 120409073885339)) (lf 9002857885867424645268) (lf 5704933397) (lf 2007157)) (node (node (lf 123705863938201) (lf 123157382692916) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504349) (lf 15101321423) (lf 16846282943))) (node (node (node (lf 110512261243017) (lf 3178821) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160329) (lf 138553498501216) (lf 128105521160329) (lf 128105521160329)) (lf 1630403) (lf 7584161833)) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 15906480325) (lf 111225898279995991999184944)) (node (node (lf 103914654638221) (lf 12214255651) (lf 103914654638221) (lf 103914654638221)) (lf 9076626847213796245654) (lf 1108003719927611542) (lf 974951)) (node (node (lf 811043) (lf 12214689846) (lf 811043) (lf 811043)) (lf 106115557138605) (lf 123710025212065) (lf 8657969249))))) (node (node (node (node (node (lf 1204357) (lf 17249050849) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 13087801408) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 141302345474209)) (node (node (lf 7379454317793767399556) (lf 3195211) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560118009301034123400) (lf 15435915366) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 132506789404873)) (node (node (lf 87421443301523) (lf 117657408552976) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783057) (lf 8707854109071898083468) (lf 132507192107185)) (node (node (lf 8117414157133615939724) (lf 1335363) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 31339772813353) (lf 712777) (lf 7986667575))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 14362894422) (lf 125906229436549) (lf 125906229436549)) (lf 106115691372719) (lf 107598678076773038304034852)) (node (node (lf 96217938927759) (lf 3391845) (lf 96217938927759) (lf 96217938927759)) (lf 3020201997) (lf 113812943986823) (lf 1958123)) (node (node (lf 6715326495144419672198) (lf 10201235480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8855301943827363070096) (lf 62128917192721) (lf 958515)) (node (node (lf 8191210140627843104918) (lf 1925283) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107974313) (lf 14698569883) (lf 2072827))) (node (node (node (lf 13355786375) (lf 3424553) (lf 13355786375) (lf 13355786375)) (node (lf 100616656707719) (lf 123158724870216) (lf 100616656707719) (lf 100616656707719)) (lf 96718788228421268288176160) (lf 108203214782563847118798918)) (node (node (lf 10134659219) (lf 3441009) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 128107132035271) (lf 139104127590573)) (node (node (lf 828746454143238280) (lf 13087506460) (lf 828746454143238280) (lf 828746454143238280)) (lf 93091568025196665124454420) (lf 8855378520966094717072) (lf 2056439)) (node (node (lf 53330676293649) (lf 11275165736) (lf 53330676293649) (lf 53330676293649)) (lf 12819341499) (lf 1008927827197264028) (lf 139104127525053))) (node (node (node (lf 92919001325703) (lf 3359031) (lf 92919001325703) (lf 92919001325703)) (node (lf 89464347826477860678582280) (lf 125358687682646) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933595545776) (lf 7047274597)) (node (node (lf 29139004465157) (lf 3506557) (lf 29139004465157) (lf 29139004465157)) (lf 16040452239) (lf 1925327) (lf 16040911055)) (node (node (lf 981886983952629915) (lf 109961766567966) (lf 981886983952629915) (lf 981886983952629915)) (lf 93696104703966975552176150) (lf 1761367) (lf 8389566565)) (node (node (lf 123705863905425) (lf 131953475846196) (lf 123705863905425) (lf 123705863905425)) (lf 35738221912093) (lf 14967070879) (lf 1153058960071049406)))) (node (node (node (node (lf 1335431) (lf 17248821441) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 123158187999296) (lf 55528894275589) (lf 55528894275589)) (lf 139100905906333) (lf 1153045214564941984)) (node (node (lf 86321394720901) (lf 3473749) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417379) (lf 16107044971) (lf 1417379) (lf 1417379)) (lf 112713432342661) (lf 132506789388457)) (node (node (lf 100615985504407) (lf 138548129792016) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833321) (lf 14966989007) (lf 132507057660081)) (node (node (lf 34636696870935) (lf 688163) (lf 34636696870935) (lf 34636696870935)) (lf 4362543159) (lf 696393) (lf 16577781975))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 15302418532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309471) (lf 130307766132933)) (node (node (lf 927837190414786694) (lf 3539301) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686309) (lf 127008023109831) (lf 68727060930661)) (node (node (lf 84626873552489231146975240) (lf 126454038577176) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3959873587) (lf 132506252353743) (lf 1007715)) (node (node (lf 18144022470673) (lf 16912769148) (lf 18144022470673) (lf 18144022470673)) (lf 101717107875993) (lf 68725987057749) (lf 2056379))) (node (node (node (lf 13355901063) (lf 3195179) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 15772221512) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421873) (lf 108203214782563297027211302)) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 936859236700815496) (lf 9298240007368015970476)) (node (node (lf 32437673631771) (lf 123155772080156) (lf 32437673631771) (lf 32437673631771)) (lf 103916265447573) (lf 5704933395) (lf 2056419)) (node (node (lf 88521357598865) (lf 100067638165556) (lf 88521357598865) (lf 88521357598865)) (lf 12819325083) (lf 1826911) (lf 9445872513899808129212))) (node (node (node (lf 92918464454789) (lf 3522871) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716705222823) (lf 131955757547606) (lf 101716705222823) (lf 101716705222823)) (lf 9445602263833815416992) (lf 7047274537)) (node (node (lf 99516339626131) (lf 83572547584016) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688721) (lf 1679437) (lf 8855513644349823500462)) (node (node (lf 85837127663781805736280084) (lf 126454441230366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107859607) (lf 122609976631447) (lf 7852564533)) (node (node (lf 8264866511433774596240) (lf 13087719478) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570810909) (lf 14966972575) (lf 1126035162746568894)))) (node (node (node (node (lf 873787397950718084) (lf 141303419248833) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552453) (lf 15772155968) (lf 95119098552453) (lf 95119098552453)) (lf 9298023808194401632412) (lf 1859683)) (node (node (lf 95118293049477) (lf 3473751) (lf 95118293049477) (lf 95118293049477)) (node (lf 1532079) (lf 138554572243056) (lf 1532079) (lf 1532079)) (lf 918844288368394372) (lf 1080992019110461608)) (node (node (lf 118209782161559) (lf 10939990040) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607913) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 88521357615247) (lf 15033172003) (lf 88521357615247) (lf 88521357615247)) (lf 35737953542185) (lf 794649) (lf 974905))) (node (node (node (lf 13221798021) (lf 3490077) (lf 13221798021) (lf 13221798021)) (node (lf 30239321546759) (lf 1597547) (lf 30239321546759) (lf 30239321546759)) (lf 12819292335) (lf 9003074085041039229124)) (node (node (lf 6493974569610265067656) (lf 3457383) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992677) (lf 7896134315035445444742) (lf 110016824881924623630434348)) (node (node (lf 88520954929289) (lf 138548666662936) (lf 88520954929289) (lf 88520954929289)) (lf 12550856883) (lf 114912724066449) (lf 811059)) (node (node (lf 35736342749201) (lf 11274838056) (lf 35736342749201) (lf 35736342749201)) (lf 106115288604825) (lf 139103322218715) (lf 114852675792889672658419804))) (node (node (node (lf 22541129293831) (lf 3391789) (lf 22541129293831) (lf 22541129293831)) (node (lf 8486322024707362447522) (lf 15033172052) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 106115691323553) (lf 9076870068535266394310)) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 1044949476249731208) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 138548935098396) (lf 120407194837147) (lf 120407194837147)) (lf 9002857885867424759956) (lf 14698569875) (lf 1859763)) (node (node (lf 123708011454623) (lf 109963242962996) (lf 123708011454623) (lf 123708011454623)) (lf 9224227824150620029082) (lf 123710025162959) (lf 17248936159))) (node (node (node (lf 110512261111941) (lf 3473729) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160357) (lf 15033262176) (lf 128105521160357) (lf 128105521160357)) (lf 680003) (lf 7047258185)) (node (node (lf 99516339626117) (lf 10939924496) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 15906513101) (lf 62129722695729)) (node (node (lf 121506572230805) (lf 11275624488) (lf 121506572230805) (lf 121506572230805)) (lf 7010591510958326464662) (lf 1108007568553951430) (lf 16443547829)) (node (node (lf 303139) (lf 123157516910646) (lf 303139) (lf 303139)) (lf 103916399665309) (lf 106390194929471084095471648) (lf 8658067521)))) (node (node (node (node (lf 2483200005) (lf 3195139) (lf 2483200005) (lf 2483200005)) (node (lf 125905424130181) (lf 13423370312) (lf 125905424130181) (lf 125905424130181)) (lf 35738356211743) (lf 1876069)) (node (node (lf 918828892453732493) (lf 3473761) (lf 918828892453732493) (lf 918828892453732493)) (lf 1053944579064430754) (lf 56630687883271) (lf 893035)) (node (node (lf 100615985488007) (lf 105563317338136) (lf 100615985488007) (lf 100615985488007)) (lf 8855301943827497320616) (lf 16040714383) (lf 9445818463007429755056)) (node (node (lf 122608365609119) (lf 15435874339) (lf 122608365609119) (lf 122608365609119)) (lf 4362543145) (lf 16846135515) (lf 2056315))) (node (node (node (lf 2617434119) (lf 3309861) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 16912449603) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1581121) (lf 9003074083391570215076)) (node (node (lf 7674638256168252850312) (lf 3342701) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906349229) (lf 40136939708425) (lf 139104396091597)) (node (node (lf 101715631349897) (lf 98966515908636) (lf 101715631349897) (lf 101715631349897)) (lf 93089501971846011145191444) (lf 132506252353737) (lf 2056437)) (node (node (lf 53328528777233) (lf 117659019165736) (lf 53328528777233) (lf 53328528777233)) (lf 864792845361676440) (lf 123709890863261) (lf 114852565098911132447113276))) (node (node (node (lf 79791760533807327459983364) (lf 3424565) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 1925204) (lf 1384489) (lf 1384489)) (lf 106115557105825) (lf 9076870068535266164902)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 11745419407) (lf 1794253) (lf 132507192058031)) (node (node (lf 120407194820755) (lf 100066161770526) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 6241820741) (lf 1024117)) (node (node (lf 106113677893777) (lf 125356405981236) (lf 106113677893777) (lf 106113677893777)) (lf 68723570860061) (lf 123710025097375) (lf 16846151871))) (node (node (node (lf 7379382255801213173892) (lf 3227973) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 126459138850916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1728707) (lf 7047028777)) (node (node (lf 30238650343447) (lf 9664225296) (lf 30238650343447) (lf 30238650343447)) (lf 91882494649641645491191824) (lf 13758931085) (lf 111225898279995991730552880)) (node (node (lf 121506572181645) (lf 12215148598) (lf 121506572181645) (lf 121506572181645)) (lf 9076653869361651826838) (lf 1108007568553853078) (lf 974935)) (node (node (lf 1351843) (lf 15772074038) (lf 1351843) (lf 1351843)) (lf 106115557138589) (lf 123710025113761) (lf 8657969217))))) (node (node (node (node (node (lf 1335429) (lf 17249050817) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 109964048269376) (lf 55528357437477) (lf 55528357437477)) (lf 103915996946589) (lf 141302345375905)) (node (node (lf 24740957921293) (lf 3244363) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118009301034107016) (lf 15772467302) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021381) (lf 132506789404841)) (node (node (lf 100615582834835) (lf 123154966773776) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607919) (lf 7449747535) (lf 132507192074417)) (node (node (lf 8117414157133615890572) (lf 1597603) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 31339772813337) (lf 712729) (lf 2023655))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 15033172035) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12953575607) (lf 130307766132963)) (node (node (lf 113810124972175) (lf 3424613) (lf 113810124972175) (lf 113810124972175)) (lf 7315234853) (lf 127008023060679) (lf 1925347)) (node (node (lf 7895918115861830975622) (lf 117657945423896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1466419) (lf 123709085573321) (lf 1007735)) (node (node (lf 8191210140627843104910) (lf 16107044899) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 101717107974297) (lf 9224371956933029675162) (lf 16980599003))) (node (node (node (lf 10134610055) (lf 3457321) (lf 10134610055) (lf 10134610055)) (node (lf 127005875314855) (lf 125357748158536) (lf 127005875314855) (lf 127005875314855)) (lf 96718788228421268019740704) (lf 108203214782563847118798886)) (node (node (lf 10403094675) (lf 3457393) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 114912455614601) (lf 130307497500845)) (node (node (lf 828750302635278472) (lf 109961632350236) (lf 828750302635278472) (lf 828750302635278472)) (lf 93091568025198314593222676) (lf 8855446076609906966672) (lf 2023651)) (node (node (lf 88521357631641) (lf 15771959336) (lf 88521357631641) (lf 88521357631641)) (lf 12685107379) (lf 1135030266232520860) (lf 9445872513900345131228))) (node (node (node (lf 110511187370119) (lf 3408183) (lf 110511187370119) (lf 110511187370119)) (node (lf 89464347826477860678565896) (lf 126458199326806) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933595545760) (lf 57731273498665)) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (lf 8781505959783715618958) (lf 1794243) (lf 16040911023)) (node (node (lf 981886983818403986) (lf 10603888670) (lf 981886983818403986) (lf 981886983818403986)) (lf 93696104730989123407757334) (lf 6376054855) (lf 8389566549)) (node (node (lf 123708011454617) (lf 138550545711156) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311901) (lf 14967038159) (lf 1153058960070918334)))) (node (node (node (node (lf 1597575) (lf 141304224686305) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 125357211287616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 9445746397716005126304)) (node (node (lf 95117487743109) (lf 3490133) (lf 95117487743109) (lf 95117487743109)) (node (lf 1532077) (lf 16108052592) (lf 1532077) (lf 1532077)) (lf 125907571875973) (lf 128108474212521)) (node (node (lf 118208171548823) (lf 85772107743256) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766673) (lf 16040730831) (lf 141303419314353)) (node (node (lf 86441664369572614550798358) (lf 1335380) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 31339772715033) (lf 5704851481) (lf 16577781943))) (node (node (node (lf 13221601413) (lf 3178761) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 15435874371) (lf 1368103) (lf 1368103)) (lf 12819325111) (lf 130307766132901)) (node (node (lf 927837191354318991) (lf 3359079) (lf 927837191354318991) (lf 927837191354318991)) (lf 12685025453) (lf 118211393151111) (lf 62129722662957)) (node (node (lf 88520954929301) (lf 10201423896) (lf 88520954929301) (lf 88520954929301)) (lf 12282405043) (lf 123709085573265) (lf 1007699)) (node (node (lf 35736342749213) (lf 98967321215016) (lf 35736342749213) (lf 35736342749213)) (lf 106115288703145) (lf 53332555767837) (lf 16846119099))) (node (node (node (lf 13356032135) (lf 3244331) (lf 13356032135) (lf 13356032135)) (node (lf 127005338427527) (lf 131954818023496) (lf 127005338427527) (lf 127005338427527)) (lf 106115691421857) (lf 131407277777063)) (node (node (lf 12013723795) (lf 3391859) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 8560226109437932765320) (lf 9298226494919463764140)) (node (node (lf 50029859676187) (lf 126454307012636) (lf 50029859676187) (lf 50029859676187)) (lf 103915996881045) (lf 6107586579) (lf 2056403)) (node (node (lf 106113677910169) (lf 105565196386356) (lf 106113677910169) (lf 106113677910169)) (lf 16845889723) (lf 123710025195735) (lf 9335178535360133824700))) (node (node (node (lf 110510650499205) (lf 3375425) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160359) (lf 138552827412566) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 7584161893)) (node (node (lf 86321931657349) (lf 85771570872336) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 7315497029) (lf 1974385)) (node (node (lf 85837127663781805736230924) (lf 10604077086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 100617327796375) (lf 118211661586583) (lf 7852433461)) (node (node (lf 8265006124671624773784) (lf 109963377180726) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115557187765) (lf 8265145767599913156766) (lf 2105473)))) (node (node (node (node (lf 1089541) (lf 1157563658807279808) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 131954281152576) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 6913040483)) (node (node (lf 112710479093893) (lf 3539287) (lf 112710479093893) (lf 112710479093893)) (lf 1925295) (lf 1026930679425286276) (lf 1049465172316979368)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (lf 132503030800529) (lf 13893165199) (lf 8892402629997261095088)) (node (node (lf 105014166282395) (lf 15033720928) (lf 105014166282395) (lf 105014166282395)) (lf 4362543157) (lf 598041) (lf 1056873))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 1925315) (lf 56628540153895) (lf 56628540153895)) (lf 12819292319) (lf 9003074085041039229092)) (node (node (lf 7674566190327676371080) (lf 3506535) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611185293) (lf 8486430125394151096454) (lf 139104396091621)) (node (node (lf 101715631349911) (lf 86871887822876) (lf 101715631349911) (lf 101715631349911)) (lf 12282388627) (lf 132506252353741) (lf 679987)) (node (node (lf 53330676293663) (lf 13087604776) (lf 53330676293663) (lf 53330676293663)) (lf 864792845495992488) (lf 123709890977949) (lf 114852675792889672658419772))) (node (node (node (lf 22541666230281) (lf 3178801) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 15301640276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744817) (lf 9076870068535266394278)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 11879702671) (lf 12175328519692063703106) (lf 13503521126143666798638)) (node (node (lf 102814874558611) (lf 10603487262) (lf 102814874558611) (lf 102814874558611)) (lf 9002839869819446395028) (lf 981902380672499858) (lf 1728691)) (node (node (lf 88521223381137) (lf 12080283700) (lf 88521223381137) (lf 88521223381137)) (lf 1548349) (lf 15101321431) (lf 17248936127))) (node (node (node (lf 92919001391241) (lf 3522881) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521225897) (lf 15772418144) (lf 128105521225897) (lf 128105521225897)) (lf 811075) (lf 7047258153)) (node (node (lf 702645114753925252) (lf 98965710602256) (lf 702645114753925252) (lf 702645114753925252)) (lf 62126769446953) (lf 14027432077) (lf 70926084186161)) (node (node (lf 121508719730843) (lf 12080021539) (lf 121508719730843) (lf 121508719730843)) (lf 9076653869361651925158) (lf 999917328870719638) (lf 138554908639412)) (node (node (lf 319523) (lf 125356540198966) (lf 319523) (lf 319523)) (lf 139100906021045) (lf 123710025212113) (lf 70926889525313)))) (node (node (node (node (lf 4630683653) (lf 3227907) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 688195) (lf 99517413499013) (lf 99517413499013)) (lf 35738356146207) (lf 107598678076773038304280644)) (node (node (lf 918828892453707908) (lf 3490145) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094042157) (lf 98530627489893313900199942) (lf 909419)) (node (node (lf 118208171532423) (lf 10201096216) (lf 118208171532423) (lf 118208171532423)) (lf 8855234388183685070992) (lf 8781650092566125265038) (lf 974965)) (node (node (lf 87421577519247) (lf 15436374118) (lf 87421577519247) (lf 87421577519247)) (lf 4362543129) (lf 14832853147) (lf 8389615707))) (node (node (node (lf 4764917767) (lf 3211559) (lf 4764917767) (lf 4764917767)) (node (lf 100617059377319) (lf 16913031292) (lf 100617059377319) (lf 100617059377319)) (lf 96716463925156082222497824) (lf 9003074085041038983332)) (node (node (lf 7674638256168252833928) (lf 3211631) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 114912455614661) (lf 139104396091565)) (node (node (lf 6789122479188201341064) (lf 100066027552796) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93091568025198314593337380) (lf 123709085524113) (lf 2007267)) (node (node (lf 53330676293661) (lf 123156577386536) (lf 53330676293661) (lf 53330676293661)) (lf 1531963) (lf 139103322218653) (lf 114852675792886373586534460))) (node (node (node (lf 84122371432583) (lf 3473717) (lf 84122371432583) (lf 84122371432583)) (node (lf 89462576903014139050622984) (lf 16107044948) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728433) (lf 9076870067985174806694)) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 1925325) (lf 16175194319)) (node (node (lf 120409073901723) (lf 105563719991326) (lf 120409073901723) (lf 120409073901723)) (lf 93694038668630720082395158) (lf 6241820693) (lf 958565)) (node (node (lf 123705863938193) (lf 126455917625396) (lf 123705863938193) (lf 123705863938193)) (lf 35738221977645) (lf 15101321375) (lf 16577847487))) (node (node (node (lf 7379454313395251101828) (lf 3293509) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 15772450916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1859779) (lf 132506789404901)) (node (node (lf 30238650327059) (lf 13087408144) (lf 30238650327059) (lf 30238650327059)) (lf 106114751783081) (lf 15906611405) (lf 111225898279994892218925104)) (node (node (lf 6936696433977169445004) (lf 12885426211) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9076653868811560468630) (lf 9076798001593970114710) (lf 974903)) (node (node (lf 1368227) (lf 131953610063926) (lf 1368227) (lf 1368227)) (lf 139101174472885) (lf 141302345490593) (lf 8657838145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5e0d7841d0885 0x2a661ce838d1361 0x2a6e2c985891481 0x294c54ec58314a9) (w 0x16242c08a62953f 0x1d2c1be4a9f953e 0x15b42f7437586ea 0xdf63ab85a106fe)) (q (w 0xd461a8874306b5 0x2a8607a821f080e 0xd42551c32f06f1 0x5fa552c0f50432) (w 0xa72553c2b5056e 0x52211c4230852 0x184a554c06700e6 0x237c4524aab901a))) (q (q (w 0x1f4439e87cc914b 0xff41d883548f9b 0x1e242f385748fa3 0x2abe4748864955b) (w 0x18fa558c8df11b9 0x195a31cc6390e7e 0x1f8a31fc74b0eaa 0x582559c7490e9e)) (q (w 0x5a20b8c171018e 0x2ad60c081870792 0x40c55bc32906c5 0x2aee3d287c69573) (w 0x43c55ec7890af1 0x3ac0798014957f 0x544076817e9583 0x41408580149587)))) (q (q (q (w 0x15dc3a4857c958b 0x2b1e2ea84a10aef 0x2b2616d836904b5 0x27944f386b713b9) (w 0x298435b8a569597 0x1d143e34acd94be 0x2b460e88146959f 0x2b4e1d983b11365)) (q (w 0x191256ac1cf028d 0x201c3e54ad78c2e 0x237c4384ad98f4a 0x79c0e7896a95b7) (w 0x2b7e29e860895bb 0x2b62570c7a50f95 0x1ce256cc3ff0ee6 0x1832466c82d119a))) (q (q (w 0x10e414e4ae3901a 0x217646a885c95cb 0x142573c7230f35 0x2abc42c4ae98952) (w 0x1f92576c36115d7 0x1e3c3d284270db2 0x1e2c21b837895df 0x281c3478a0e95e3)) (q (w 0x1adc31a4af39366 0x2bde1c4834295eb 0x129c3c682470cb5 0x2bee253865a95f3) (w 0x249c4918af9122d 0x227a57ec91b125a 0x2b6c42d489f9142 0xcf4580c43f15ff))))) (q (q (q (q (w 0x2c16578891a9607 0x248c48b868915f9 0x129c2bd4afd925a 0x222e46a888a960f) (w 0x2472584c5d90af1 0x2b4e5698917075e 0x15f2585c7a50f91 0x2c363c485eb0952)) (q (w 0x84c10d8a7f0539 0x12a42bb4b0f83fa 0x2b82589c5d71623 0x19945384b15900a) (w 0x2c663b08562962f 0x21ba58dc8e911b5 0x21741a34b1d955e 0x2c0c21f872510e6))) (q (q (w 0x2c7e184829c9607 0x2c864c78a5d0845 0xd82591c1c70345 0x14f4309486590ca) (w 0x2bde1948af6964b 0xcf61a387250679 0x1f221a3c6b70f99 0x20d2593c7430ea2)) (q (w 0x1dcc4eb48299052 0x276458389de906b 0x214444c88889653 0xdea444c28909ae) (w 0x12a400a4b2b848a 0x2cbe1098350965b 0x2cc63b983ff0f95 0x2cce0e7842b08d5)))) (q (q (q (w 0x2096144882510a5 0x1dfc1c48aed15ed 0x1e2c1bc48538652 0x2cd6027828295db) (w 0x119259bc24506e9 0x2ce61ff82130846 0x1f2a59dc42708cd 0x111a59ec40b0ee6)) (q (w 0x17ac55f4b3f8836 0x26f41d989d8957f 0x252407889d69683 0x26bc1d689cc9687) (w 0xecc1d389b0968b 0x13c42694b45968a 0xab414e4b4789a2 0x2d2e46f885a9693))) (q (q (w 0x27164e283ad13f5 0x17045a6c6bd0f99 0x223c4508860969f 0x24cc337892a96a3) (w 0x2d5619b801496a7 0x2d5e123878f0cb9 0xa725acc40b06a9 0x2bfc2244b5b885e)) (q (w 0x223e450888e96bb 0x2d7e4ed81e7139d 0x2822596c47b1659 0x282a5b0ca5503ce) (w 0xa1a5b1ca6303ce 0x17f42694b65862a 0x7645064b678aee 0x17fc3e54b6983b6)))))) (q (q (q (q (q (w 0x7f40ff828296d7 0x2dbe35587cc96db 0x15da5b8c5cf1621 0x23a44574b738bb2) (w 0x2dde35b871296eb 0x2de63a4875706f5 0x2c0a5bdc7a70b4d 0x16ec3044b0387c2)) (q (w 0xdea5bfc53716fb 0xe5c5814b818f16 0x214642882889607 0x2e0e0e885df0c21) (w 0x2d9e253868916cd 0xa125c2c59f0c19 0x2cf25c3c6890492 0x13ec3894b3d8b7e))) (q (q (w 0x12ac5aa837a9713 0x13aa5aac2470f1e 0x184c289859909f2 0x5642d34b8b8c22) (w 0x1ff449941598aaa 0x1afc186871c971b 0x44c0848014971f 0xd8c41388669723)) (q (w 0x2bdc1c4832910b6 0x5225c9c77f0ec6 0x525cac1d901e2 0x4244b1c95912c6) (w 0x25a25cbc10f0226 0x2e5c4c98a25158a 0x263c5628966972f 0x1e441bd4ac59442)))) (q (q (q (w 0x7fc100897d1733 0x2e4408a897c9737 0xcbc3b98b589723 0x1a4418a828496b3) (w 0x764202846c973b 0x2e8658e8442973f 0x238242ec85d11c1 0x21743dc4ba391aa)) (q (w 0xbdc5ae833c974b 0x1e40a04b5d8412 0x6f60de85f4974f 0xd7a5d4c079028d) (w 0x2eae20e8a97163a 0x23725d6c72b067d 0x2ebe2218adb95b6 0x2ec642d88df1085))) (q (q (w 0x225a5d9c0ef0291 0x225e43685691056 0x24423d7c7af0eb1 0x8141304bb5836e) (w 0x2ee63d287e2976f 0x207a02cc05911d9 0x44278bbb91a6 0x18ec15c86cc977b)) (q (w 0xae41434bbf8c6a 0xa725e0c6cd0566 0x23544224bc38812 0x2f0e1fb8bc2908b) (w 0x135c0008bbb110d 0x2f16194833e9777 0x169a5e3c8dd0f6d 0xa725e4c1550b72))))) (q (q (q (q (w 0x1b0c31a4bcb8662 0xce43d48758979b 0x2f461948360979f 0x103414e4bd38706) (w 0xccc06a43f987f2 0x2f5e19a875897ab 0x19cc5ecc20904c1 0x2f7619a829c97b7)) (q (w 0x119a5efc7a70eb1 0x1ab44ff4be18842 0x2ebc3dc4be393ee 0x2bfe57f8442975f) (w 0x1b042754be58682 0x11ec38d87150a16 0x1c6c159871297cf 0x2ae63c28ab897d3))) (q (q (w 0x2fae3898be90d9d 0x1eda5f6c7ad0539 0x209c5e34bef95b6 0x37e06f893c978f) (w 0x2445c88b11c1 0x219240fc821103e 0xb4c2324821905a 0x13d4367482d85b6)) (q (w 0x692432c7150e36 0x15443d74bf182a6 0x2fd6197835297e7 0x21b2424c82b1091) (w 0x90c14e486d9056 0x218e415886297ef 0xa225decbbd0511 0x1cb430f484f909e)))) (q (q (q (w 0x221e44384d697f3 0xa725fdc3ef0539 0x1efa1fac40707ea 0x23244634bfd95b6) (w 0x2f3a44ec89d118f 0xbdc5ed4bcf8aa6 0x2ffe452884297b7 0x21dc37f882b1195)) (q (w 0x300615a83549057 0x18da06fc0e301bd 0x20640004c038d8a 0x232442348199036) (w 0x211e3548bec9037 0xd9a5f6c33507a9 0x1f92602c785083a 0x1cac1af4c078f4a))) (q (q (w 0x10dc3f6435f86ce 0x30265d08bd286cf 0xd04605c7310f71 0x209c42d88dd181b) (w 0x216e20d8be4904f 0x303246ec4310fd9 0x23963b488e510c2 0x2102607c06b016d)) (q (w 0x10745e94c1191d2 0x305635687b49827 0xf461e983d10eb1 0x303a60bc2dd0169) (w 0xf242084c0f811a 0x94c21787ec8823 0x30660ff82950f5a 0x2b246ec7ad11b9))))))) (q (q (q (q (q (q (w 0x1ec0a44c1b85ba 0x2fee1fd8bfa983b 0x106260fc2b50829 0xd7a209c413051e) (w 0x18da20cc447163a 0x982610c63b09f6 0x154c3ac4c239092 0x1ca6394861e984b)) (q (w 0xd0c613c7350c41 0x1c6c27a87149853 0x30b616e80b09857 0x30be008800d024d) (w 0x1f2423386c50845 0xd4a618c7a507fe 0xacc3e48751055a 0x30d605581a69867))) (q (q (w 0x222261bc53f0999 0x1a5261cc14d029e 0x30ee26684d10a7a 0x30f618887010581) (w 0xa7261fc091030d 0xabc18f4c418dce 0x310e235846705b2 0x15d25d1cba3114d)) (q (w 0x15ea622c5510b9e 0x311e3c8811b0aa6 0x312623682ad06a1 0x312e38c864f0e39) (w 0x1e4421385d70fcd 0x16c02b8900989b 0xffc5498bfa80b7 0xfc4200829c989f)))) (q (q (q (w 0x314e2ef87e698a3 0xd4a58dcb1b115d 0x315614783310452 0xdea62bc1e108d9) (w 0x182262cc04d009e 0x186432b4c5b8b92 0x1bec46a88c498bb 0xb6c12b48b39166)) (q (w 0x1d5c5bc837918bf 0x22ce459864698c3 0x317a631c043028d 0x15ec1bd837918b2) (w 0x76c07c4c5f822a 0xc0218147028a 0xde416d82570016 0x9c1ab4c6586f6))) (q (q (w 0x11aa633c0f30292 0x10946284c69860e 0x2f82635c46b08da 0xc44183829d18a2) (w 0x14c43094be198d6 0x222c3de4c6d8b76 0x2354453488b8ac6 0x235635587c8914f)) (q (w 0x192445ac8c91169 0x31c62ec861098df 0x317c639c1151735 0x14b42ea861098bf) (w 0x173c2db860c98eb 0x22be60888ae98ef 0x7fc169811104ad 0x2eca608c37706f2))))) (q (q (q (q (w 0x23244544bb380e6 0x51c01281429153 0xd541e28c1e9193 0xb4c2354c1f86ae) (w 0x1094188829c98f3 0x31ee233846d0842 0x249263ec24d06ed 0x32064938c7f8b02)) (q (w 0xddc16f87eb0bae 0x2fec212878b101a 0xcbc49889150702 0xe6448c83911236) (w 0xe04406882c9907 0x32143c58376990b 0x246c1978381084a 0x32161cc89190722))) (q (q (w 0xf52643c4210539 0x109c1bb415382a6 0xcbc1c08c898f16 0xe6448c83911236) (w 0x32c62c80149917 0x246a2bec5790afa 0xd42646c391084e 0x15d2647c025004e)) (q (w 0x194c3f64c918bae 0x31364068c4c9927 0x32561c8891b0e7a 0x325464bc581124d) (w 0x3145514c95924a 0x326612b80150f1e 0x12c64dc78b1545 0x2fd41aa80311932)))) (q (q (q (w 0x32146458c8d192a 0x246448d832f1906 0x248448e83990722 0xe841c0825d122a) (w 0xe0440684669907 0x326c4fe4c8583ce 0x11ac1698bfb0722 0x322e0f38381101a)) (q (w 0x2fec169880d08d5 0x12c5608a37191b 0x32140f383811916 0x19f43368a489917) (w 0x1d743b08a60992b 0x32760f381429933 0x2fec42386a50fc9 0xdcc406846b05a6))) (q (q (w 0xdce64e83fb03ce 0xe441b989fd1919 0x321464581e70702 0xdc4025825286e7) (w 0x1adc3e44c8585b6 0x79c63182529917 0x109c12e8c8505b6 0x32221b9c38106e6)) (q (w 0xdce1c08373065e 0x2d22646c39113f9 0x11432d4b4985aa 0xd6c1988b48993b) (w 0x1f921adc46d06aa 0x1e1c32f8c9f8e9a 0x1cfc3aa83529943 0x32963c3865a9947)))))) (q (q (q (q (q (w 0x329e39f875506ad 0x11aa654c78d0cbd 0x175c21187eb05b2 0x13d43094cab8f12) (w 0x1a2c29e871a995b 0x5bc0438c38995f 0x195a658c1ad02da 0xb8c38c4cb38f0e)) (q (w 0x15da65ac30708d6 0x1e3432d4cb78bae 0x32ee30c867f1973 0x2e4465ec58113e5) (w 0x51c0a480f313e2 0x2fea65fc9ed03ce 0x2e4464783fb1956 0x50c65e89ed03ce))) (q (q (w 0x16344f74b9183ce 0x2e440758aa91957 0x2aa665f89f113da 0x2e464f9858113e1) (w 0xe0440683911551 0x31e41bb4aa9991a 0xdcc5544c79884a 0x19ec33b8a8086e7)) (q (w 0x3236128837a9553 0x2d6a65ec0a50351 0x16cc3dc4b5b886a 0x330614a8414997f) (w 0x330e3ba822506ad 0x1f94662c2df06ed 0x331e3c587a5086a 0xcbc55182db06f5)))) (q (q (q (w 0x1d143d4829d1993 0x33362c08a089997 0x185c3234ccf873a 0x31f63c78c7c99a3) (w 0x27a408a8ccf1415 0x333e1ce83730722 0x2a8a666cccd1415 0x12ac2694cd38f1e)) (q (w 0x3006600835699ab 0x32dc66bc5811415 0x30045608a0918b2 0x2a8c5ad832f140a) (w 0x2af2560ca150f16 0x282466b8cd98bae 0x27a41c08ac10e82 0x333c1b9839d0722))) (q (q (w 0x14001812886e7 0x333e2ff81469583 0x21da66bc3cb0eb1 0xb4c1ba487790f2) (w 0x148e29186fe99b7 0x192266ecb5b1545 0x1e2c66e4cdf8c2e 0x23b417c893299bb)) (q (w 0x326e2138c9a99c3 0x2f0a1b9c3731905 0x1f92641c32f198e 0x1a142694ce3908e) (w 0xc07b4ce58a7a 0xe741b94ce78016 0x31ce1ae8c7286e7 0x33a60ff82011911))))) (q (q (q (q (w 0xe04674839112f9 0xdce1ce83731302 0x211a674c78b180d 0x16044eb4ceb85b2) (w 0x33be1cc837319db 0x33c620183f30539 0xcdc2bd80450029 0x2ea679c7910eae)) (q (w 0x1904594807f0a72 0x278c14e82570576 0x5406584250086 0x113402184eb185a) (w 0x17642e785d50842 0x33cc2be837906f6 0x4540a181471192 0x97467789d90f22))) (q (q (w 0x17c45af89cf0702 0xe644f189d3073a 0xe0459d457d86e6 0xe742f88b5f139e) (w 0x20342be83730732 0xdcc1cc839d139e 0xa2c14a84168afb 0x33c416c8c069653)) (q (w 0x33be30c86549677 0x336e2128cdb08d5 0x62e0c5818d02d9 0x1112679c4810995) (w 0x11163fb86ad17fa 0x15f41cc83911399 0xe8448c457d86e6 0x15f61b9857d0732)))) (q (q (q (w 0xdcc2be839912f1 0x15f62558ce486e7 0x2ff650083e7127d 0x1fac3f386e1108d) (w 0x33de20d87e699eb 0x33e63fa87fd1529 0x33ee33e867b149d 0x33f6197810d15e1)) (q (w 0x1b6446e8ae519e9 0xc442364ae58f0e 0x1d3431e4cff87f6 0x1f9a681c7c71a03) (w 0x3416423829d0862 0xd6c3a886a30f91 0xd6e1ff846706aa 0x1fa63f487450fd5))) (q (q (w 0xade01682b70451 0x306a3f5c0491859 0x7fc6424c1b8092 0xade0fe82b6985b) (w 0x95212cc1ff04b1 0x11ec25c425583fe 0x1bb635286ec8973 0x186a25bc47b096d)) (q (w 0x11ec25a461b88fe 0x124e23c8492896b 0x12622abc47d0aad 0x11e424a449988f2) (w 0x125e23c8496892b 0x96a129c1ff04a5 0x7fc12b425b83fe 0x1b2e35186ca84af)))))))) (q (q (q (q (q (q (q (w 0x1b3a366c6a30d99 0x7f411446cf8d46 0x89e0fe82268453 0x8b2115c1fd0455) (w 0x7fc564422d83fa 0x32161d18c9a9593 0x2d2264dc3a719f9 0x3c43e84b4983fa)) (q (w 0x1ad634e86b48fa3 0x127a11ec1f70479 0x7d4107449f88e6 0x1b5e34f86d6841f) (w 0x842244c4710911 0x1d8c57b421183ea 0x2c3608f8b0c95ef 0x2e1a5cac3b11729))) (q (q (w 0x1dc46014b8780d2 0x303e0eb8c0e9807 0x2f6a429c76310a5 0x40c6024bdb872a) (w 0x33f63b88d02980b 0xdf2619c4091865 0x11e45c5437d8e92 0x2f9e1488be69717)) (q (w 0x31525e0c6a31781 0x1d246304c558532 0x2d5623d8b5498c3 0x11125aec39516b9) (w 0x117c59d44458eca 0x2ce60fe8b3888bf 0x317a59dc7711861 0x208c0004c3186ba)))) (q (q (q (w 0x640e80009047 0xa22061c8310185 0x2134144481d9096 0xaae42a82aa8513) (w 0x135a418c88309ad 0x233c39c44d7910a 0x1ce646887389097 0xaaa061c8e90185)) (q (w 0x237c42542ab91be 0x20e645088389097 0x220241bc879106d 0x235c40e484d91ae) (w 0x20c646b8830903b 0xa22000c8d90001 0x236426b428991b2 0x20ee469883a89af))) (q (q (w 0x21fa42ac8d310f9 0x226441148799132 0x21f651b80149047 0x52270c4e10029) (w 0x11e400a447d88fa 0x21fe4c1801488f3 0x52440ca350029 0x11ec00a446f88de)) (q (w 0x11fe23f801488f7 0x5226dc4db0029 0x26dc00a44e789ce 0x221651680149107) (w 0x5244cca1d0029 0x281400a48a19442 0x234651f8014919f 0x52469ca3b0029))))) (q (q (q (q (w 0x27b400a48d7944a 0x237e518801491b3 0x52474c9210029 0x274c00a49219452) (w 0x23fe47f80149307 0x13aa00ac9450029 0x261c27540138026 0x2600484ea928b)) (q (w 0x2512007c00f09d5 0x269443e44eb934a 0x186e101861a90fb 0x220243fc1f310fd) (w 0x261423748819346 0x11fe101847e88df 0x2212441c9751105 0x262c44c48859336))) (q (q (w 0x22864c788a09133 0x2342467c981119d 0x26a446948d1935a 0x235e4c988d691a7) (w 0x237a46cc97d11b1 0x245447448df933e 0x24864cb892091d3 0x23fa4a2c9791305)) (q (w 0x24ec00a48f591ea 0x23fe3b98c32802b 0x2ce222fc44d08bd 0x201c59d4983875e) (w 0x26963c88c30930f 0x10fa4dbc2091851 0x274e20e8ab9163a 0x291a2bec0670af9)))) (q (q (q (w 0x8a24f6c67d0cee 0x28161ab8c01004e 0x1a2c29e848f09a9 0x11244138870943b) (w 0x1dbc1f085b30fee 0x309c19f4a2181ce 0x239c4708863114e 0x82433986ad0f6e)) (q (w 0x1e3c32d4a258ed2 0x1052516c2471453 0xd5c31b83310d76 0x86c3ba8ca706a2) (w 0x14dc3894a318d1a 0x176c0074a358d72 0xaf43e54a378ba2 0xab41164a3b8d96))) (q (q (w 0x9243448b870506 0x300420a8354947f 0x1e6a59cc7510f5a 0x2d6c5764b3b8712) (w 0x30a61cb879a984f 0x148e17d86ad0a45 0x30c629e869109a5 0x30ce2c085851481)) (q (w 0x317e3b0875f14ad 0x1a7415084ef1111 0x2732681c6210c46 0x1c52683c38d072e) (w 0x10ea684c6870db2 0x1e945dc87e705c6 0x34363fe879a9a17 0xd5a687c38d0f35)))))) (q (q (q (q (q (w 0x1dcc1978d118432 0x279433789dc9a27 0x19bc33c8a469a2b 0x2ce639e8b389a2f) (w 0x346652b866f14bd 0x346e332866f1511 0x34761f183e71279 0x347e5bc824508f9)) (q (w 0x182251dca3b0f8d 0x27ba690c5db0a5a 0x2772691c965083a 0x30a692c75f0ec6) (w 0x2d22061c32b0296 0xa141418377085e 0x1e2c36c86870c7e 0x1a1c31f432b848e))) (q (q (w 0xe0c4e94d278db2 0x41c44149d387c2 0x41c4a24d298222 0x91c32b4d2b8222) (w 0x1a3430c8d2d8db2 0xabc6754d2f8f16 0x119c3f38ceb8fd2 0x1e242f5842b08d6)) (q (w 0x217c45486209a63 0x19cc512833f0e5a 0x34ce35682090eda 0x117c69ac42908d5) (w 0xc3c643445f99e2 0x321e2368467060a 0x119a69bc42508d5 0x1cc4699445f88be)))) (q (q (q (w 0xc41a94a25944a 0x315662a83311a67 0x119c47f82d5053a 0x122269cc35b08da) (w 0xadc0c3487b90f6 0x1cb43da4d3b86a2 0x1d944528ab10c42 0x15342a58bba9a7b)) (q (w 0x13fc15c86ca9777 0x1f243e583531a7f 0x2ef26a0c7450e96 0x1f9a119c2330472) (w 0x1dcc69c4d438f4a 0x31541aa4d3987fe 0xc1414e4c558662 0x1d3c2bd4d45861e))) (q (q (w 0x352611b8cd09a8f 0xcc6a5c4f90931 0x54e19881529a9b 0x1bea6a7c2f70891) (w 0x9826a8c69d0d3e 0x2f226a9c1f703ea 0x178e3d385e30aa2 0x350a5e4c6ab1615)) (q (w 0x16a45b74d558f12 0x28ac5e4861e9aaf 0x2fd26acc47108ee 0x13fc3654d5b8746) (w 0x357e0b4817e9abb 0x35526b0c7a90f95 0x358e40385eb0856 0x1f2a6b2c2370c91))))) (q (q (q (q (w 0x12845564d6789fe 0x3c00988ce9ad3 0x201c6a14d6b8012 0x35be21584689adb) (w 0x26626b8c3a306f1 0x35ce0fa81fb0c42 0x187a588c11f1621 0x28ac51e8d758d5a)) (q (w 0x15da6bbc47108ee 0x1e843dc4d798bd2 0x1e243f643dd87ba 0x35f64038b0a9af7) (w 0xd441ac832f0775 0x20c445d86b49aff 0x202c6b748318d3a 0xbf440e88569adf))) (q (q (w 0x1e34253857485fb 0x1ad615086b490af 0x350a6c0c8031771 0x200c6aa4d83886e) (w 0x11941fd8cf49b0b 0x361e40583a3084e 0x98a6c4c2c706c1 0x1efa6c5c1f703ea)) (q (w 0xfc3244d8d853e 0xb241628cd0807f 0x363e21384648593 0x298201ec03d007d) (w 0x129c65c403f8fe6 0x1b6438d4cb98d0a 0x364e30b861e9b23 0x36563b983ff1615)))) (q (q (q (w 0xffc1ac87510f95 0x209445e4d978ee6 0x1fa234ec69d0d6a 0x2b6450148258db2) (w 0x129c32a48bd947a 0x366e36c86851b33 0x337a6cec43712e1 0x1dcc55d4cdf8ef6)) (q (w 0x367e5fc87b69577 0x259a6b8c32f1ae1 0xd423c4da18bd6 0x369635f82289b47) (w 0x36326d3c01d04c5 0x1b6440b4d8d8542 0x33426d4c7e70fda 0x1dcc5304dab8ef6))) (q (q (w 0x35c63c88d709b5b 0x313e1ff89ad189d 0x36be3c486d90cb9 0x35aa6d1c1fd1b45) (w 0x1b7c5dc4d6b942a 0x36ce2cc85c49b63 0x10246dac6bf1615 0x315414e4db78ee6)) (q (w 0x1dcc4018ae09b73 0x36ee117837e95c3 0x15fa6dec01308f5 0x195a6dfc7ed185a) (w 0x35226e0c6dd049a 0x200c6db4dc38efe 0x361c1888cf49b8b 0x361e405878b084e))))))) (q (q (q (q (q (q (w 0x4c004800f11ad 0x2c405c4dc794d6 0x15fc3a986549b93 0x372e34284a70db2) (w 0x30b46e6c74d0fd9 0x1b646d78dcb0caa 0x15ea6d7c4a70f1a 0x372e3c884a90246)) (q (w 0x200c6db8b5b0fcd 0x2f0c6dc4dcf8f4a 0x202c2118cf49b73 0xc1c2118ce29ba3) (w 0x36ba671c80b0622 0x14243244daf8d0a 0x1e0c30b86671a92 0x1b646154509846e))) (q (q (w 0x202c36c8ce30d0a 0x1a1425384d29a93 0x37563d487c89ba7 0x35545dc82e31a09) (w 0x1b7432e4dd79b6e 0x2f0c35f87c89bb3 0x1340924ddb853a 0x3c6d14ddd8aea)) (q (w 0x1f8c3a686549bbf 0x378e43688b89bc3 0x2eba6f2c43919e9 0x1fe63fc85b107ce) (w 0x21025d7cbef0885 0x2ffc31148219042 0x2fbe0fa81fb1b16 0xa725ffc12115e1)))) (q (q (q (w 0x1f8a6c5c311060e 0x7f41a94de78d52 0x1a946f34de98402 0x37ae6db84229bcf) (w 0x1fa26f6c75106ad 0xfec5fd84230dce 0x37c61fe83509bdf 0x36f625084a91b79)) (q (w 0x5fa6f9c7831ac9 0x234a6fac359056e 0x37de5478013001e 0x37e64378aaf06c5) (w 0x227637f889d0be9 0x15da6fdc48d09a9 0x18c2694dfd894e 0x2d1c24c84d09bff))) (q (q (w 0x195416f82529c03 0x2d1c2a34e038cb6 0x1a9c30d454789a6 0x134c01484ca8c37) (w 0x381e24c84ca9c0b 0xd742b78b9b18c1 0x34ce69983549737 0x2ee4704c2e30dd9)) (q (w 0x377455e4e0b9aaa 0x15dc07d835e9bbb 0x123429a84cc9c1b 0xf5c46a4e0f80de) (w 0x12a4091857691ab 0x384e2a9847c9c23 0x2faa70ac32f17fd 0x1b843f24e178dbe))))) (q (q (q (q (w 0x34cc6d283529c33 0x36963a2874b0f92 0xdda70dc41d06c5 0x8c05d4e1d886a) (w 0xf9c4a44e1f817a 0x16b42d889489c43 0x16c62f085748b5b 0x34b26cdc7891b35)) (q (w 0x145425b4d2d8d0e 0x389606681689c47 0x171e2e584dd0b8d 0x17742e5c5270c21) (w 0x68c17080ac9c4f 0x5f404f41a3834a 0x2f4158802b0a02 0x144c25c409f816e))) (q (q (w 0xac6033888282fb 0x38a60a1814701d6 0xcbc3b98c671a52 0xe041cb8a99135e) (w 0x51c07482b09c57 0xac65d98d290286 0x26ca716c4a7188d 0xe241cb89b1084e)) (q (w 0x38c607981489c5f 0x38a67148e3380e6 0x44c71ac5811379 0x38a44dd80eb1106) (w 0x312271bc9af1c66 0x3126406842307f6 0x34a454c89b31c6e 0x38bc4d78e331c52)))) (q (q (q (w 0x38a61c08975138e 0x204c1adc77306b5 0x38e62c089ba9c5f 0x220c0848e3b937a) (w 0x50c0a4807300ce 0xe0471b4e3d8702 0x193c2684e379c7a 0x1f9460880330ca6)) (q (w 0x1e2c64481311a52 0xf1c4ba89c7184e 0x2ca4157829d0796 0x25d44e3846708d6) (w 0x26cc40682b10f62 0xcec1c483971362 0x38f471483811c6e 0xe2467489b08263))) (q (q (w 0x33c41ff82d9135e 0x26cc409846708d6 0x38a409889cb1c56 0x4c61c08975138e) (w 0x2692158c1151c69 0xac42c089bd160e 0xcbc39d87411376 0x2f0c4028cc68563)) (q (w 0xac41aa8975138e 0x1332714c12f065e 0x181c2ff8c190ca6 0x381260cc29504ae) (w 0x1f9c32786530bfa 0xddc12b8c190fca 0x105414a83cb0f16 0xd5401a8e29183e)))))) (q (q (q (q (q (w 0x44409a83571802 0x76c0f3812f1a52 0x38d260cc2b1065e 0x3ac07988831626) (w 0x271c6138c011376 0x3064158832f12ea 0x17ec5b542b1935e 0x306640787c696d7)) (q (w 0x26cc54c83970561 0x4c61c0813103ce 0x1fa158c6b70f8d 0x50c0a380f90016) (w 0x1e2c22f4a999192 0x362c69b445f884e 0x34a663d83f319e2 0x26e2291c7f70a45))) (q (q (w 0x26ec09889b98b1a 0x34de4dc89ba8263 0x222a646c78f1919 0x158a396c72d0e66) (w 0x1cbc399c8ab111e 0x1d9439687bd0c3e 0x1ef608a81428e5b 0x222e3c386d919c5)) (q (w 0x1754455c045096d 0x2c22714c5790af6 0x10c64e4b09821e 0x38ae35c871c993b) (w 0x38de1bd80430289 0x272271ec1150af1 0x35f271fc9c10cde 0x1b8467884650e0a)))) (q (q (q (w 0x201c22f4e41980e 0xb7c32982569c87 0x201c6034e45809e 0x392603581489c8f) (w 0x392e08a8b790af5 0x51a726c06708f9 0x108c233410b8216 0x16244df4e4f99fe)) (q (w 0x3502098c9bb0262 0x2e8c3df4d419b4a 0x50c02081489b4b 0x52423083509ca3) (w 0xde2729c029006a 0x88431b4e55884e 0x186431b4e578d76 0x33161718cc49cb3))) (q (q (w 0x331c32785190dd9 0x109c7238e411a86 0x390272dcc890f16 0x12c12b4e5d9bd6) (w 0x398615984649cbf 0x35d630b87651ae9 0x1fa43f38cc5108d 0x16444dd4e6396b6)) (q (w 0x399e0988e65922e 0x1c72734c2d304ad 0x3d46614e6b8a7a 0x185c33186209cdb) (w 0x39c629e86109cdf 0x39ce0fb81f906c1 0x368a512c3e31449 0x39d61a883550666))))) (q (q (q (q (w 0x287a73bc6e10fd1 0x3cc2374e798b12 0x39f60f38ae29cf7 0x167c2d18e79144e) (w 0x3a062c88a1e9cff 0x247a741c0cd0249 0x39fe73f8e859d02 0x1f1a743ce79144d)) (q (w 0x163450f4e899006 0x14f4746ca1b1d17 0x167c2d1880f0c12 0x3a46337879a9d1f) (w 0x215c5114e938ebe 0x28bc50d8a1f0b02 0x1ff43cd86690cf2 0x3a3c51c877f071a))) (q (q (w 0x168c73c8a27147a 0x1d8450f4e8f8b4a 0x3a5e40287c69d2b 0x183a747ce951d1d) (w 0x14f450d4e998a86 0x280c74789ea9d37 0x287451c4e8f9cfe 0x1e6c0398e9d8cd2)) (q (w 0x129c0668a2f08de 0x286c51185750af2 0x16442c68581123e 0xe343bf8a1f0eee) (w 0x1d743d8833b0e76 0x27ac2d185a50fea 0x3a7e73f8a031d1e 0x129c51786651a1d)))) (q (q (q (w 0x160450d8a230aea 0x1dd45158a1f0b1a 0x169439d8e9f13a2 0x1d744f5877f0b46) (w 0x39fc5018e8f0fea 0x343c74e861a9d3f 0x1d743bf816107a2 0x34321e8ca2f0fea)) (q (w 0x182c29e8a390cd2 0x28bc03983d103b6 0x15d406684a708de 0x160450d8a230af2) (w 0x168c2d28a1f0b1a 0x1d741c6877f0b3e 0x288c741857887a3 0x27ac1e8891f0b0e))) (q (q (w 0x280c74785a30b4a 0x287a1e8ce9f1cfe 0x2c2473fca230b02 0xf462d283d11d0a) (w 0x287c2c087891445 0x376a1e8ce8707a2 0x28cc4c288031cee 0x128c32a4e838f4a)) (q (w 0x3a763c386e51d1f 0xd4274fc6770c45 0x1f8a750c3b30436 0x2ad2751c7870db2) (w 0x58c0048ea5812e 0x3362753ca3308de 0x7440b14ea9819a 0x163450d4eab83b6))))))))) (q (q (q (q (q (q (q (q (w 0x182c29880089d5b 0x3abe08785d9158e 0x3ac62ea85270c15 0x3abc0b180ef1d4d) (w 0x3a9e7588a3308de 0x3aa2757c78d1b31 0x3a347538ea981a6 0x3acc7548eaa9d67)) (q (w 0x3aa61e88e871cfe 0x3ace36f85db0fd1 0x58c0b28013079a 0x163450d853d1706) (w 0x28e42df85bb143e 0x1fbc3fa87fd147a 0x3342bc4eb59466 0x1e243088eab01a6))) (q (q (w 0x3ade2c08a230bae 0x3ae6009800908dd 0x28cc2798ebb8a5a 0x202475b8a1e9d7b) (w 0xd045a88b189d7f 0xca407383e116a3 0x1d841c6847108ea 0x286c2508e049d83)) (q (w 0x16042c686611446 0x3afa761c7610f36 0xf447438ea91d7a 0x1ec5b381409d7b) (w 0x288c50d89b5145e 0x16042c6867b0cd2 0x2d9e75a80cd0f36 0x28ac75fc48f0999)))) (q (q (q (w 0x2474985270942 0x50408781630b7a 0x16345118a1b00e6 0x3b167558a330b02) (w 0x287c75a8b6708de 0x280c1c68e871d52 0x28e41e889eb0efe 0x3b044e84b679d7a)) (q (w 0x11bc4a18a1f01e6 0x3a545b380c702ea 0x27ac5018ea90b52 0x184428881a896cf) (w 0x2423385dd0266 0xfb451e85bb1026 0x274419483890682 0x3cc1e483cd10c6))) (q (q (w 0x58c0b389431122 0x31c0ba8b1908de 0x11c423a8a3301ae 0x5d60f387610b52) (w 0x1adc18f852f0c21 0x82451587710f92 0x119c2ee83b5136a 0x16ec409800908d2)) (q (w 0x2bdc1a083ed147a 0x39c58c889110c6 0x11d451983290712 0x79c3b085a908e2) (w 0xec464781489d53 0xf4c1e68ea913a2 0x59c14782950792 0xf4e0f3894302c6))))) (q (q (q (q (w 0x5dc1d88c8f1729 0x20547628a389d53 0x175429386110fde 0x16042c68a231436) (w 0x3aa44e8838903ce 0x11bc1e985bd0012 0xf4e0ba877f1466 0x286a754c5811445)) (q (w 0x16042c68a23158e 0x287c51980131d6b 0x39c1a04ebd819a 0x28f44a183ed1d8b) (w 0x218c75e85bb0b7a 0xca450f87611122 0x16f44a148918712 0x2c6475a80e70026))) (q (q (w 0x11c423a8a331122 0x22460668a1f0b52 0x22444e883b10285 0x79c0ba83d3019a) (w 0x16245134175943e 0x5d650f817507a7 0x22460ec81cf02c5 0x11dc23882091d3d)) (q (w 0x18647014e9f8ec6 0x28ac75ec78d094e 0x19b433b8a1b145e 0x3b1e4da86610cfa) (w 0x2d9c4f583d102e9 0x524066889082eb 0x1ec0a24891828a 0xed403d88909d93)))) (q (q (q (w 0x3b2e372865e9123 0x3592583c78d160d 0x2b8a6b2c47708e6 0x1fbc3cd4ae38bae) (w 0x22442988ec70c26 0x3a9c75880c70026 0x16242c68a271436 0x27ac3bf83d11466)) (q (w 0x286a0bac17516ce 0x5d450f48919122 0x5d40f38e8682eb 0x14dc75d417596ce) (w 0x5d60ba8e7e9d4f 0x224273dc0c71cf5 0x274473d8a1f0b1a 0x5d41c881310712))) (q (q (w 0x3a545b383d113d6 0x177c3f441759d0a 0x1b7c2f687e887a3 0x2d9e7028e069123) (w 0x1dc43d284030f91 0x1af43e34e078d8a 0x3aee2df8b149cf7 0x308c4564ecd8816)) (q (w 0x61c01181409847 0x218c456402381de 0x15e4289857a9d9f 0x3b4e0e68ba69da3) (w 0xca407e838706c5 0x1dbc0738b509dab 0x2ab25a8c47108ea 0x37e42214ed7895a)))))) (q (q (q (q (q (w 0x3b6617a84469bf3 0x3a9a76dc6d10c89 0x1e1444b4ea79466 0x288c20e81031572) (w 0x11cc2ef85d712c2 0x33da44bc5cd08ea 0x7843074edd8f3a 0x15d402685789dbf)) (q (w 0x12be25785769dc3 0x3b8e20e81b7088d 0x15ea772c4950c75 0x1e744254ee78096) (w 0x1f8c70487e68f3b 0x1da41c183409097 0x1dc41584ee98652 0x18641248ca48563))) (q (q (w 0x17640b14ca58956 0x1d3c7704eeb8b46 0x32b43e64eed8e8a 0x204c0f3860c995b) (w 0x39fc0898abc9ddf 0x3b82778c5a30b4a 0x247c2c38a230f12 0x3bc62d285a31de2)) (q (w 0x2c425d0cba11da9 0x3c44e84b118bb2 0x5042bb88971dd6 0x19c00581130952) (w 0x2c755838d1cfe 0x289c7788e81123e 0x225e4f581751cf2 0x3a32740c3290681)))) (q (q (q (w 0x168c5c24897912e 0x18342988a36970b 0x3a555c80d1556 0x2aac2de8eb70a4e) (w 0x79c519880d170a 0x2aae50f8e8b1436 0x51c0a083b101f1 0x2e140898ea8970b)) (q (w 0x286c0338a1f1556 0xc00581e71d16 0x289c44b8a031d0a 0x182a0bac1751cf2) (w 0x122c26648978a62 0x39c2755c5311557 0x1fc451c8eb78bae 0x175c5114ed58fde))) (q (q (w 0xa0c0278c309dd7 0x3cc09c846f092a 0x13ec35b8a3101d6 0xecc10d86370c76) (w 0x28c60f381db0eea 0x288c76381131625 0x1dfc3fa85811a1e 0x1d844f581e71406)) (q (w 0x39ac16c87129d8f 0x203c1a386b71786 0x261429e8ec7147a 0x287c1a3cead1466) (w 0x184a518ce851462 0x175c3064ec79012 0x3a9e0078ea69de3 0x183429b852d0ba2))))) (q (q (q (q (w 0x28c44048a330c26 0x42407580d49463 0x134a779c7530eaa 0x3bd623780670952) (w 0x3c25c4ef39de6 0x174428c807b1862 0x184c3048713068e 0x122c50f86191466)) (q (w 0x5d429e848f1de6 0x3bde4048a310c52 0xd1c25c85130c15 0x114039807b1de6) (w 0x14f477b84cb09aa 0x28c450f861902ea 0xd1e7428a1f1d5a 0xd1e1a3868b1d19))) (q (q (w 0x280c3fa8abb1479 0x1aac3f7861303ce 0x22c4452861f0f36 0x28bc4da83911aca) (w 0x11dc23886850d22 0x28c629e875f0efe 0x280c2eb8c051445 0x18240e881e712c2)) (q (w 0x21b43cd87ef0c26 0x1dfc6b282371172 0x195a55dc3910ebe 0xc6c16982d5193e) (w 0x1e1c36c8be90e36 0x327e0f381e51012 0x26d455d8a2f1d8e 0x14f46e98e7e9577)))) (q (q (q (w 0x352763ce8b1436 0x42407583330aa6 0xa0c181825a9de7 0x3bcc77bcda3050e) (w 0x287c2c08a230952 0x1ec26a84d31d8e 0x27ac5188abb0766 0x14f41a38a2b02ea)) (q (w 0x3b1a518ce8b1436 0x19dc51789b500f6 0x3a2c50d8a310cca 0x3a1a3c3471456) (w 0x1822518cac716e2 0xd1c7424abb8bae 0x280c0f3891e868f 0x3ae25b8c38d0726))) (q (q (w 0x1adc6ea4eb9801e 0x14b45198ea69bab 0x40c2b44ea789e6 0x31d42ee8a2312c2) (w 0x11ce2e6847508e6 0x18422b4ca331d71 0x11ce753856908e6 0x287c308858d1d35)) (q (w 0x1a143894e9b8b32 0x16143558a2f1436 0x22d4511861f1aca 0x225463a8519114a) (w 0x11c423985691126 0x19dc74a877f08ee 0x11ce74d8ea70c22 0x286c5118ed50f35))))))) (q (q (q (q (q (q (w 0x28f450f858d0b02 0x3a543bf84730b76 0x19dc4f58391068e 0x79c7424893902a) (w 0xb5438c48939126 0xfdc36f8e83112b 0x16d46ac85691786 0x1aac3fa8a3d0ee6)) (q (w 0x22c4452861f0f36 0x11dc2388a33130a 0x17ec3018a2b1d2a 0x327c74244778c0a) (w 0x35945178e8d0d0a 0xe443bf860308ee 0x11de51589b50cee 0x26d423b880908e5))) (q (q (w 0x1fd468744739456 0x280c23985bb147a 0x1dfc4da86771126 0x28ac1a38e9513d6) (w 0x13547198d4a88e7 0x164448f807b0766 0x3a3429e8691143e 0x374c2548ef688ef)) (q (w 0xecc7798c3109aa 0x160448f8a2300f6 0x11dc30181750b22 0x287c2398691068e) (w 0x44c25743479d1a 0x11de0398a1c88e7 0x247c5118ef31dea 0x1a2c50f85910b02)))) (q (q (q (w 0xd1c7458a1b0a7a 0x14c4266434782ea 0x12a47558a30895f 0x3aa4449c0670226) (w 0x1b3264fca1f1466 0xe043cd4d4b857e 0x18f43308ca71ab3 0x28f43f88d4b0c72)) (q (w 0x35963ba8a390efe 0x149c26684a11d51 0x280c2da8d969d07 0xdc3f787fd1aca) (w 0x11bc3cd80f3044a 0x16041c88a231de6 0x5d4330868f136a 0x3a0c2b487610efe))) (q (q (w 0xd1c51c8c9f143e 0x16d42d34d9793d6 0xdc31d8d650e9a 0x173c23780f3044a) (w 0x1dd40ba8ef30aa2 0x287c74185690ec2 0x365c4f58347193e 0x15543c387589acb)) (q (w 0x8943d3846f0666 0x12e430c863b177e 0x15a46cb84d11aca 0x287c74187751466) (w 0x28f26b2c347193e 0x1e6c3f787f119fa 0x89401b85010a06 0x3bcc1c8846f01e6))))) (q (q (q (q (w 0x1a0434784b9136a 0x14c426684d50cc2 0x1dfc0ba8e831aca 0x28e464f8a1f0ec2) (w 0x1e6a67ec34713d6 0x3bcc7544d658cf6 0x287c67e848f08de 0x39fa67ecc9f02ea)) (q (w 0x33f4039846f1de6 0x22f264fc175193e 0x18ea45ec7fd0fe2 0x32c66c4cfd8c32) (w 0x164448f4d97818a 0x327e50f8c9f1d07 0x3da5bdc5cf16f5 0x15dc3e7812f02f2))) (q (q (w 0x5e60058eed0c16 0x3a1648f83930f35 0x19bc3af89eb0efe 0x126427c88bd1456) (w 0xd1c51c8c9f0066 0xecc66787c69d2b 0x2c1c2bd86950e8a 0x3a5403381131c02)) (q (w 0x1dcc1a384a902f2 0x126427c853109f6 0x3a120bccc9f0066 0x22f40bc846f01d6) (w 0x1dfc019849909f2 0x28ac337875f13d6 0x5e61a38a39193e 0x44c25484af1461)))) (q (q (q (w 0x3cc075846f00ce 0x247c0bc84af9466 0x51a0bcca1f0b22 0x1f1c3e785ff069a) (w 0x15dc3a784fb09f2 0x12a408981790932 0x1dcc2c08a23095e 0x3ac079846f00ce)) (q (w 0x327c50f8591123e 0x35dc2d9873282f3 0x3c44a18179147a 0x11d406b8591123e) (w 0x28ac337875f08e2 0x287c1a38a39193e 0x4c45b88c1c82f3 0x3a4a098c3810722))) (q (q (w 0x343450144718fe2 0x19bc3af877f03ce 0x1cce3af879a88eb 0x22f64f5877f1d25) (w 0x1ff450183b11c5d 0x11c451e8475117a 0x27ac3bf89850262 0x327c51583471472)) (q (w 0x3a3450f8e8302f2 0x5e63b88c8a8263 0xd1e2e785d50ad1 0x11d62e887ab0b4d) (w 0x79c4a18ec11405 0xfb45a848bd83b6 0x16f451e89431463 0x11ba5a8c5a90b76)))))) (q (q (q (q (q (w 0x3ad408981091d86 0x28c44a185b70ad2 0x286c3bf8a3d1daa 0x22f42c08a230b1a) (w 0x2d442d48591123e 0x2dc61948389143e 0x175450188130c21 0x16d44a185691d82)) (q (w 0x22f45a88b710b7e 0x16042c88a23123e 0x16a41c48329143e 0x16342938a1a96a3) (w 0x13cc2da8a1f0ad2 0x149c2db856896e3 0x16345188a1b1286 0x2dc451e84f30b52))) (q (q (w 0xe241948b51143e 0x2d463d287ce9463 0x28c40ba855108e9 0x288c4f5813113a2) (w 0x2cea0baca1f0b02 0x4d43f784d30cc2 0x149c2508eb10c12 0x1dfc0ba85691d6a)) (q (w 0x4c44e88a310ec6 0x288c2c68a1b13d6 0x287c2c8891f0b02 0x287c2c08a23068e) (w 0x2dc603984cc82eb 0x322e3c684a70cb9 0x327e50f85811dd5 0x250c20e83e117c9)))) (q (q (q (w 0x76c2af8a0312c2 0x6ac45e81e703a2 0x327c304860b0fde 0x286c48f81750a62) (w 0x28c450f858d0b22 0x274419483890ec6 0x182a098c9eb0262 0x22f62de81758396)) (q (w 0x1b324a1c7f71a9d 0x15447704961857a 0x1bf617b86fc93d7 0x2c1a518c3e3067d) (w 0x24c05f4c9f8aa6 0x1e942058178999f 0x38be294871a9aef 0x1a5a741c8031bad))) (q (q (w 0x128c2694e8584ba 0x3a6e03384e09d2b 0x15d2753c6df0e35 0x4c47434eab896e) (w 0x3ac612482828263 0x15a46238e9b09a1 0x4c451989851b7a 0x15442f085789d37)) (q (w 0x4543c88e9b1d6b 0x85c6134e9b8262 0x4545198985134a 0x1d8c6864eb98262) (w 0xeac1d38a0313a2 0x1dec3348eb90702 0x11bc51783370aa6 0x12a42538a390c72))))) (q (q (q (q (w 0x1354268853309ea 0x289a74dce9b0262 0x154c50f858919b2 0x45474d806708de) (w 0x15442bc4e9b8262 0xd1e2b483471d73 0x3a1c09887910a62 0x1cc26a84d10a16)) (q (w 0x3a3409881151d36 0x3b063d28c4c9d37 0x1ff43f88a03147a 0x1d0466c4ec38262) (w 0x3a6e74d8e7e9d8f 0xa0a76ac53d09a9 0x79c22f4eeb848e 0x1ff43f88a03147a))) (q (q (w 0x1fbc0988a33130a 0xc5419a8c1088bf 0x109c235888b1b16 0x4c451989850f16) (w 0x19c0a34c118fde 0x38da77bc1111deb 0x19445bc4e378222 0x336277cccd9196e)) (q (w 0x28cc4c2889318c2 0x1a3c1e98131022a 0x3a2c50d8a1f0d02 0x117c5134efb9d36) (w 0x3bec73f445f8ff6 0x4c408a8ea89df7 0x19843cd4ea9943e 0x28bc3408eac9dfb)))) (q (q (q (w 0x7943084eff8ef6 0x1d8c77f8efc9e03 0xe0409883a713a2 0x28e43458eac9dff) (w 0x287c1e98eff1d86 0xf4e73f8efb1d36 0xdfa22fc45f1471 0x304422f4e9b8f22)) (q (w 0x117e09881e70756 0x1dc43d286b71d11 0x3a2621383749823 0x14f4756c07b09a9) (w 0x19dc51c8a1b136a 0xf4c515866f0cea 0x280a761ce79144e 0x1e6c17a845f88be))) (q (q (w 0x824456884904ce 0x26d447e83731d3e 0x289c029807b00f2 0xf4c515875f1cf2) (w 0x3aa6754814691fb 0x39e451387f508bd 0x289c47e8ed488bf 0x28e47468ec31cf2)) (q (w 0xe5c1e98a2b08e2 0x32dc2538e8c88e3 0x1dec5118a2f022a 0x289c09884710efa) (w 0x1d5c1bc44719cf2 0x288c08a842719b2 0x289c09887790efa 0x23f47464a399cf2)))))))) (q (q (q (q (q (q (q (w 0x280c0f38ea91472 0x39e45138ec308e2 0x79c6148a0288e3 0x39e451388fd1d52) (w 0x117c1e98a2b0ebe 0x23f674684710cc2 0x288c51781151df1 0x11c447e877d0ef6)) (q (w 0x11c673c8a270262 0x22b44318bad0f35 0xf8c33b8e9f0412 0xeac1d68a03136a) (w 0x4c422f84710702 0x117e1e98a2b0ebe 0x15a42dd86c90f8d 0x35545dc8b5b0a2a))) (q (q (w 0x1e445198985100a 0x15443a0874f0262 0x289c22f8a3d0ad6 0x39e45138cb71cf2) (w 0x45466c8131022a 0x39fc73c8a270262 0x11c6123837a88bf 0x286c08a84af1d91)) (q (w 0x289c2c0858d1446 0x117c4e883a71cf2 0x2c1a2b4ca1f0262 0x51412b8a050e82) (w 0x12bc71b837b1992 0x288c50d8791022a 0x289c1e985810b1a 0x27441d3832f1cf2)))) (q (q (q (w 0x287c2b4813108be 0x117e08a8b1287a7 0x12be01480330289 0x33622b4c3c50f99) (w 0x11be23788fd8aa6 0x1e4402180451c95 0x4c43c88346930b 0xd1c246846e868f)) (q (w 0xf4c0988115158e 0xd1e7458a1b1cfe 0xd1c73f845f0261 0x28921a3ce871d1a) (w 0x398458543d38fee 0xcbc3ba835688bf 0x86c075835688df 0x1ec0a349b58eea))) (q (q (w 0x280e3fa879a93a3 0x36c250dc5d70fc5 0x1e2c1b34a2b8bb6 0x1e2c21b837e86cf) (w 0xe9410d846e945f 0x1a2403a82829467 0x13642968e169473 0xc1c6784a3d9012)) (q (w 0x2eb635b81790e2a 0x3c00480131141 0x10c40a94db194ba 0x3ac07988a082a7) (w 0x15e42598e129c2f 0x602709c78d0aee 0xd4a71bc5bd0126 0x2c7a730c21b0662))))) (q (q (q (q (w 0x1e3c1bb4b1f85fe 0x145402284b89cf3 0x195273fc4cb09aa 0x1e3425a4e878f0e) (w 0x2f5a745c6570cb2 0x1e1c32e4bd78f1e 0x89a746c6d90cbb 0x18645164e9f806a)) (q (w 0x7140db88f09d53 0x2ed60e18bb49d87 0x1c7e392871f06c5 0x34c26b7c1d51add) (w 0x23a2698c80d03aa 0x24c4004800f0026 0x16d42a88b7a9df3 0x3bee1e6816696f7))) (q (q (w 0x1d3c3a4880518a5 0x149c298800e9dff 0x19ac33c8a889e07 0x33a65ad8ce89e0b) (w 0xaf4783c3c50539 0x37da784c7cb0f8e 0x16c26fbca8f0012 0xd6a2d8c7890aa2)) (q (w 0x3cc6004f0b81d6 0x3c3e08a85769e1b 0x1efa754c6831d51 0x147437642a7854e) (w 0xa9c19f4f1185ca 0xa9e5588b4b07d6 0x21fa1f5c75118f1 0x7e45184f138666)))) (q (q (q (w 0xf8c57f8a3183ea 0x28c257fc9770ed2 0x31443f4a318ed2 0x4542bd4f1586aa) (w 0x3c66033887e9e2f 0x2caa61dc4811875 0x2d6c1bb4b2b8246 0x7cc1ab8c0104d6)) (q (w 0xe943c5832f1342 0x3c6e2c8891284d7 0x1e6a78ec98d074e 0x129c65b4f1f8ef6) (w 0x26444ca8f21822a 0x1dec3be8589133a 0xe742c889130f36 0x1fd44c6875d0cc2))) (q (q (w 0x3c962eb8f0e9e47 0x160448989951322 0x1e6c24d839f0b12 0x35cc4518b750c92) (w 0x26744d386ad0ef6 0x1a3c34486911332 0x7ec0fb8f2312e6 0x1fd44c6875d0cc2)) (q (w 0x7d424186229e47 0x16344c44f2783f6 0x3c8e4c68f231e53 0x2a7a78acd331e29) (w 0x16044c84f2b822a 0x263478d8c85022a 0x2632791cf2312fe 0x4441bd4f2d8b12)))))) (q (q (q (q (q (w 0x3ac079887f048a 0x1dcc197878b04d6 0x9ae1d28f231356 0x5e46dc4f2f9226) (w 0x200c6418cc71b6e 0x1dcc19789a103e6 0x201c72d4cc78f4a 0x36e617c8d529b6f)) (q (w 0x26840f983a31b6d 0x3c8c4d58773065e 0x3c8c66389aa9b6f 0x194465b4cc784ba) (w 0x1dec08a837b133a 0x16043cd89910ef2 0xcbc4c686610ec2 0x263272dcf2d132a))) (q (q (w 0x3cc64898f238b22 0x331c4d387fd1cb6 0x331e78e8db712fe 0x396e1d280f31a25) (w 0x331c4b98f231e5d 0x244c1358972998f 0x25fc663839f06e6 0x9ae79689951b6e)) (q (w 0x2632663c6ab1ae5 0x3cbe4c88db78b02 0x1ec4c44f33822a 0x1054157858d050e) (w 0x1dcc5fd83f5078a 0x7cc1ab8351131a 0x2a8c664826b1342 0xe943c5832f1e66)))) (q (q (q (w 0x3cd41098cdc9e6b 0xe9479989a103e6 0x3ac079887e9e6b 0xdec1228f351e6f) (w 0xe94197878b1e66 0x941414f359e62 0xb5413f4f398432 0x3cf60d784429e77)) (q (w 0x1e2c6648f331225 0x3cfe29e87169e67 0x3172799cf231e65 0x93470e4c5d849a) (w 0x3c747994e1d8f1e 0x1df46cd89909e3b 0x3d0630c8d9a9e67 0x2f27a1cf2d1329))) (q (q (w 0x1d6205ec54303ca 0x337c4ce4f45908e 0x3d1e0fb849b094e 0xdec43f8e2d04ad) (w 0xe9c08a807300ce 0x3c7479a832f1e62 0x31647004e2d8f22 0x4540a28f3701e6)) (q (w 0x1e44135832f074e 0x2652135ce2d1e62 0x224c7a14f1d8b12 0xe9c08a81451e6e) (w 0x9ac4d08f231226 0x16344c6426b9c5a 0x9ac79ac9891c5b 0x2443f426b9e5e))))) (q (q (q (q (w 0x26164c281469e93 0x31541e78179063d 0x2e1414e806500be 0x3cc47f82d50226) (w 0x3c2c2338f3701e2 0x204c0f3835b08da 0x26840f983b107fe 0x1af4585435b8ee6)) (q (w 0xa541fb86ed001e 0x2ee470989eb0a2a 0x20142eb8cb71a16 0x9ac4d081f30f12) (w 0x38221e7c0030ee6 0x350c70985151bae 0x175c65b83cf1772 0xc0898789100a))) (q (q (w 0xd6e1ad89a103e6 0x336428a85531e91 0x221e7c9a1196e 0x4dc43f86110a1e) (w 0x16ec2da83cf0212 0x2ee46a182e31e12 0x1e2440285d70f4a 0x354a1e7c9a103e6)) (q (w 0x266247fc67b05ee 0x19dc4c4899d1d7a 0xf3a5c2c67d0cda 0x25ca1e7c35b0ee6) (w 0x2eaa5c2c661170a 0x39d44ab893907ae 0x135407d810f03b6 0x1ec29e81450292)))) (q (q (q (w 0x9ac4bd81f903ee 0xae45e54bab9e6e 0x2f0c585835106aa 0x175c5dc8d4305c6) (w 0x1dcc4d081f3100a 0xf3c1ad8f370f12 0xf3e3ab835686b7 0x21fa1adc35b1e5d)) (q (w 0x245e5c00f0026 0x26341ad8f1a9baf 0x38261108c0286b7 0x39d636c8787180d) (w 0x21fa1adc35b1e85 0x154c43f4ebd8212 0x366630c8d989e17 0x15fa7a4c4fb0929))) (q (q (w 0x26727a5c7ed0e9e 0x3d3636886d90c9a 0x3d3e038806510fd 0x3d466db85d71321) (w 0x1d747a9c77f0f35 0xe341ad89ab0fea 0x2eaa7aac26b12f6 0x26ac3fa89a11126)) (q (w 0x9ac4bd838d06b6 0x3cc41d98db71322 0x19ac4c44bab8eea 0x25cc4d389991756) (w 0x198433686690cca 0x2eae4ce8f431eaa 0x380c43f83b31a21 0x1d043ab87531e6e))))))) (q (q (q (q (q (q (w 0x15dc2ba81130212 0x36dc4c88bab0f1a 0x19847a18f511e62 0x1fd43ae877f0f36) (w 0x25ec1c6835b1356 0x129c79a4f5184d6 0x36dc4c88bab1ea2 0x37bc0f38e4e9757)) (q (w 0x1fc44ca89a70bae 0x26840f987ef0fe6 0x25fc1d8835b1356 0x79c7a14def9756) (w 0x44c084887f1c66 0xec47168989160e 0x3a7a8cbab12fe 0x15dc5a38f558a32))) (q (q (w 0xd5479b811300ce 0x195432d82df17f6 0xec43c689a103e6 0x1d5c3a08bab12fe) (w 0x129c7a885510ea6 0x3d5e1c8879a9ea3 0x3d44330868912e6 0x1d74135897b0efe)) (q (w 0x3ca41ad89ab1bde 0x323c7894def931a 0x9241218bfb06a6 0x26840f9827f050e) (w 0x3c4e5d5897f075e 0x3d466f785971225 0x2c1a6ecc2431bb1 0x1cfc3aa87531e2a)))) (q (q (q (w 0x37645fd86d90caa 0x26840f98315170e 0x25fc1d784a70f1a 0x3d444c486891756) (w 0x1dfc7488998970f 0x1fc43ae826b12f6 0x1b326ecc35b1356 0x18ec789848b0612)) (q (w 0x1dd430c821b0c6e 0x1a245c389a71bb2 0xe4c5d5897f06b6 0x9ac4bd8def1226) (w 0x35925c3cf511312 0x1dfc4d38dd98fe2 0xe4c1ad89ab0eba 0x9ac4bd8def1226))) (q (q (w 0x366c748cb8712e6 0x2fba789cf511312 0x132c672848100a6 0x165433b89950a7a) (w 0x1a1478986191332 0x129c5c389731d22 0x244c1c98f511312 0x1d74135897b1bde)) (q (w 0x2e1e797835b1356 0x2fbe4cc86ad1ae5 0x196632c850b1d15 0xebc3ba83ef1cc1) (w 0x50c7198ebc99cb 0x26244ca889303ce 0x26844c6858d0b12 0x26526f7cbab12fe))))) (q (q (q (q (w 0x16342c489891126 0x26846f78f37131a 0x3cc26f7cf311e5e 0x2eac4bf8def0762) (w 0x2fec2118c689bdf 0x3242634ce4f19fe 0x1b443c485d71566 0x2dd4324849b0c8e)) (q (w 0x269c3568d731146 0x26841d8880d18d2 0x244c5d5897f03ce 0x26ac3ae81f31e46) (w 0x25ec3bf81fb06b6 0x37bc4cc866504d6 0x3cbc0fb8b87133a 0x2fba135cf2d132a))) (q (q (w 0x19bc13589770ed2 0xe5c518435b9332 0x38ba518c26b12ee 0x8541434b878dbe) (w 0x21fc14e80711757 0xcd4122823f163e 0x7cc5768375066e 0x25ea5f7c4271342)) (q (w 0x13d431a4def86ca 0x393e19a83769c5f 0x1b2a5b7c3d716dd 0x3a462818e8b857e) (w 0xf5c49c85bf0f95 0x7e41a1833f01ce 0x9ac4bb876f03ea 0x3c4e44f88b69d7b)))) (q (q (q (w 0x354a78ac8631171 0x33c25d8c33f1762 0x2eb40bc8f2f8dc2 0x7cc3fd89a70f4a) (w 0x1ec0a04bad9342 0x1e2c2138e409e6f 0x25fc3fd83ab134e 0x3d464d081f30ffe)) (q (w 0x31727acc50d0c25 0x109c7234c5d8f1e 0x7dc32386d10f16 0x9ac57f4f5b83f6) (w 0x25dc3b18f5295ff 0x336478e4f5d84d6 0x26447ae897b022a 0x3d7e33787fd1b6e))) (q (q (w 0x16246e9853d1329 0x19940388989133a 0x21fc7ae8b850cea 0x36dc4c881130212) (w 0x2c1c4ce4b8592f6 0x3d7433a86651312 0x25ec6db8991170a 0x16fc0ed8ef0970b)) (q (w 0x36dc4c887ff132a 0x173c0118bca9ba7 0x26444d085bf03b6 0x144c78e80239b6e) (w 0x2e1408a85790af6 0x3d7c4d38b4f1ba6 0x1d0439d8db71322 0xcfc1eb87711332)))))) (q (q (q (q (q (w 0x1d8c1a180e71272 0x25dc4c681f503f2 0x3a2c3e64b8584d6 0x16fc6568b25030e) (w 0x16242c689951312 0x24e45c2897f03b2 0xcfc06b80e707ae 0x1d8c0fa81f90686)) (q (w 0x26343b8826b12ee 0x2f2e4d08dd6970b 0x25dc3b186751e4d 0x4546f74dd384d6) (w 0x7dc5838f3301f6 0x1cfc6db899103f2 0x3d1c6794dd78e82 0x375c4ce86650c46))) (q (q (w 0x26440fd81f50a7a 0x9ac4bb87631b6e 0x173c2988bca99e7 0x12042ba84cb0baa) (w 0x269c33786231e8e 0x26242c4899519e6 0x2abc5ba88a91ba6 0x7d45c2885910be)) (q (w 0x1d8c6db899103f6 0x1d0439d826b12ee 0x33ce4c687711332 0x25fc6e9c11517dd) (w 0xe241cb897312f6 0x25dc67983810732 0x33ce6db899104d6 0x35cc2fa83d71aad)))) (q (q (q (w 0x218c452889f068a 0x7e445c88b1116e 0x9ac4bb876303ea 0x26741238e4a868b) (w 0x18741a28f5b1e8e 0x51406b81ab0f22 0x26540f188f30a4a 0x45403d814703ce)) (q (w 0x2be21a2cdb71322 0x374c4c8489f8c32 0x25cc1cb897f1b6e 0xe244bd83810732) (w 0x134245bc26b12ee 0x327a57cc48f00e6 0x15447aa4c9f8212 0x32745838577168e))) (q (q (w 0x2be464f887f0226 0x1e3430c84a70caa 0x355e6db89911342 0x2d1c28685b1001d) (w 0x12a4033857709a6 0x36dc4c889a10226 0x16d45638bca9ba7 0x2c2c3e589950d86)) (q (w 0xcfc3cd83d70ff6 0x7d40fc88b910c6 0x25dc3b18db71322 0x15ea6ebc7a504d6) (w 0x192424d8af91e16 0x33cc0fd81f71bae 0x1e246e986690ef6 0x264445b8d57133a))))) (q (q (q (w 0x126c6374dd79b6e 0x21fc1b28af910d2 0x3ec08a810912f6 0x1dec3348dd31bae) (w 0x7e40fb8d57133a 0x22dc6db899103f6 0x26543fd879a95f3 0x36ac3688bb90bae)) (q (w 0x9ac4bb876303ee 0x1dec57c89990cde 0x36dc4c888b70f12 0x35cc1eb8bc898df) (w 0x22c443188a5067e 0x7d40fc8c6f1172 0x33cc13589770ec6 0x2be44cc866f116e))) (q (q (w 0x1ec13189729793 0x31be0fa81f700a6 0x4544bd877f06c9 0x26440fc81f701f6) (w 0x14345e54d739b6e 0x35cc58385770aa2 0x212463784d3168e 0x36dc4c884a710da)) (q (w 0x13440398f189ba7 0x374c45686230902 0x2f244ce84a7193e 0x22dc57c89990cde) (w 0x36dc4c881fb03ea 0x2be613589770ec6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,42041399461042310834536387545786400803),(30,108203214755541699262603271),(31,138547122937940),(44,5608458756888971116553),(45,900799093062967305),(79,66800826099900788803485832),(94,72846082459332233862955144),(97,1022563257384520706310814203923),(111,810733700538114069),(133,6789122482486937452679),(152,1491011),(169,9224218816401206665373),(172,9224371956933029240979),(184,837758051981418645),(186,8302034753246813479069),(188,9445872513900143747260),(190,1035950524204638342),(197,703177749932507118923143110676),(209,549707643026093256057979797638),(222,871548476862227120910103715857),(263,10773132750418941878276),(264,10773348923201055662084),(275,810742502202318980),(276,1026915284316102788),(277,1026919682362613892),(278,1026919682631049348),(281,17614360195764927671581866039235985412),(286,10847144912193109417990),(297,819750800968704134),(298,1035927981531660455),(299,1035923583082487942),(300,1035927981128999046),(301,1035927981531652230),(309,1482787),(324,14499618255385133416482),(339,8458081755156015546080595888455725),(341,126034501461787381667758092),(344,9445872513900143747292),(347,125355601207437),(356,108203214755541699464142895),(382,2271892338242268744948661323317264),(405,72846414748440585120850056),(414,11363464596172608667668),(418,1569464769285030078158717475707716667044620914265112166435),(419,1253443),(424,846777897163456660),(429,1603406820058996771),(431,11437260579666835849238),(435,1126030763625996447),(441,15099961385),(442,855785096552431766),(446,554664542999747723825853546654),(487,9002961468658854166676),(488,1153052361591603359),(489,37783101282017120319086633),(494,114852675792886372512522269),(501,633901169285962898889598427296),(506,8633927506343123763357),(508,9335106447525364908189),(520,9298023808193998979227),(521,1135012671898681500),(524,2596309380212937400788363063328790),(529,1053948428495978658),(546,2535581005434108737882547498123296),(559,633901773675085733208218075309),(567,8449437548707872800916),(568,74357461130824696754151574),(569,999917328669024391),(570,1013430877135978650),(571,8892362091551219982469),(572,887298196832829572),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(580,11953868503918762827780),(585,125358017413317),(586,112163609419908),(587,125357748953220),(588,125358017388676),(591,12027664488512367419398),(599,887310291930628229),(602,963883583378350214),(603,1035941177416278150),(604,1035945575865442438),(619,14499618272979467206722),(621,923326993851793540),(624,932334193106534532),(627,986377388634980484),(629,119860593524899),(644,13208332683068297371689),(657,911161652015335430037306875921),(675,594281344819589377503037358216),(683,119861130453138),(692,9445872506202152755387),(699,122060220711062),(702,8892371098750474723463),(726,85770296369245),(728,14698602694),(739,138553499295900),(741,9445746397715132653728),(753,1139531116677685405),(781,15436906723),(796,1062977070777794724),(799,1071984270166614182),(812,589329584920792349826102902918),(814,1071984270166769830),(846,2515296122367639808584604935618594),(858,13429788193594314162225),(869,1080994217999302828),(870,1135039063399170220),(871,1135037413527748780),(875,1648379043718479918),(886,1080995317645164718),(894,911162558709727164256689332265),(911,11437508280944943357974),(916,107598788793268476805161028),(918,63140865368410444705342629295335899156),(921,576525630469611576),(924,130568490055422470280331314),(974,126039777491838627939500082),(983,74357940935341590908985522),(990,7932928714642595979412),(998,1153060608667254972),(1000,9002880402216092672153),(1012,140753462083774),(1013,113260906135695),(1020,2535603292888472165723091914457117),(1036,14351864145614343290884),(1037,3481897),(1038,14352044302795457003554),(1039,14647012050793696116740),(1040,89767095817241578590060582),(1041,14942159955973048942596),(1042,1153054011261960382),(1043,8458081755156015546082795113062420),(1044,3514653),(1045,97021019899522999416127536),(1046,9445602263833815408807),(1048,307042983687519092713074475052),(1050,139104663273524),(1051,3547421),(1052,3514655),(1053,3252517),(1058,3449129),(1059,138000387637410),(1060,3547433),(1061,77380476935390587122335950),(1062,3187015),(1063,14610298719827390726178),(1064,14905446625006743552034),(1065,2287643992259098345492),(1066,3252549),(1067,1040453574143393993),(1069,31737914835015870252031139877736415252),(1070,3121461),(1073,3547445),(1074,5192920853161189796119410466226348),(1078,3547447),(1083,3547457),(1084,3318085),(1085,14315051745353585434628),(1086,129202415255684),(1087,80273342496803),(1088,80273342496875),(1089,756685010740740136),(1090,1026900988382969956),(1091,14610298737421724516418),(1092,2150158270771006118241827568320546),(1093,8892384612847355044002),(1095,3514709),(1096,1153054009651085471),(1097,70730610069669692843434119),(1098,77380144857966262831538351),(1099,8302034753246612496544),(1100,900800198816596040),(1102,21269940112270350741262677988163846176),(1103,70126220964853071604015273),(1104,80273342496852),(1106,3416421),(1107,3449189),(1108,3481957),(1109,1035941177416278153),(1111,2941225),(1113,21270041536699583187071434083579330598),(1114,3481959),(1115,127553616945187),(1118,8302034746649542385821),(1123,3481969),(1124,828750302635278469),(1126,124826092412252981700476978),(1127,864771401797632064),(1128,1134987379439861884),(1129,1080944183911415920),(1130,9445872513900344090685),(1131,963850593599782998),(1132,819735405523927094),(1134,1108016365116547231),(1135,1035908187637710950),(1138,1059715363866613566029454286868),(1140,684627416702812184),(1146,657604719426961424),(1150,123709487759507),(1151,10920981434131833757731),(1168,1008886589873487968),(1185,792319408243763260720394084384),(1186,810728206269186100),(1200,1135039063399170237),(1201,711649014467035166),(1217,633901773306150846785419288741),(1218,64986552030352146263359623),(1219,626468390488327956559952101536),(1234,569517405582540486678446145689),(1242,69217792390006045798506643),(1243,59156893081821415007425470384019152916),(1244,109962437763112),(1250,833250050884157480),(1256,7416419872882147139734),(1257,215421213909605470835264708637),(1269,1108007568822427783),(1270,125357748199465),(1281,4612217506962071887928),(1282,604183654732200676539210301577),(1293,9445859000902037020887),(1294,8892362091551219843205),(1296,2535581000597409294706705229414429),(1298,316950433158339367494494887977),(1300,8560329705973257527462),(1301,9445872511701120458959),(1302,8560329705973257527465),(1303,824256599485046934),(1304,169333179818019),(1305,1031424932129874068),(1306,77380144857964065217847501),(1307,1053966022829768839),(1308,69822882502617717389164677),(1309,633901773896676373164203933900),(1310,76171219020335037466550479),(1311,4685801179856761649532260978843780),(1355,792320313167218020418930860061),(1356,4056937537072651814059404961169552),(1357,1638497),(1358,15033098324),(1359,1835222),(1360,828761848849604741),(1361,9076653869361651949718),(1362,6936804533563372576901),(1363,6383316631413488566420),(1364,131956697014313),(1365,8449545647194900054152),(1366,118211594543302),(1367,3383607),(1368,3416445),(1369,140753462083795),(1370,544759509646406076895413289100),(1371,93696104730989123407880214),(1372,93694961032856553415680031),(1373,1153045214430683344),(1374,122060220809366),(1375,118211594150041),(1376,963870386419851397),(1377,56826191963905616159858828),(1378,689133764974641182),(1379,1013428127551529110),(1380,1035932930072174726),(1381,8744567407048492089396),(1382,1067421288924741716),(1383,9445872512251077689564),(1384,8301863582922177691784),(1385,833265441161150488),(1386,7121271962204766388360),(1387,108203214782563847118823494),(1388,139102986444981),(1389,3121473),(1390,869283249036984350),(1391,9445818456959444811977),(1392,1139543211641372853),(1393,1013430876867403936),(1394,633898146528863162223455125663),(1395,576525630469595192),(1396,64987179143083960426365063),(1397,2548021),(1398,855785096552530070),(1399,9445872508951670038711),(1400,828762948696793238),(1401,8597047484457519939624),(1402,76473561187228334476247236),(1403,1387138925356941332),(1404,77380587552783188951441443),(1405,74357498236005668642955430),(1406,559594840701660380353788182552),(1407,38690238206454625376428064),(1408,93391917921215851992055840),(1409,160950945412874526877777371156),(1410,55617155459319096339251224),(1411,1040449725517078678),(1412,9076811512392851906713),(1413,1153060609204256956),(1414,118210990170247),(1415,6863004042621361627236),(1416,1013428127148531847),(1417,1013428127148458119),(1418,1139544861244620988),(1419,1026943867390058592),(1420,12544200348022960848916),(1421,3121511),(1422,2629943),(1423,8633945523490613698722),(1424,106115691282516),(1425,67101249760377172994998414),(1426,9445818456959310438560),(1427,1153060608666992819),(1428,1135011022027219100),(1429,74356870835014338048499847),(1430,7933005284632488460420),(1431,6936804533563641110676),(1432,9445872513898734166197),(1433,9445602261634255151257),(1434,70125040170545079710187655),(1435,7010591510957722353799),(1436,76171587766038935874273428),(1437,4722897971404329115701),(1438,9445872513899069612189),(1439,96721112801902981215027232),(1440,7896039713597162946600),(1441,689132662241525788),(1442,833250047327371304),(1443,1044947826982305928),(1444,1053947328648847525),(1445,3416373),(1446,9445872508950931939516),(1447,9445872508949925167261),(1448,1139544861982818492),(1449,1080989265095893016),(1450,4685734330490177342700902465847428),(1451,8781695141206178586793),(1452,9334881264245931221140),(1453,1053947328447479970),(1454,2596428234244067602451461721817108),(1455,6641553030194527731764),(1456,725163659089313856),(1457,7895931627206777421888),(1458,72846340790327503502999688),(1459,8560316185279173566662),(1460,725165861937872960),(1461,76473782561664169179316385),(1462,1044936279962443912),(1463,1153060607592603709),(1464,7674750867053080682629),(1465,1013428126947205270),(1466,3383655),(1467,77380587593335931865440464),(1468,950360688727212182),(1469,1139534415481462938),(1470,9445872500154973159629),(1471,9445872508951267623117),(1472,828762948696850582),(1473,1153045213624918169),(1474,93096733982837591910055971),(1475,9445818460806728720560),(1476,77380144857964063808397509),(1477,77379886544987041975279776),(1478,1080947482110205976),(1479,77380587593332631719485609),(1480,14362787894),(1481,2287643992258964013076),(1482,869294244422164616),(1483,689133764974657566),(1484,7932928714643804045462),(1485,569517405619501529370367164550),(1486,72845197092194933510815880),(1487,77380587377133459179020441),(1488,174244179294968467740556672152675085967385),(1489,3121509),(1490,93394242494730004807254076),(1491,7416311777694326096017),(1492,7416419867933875028113),(1493,70124486732196270763475077),(1494,633901773232526006671081480227),(1495,21270183535851542844455005678278737952),(1496,19275915458049791562129608870151356451),(1497,7416419867934143488133),(1498,711652310518341665),(1499,89466598545432033873960998),(1500,1153060609338491102),(1501,2150145892881844370974053398265860),(1502,2150098843603384418178676142686212),(1503,5111771407403575510474127448834244),(1504,623994324093810174514053849224),(1505,9335106447525834768546),(1506,93091568025198314727579684),(1507,126035239624324992524451900),(1509,119860593524771),(1510,76473561146694288360972484),(1511,76473634987712128721838227),(1512,93696104730989123407880230),(1513,93696104744503220824875046),(1514,7748447747163028619411),(1515,75566866777478066511241399),(1516,732891939054749636707565772838),(1517,89464680070542517336350758),(1518,8633900483645847994530),(1519,76473634987712128990462130),(1520,5192893616363044901254203937390749),(1521,8855464076159572877366),(1522,21270000853023623231395072899421569044),(1523,633898146676441616215547707565),(1524,9445818464106941382829),(1525,5192920853161189796119410466488524),(1526,9224227824150620070042),(1527,574462515688438924186798440483),(1528,67102393593621030745907350),(1529,74357940935341591244529842),(1530,9002857885867559002276),(1531,70730683680981960566825122),(1532,107598936367221066481573956),(1533,8633945525140149616802),(1534,9297978754048064987190),(1535,968375087236792479),(1536,9002839869819446468756),(1537,9335097462319832473764),(1538,93694961046367352297668639),(1539,1153060609338491070),(1540,21270041417842830534735921893637144608),(1541,114852675792886372512530483),(1542,63144577098891861946400707908039254036),(1543,7674552683927042113669),(1544,139104396026076),(1545,93696104744499372399837215),(1546,940873120095352198418110652508),(1547,53199193175658590463164552),(1548,76473782561672966145056988),(1549,113260906021007),(1550,7416419872882147139732),(1551,5111771392894879038909064716451988),(1552,9003056068993060806820),(1553,107900466575600955592851492),(1554,75566940623001156840734867),(1555,70728949673531531723030678),(1556,4722897971404329197621),(1557,9445818464106941358256),(1558,105014636109975),(1559,963859941059395735),(1560,8892344063958369771656),(1561,1638487),(1562,67103020796438582157107354),(1563,8301940165559205372040),(1564,17613853160286055090968586459025743899),(1565,569521335144933125873881645125),(1566,596759340850327303037004316812),(1567,66497856833787026402869393),(1568,8818597636552047034530),(1569,5192891141994123632034088530215056),(1570,1108009218089869510),(1571,118210789040275),(1572,4746640978609887581731224246550676),(1573,77380144848956314797605031),(1574,1126023616330735799),(1575,869298644079460476),(1576,8633945525139679756445),(1577,9445859000901164318879),(1578,73752887558569537844977832),(1579,77379554359467531004412061),(1580,9076694401758298259591),(1581,633901470742785174533660311708),(1582,8781695141208258961583),(1583,1867893),(1584,569516195697485668369336287366),(1585,6789154008234084974727),(1586,334876068919080042450387340464061100007574),(1587,73751264213560904599675013),(1588,633898146528692004547498098848),(1589,5192876272810673208979631618916509),(1590,9445872500153832251552),(1591,89467926931726256681975843),(1592,9445746393866908729503),(1593,968375087236669593),(1594,9445818456958974943392),(1595,9445746396066401747101),(1596,633899656173292975843179880608),(1597,5192893616363044919269153611989152),(1598,8523251547150365376687),(1599,10201260056),(1600,14362542104),(1601,633901773306132834036647108770),(1602,106115154485398),(1603,5192876272810820787439669213397137),(1604,869295895434641574),(1605,8781695141207319584934),(1606,8523224525002509566087),(1607,846777897163235461),(1608,1108009217821393094),(1609,75566940564452161588019367),(1610,126457259827241),(1611,117657945415704),(1612,2064501),(1613,100617461948569),(1614,9076843046387410083975),(1615,1040449724912705683),(1616,9445804949457486725286),(1617,1022420481855627428),(1618,8560329707622726180999),(1619,1022418282630906004),(1620,8781690634858913120422),(1621,109963377287222),(1622,77380587521268440410587296),(1623,77380144857962415681773744),(1624,25942836127355921462632720756362311845709443399697),(1625,1071984270166999206),(1626,633898146602546539784750620832),(1627,123709488152726),(1628,8892371099301170454694),(1629,8892371100950437871782),(1630,67102393539577835217404049),(1631,940873120095352198416231268381),(1632,9298023808193663434908),(1633,8449437547608159715461),(1634,9076874545743393079471),(1635,13135149258944998604835),(1636,9076626847213997645974),(1637,5132071146352543551689834926194838),(1638,14362869824),(1639,62871706577752443885592712),(1640,108203214782563847118823462),(1641,8523251547150365401238),(1642,8560329696077853819015),(1643,74357940935336641697374386),(1644,123709488251030),(1645,77378373727311667563593878),(1646,70728949673533180990472342),(1647,13208337187768912887846),(1648,8855121781692070961176),(1649,74357830308928589376397474),(1650,1031430430090764457),(1651,85772108734599),(1652,77380587579822930671272098),(1653,77380513720764852942020770),(1654,12080308276),(1655,9076870068535266418886),(1656,9335106449725394895010),(1657,9445872511150760075299),(1658,77380329338910101019656354),(1659,1153058960070918207),(1660,138554572283969),(1661,131954817966121),(1662,9003056070092773687460),(1663,77380144655275690485457056),(1664,9261364533069014925476),(1665,32519705015408352836630375904680141983094006906914),(1666,633899657686097121724998107295),(1667,100067638255673),(1668,9445818463007362384041),(1669,633901773749003314991627419806),(1670,4353954081081615982648),(1671,4722897971404329197623),(1672,73751264213560905203613829),(1673,76471347316702669368885381),(1674,1080989266974941236),(1675,125357748265065),(1676,131956697014356),(1677,131956831232101),(1678,810733703222796349),(1679,522466313918402277334697787524),(1680,1153054010859290831),(1681,7379517371482253041727),(1682,15302295669),(1683,1085494515803168934),(1684,5192923329041120608253394566791328),(1685,6752319063033396625460),(1686,9076883578784056795305),(1687,1085494519158726825),(1688,8302003213204404322463),(1689,9002857885867424759941),(1690,9445602261634255282336),(1691,13423149096),(1692,42540427894171886084087061399695802528),(1693,4624934140076169162931527503552660),(1694,1032480683002407281767987511332),(1695,1080994217999442085),(1696,5192923330854878430184998568370344),(1697,1153060609338359998),(1698,8633945523490613641361),(1699,1130538760830238870),(1700,609139345743155547381570216098),(1701,1135039063399170189),(1702,125359158239381),(1703,792320314938127971692275114016),(1704,13577380161132121882672),(1705,10920940896786848227363),(1706,1153060607727689918),(1707,8560329707622726049827),(1708,833236307727515752),(1709,9002880406064719110308),(1710,1080994217999442092),(1711,4422030815271789737242769252040844),(1712,9445872510600199241915),(1713,139102650900639),(1714,4722897971404933103657),(1715,77380587633871627382005948),(1716,118211594543305),(1717,981897982156210240),(1718,1139545960554700990),(1719,8892344059559652229279),(1720,7932969250889076744342),(1721,1396200007258275875),(1722,107599010140684363347304516),(1723,9445872508951535722653),(1724,968387732626989206),(1725,1126030763626258622),(1726,1139544861982597308),(1727,604172774547398091968487817364),(1728,1139545961830138078),(1729,9445872511699845046431),(1730,1139543211775811774),(1731,8892330548760434614434),(1732,767558489734897463724165423142),(1733,8892384591956164354210),(1734,114852675792886372512440365),(1735,9445602263833815474352),(1736,9445818460808339390640),(1737,107598678076773038438522948),(1738,1153060608667033781),(1739,123709487751315),(1740,74357719601440902503653577),(1741,1085494518957662409),(1742,1135012121739755550),(1743,63145550654552837226653139162414743612),(1744,122609975590942),(1745,108312969494662),(1746,107901352330102255831973948),(1747,732891937394475107831146151941),(1748,623997346740396111811801776318),(1749,13208364209916567396390),(1750,134702322122836),(1751,8892371097102147199144),(1752,119860593524820),(1753,1008928926910218396),(1754,9445872510601608528045),(1755,712739),(1756,89464680084048367610781713),(1757,9076653868811560337447),(1758,579421832775745762476176982148),(1759,5071211539351523602910608021061799),(1760,74357830281905344559374511),(1761,108202919607636520111366185),(1762,139104395632813),(1763,981902380337037398),(1764,4219251282054889266484086431613062),(1765,968389382095954055),(1766,1108016365452378302),(1767,626472017708693326692082950306),(1768,74357830290907593797107874),(1770,77380587606848379813331131),(1772,4612217506962675793961),(1773,42540427933790804815610302520303665314),(1774,609133602644441514852582883474),(1775,70730204155725630730969234),(1776,77380329325404802447556806),(1777,2941239),(1778,633899657944351539306687643807),(1779,140753999061214),(1780,1098981675520925859),(1781,633901773564589918000151699618),(1782,9261364504478491115668),(1784,7121271974300132548756),(1785,108202698242201285109932073),(1786,40546078726349731936860903593536077972),(1787,1080983771162443888),(1788,21270041417842830534735921893435768854),(1789,8560226111637156855941),(1790,1040453574143320214),(1791,8560226109437932347527),(1792,8560316181430479683716),(1793,609136625549358428175966994566),(1794,1044949476249747589),(1795,1153060608197271725),(1796,9335097462319832539309),(1797,633901773749084400678057205966),(1798,767589927672916080866598772774),(1799,923348437818286213),(1800,999917328266616967),(1801,8523395679379461947524),(1802,968375087236817055),(1803,815235655193903188),(1804,9445859000902238060719),(1805,767558490066943363399410769942),(1806,1040432681274720431),(1807,7674638256168252850309),(1808,702630266984210493),(1809,1076486768202145926),(1810,981886983952621719),(1811,9445746389468392456351),(1812,609136020865038158979241525385),(1813,77380144830940816776732848),(1814,598051),(1815,73753035317191154398240964),(1816,6789217058628868046981),(1817,7416419879479216906373),(1818,117659019157544),(1819,68009641239055374371422353),(1820,11275001896),(1821,14362673192),(1822,9076798001593969991833),(1823,1080989266169634856),(1824,42540427923887284501327264170005430434),(1825,76473192036147686804832416),(1826,131404995559591),(1827,1139545961628442814),(1828,6789122479188067098757),(1829,74356870898065282923020441),(1830,63778253305456582278062212),(1831,9076653871010986516646),(1832,828750302635262087),(1833,636360726910573456084398407813),(1834,9076667380160534036630),(1835,73753367372096930460377261),(1836,9003074085041173471396),(1837,9334876759545986883717),(1838,42540427923887284501327264169602752674),(1839,1035923583082487959),(1840,73752924452057685264081065),(1841,5192905995764507666213229156466850),(1842,11275534376),(1843,11274756136),(1844,1035925232349929606),(1845,77380144848956865694474416),(1846,8449437547608159789189),(1847,107598678099293235598630948),(1848,9445818456959444656288),(1849,11437512784544570728483),(1850,1153060609002889406),(1851,1153054010657718447),(1852,8523251547150365376678),(1853,77380587633871627650564301),(1854,1013431976714576025),(1855,72241878047169870420320452),(1856,93091568025198314727579668),(1857,5132058769069615732279135714951327),(1858,1049465172316979241),(1859,1071984270166999238),(1860,869295895434543254),(1862,1085495069048881318),(1863,74357719601440902302261449),(1864,131957302001805),(1865,576525631073591352),(1866,8560329696078257004680),(1867,9335178535360133865692),(1868,77380144799411771899379857),(1869,7932955736241568268438),(1870,1044962122311262409),(1871,887308094182588581),(1872,8449455562006065258644),(1873,1153058959735447774),(1874,4462669916623847844076646281920645),(1875,9445818460806795878576),(1876,1040457421293019305),(1877,609136020754357694537387278470),(1878,8560226109437798326425),(1879,8781695141208057897161),(1880,70126220762165797121491079),(1881,1153054010859184318),(1882,135254628819094),(1883,9445818456958974894240),(1884,1108007568822427798),(1885,1139544861244358813),(1886,6247616059698611166940661664907299),(1887,8449545644995674964101),(1888,1139534415212847287),(1889,711647912471830561),(1890,762606126184779812882075762717),(1891,134705275658390),(1892,7416419872881677353108),(1893,9076838540037729075366),(1894,1139544861244301469),(1895,2924853),(1896,1108003719927685270),(1897,7416307274094698725521),(1898,8892375602350102446216),(1899,127008023134415),(1900,792320313167227027617246085137),(1901,108207678930658481849253958),(1902,1153056759436238911),(1903,77379554490089513994952861),(1904,1108007568553951367),(1905,792320314347832159134479155231),(1906,604184865318429934081275101316),(1907,9076766473646993891463),(1908,93091900089111838659616788),(1909,70126220762173494038659208),(1910,138003609215111),(1911,9335065933273747693721),(1912,1153045214430683296),(1913,968373436022988947),(1914,7416419867933875028103),(1915,7416419880578728534151),(1916,981897982155882520),(1917,981889732597473426),(1918,1049409089841299512),(1919,1139534414944387231),(1920,9445746397715199369361),(1921,8634089656273023344775),(1922,131956831232073),(1923,8633936517940425097378),(1924,5192923331761572821935160869372066),(1926,73751264213560905472090245),(1927,999917328065290393),(1928,131957436235919),(1929,2941281),(1930,2941237),(1931,9076766473646994022553),(1933,10201243683),(1934,15033081891),(1935,576524530958000184),(1936,8523409190180961575065),(1937,286745),(1938,1013428126947401881),(1940,13422469155),(1941,123157584486551),(1942,794659),(1943,76473450497757790059602082),(1944,1245219),(1946,1638435),(1947,7416352313939464470676),(1948,70124486754712069675851909),(1949,70124745022643199228035236),(1950,792320313167227029817275965469),(1951,72846562344937564032016560),(1952,1085494519158989001),(1953,1835043),(1954,609140252142277762736704553122),(1956,130305551278212),(1957,74357719556396108056346774),(1958,886437914727039204105512075299),(1959,761192459464155171),(1960,633901773675040676867019120675),(1961,576524530957615159),(1963,4722897971404329115689),(1964,9445746398265760932000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2081034,get4 s2081034 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2081034 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26543d28ebd1319 0x32b40114bc98ff6 0x15e42df81db0baa 0x39c3a2874f1272) (w 0x36dc4c8898d1d7a 0x7d419f83d70686 0x7e413589770ec6 0x269c57c8f348047)) (q (w 0x2fbe1d58bee95f3 0x25cc6e9c66d0f35 0x1d8c4ce877b17de 0x3d4445b826b12ee) (w 0x2be469481e7132a 0x33cc4d081f30756 0x34a6073898c97df 0x26226ebc26b12ee))) (q (q (w 0x19dc33e89991aae 0x2be45778bee9bdf 0x2fbe20d8e7495df 0x51440d805304c5) (w 0x214c5e880d710d2 0x25dc0fa81f717de 0x39d2745c77f04d6 0x98c029814108a6)) (q (w 0x7d40fb88691036 0x3c2c5f78e729e17 0x214a745ce8b0efe 0x37bc74580d717de) (w 0x9ac4bb81f503ee 0x2bbc4bd8af9116e 0x2fbc69488529bdf 0xed418a8b9f1272)))) (q (q (q (w 0x7d40fb8def12e6 0x25ec57c826b12ee 0x375c49c4bef95de 0xed457c8315173e) (w 0x106c3c48e409a53 0x7dc1da8d2910a6 0x25dc0fa89a103e6 0x33cc6db899104d6)) (q (w 0x214e577897b15f2 0x33c45e586bd1af9 0x355437086df0bc2 0x26444d081f3180e) (w 0x264420d87891b6e 0x331c38a4d299b6e 0x265417486d1175a 0x8c6a986470f36))) (q (q (w 0x2d2c452881b116a 0x34a45e8886710d2 0x267442989730cda 0x2bbc4bd877f17de) (w 0x25dc3b181fb03ee 0x2be445b8cf304d6 0x2bbe0118f4290a7 0x1dfc5e988671696)) (q (w 0x2eb6135897703ee 0x23cc4ab854318e1 0x110c0d581bb035e 0x2644135897707c2) (w 0x2c9479449579b6e 0x24e42df81db131a 0x21c4796899512ae 0x214c4bf8aef1696))))) (q (q (q (q (w 0x255e6798af9116e 0x179c78484f31795 0x1f8c2f08be9086a 0x1e9436c8e7519d2) (w 0x26840f9877b133a 0x2fbe6db89910f22 0x126c3f18b751e99 0x8c65b85d710b2)) (q (w 0x255c7a889950f4a 0x2eb44bd879117de 0x36dc4c881fb03ee 0x25fc57c88b719e6) (w 0x175c7a1402390a6 0x214e6db899103ef 0x36124abc2af0635 0x2644011841b10a6))) (q (q (w 0x3af2011caf91b6e 0x7ec4c6855b0f3a 0x1d8c0fa8b4b0686 0x3d0c0fc826b12ee) (w 0x25ec433877f0ab7 0x22dc01181151ae6 0x8e6db899119e6 0x26323cec0350929)) (q (w 0x1d8c3cd40e381c6 0x22de135897710a7 0x25fa011c0231e61 0x1fec3fe8995189a) (w 0x1c7257ccdb71322 0x26525d6c6bd0a6e 0x16244798481186e 0x26644c68db90c46)))) (q (q (q (w 0x1a042538c6f12e6 0x7d471689890d12 0x1d8c6db899103f6 0x8c330826b12ee) (w 0x7ee42f881b1152 0x1d8c0fa81f90686 0x3c8c489826b12ee 0xae47a7827c97df)) (q (w 0x33c414e8b1f0f92 0x10843a88743066e 0x4541ba837b084a 0x25cc4bd897f048e) (w 0xe041cc8389072e 0x7cc791891317de 0x1e3413589771342 0x3a225f7cdb71322))) (q (q (w 0x25fc4898247022a 0xe5c1cd897312f6 0x26441c083990712 0x30de13589771b6e) (w 0x31be01186891e69 0x26445bc8b071e69 0x1cc43f4cc79b6e 0x94479a8c9f028a)) (q (w 0x35c6db8991198e 0x2bba663c9a717de 0x23fc4218b4b170a 0x25cc66383ab12fe) (w 0x2bbe4d38c3718de 0x19845c28bc9116d 0x7ea45bc023186e 0x25ec3bf88b7186e)))))) (q (q (q (q (q (w 0x156a0fdc9a715de 0x219c3bf8b4b170a 0x7ec08a8d7312f6 0x7ee61b8db71322) (w 0x2fbc0fd80e31225 0x38e4d3826b12ee 0x2abc739841b1a85 0x265442c897b0bae)) (q (w 0x1e6c3fd8bc915f2 0x198413589770ec6 0x26443c4877b0046 0x38c4ce87a51b6e) (w 0x175c78e41fb934e 0x1a4c4c68d691c16 0x1e240fd87410ee2 0x38c0118db71322))) (q (q (w 0x1a3c1a2899883f7 0x244c3fd85931312 0xe644b983811e46 0x8c330839712fe) (w 0x7ec1c4897b0ef6 0x26744d3826b12ee 0x16ec65640e381c6 0x173c66d8bcb19e2)) (q (w 0x38c4ca85d503ce 0xe044d081f30b9a 0x25ec08a839712fe 0x9ac4bb81fb0712) (w 0x36dc4c88f231226 0x23242a98d1e81c7 0x1e440f981e70af2 0xd166db8991022a)))) (q (q (q (w 0x25ec4bf80e31e86 0xe641c4839712e6 0x3c8c48981fb0702 0x25fa071c26b12ee) (w 0xe5c4b9897b068a 0x25dc1c083990712 0xbd45d841fb84d6 0x25fc49c88f307c2)) (q (w 0x25cc0f381db03ca 0x7d40fc86911ce2 0x198413589770ec6 0x3d0c0fd80e30046) (w 0x7942a186108047 0x3cc40118f3481c7 0x7d62028b4e8047 0x26444d581f70045))) (q (q (w 0x3b743dc40239b6e 0x18240d585a915fe 0x26443c485d71ce2 0x1fd41cb87631b6e) (w 0x239c135897707c6 0x14f40118a3110c6 0x26240fbcf2d132a 0x1d8c3bd879b0cd6)) (q (w 0x9ac4bb87f5072e 0x35cc48941f98046 0x2624559859719b2 0x26742eb81f70db2) (w 0xe5c6db899103f2 0x2164557826b12ee 0x3cb44ca80231462 0x1f8c36c84b683ef))))) (q (q (q (q (w 0x2f2c3d585b113d6 0x1e243088c750a6e 0x36dc4c885d71ce2 0x3cc20fccf2d132a) (w 0x3cb44ca81f903ce 0x1e6a0fbc1f712fe 0x26743bd81f98cd2 0x4540f3814683f7)) (q (w 0x25cc4bd897f00f6 0xe041cc8389072e 0x36dc4c8826b12ee 0x327c0648c64868b) (w 0x23240a1887f00f6 0x1e441d58ef7028e 0x36dc4c8826b03e6 0x1d8c6ec455b83ce))) (q (q (w 0x269c011826b12ee 0x1644489834503ee 0x26544c6858d1312 0xed44e8487f9e5a) (w 0x25ec3bf887f12e6 0x79c2c689890ab6 0x26544c685911226 0x355c4ce455b9e5a)) (q (w 0xd6c3cd86610cd2 0x219c4bd88a50efe 0x36dc4c88d73022a 0x1fc413589770ec6) (w 0xd1401181f7134e 0x16344c485911226 0x21fe7968995131a 0x25cc3478d5703f5)))) (q (q (q (w 0x206c45488ff06b6 0x156c4bf8a3110be 0x2624489834510fe 0x1d8c4c6858d0b22) (w 0x269c3f8826b12ee 0x3cb44ca802303ee 0x25fc51889aa8047 0x26ac4028f1c83ef)) (q (w 0x25fc0d5839715fe 0x347c20d84271192 0x7cc08a83ad15da 0x8c3f7826b12ee) (w 0x26444c685530eae 0x7ce4c68f1b1b6e 0x244c08a8cd91e85 0x36dc4c881f31e46))) (q (q (w 0x19a4253899c83e7 0x2abc6b9879b196e 0x269c4bf8a3110b2 0x2014404880d1356) (w 0x16242c689951312 0x1fbc3b18db71322 0x9ac4bb83890046 0x25ec3bf85911226)) (q (w 0x20340fb41f383e6 0x26320fbc023100a 0x206c47f41f383e6 0x7dc4d3897f10be) (w 0xe640118809101a 0x9ac4bb81f312e6 0xd1c48f40239e86 0x7de2818d4a83e7))))))) (q (q (q (q (q (q (w 0x39d20fdc8071c0d 0x20440fa426b9006 0xd161d28d1283eb 0x337a1a3c8091a41) (w 0x19946d5435b8cca 0x21fe3c38d2c8ab7 0x2caa45bc7711ba9 0x200c6bb48f38f22)) (q (w 0x244e0ef8e3691ff 0x26d248fc7751cc1 0x1a0c44f49398766 0x30e06c80c2913f) (w 0x148a4b9c1af13a5 0x1e9459c45238ce2 0x25de3c88e4a8ce3 0x260a4bdc4e51479))) (q (q (w 0xc51f497f900e 0x26263bf8b3a9307 0x1fe24c6c78b1b9d 0x1e1c6a447f9837e) (w 0x26563c48e0a9323 0x394a4ccc73b1a81 0x202c634499d8066 0x269e4058dea9343)) (q (w 0x343a4d5c7631851 0x1db44db49b58efe 0x274e3b98dda936f 0x36fa518c7651b3d) (w 0x1e2c7314a3d8f12 0x2bbe3c38da8947f 0x21257cc80b1cb9 0xc92041c0830006)))) (q (q (q (w 0x399a042c3230516 0xccc49c4323873a 0x24e63338dc2864b 0x26224c1c0691305) (w 0x137c4c849898ec6 0x26761d8899c9323 0x2be257fc7891d05 0xcc7004af98ee6)) (q (w 0x19dc53e4b2b89a2 0x13f40c24b398cda 0x1db43114b8589f2 0x377a5d8c6170412) (w 0x1644914bc98026 0x3a440c3405980b6 0xf45de405b8f9a 0xcfc16383c10182))) (q (q (w 0x2f441b282610686 0xca4436884910c6 0xf0601182370f06 0xf04130829f067d) (w 0x8dc194884910c6 0xb3c4108260853f 0x8dc3c186670592 0x30441142c99272)) (q (w 0x188c1b2801f007a 0x2d2c4528aaf0686 0xca43b688431082 0x1e0c30b835d0262) (w 0x8c11b86670412 0xa7c00c8342803f 0xd74098832910c6 0x1e7c2a68738807b))))) (q (q (q (q (w 0x1bcc35a88230912 0x340c00d84bd09de 0xf445686230c42 0x7c13182610076) (w 0x214440e88791176 0x14241ae81310eda 0x1e0c11b86670c92 0x82419482c90c2e)) (q (w 0x6e01189390d3e 0x7e3d1854f0e71 0x1e842448bbb0e71 0x13bc443883110aa) (w 0x152c43d40c18046 0x1e8c00f87391032 0x1bcc150801b0182 0x188c31084bd09de))) (q (q (w 0x4c43b6803d115a 0x24e434f850906ba 0x1924131803b04c2 0x185c3c182370cce) (w 0x8341a1401b8046 0xee4028bb8803f 0x1f3201ec8091d31 0x13e43ce40c189f6)) (q (w 0xd0c7678622841b 0x1e2c6c1429f8eda 0x1e943c587588593 0x1afc20487cc859f) (w 0x12262eb80e28783 0x12f603282450505 0x13be005800301f1 0x152e3c485510afd)))) (q (q (q (w 0x50a2a6c0f31c91 0x293a2a7c10901d6 0x1ad668b8a810cea 0x1bce3be877f13e5) (w 0x310239ccda51cdd 0x1e1c32f879d8d4a 0x1cec1d684708f47 0x3d64306481d8e86)) (q (w 0x1e242eb857e9043 0x14dc2de860e9063 0x21e62158c5290ab 0x21ee1cc875f1bb1) (w 0x3c1a443c4391869 0x6040c182e10576 0x15da45dc1a51646 0x15da591c04b009e))) (q (q (w 0x31125ddc041008a 0x225dec78d094e 0xb225e5c5390a5e 0x1b143e342c9900a) (w 0x8c61c4bef9476 0x30de0118cb0986b 0x2062119c0230465 0x8c00048198046)) (q (w 0x207e011881e8003 0x2142411c0231045 0x8c42748518046 0xa260118288909f) (w 0xbf2444c0231111 0x8c34e42fd8046 0x1a762cc85ee8047 0x214261cc6811b31)))))) (q (q (q (q (q (w 0x20644174c419046 0x844411883c9033 0x2400789208423 0x1c4a417ca770026) (w 0x3be241ec6bd0a66 0x315a632c5c10b72 0x146477c4c5798a2 0x37447238c698b32)) (q (w 0x1dcc6be8ad909fe 0x24c448a89a707fe 0x1e2464049a79b8a 0x350a4d3c9a718df) (w 0x13fc4038e4718d2 0xffc3b98d7d15b2 0x179c77c4c6998de 0x32043c48bb90b32))) (q (q (w 0x35f456c84ff100e 0x3772637c3ff0ee6 0x249c1a987570666 0x31bc3ef87e118fe) (w 0xffc3b98d7d0572 0x31a421184270856 0x2492656c931122a 0x16d44948cb18b12)) (q (w 0x14c61d8058998f 0x1fec132861f1252 0x22c44598849114a 0x8dc49c8ce11172) (w 0x147449680bb0c2e 0x3be437285150a1e 0x2b4c1d78453198e 0x1d7c3378cad0702)))) (q (q (q (w 0x24ac63786d10efe 0x246c0fd82b3057e 0x24cc63484270846 0x35f427f86ab134e) (w 0x24c43b983ff15b2 0x15e202cc43d122a 0x269e2a987910236 0xd0a060c4f90181)) (q (w 0x3cbc72343438412 0xafc15e81869877 0x2fde0ff8bf698d3 0x59a637c3a71991) (w 0x5020b3c0d30b4a 0x2ba2656c1131776 0x331e0898b231776 0x1d2408a83ab06f1))) (q (q (w 0x741084cdb8eae 0x2d200ec33f0682 0x8460358d45011e 0x38ca66fc2230c71) (w 0xa542074ce18762 0xe945fa4cf38516 0x924259865a9a07 0x8fc5ee4d138f1a)) (q (w 0x30325eec375184e 0x2ac45a585b301ce 0x3cc1d38cc2981b 0x347e5ad87ec9a2f) (w 0x348627f84f50c15 0x2a5a694c2bf0139 0x2c7620e8363163a 0x34b63b783e11d89))))) (q (q (q (q (w 0x35063fe87f11431 0x290c6a2c58d14a5 0x29326a5cc331a93 0x1e246f34d538b1a) (w 0x1e3c2384d578012 0x35ce21389fc88e3 0x197c18f8c2d1751 0x129c3c686850d12)) (q (w 0x16044988dc71d5e 0xa442c68a4d0b22 0x139426f82970d4a 0x115422886a709d2) (w 0x371c3408eae9753 0x1a942c68581149a 0x1a9c27484e509be 0x1a9429e87129aef))) (q (q (w 0x16045354d838d46 0x367e2c4882e9b33 0x195a5d4cba914b9 0x323c7184da58cfe) (w 0x36ae08a837a9b53 0x354a6dbc58114b9 0x21f4089814700ce 0x29746db8dc70a9e)) (q (w 0x13a427284df1b52 0x354e226845508a2 0x44c6d4cdb714d5 0x9940298db9828e) (w 0x8dc1b088691036 0x19b41cc877b0652 0x36e26dfc41b1ae6 0xba46df89c700ca)))) (q (q (q (w 0x2ea4543845508a2 0x12da6dccd5313c6 0x4240a3857b00f6 0x1d0452e85811b8e) (w 0x137c35487c90e76 0x36fe35184e909ca 0x36fc54987f10f35 0x19a43b1877b0712)) (q (w 0xc545478d73150e 0x113422b845508a2 0x21f46a989e31752 0x3140a4444d9b72) (w 0x9940298d73828e 0x8dc5e888691036 0xe64336842713fa 0x36e443e844d138e))) (q (q (w 0x114420d82e90ef6 0x278c5d48a8708aa 0x44443e444d9aa6 0x175c6ab4451820e) (w 0x16042c48dc714ee 0x13a427284df14ba 0x2f42226c44d08ae 0x3f41af4455846e)) (q (w 0x164452e4457846e 0x13a42268ef91753 0x2972226c4df09ca 0x355e4178d538b12) (w 0x36e6526858d14b9 0x35cc0a3811310f9 0x370e3bd88529b7f 0x1aa43f287891b31)))))))) (q (q (q (q (q (q (q (w 0x11362268a5d0d4a 0x137c226880d1aad 0x992226c4e909ca 0xde2132c391046e) (w 0x18826abc3771cbe 0x1e1c3f24c239846 0x373e3b08a5c9b33 0x375631b8e9f0c69)) (q (w 0x4fa6ebc7871c8d 0x3cc43e4ddb81de 0xdcc7334ddd81d6 0x379e02582529bbf) (w 0x1ef2631c04b18c5 0x1a2418e47bd8756 0x29ac5268eaf0d0a 0x1a9414885810b1a))) (q (q (w 0x297422686a7052e 0x37be08a81469bd7 0x1a942a188090e25 0x3a423d4e078d46) (w 0x382e0eb814101de 0xa5c53f8b0f0c6d 0x2c3e35386a30536 0x1fb2716cb790af1)) (q (w 0x38c635286a90bae 0x2c3a71bc32f06ed 0x1882587ca7f0eea 0x36e2151c2a30552) (w 0x2ea449842a980f6 0xc82154c2a91c83 0x293453b8ed503ca 0x297424c858d0b12)))) (q (q (q (w 0x137c14b82911b7e 0xa0c10c8da9089a 0xaa45d489310766 0x360a154cb0f0c3a) (w 0x1e6c3348a8f1012 0x16342c48a4d14ee 0x278c3b1839714ba 0x1dec2268a150552)) (q (w 0x286a154cdeb150e 0x137e35286a90f12 0x396c3c5845106f5 0x27f44f18931065e) (w 0xe041c68397073e 0x286e26f8da888a3 0xaa43f787ff14ee 0xa0a154c44d142a))) (q (q (w 0x1052587c0710432 0xa441a9835701e2 0x1e42694ba98536 0x36a67708eaa9b07) (w 0x139408681150bdd 0x206402e44e589d2 0x1ffc6e7879a80bb 0x28543bd83230cda)) (q (w 0x29dc4e38deb150e 0xaa418d831d1c0e 0xaa614b8291089a 0x1dec19187ff0e65) (w 0x164c526868b14fe 0xa5c148825d063a 0x37ac543844d142a 0xdea274c2a90cc2))))) (q (q (q (q (w 0x1e2c19787e309ca 0xe7c4fe89e31262 0x1a94354838d072e 0x1a3c3998a7e89cb) (w 0x2a1c3bd86610d53 0x9dc27287ff1bd6 0x17c415484e9138e 0x2932272c44d142a)) (q (w 0x2932272c4e50b26 0x1dec2c984510d52 0x37ac5438a15102e 0xc743f785f10cc2) (w 0xa4415484e50e1e 0x21f2228c297089a 0x79407580f31dee 0xe341cf89fd1262))) (q (q (w 0x10544f1879b06a2 0xa6c148816b1356 0x2a1c3bd844d142a 0xa6e549875d1bd6) (w 0x278c49880f11839 0x213a272c397073e 0x1e6a107c20f1076 0xa6c4a981df09ca)) (q (w 0x1d743bd844d142a 0xa6e5498deb150e 0x13963cf85ab0f69 0x9cc53b86610535) (w 0x1dd45d4429b84ee 0x27f44f18931065e 0x28541c68397073e 0x1d7414d86930f36)))) (q (q (q (w 0x2a4c3bd827304ee 0x1c3c4028321063a 0x113414b82910fde 0xaa43308deb150e) (w 0x314a139c45114ee 0x286a14dc78b086e 0x9ce2288a7704e6 0x15da154c11506e9)) (q (w 0x45412d4451821e 0x1e40f2814718c6 0x20245918ac90642 0x1e2426f85d71c62) (w 0x1624535893114ee 0xa5c14885810b22 0x9ce1398deb089a 0x2972148c04f1dcd))) (q (q (w 0x12da139cdb904e6 0x1b544444297809e 0x2f644578cd0889b 0x43c4648e1289d3) (w 0x2bac19f45ab83a2 0x8243b6833e8d53 0x8243b686a88f3f 0x1ed61eb83408d53)) (q (w 0x206610584870c45 0x8e611c849d06b5 0x207a24ec53f0c15 0x110211ac84f046a) (w 0x1e24718483b85ee 0x24c61d28aa29113 0x27f24a9c80509bd 0x26244fe4a1b9ea6)))))) (q (q (q (q (q (w 0x23245dd887c9593 0x18e243ece41028e 0x280a261c4c90986 0x1df44d54ba98eba) (w 0x1d040ed8c1e983b 0x316455e887d1bba 0xe9c1978115134e 0x175c4a98e411e4a)) (q (w 0x137c40688890f12 0x1d743f78a1b10fb 0x222626f89531526 0x1e6c3bd8d77150d) (w 0x286e3ae8a2514fe 0x11c4543877b1a19 0x45455e8757075a 0x286c4e3875d0bae))) (q (q (w 0x390452e888913c6 0x203450a8809151e 0x254c54984df0fde 0x1fbc44489e31592) (w 0x21f44f1488989be 0x22241c6839713fa 0x29ac26f880d142a 0x293243eca771b6e)) (q (w 0x19a43358a8f1e7e 0x29dc13986a30d4a 0x2a3a139c87d0cc2 0x3abc4048a4d0cf2) (w 0x2a1c6db8a6b09be 0x29dc43e866104e6 0x2bba139c6a70d4a 0x354c13944df8bd6)))) (q (q (q (w 0x1a8e014849484e7 0x2142352c77f0e65 0x177c16446a7840e 0x21f64028d428593) (w 0x6a402482dd04ad 0x72c51784371113 0x24fc517893692a7 0x254e2ef8952938f)) (q (w 0x278e21b88090fd1 0x32224fec7731d99 0xf8419e4a158096 0x1e2c1bf4a1b8412) (w 0x243c4fe8934944b 0x25aa4fec9191252 0x3372526c9f51936 0xe9c1978b8103fe))) (q (q (w 0x14f42654a5d84e6 0x3ac4904a6b8d0a 0x2e047868c0104a2 0x29cc1d3832f14ba) (w 0x27bc64d896494bb 0x246402c893494ef 0x29fe03388d080b3 0x2a1e35b868b0e39)) (q (w 0x2a3e07883a716b1 0x3a22549c3a71701 0xbdc6a84ac98756 0xeac72a4b598ffa) (w 0x332e1398cca99a3 0xa726a8c2510cb5 0xdec210842503fe 0x369a6a9c27306f2))))) (q (q (q (q (w 0xe9c50040198032 0xcbc5494d77926a 0x36de3428e8c9b4f 0x3a1a175c2eb109d) (w 0x36e633f86d90c32 0x2c92668c78b19a1 0x26045ad4dbf83b6 0x373e5128273084e)) (q (w 0x98a175c2f105d5 0x213c17582c500ba 0x8cc13081f3103e 0xec41a8405d83e6) (w 0x12602482568467 0xb160d4851d0fd9 0x35b2175c5bf1b7d 0xdda40fc78b084e))) (q (q (w 0x2832427c20103fe 0x36626b6c807100a 0x1b646d24d998db2 0x1f9a6d2c7870c32) (w 0x192a6eec78b084e 0xeac6444deb846e 0x276c40789e49c0f 0x293652689289c63)) (q (w 0x18d2720c74d0c69 0x31242334e498cfe 0x392e13983b103ce 0x37da729c22f1b49) (w 0x1e1c01d86d90dca 0x392630c8e489cab 0x277c56589e50ee2 0x9cc2114acb93ba)))) (q (q (q (w 0xa76139829c8847 0x25fa5c5c2731715 0x9cc432497f84e6 0xfe613983f890cb) (w 0x2efa1fac27307e9 0x9cc5fd4bbf84e6 0x31461398c5097f7 0x2faa4c3c273130d)) (q (w 0x9cc6354beb84e6 0x2b961398ae498d7 0x2d6a5a4c2731691 0x9cc63d4b5b84e6) (w 0x33c61398cf098f7 0x34125e1c2731785 0x9cc6414d0584e6 0x33761398cdc9907))) (q (q (w 0xcaa613c273184d 0x9cc004432b84e6 0x34e61398d388013 0x3a643c273190d) (w 0x9cc009400f84e6 0x28de1398a368027 0x2bfa4c6c2731319 0x9cc6714aff84e6)) (q (w 0x274e13989d299c7 0x31226e8c2731ba1 0x9cc57c4c4984e6 0x362e1398d8a95f3) (w 0x222a4d0c2731341 0x9cc721488b84e6 0x2f861398be09c87 0x28fa6dec2731b79))))))) (q (q (q (q (q (q (w 0x9cc4494a3f84e6 0x39761398f089127 0x2c7a674c27319d1 0x9cc7814b1f84e6) (w 0x2f2e1398bca9cbf 0x2f2245dc2731175 0x9cc62b4bc984e6 0x347e1398d1e98af)) (q (w 0x2fda108c2730421 0x9cc61d4bf784e6 0x9ce1398bdc9877 0x267a5eec32d1199) (w 0x7fc4cd89a91b4a 0xe8c1d8891a9cc3 0x1e863d08bdc9cc7 0x2f7610282e904c1))) (q (q (w 0x1e2c2138c791aad 0x79c4a64c79865e 0x29344ed4e7383b2 0x39d60048944949b) (w 0x24da3e8c7750fa1 0x1bfa741c93f1936 0x381c46c4e8985ee 0x1dcc6f48d389d17)) (q (w 0x4c46c4d3987fe 0x208c3534e918012 0x4c00788de8d4f 0x202c53c4e998012) (w 0x1a1c7464e9f901a 0x11b41fd84229d1b 0x108c2334eaf88d6 0x3abc17f830917f6)))) (q (q (q (w 0x1ec3488ed49d5f 0x3b546a686089d7b 0x39d2762c6910a7a 0x108a73ac013001e) (w 0x3b36233846d0612 0x1a3410b86bb0c6d 0x76153801c9d9f 0x1a3410b86bb0c71)) (q (w 0x340ff8e8a854f 0x3a2e0088201000e 0xd544bf8331163d 0x1dcc1ff8de906a2) (w 0x24009888292ff 0x108c58f846a9dbb 0x3b3420183f31dcf 0x3bde0f383f3900e))) (q (q (w 0x2f0c781c4391ced 0x3c2630b86209e0f 0x342a785c4390539 0xda78cc74b0662) (w 0xf8c3df4f1b811a 0x33f63418cfc9e3b 0x23ba618c07b1861 0x7f41ab48ef8382)) (q (w 0x185c3114f238402 0x3c9e78881a88c47 0x37c48780e71231 0x3ca61cb8d0c81bf) (w 0x246a796c6911cd5 0x2b82797c39f071a 0x1892783c8031e0e 0x203475746258d5a))))) (q (q (q (q (w 0x2d6c1fa8b2e9e63 0x6d44764b2f886a 0x2a4e1228a929e67 0x3b341f884011dcd) (w 0x44459b43f1901a 0x3a40778920966f 0xc0c186829c9d9b 0x390e7458e429dcf)) (q (w 0x25060f381db1281 0x3a2e3ba821b1a05 0x10b6219842d0539 0x144c79ac5150fc5) (w 0x2d6c1394f3f8972 0x1c7416c8bc284e7 0x1af4299883d0f92 0x1b8438c4f438ee6))) (q (q (w 0x13cc1fb8bc31dce 0x1e9435e87c70f92 0x54445d4f478ee6 0x7fc5c0897c9177) (w 0x3d4474497d8402 0x2a4a7a6c90f01da 0x202454a4a93865e 0x1a4438d4f4f900a)) (q (w 0xcdc2384f518a7a 0x3b760078edc9eab 0xa72748c00f1d21 0xcbc2384f598842) (w 0x11c43aa8a2c9eb7 0xf5414e4f5d8d12 0x1a3c58f82869ebf 0x22ea672c21b19ca)))) (q (q (q (w 0x10947ac48bb820a 0x22ee00888ba9eb3 0x3d865e182d504f9 0xa725f0c81517c1) (w 0x24b25f8c42d17e2 0x156e11782470ab6 0x3cda5aacb551eb9 0x362c2344f5d83b6)) (q (w 0x18e40fb80369ec7 0x9f41578b5a9ecb 0x3da63c58f6786ee 0x3dae298848d0999) (w 0x69a1a7c34f1ec1 0x85c6014f619e22 0x1b7636e86569edb 0x54e14e884702a5))) (q (q (w 0x3dbe3488303050d 0xac27b8c5430c25 0x1b1414e4f73901e 0x300e601829c9eeb) (w 0x2cd2222c2fb0889 0x2cd603d8c310d22 0x2caa758c6891d61 0x12627bbc6890956)) (q (w 0x3de64028ebd1e8e 0x300a7bdc561186d 0xb4c5e1891f1946 0x1a3c48fc283050e) (w 0x3052601c21b00f6 0xfd41a84bf997f2 0x120426a4f7d81e2 0x86c5b6891e9eff)))))) (q (q (q (q (q (w 0x18dc0198f48923f 0x1a47584f498c76 0xcc4109829c9d63 0x4a7c0c35506a2) (w 0x1bea7c1c5b70b7a 0x1fb2283c6ff0a0e 0xb8c1fc4f858dd6 0x34166f28d049f0f)) (q (w 0x12ba6f2cb7515ad 0x1e1c01d4f899582 0x122c31c4f8b8dca 0x10c47734f8d8d72) (w 0x100437088649f1f 0x16ec73a4f9198a2 0x157c3dc4f938b6a 0x142c25c455f8682))) (q (q (w 0x1fb27cac4d109aa 0x18e27cbc1a91e22 0x3e66347821d091e 0x18ea00ecb4b0039) (w 0x11ea7cdc73b0e8e 0xb4c12d4f9d98b2 0x3e863418eea9f3f 0x14f46188b8b1d79)) (q (w 0x10ce219837e9f47 0x1c727d2c5370c25 0x7841f84fa78a66 0x764628846c87e3) (w 0x310611d8c409f53 0x39e419a879d0c7d 0x1e763478ca48c7f 0x329618583010539)))) (q (q (q (w 0x2c527d5c6891dd5 0x1f1a58ac5bf07f2 0x1dc4361848b1c82 0x16d42dd8e909c83) (w 0x21245ba801a9d23 0x82431088ad1146 0x108a7d6c3290c2e 0x3ec63f38faf83f6)) (q (w 0x350a7d9c70719c5 0x3ed63d287e50a32 0x3ede1bb882d1aad 0x26da7dcc2df06e9) (w 0x108a4dbc33d16de 0x2e7c58584670566 0x1bb25b7c40503b2 0x12642674b9f85be))) (q (q (w 0x9ac35f8b5a899f 0x123c112863a9f77 0x2f24294871c9f7b 0x18d43d38d8b0916) (w 0x2aa471f4bc98c6e 0x22dc3a68bc89553 0x2f2635b877102f2 0x29c26ebc6e71bad)) (q (w 0x2db271fca790cde 0x195a5b6c98b00f6 0x19dc4954fbf8dce 0x279433d89ae9f83) (w 0x270c33d8a889f87 0x123c10e8cfc9f8b 0x22d440c801a99fb 0x219c43488a51036))))) (q (q (q (q (w 0xca410486170ed6 0x3f2616c86ec9f8f 0x2260b78089186d 0x33c420184231bad) (w 0x2f263458bc8986f 0x2262543c53d150d 0x375e0098009001e 0x2a06540866914f9)) (q (w 0x3a0245bc8b71b15 0x2fdc7df4e818712 0x2f327dfc787053a 0x1af438e4bcd8916) (w 0x1a47bb4fcb8a66 0x3f3635f829c9eef 0x1d0439e815b0b4d 0x3a3e36d8e8e9f9f))) (q (q (w 0x33a27e3cfc708a9 0x10361fc840d0dc2 0x2532784c6671e11 0xab431b4fd18372) (w 0x10c47854dd59baa 0x396633f8e589e17 0xc727e9c6ed180d 0x3f5605f80b705ae)) (q (w 0x28ea7bac7a91ee9 0x76c3094fd789ea 0x1f2c7ba87cc9fb3 0x3ed47e94f7587f2) (w 0x3f6e1e2840e9fa7 0x10ca7ebcfd70f8d 0xca46964433849a 0x3f7e2df8f749fbb)))) (q (q (q (w 0x11327f0c6e718b9 0x3c9c1b3444d8da6 0x18ea793c437021a 0x1cc24781410062) (w 0x10ce3c784329fc7 0x155a7f2c5a302d1 0x3a22069c0d30b4a 0x34c1ea4e89918e)) (q (w 0x34a25ebc33517ae 0x17842a54d298a06 0x30e63c68c388a97 0x2cda68bc32f1a2d) (w 0xe947ad4b37875a 0x3e363458f8c9eb7 0x28aa25ec3ad0979 0x199c5d84a2b900a))) (q (q (w 0x221e2f688869763 0x21e2244c8090911 0x203c5d64879901a 0x2c3e1d98b0e975b) (w 0x2d62175c80f05d5 0x79424e4b598cf6 0x25fe1d7897e9fcf 0x2a1a7dec7751f79)) (q (w 0x1d8c7404a87901e 0x37063c78dc09d03 0x2bfa747c6851d1d 0xa840114aff8bd6) (w 0xa863ae8dd88047 0x99200fc76d003d 0x1e2c68f42658cda 0x37663c88e2c9a3f))))))))) (q (q (q (q (q (q (q (q (w 0x11521c7c38f08ad 0x1ec456544558f06 0x2b2e3c18dea88af 0x339240cc76b1031) (w 0x1d943124ce5875e 0x54e1fa81528c4b 0x3aba6f5c3af1e61 0x7845f04e2d875e)) (q (w 0x390e1ae8e4297c3 0x3052757c7691e39 0x200c7a34c158eca 0x300e1d98c029e3b) (w 0x1032798cde91f01 0x1dc47ba440d9006 0x3dd63b88fde9e8f 0x3032108c0070421))) (q (q (w 0x17642d54c0d8ed2 0x392e4068e4a8b57 0x31e278cc32f1e31 0xe945974c798746) (w 0x2dbe4038b6e965f 0x13a2226c69f0899 0xd341a744e98cce 0xd3e03d8ec4869b)) (q (w 0x6a762c6671f59 0x202c7c8401b8412 0xf4e1ca83d29f03 0x390a22ac38508a9) (w 0x78c1084e438756 0x30361f68c0c8423 0x3b1245dc0e91175 0xe1400d4ec58eda)))) (q (q (q (w 0x3e062028f808037 0x389a59fc877167d 0x1c8c4594e2783a2 0x1ea47e647238d56) (w 0x1c6a7c8c7cb0f9a 0x3042371c5290dc6 0x1152748ca2b1d22 0x206c00d4aeb95d6)) (q (w 0x2d2c3da4fad96ea 0x3f36437843e8f6b 0x3f7e1af8de31595 0xdfa7f4c4f90f8d) (w 0x1fa27f5c7450ea2 0x3e3e36f8b871f1e 0x2e3c25c804d04e5 0x1ec29e8c310656))) (q (q (w 0xcae3c58a2b100a 0x2fc257ac68b15e9 0x2265ec42d197a 0x3c1a7f6c5310a4e) (w 0x359c5854f078bbe 0x3de47c48ebc9acf 0x3e2627d84d49ef3 0x13327f7c1550349)) (q (w 0x3fce0a48ff19a9a 0xcaa7fac5db0b95 0x300c7bc432b8d22 0x70c4874f798766) (w 0x1b4449c4ff7837e 0x17b421c8f849ff3 0xb542cc87e89f0b 0x1a2c7a187150b8a))))) (q (q (q (q (w 0x1b8447f82b10d6e 0x200c3d281791786 0x3fee035814091ff 0x2752307c1cb0c1d) (w 0x10ea7fec94701ce 0x33cc7e98fff878a 0x79c1d88d38a003 0x3cc65e18f309a73)) (q (w 0x2ce44e086651385 0x245c336892ca007 0x3f067e08916a00b 0x401e334866d1391) (w 0x402625f84f10929 0x14f45e186e10e25 0x1e9440188ff02f2 0x174c30648ff8d6e))) (q (q (w 0x19944ef500b8b6a 0xeb4139500d93ba 0x2c5e58b8a72a01f 0x2462808c1d11f45) (w 0xf146a15013873e 0x3cc63b98f30a02b 0x405e49586651259 0x1dcc5e18d610539)) (q (w 0x266c332899e9ac3 0x19d43328a489337 0x291c3358a7ca033 0x4c4b14a47a032) (w 0x80c36c8cb2a033 0x40447bc4cb383fe 0x2423f4f79901e 0x2a02808c00f0026)))) (q (q (q (w 0x1cfc3e54a819a36 0xcd47df4d1b8e9a 0x91c5ad8e790eaa 0x404e1cb90129f7f) (w 0x406e3fe87ff14f1 0x40764f2866913bd 0xdda80fc5d11bed 0x1f146b0823f1e76)) (q (w 0x18e47cd82030f86 0xcbc10d87710c76 0x1f0e7458409074a 0x1f1652786691491) (w 0x8245a588a5136d 0x20fc01c823c936f 0xf641ef82cb0512 0x8f6297860a8073))) (q (q (w 0x22821ecc76313ad 0xf7e0088007001a 0x20fe10081ff06f5 0x5540cf8bcb016d) (w 0x29e05381a8833f 0x3cee2da85bb1b61 0x1604810c5871249 0x409616a829ca047)) (q (w 0x28b2813c5bf1291 0x67a516c47f08f6 0x21420cfc08d0396 0xd0a428c3db07d2) (w 0x56400943438eda 0x10362068b4ea053 0x17be26c84dd0bdd 0x3d561d681071ea9)))))) (q (q (q (q (q (w 0x12c432f851d00a1 0x13c4287800ea057 0x3640728822a05b 0x1dc472c482390a2) (w 0x40be0ed894890a3 0x2ae2818c3290f3d 0x39400f46a98d52 0x13a43788c22803f)) (q (w 0x2ae630b82090eda 0x22d41a180e50035 0x219c4348b4b1036 0x2e72072c3850652) (w 0x11925cec3b500f6 0x1192819c315076a 0x224281ac315075e 0x108c61d48918862))) (q (q (w 0xabc38c4c3b8806 0xe1473350378d7e 0xa2c147843aa073 0x1e9421c8e5ca077) (w 0x218c00c8342a07b 0x3b1478488ad1092 0xca43b686670412 0x23543cf4019846e)) (q (w 0xac23b6c3290032 0x1bdc55c42b18f4e 0x3a8a37bc2370032 0x33c47c848d58ba2) (w 0x3b163688e469573 0x24723e2cf050f89 0x149c3044b8d971a 0x2abc1eb8fcc9e0b)))) (q (q (q (w 0x3e46275847c9e13 0x36c45ad85d119e9 0x1f2c60c86bd057a 0x28ac79d87a5131e) (w 0x176c7c54fcd8f16 0x40fe29b8db09f17 0x3582354c3290d51 0x17446d843c18782)) (q (w 0x3bde1da8ef69ac3 0x1bda54ec5811539 0x3bba37bc6732072 0x3cec0f38c6d1ac2) (w 0x1fbc81081e71fea 0x40e62c08a9d1866 0x259c1f0841d0d51 0x1fbc1758b831292))) (q (q (w 0x297c29e8ddf1376 0x160481c8a090ffa 0x16048108a9d1866 0xbbc35982aa8d53) (w 0xa24045820b07ca 0x1b5c45f84d70002 0x53c0a5814d05a2 0xd6c2b3818f0322)) (q (w 0x20e411c89390a12 0x219c434886b116a 0x40c0d78237180a 0x3d0c6b04001883a) (w 0x263c3428f8b1d46 0x22444e9408b8f4a 0x177c7838f031e76 0x22c52c800112ce))))) (q (q (q (q (w 0x1aa44eb8b3d1292 0x1fbc3fe8a5f0f4a 0x30cc4c78a5b143e 0x282454e8ddf1376) (w 0x62c08a572072 0x2892045caeb0ed9 0x13a46ab822f026e 0x255c38c86d10fc2)) (q (w 0xbd435e87cd19e6 0x7942e889031b62 0x26ec1758b250c12 0x1d0c29e8a091bbe) (w 0x3cec7e688350ee6 0x4084320878b1456 0x1ff452f877d1866 0x44f890391412))) (q (q (w 0x160452b87ef153a 0x5365f48b5a8297 0x2964342826b0db2 0x1ff452f853d0296) (w 0x2a74619898f0fde 0x44f890391412 0x1b7c79d40018b02 0x14f434587130297)) (q (w 0x1ff452f8acd1822 0x53e30e87ef0f62 0x160481c8a090002 0x1f9a000ca9d1866) (w 0x36c455c85d10e76 0x2eb45c386e11e76 0x263c18a8b211ea2 0x1a4429e8b8f0f4a)))) (q (q (q (w 0xd1c2e88008831f 0x14f475e84990c12 0x25cc4b34191a042 0xf1462989490417) (w 0xba4773873b07f2 0x2eb460c87cd0dc2 0x263c0c886bd107a 0x63c50486910f4a)) (q (w 0x1fbc6198a9d0002 0xba410541918b02 0x409c2ed8b871f1e 0x1a444c781911e76) (w 0x2a74000818f1412 0x63e2c087ef1866 0x161c49283ad0655 0x263c2b2818f13e2))) (q (q (w 0x46198a9d0b02 0x3f347bc9020831f 0x15940c789d7106a 0x2a74619898f0fde) (w 0x40820c7c5810002 0x1ff40c8ca091dee 0x2a744c7818f14be 0x3e8a0c7c5810002)) (q (w 0x53c0c8420b83ce 0x2a740008c33031e 0x1c62000c581131e 0x37a44bc418f85d2) (w 0x8e65ac8a8c8323 0x2262144c68109a9 0x2e744c542d180d6 0x29dc4ea42eb83fe))))))) (q (q (q (q (q (q (w 0xcae2958e9485df 0x24ca1f2c68f123d 0x283a26bc92d0cd2 0x2752295ca110cca) (w 0x28422b3c9df0cd6 0x3bfa354ca170cd2 0xdfa359c805207a 0xf8479e46d7823a)) (q (w 0x14a429980088edb 0x12760ef849c9073 0x380a435c5db203d 0x2fb2448c74b0eaa) (w 0x94436b48bf8842 0xe943c78e368daf 0x1454376491f848e 0x15fc16f865312e7))) (q (q (w 0x1f9c3f4874f1fd6 0x305c13e49d38f16 0x23410c8f7d0602 0xecc03b81d7000e) (w 0x287e08a8b068603 0x1e44626874f1921 0xe947b4835094ef 0x2ae619782470432)) (q (w 0x2b3625386890cb5 0x292a575c59114b5 0x16242c68a751e42 0x2a14575892f14b6) (w 0x296a542ca6913f6 0x1ff43b64b3d8b12 0x21dc1cb8951151a 0x22e44f081db1d7a)))) (q (q (q (w 0x3c3446484af1496 0x22043bd858d0c9a 0x8bc4b7841b18c2 0x2ffc1bc8c2718b2) (w 0x1a8434f89a31bb2 0x126c4d386410f22 0x1d042eb8a5b1e4a 0x1d3c6268a130eae)) (q (w 0x2a42257c11519b2 0x20243fa86090b76 0x2411c879b0a6e 0x2c4c56388c11102) (w 0x16343228a4b16ea 0x2714336877b0ec2 0x313450984af0702 0x3ae424d8a5b0e9e))) (q (q (w 0x1a7c08a8f2519b2 0x175c4d387910d42 0x2bac497423993f6 0x29a459e8a750472) (w 0x1a445d54239950a 0x1b6c67744af80ea 0x19363a085748c8b 0x8d234fce0508f1)) (q (w 0x177411e42358462 0x177608a837e847b 0x1a8635686730df5 0x195c32a804f04a5) (w 0x21de40289948df7 0x3341e4817302c1 0x5c401b48818326 0x11ec14782bf0572))))) (q (q (q (q (w 0x3b8436584bf098e 0x1f3439d87710aea 0x3340c988810f96 0x25462cb89249183) (w 0x18340e8896f9482 0x3ef44eb49a38b6a 0x1d1c26289ab1fae 0x15dc3bd86690e76)) (q (w 0x64c2738a591d72 0x2c445de87fd02ba 0x28245298a5f16f6 0x74481187a7131e) (w 0x268c29e860d03aa 0x249a4d1c5b50c12 0x89427349c58b22 0x131475c8f9b03fa))) (q (q (w 0x27145888577097e 0x744811853d1fae 0x64c0ae86091346 0x7540e5815f081e) (w 0x1f2c3e382bd0c1a 0xa724f0c7a70b6a 0xa5c25b82e7001a 0x138c75c85770f1a)) (q (w 0x151438687031a96 0x64c0cb819513c2 0x74c26e84e302be 0x1f2c15e86090c1a) (w 0x57e3d385b50f8e 0x2dec2d389930d65 0x74481187a702be 0x27120afc5b50c1a)))) (q (q (q (w 0x1d042d381930af2 0x408c4d1815f0e76 0x16d430687a703a2 0x27144608eb882bf) (w 0x5cc3e686cb051a 0x28ec39d87410b4e 0x64e3d3858109ba 0x1f2c0b98b7b1389)) (q (w 0x16043d381930ee2 0x182429f81eb0a7a 0x57c2da860d087a 0x230414c81608327) (w 0xd2c0a24195819a 0xf2431d8171081e 0x131c3e58fd717de 0x1cec3a384bf098a))) (q (q (w 0x2dec0ca85790aee 0x57c3d384dd0aa2 0x18340ed86090a7a 0x35944de41958b6a) (w 0x103c19281979bbe 0x3f5c5f783c902c2 0x10f439d87790f96 0x13420e9ca6d0ffa)) (q (w 0x18a465384b9027a 0x103c30c86270c56 0x1f1c7eb8bef0eb2 0x1e9c26e84e30f96) (w 0x26f440e8a66852f 0x26ac5ae89f30ef6 0x19bc07383e11312 0x1dc43b98a6513b2)))))) (q (q (q (q (q (w 0xa5a25fc7fd0b02 0x5c40b083330016 0x1f2c5f783c9081e 0xa5e2d287a709ba) (w 0x5843e6828f0d95 0x1dc425f80cd1102 0x1e9c26e81d3052e 0x10f43b081ab0b6a)) (q (w 0x160453681db1296 0x19ec41541d38a7a 0x300c6ef89bd0892 0xf5c3559015081e) (w 0x1f2c3e38fd717de 0x74c2d387490e82 0x264c53682fb0ffa 0x10f40c981db032a))) (q (q (w 0x18340d587a709ba 0x14f42c0815f0a42 0x2d8a0c9c5b50c12 0x18342f88eef032a) (w 0x16044e241d38b6a 0xe6c1c4891a852f 0x24641c989cc897f 0x2ef44ca44c7897e)) (q (w 0x64c0e982970c4f 0x182429e858109c6 0x189c48241938b6a 0x138c29e853f0326) (w 0x64e2c085b50c12 0x5842bb800b096d 0x12da0e9c3c91102 0x1cec6d446279dc2)))) (q (q (q (w 0x3a8c0e9c1d30f96 0x76c0af855116f6 0x182430681e50a8a 0x13742da87a709c6) (w 0x18a60c98d4b0326 0x19646e081ff0539 0x15d47708125096e 0x1afc38587031d72)) (q (w 0x346c3e587cd0e76 0x15445bd815b02e6 0x57c304860d09c6 0x5662da87a702b2) (w 0x18ae2c8858d1245 0x1c0c232836d0cad 0x1f34210870d0e16 0x220409281611a36))) (q (q (w 0x1e3475c8ee1019a 0x138c2a88b7b03a6 0x7840af86090f4e 0x18aa210c5b50c1a) (w 0x7aa0c9c1930c52 0x1dc436585430842 0x5843e587cd051e 0x1e3475c80cd1102)) (q (w 0x1e9c26e84e303a6 0x57c2da86090c1a 0x1512210cb7b0aa2 0x138c21081df02b2) (w 0x16d4304860d09ba 0x74c751854482b3 0x2dec0ac81db03ca 0x1e9c26e84e30aa2))))) (q (q (q (q (w 0x57c2da860d0c12 0xf240b841599a96 0x21d433d8e8882e3 0x300c0e9c4491376) (w 0x282420782fb029e 0x6ac1c0845b03d6 0x103e1eb898f1206 0x53c0e9cddf03a5)) (q (w 0x7ac5048ec905f6 0x27c20a7c9030356 0x161c4c48a53134e 0x18a68118a528843) (w 0x10843348a59177a 0x294a210c92513ae 0x3bbc210800119b2 0x584207814f1662))) (q (q (w 0x22041e4817302e2 0x57c290860d0b4e 0x3f5c0c9853f14be 0x56429e84dd17de) (w 0x1aac3e583d70c12 0x53e3d385b50f8e 0x74a0b8cfdb1a85 0x2d8417d81711806)) (q (w 0x48108eef03b6 0x53c3a4855114a6 0x3f5c5f783d70d56 0x1e9c26e87cb0f8e) (w 0x148430681ab0be2 0x14fc52f898f1206 0x16d430481590a7a 0x26ac5b0414f8326)))) (q (q (q (w 0x294c3be80012042 0x18342f888811d72 0x1d042d388350e76 0x14f43b88d190f4e) (w 0x16d43048159029e 0x307452941718326 0x3bbc5b081950ffa 0x20d452f860d0be2)) (q (w 0x53c29e87711a32 0x64c2da860902b2 0x33475c8a5282e7 0x1f9a0b0c1610b0e) (w 0x1ff437f88cb167e 0x5840f08a0905f6 0xa3c0b989250736 0x5c43e686ab0d96))) (q (q (w 0x1dc441a85a71a32 0x297c0a7873b0e82 0x56429e853f1206 0x6ac290815f0326) (w 0x1e9c26e860d0c12 0x1d0472e414f8b6a 0x7040d988f082b3 0x257c0d888fa82bf)) (q (w 0x13c1bf416182be 0x5ce20187cc82e3 0x64e4eb858113b1 0x22820cac5d11bb9) (w 0x74e4c981b18b02 0xf260088007001a 0x294a207c4a10ae9 0x3c12210d0211d82)))))))) (q (q (q (q (q (q (q (w 0x120c6c946598baa 0x160476089c48d67 0x175420744218842 0x269c702847c881f) (w 0x149c250840f1c22 0x172a365c5d50f22 0x36f4535470b8baa 0x246fb8e9908f2)) (q (w 0x390a386c00f0026 0x2992210c42103ce 0x3c5a3a4c9bd0cee 0x16046d847798f22) (w 0x1fc0a447a79b8e 0x1d4c32f481d81f2 0x15d2415c78d0aea 0x1e2401d48358ea6))) (q (q (w 0x1844460c50f1103 0x207400488cb8baa 0x204c54c81130212 0x16d42df85bb03ce) (w 0x142c00784b6903b 0x1d046da86ec9347 0x108c214844b0a1e 0x1e246aa88810aea)) (q (w 0x204c30889a31026 0x20742da85bb03ce 0x11f4648444b8bae 0x4c004881d88f6) (w 0x1e342da85bb001e 0x3bc42258f8b0896 0x3bc2225c81303ce 0x15d24d1c81303ce)))) (q (q (q (w 0x26ae23d847d0f12 0x2f2c007801309d6 0x16d42dd852f0bee 0x27ee2eb861093c3) (w 0x13aa525c81303ce 0x17dc4f0844b1182 0x292c4d185b50b76 0xffc0c889868897)) (q (w 0xcec3b98d390762 0x112e40981e70896 0x53a2fbc73b159d 0x16ec77848c18b9e) (w 0x3bda4c3c1e71026 0x204c460898709d6 0x1cec326444b8896 0x79c465844a8c9b))) (q (q (w 0x1e24648444b9026 0x3c23e8dbd1197 0x1c2c27580090026 0x79c460844b18da) (w 0x1d841ec444b9026 0x1d163a28d4687b3 0x1c863dd87210f7d 0x1eee37284ad1d0d)) (q (w 0x1efe2a08313017d 0x11ec07785d703e1 0x25dc6e58dd9033a 0xcdc5bc89d11d92) (w 0xcd458f8ca506ea 0x31cc08a879106f6 0x164c5064987875a 0x1dec79449a3940e))))) (q (q (q (q (w 0x2a6c5398a7913b6 0x11ec25983d91346 0x6742eb81f101de 0x51c4bb81451bb2) (w 0x9e419b832f0cc2 0xdd458f8ee7194a 0x1e441bd833518e6 0x6764c38115075a)) (q (w 0x68413cc51b015d 0x2d240ce84bc8343 0xdd43c8837b066a 0x3baa28dc3ad022a) (w 0x12dc23d819d00e2 0x2d2419b8c730a26 0x1e441bd833506ea 0x146c4c38115075a))) (q (q (w 0x3a6c1368378833b 0x10b63c8842d0242 0x146e3c485d710f9 0x1cc478810511e9) (w 0x414168487d80f2 0x394443e89651202 0x3692168c1490286 0x2f8243ecdb9009e)) (q (w 0x2dfc6eb49878756 0x1d5c2ba49a39182 0x11f42ba49e18e96 0x1ca43cd4a4b88f6) (w 0x1e6a394c75f114e 0x23843af87b70e4e 0x10ec28d4a858e52 0x2abc38f879a951b)))) (q (q (q (w 0xcd46c5471f90de 0x78462884669523 0x2b3e06281269533 0xa0c25e80711459) (w 0x12f67aa83ad048e 0x196a516c58114a9 0x129c575c1ff0406 0x39d2588c9930f1a)) (q (w 0x1a7a58fc5e70bc2 0x1e3464f84cb0522 0x16dc275469f894e 0x215463a860d1663) (w 0x80c0ff8ca8967b 0xf8c3fb8440967f 0x214635b885096b3 0x31ca5b1c3a718e5))) (q (q (w 0x31cc46c4b7f875a 0x2e762c6898e971f 0x4400680071132 0x2cc62de8b3097c3) (w 0x441c0838d171d 0x23625c7c00d000e 0x175c4404bed8efe 0x183427984ea9103)) (q (w 0x20140f288c10c22 0x300e2c083de97df 0x146c4cb4c059622 0x4543f08576982f) (w 0x8047a988d90bba 0x6c446b8b8f03fe 0x340038011119e 0x22144d4875f0ffa)))))) (q (q (q (q (q (w 0x129c33086810d0a 0x6c446b8b110f1a 0x340038011119e 0x2cfa60ccbe1133e) (w 0x2f8460c81d3094e 0x340038011133e 0x59c5f781a2967f 0x15dc4408abf0a2a)) (q (w 0x2a3408785d903a2 0x59e00682990526 0x59c2ecc589132d 0x59e14c828d082a) (w 0x2e3c3bd866d1405 0x4400388d7151b 0x59c20589ad001a 0xd641ab83b31106))) (q (q (w 0x235c59f81fd0402 0x300c1ef8761119e 0x340038979122a 0x3adc4c54be18022) (w 0x1ff42c6899711a6 0x1dec3cd87ef0ffe 0xf7c3b088d7171e 0x1c00888cf167e)) (q (w 0x59c0c8813b001a 0x3400383df11ae 0x59e4bc80f10022 0x19b44ba83b316d9) (w 0x26d25b6c6610cd6 0x1dcc4d68bef8fea 0xf7c3b088cf02ce 0x236459f897916da)))) (q (q (q (w 0x59e008800d000e 0x2f843b98a031359 0x235c5c7877b02ce 0x340038011119e) (w 0x2db460183df0ec2 0x2d8c48a8b3f12f2 0x300c46b891512f2 0x59e0068011000e)) (q (w 0x1c5bf8a8d1105 0x18f2546c011001a 0x179c2754b638d86 0x2dfe2f3857696db) (w 0x1d0473d4be18942 0x336443b85bb100a 0x1e942c489970bae 0x1d8454689ad0c82))) (q (q (w 0x2f8459f88cf07be 0x4400388d7022a 0x3ad42754a8d801a 0x4543c88be1151a) (w 0x34008800711ae 0x2db62f08b6c951b 0x2f863d2880302f1 0x2a3460cc58d1131)) (q (w 0xf7c00680070022 0x1ffc60b89ac951b 0x1dec3cd8c178fea 0x4400388d7171e) (w 0x30763368761001a 0x71c4cb8b3d11a5 0x24ec3f787ff0ffa 0x219c5a58d2d0f36))))) (q (q (q (q (w 0x106c21d84550bd6 0xa4c441866d183a 0x2e3c59f877b0532 0xf7c3b088cf11ae) (w 0x1c54688d90652 0x225a59ec011001a 0x3e42ec88978b7a 0x442bb84b71e6e)) (q (w 0xcec320800d000e 0x2cf41ef8b3f09b2 0xa6421d85eb021e 0x235c1498167151a) (w 0x3400380111806 0x7442ec4b3d922a 0xa64149843b167a 0x24546018a8d07be))) (q (q (w 0x262c7c688d2967b 0x4433586691336 0x19040fe800d000e 0x1dec59e8c170f36) (w 0x233c46b8b8f167e 0x245460183df0ec2 0x266e008800d000e 0x1e2428b851d1e95)) (q (w 0x2cf475c84ea967b 0x2e5c3c48b6d0352 0x106c20e81ab12b2 0x235c5c784410892) (w 0x2db60068011000e 0xeda59ecb3d0351 0xa0260bc1431e6e 0x1984336897500f6)))) (q (q (q (w 0x7f42c6898b1312 0x2db417483df03fe 0x59c54688d91336 0x444678b3f1806) (w 0x2db648a800d000e 0x3d7407d8e1b172d 0x16244c58975132e 0x24ec06b866b0cda)) (q (w 0x2d2c6968e810f36 0x2db44378871155e 0x235c5c78b3f0ef6 0xca41ef8761119e) (w 0x24546018a8d11b2 0x59c008800d000e 0x230451584ea951b 0x26b44cb88d30f12))) (q (q (w 0x1fbc3fa87ff0ffa 0x2db600680070022 0x2e3e27588051181 0x76c5c788051041) (w 0x26b449d85d90b7e 0x2db454683e307c2 0x235c1ef81671336 0x1c00888cf1806)) (q (w 0x2cf20b3c915001a 0x12dc2bf43df8bd2 0x17a62c488a08bb3 0x24ee00680070022) (w 0x1bb4275859d0fc5 0x2e744c58e710e16 0x175c306861109e6 0x245414981e7101a))))))) (q (q (q (q (q (w 0x265a4cdc78902ce 0x74c320899b1276 0x74e00680070022 0x25e41ff87730321) (w 0x2a363f9879a9337 0x30824fdc80d13f5 0x31ca59ec20303fa 0xe2455b4b6d8756)) (q (w 0x25e41d8899a956f 0x2e763408c04971f 0xca442c8fad10bd 0x30760ea8c70980b) (w 0x263a610c0f706b1 0x31ce0b38c718b22 0x2e3c6104ca9887a 0x8046548981189e))) (q (q (w 0x1ec419d829303fa 0x80600880070ee6 0xa4e48a81e715c5 0xa4c2e4853113f5) (w 0x267c2c6898b177a 0x31c448a81d303ce 0xa6420a893b132e 0x806100898f051a)) (q (w 0x1d0439d84a71921 0x267c0c8898f1832 0x4448a81d30762 0x64619d800d000e) (w 0x644149c5911141 0x235c100893b132e 0x3400880071806 0x484517419198e6)))) (q (q (q (w 0x1ab42418a848403 0x1e3456642998fe2 0x19ec4cf898b12ea 0x80c0ff86690cf2) (w 0xec40788df0950b 0x31c40fe891502ce 0x2fb443d41918322 0x129c441888514ee)) (q (w 0x80c0ff8acd173a 0x6444a2893b132e 0x1c60188d70f12 0x26b460c800d0022) (w 0x21ee0068011000e 0x112c442c59111d1 0xe6e1cd879a95c7 0x21ec46f81d30ef6))) (q (q (w 0x235c5428ae30ec6 0x265c0c889451806 0x44003800d1276 0x265c57189ad0fe2) (w 0x1c60188d71276 0x59a0c8c00d0022 0x6464c781910b22 0x2dca43dc1211979)) (q (w 0x6444d5493b821e 0x136c2708d9f0bae 0x2a16450819109ce 0x2b8e19483e31bf1) (w 0x371a5b9c5eb1495 0x13845ceca850362 0x2fb60c884e709b6 0x197c32a82470d35))))) (q (q (q (w 0x313e2ea8ee09843 0x1052638c5cf1dc1 0x32461e2828b0852 0x32a61d2824504f9) (w 0x2efa65ec805029d 0x28546424cef9c5e 0x2ae250ac32f0746 0x44446b80f300e2)) (q (w 0x299c55ccf5b1eaa 0x2ae2679c9930ef6 0x12147bd4ab99326 0x187c48286d30daa) (w 0x2dd445381e50c8e 0x236c4708149106e 0x1ab43908a9f11ce 0x185c3af8a2314d2))) (q (q (w 0x187e52985b30cca 0x2a7c61888091e7d 0x1634521861f14da 0x8bc11f8f7d1296) (w 0xf5c7b4873d0fea 0x294c1a8835714de 0xc10c80711cb6 0x33cc19783811326)) (w 0x299464d89690f16 0x276455c8a671466 0x249c1c689f3072e 0x30fc323073e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979599447),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,32644797613768524266119209),(13,7261835529744121302002566739337220),(14,312048138983750226415136510217153922166210054813007878),(15,93091014604860055328366597),(17,37480832969660160073408558),(28,2150187977402460415754767190777865),(29,1139545961628704990),(30,8892344075504718184593),(31,138547122937940),(36,1035923583082487951),(44,869278299288141848),(45,5192923328738667914020240177209492),(46,221503179748899274914430253670477879878238814957780996),(65,900812294652559497),(66,1080969475564830864),(68,3166850113202627106908418604445470220431294481),(69,348491185633614231336631429102933100634153),(79,66800826099900788803485832),(83,67103020796430335752716433),(94,72846082459332233862955144),(96,1153060606586691772),(97,124824616379946375282081811),(105,14363025563),(111,810733705034899477),(113,9445818456959444263057),(114,93997782959210404992327709),(133,6789122482486937452679),(152,1491011),(165,9335138000213970231380),(166,633898146676441610717452755106),(167,1153060607929073883),(169,6678505075586893078685),(172,633901773896568270827745034402),(175,711647910324084761),(176,864777999537676313),(179,12886237208),(184,74356280566225577106915463),(185,9445872506202152771757),(186,8302034753246813479069),(188,9445872513900143747260),(190,1035950524204638342),(197,703177749932507118923143110676),(199,9445818464107209818161),(200,1335409),(201,14362771508),(202,9445858989355889598647),(203,557137701408453040763137040470),(206,552186244626712286309482021017),(207,557121078272726585324201902213),(208,1004407731942195343),(209,549707643026093256057979797638),(216,80273342496855),(222,871548476862227120910103715857),(233,10939588632),(249,548888),(250,1139543210634780829),(251,138554573168781),(252,4722897971404933488696),(253,139103590424749),(256,968374537145335967),(261,77380144799400225215422617),(262,121509458256037),(263,262460819671553603842240454660),(264,58337533764408135539343493),(275,810742502202318980),(276,1026915284316102788),(277,1026919682362613892),(278,1026919682631049348),(281,7121289988698641997972),(282,2150098843603716459575852614696964),(284,7181353014),(286,8302025738897511932049),(297,819750800968704134),(298,1035927981531660455),(299,1035923583082487942),(300,1035927981128999046),(301,1035927981531652230),(306,10920936392637465042952),(309,139104396042430),(313,6789226072426266509462),(316,1004398385019617423),(324,8523427200731180466312),(328,1108003719927357575),(329,80273342496793),(331,14362542165),(332,309519165813126859627061280824),(333,1153058958661312671),(334,102266259734690),(335,2109620692288900960889202582781972),(336,563014832191111209),(337,107598678058756990325727277),(339,1085493417432424617),(340,7932955736791659626649),(341,126034501461787381667758092),(344,9445872508951536042203),(347,125355601207437),(354,619044376771883155458056511638),(356,139103321907359),(359,9335151503865019818162),(360,55616491349508640773226512),(373,8892199931175758929992),(375,7379386719812851236894),(382,277330607695589446404865884176),(384,6678482549341814923397),(401,11274821689),(402,1031423831812808851),(405,8560329695528098078856),(414,11363464596172608667668),(417,93091014604860055328464916),(418,9334876759545986842757),(419,132506252443855),(422,5131922579947303091869184766943368),(423,5192893614550836934599659501068437),(424,846777897163456660),(429,1612345298226036774),(431,11437260579666835849238),(435,1126030763625996447),(441,15099961385),(442,855785096552431766),(446,554664542999747723825853546654),(455,93695551328666361425813529),(461,4722897971404329099289),(480,77380587593326032837787810),(484,1753251),(487,9002961468658854166676),(488,1153052361591603359),(489,4612194980714980483113),(492,1474677),(494,114852675792886372512522269),(495,7933032301282316247190),(498,76473007604735746594119816),(501,633901169285962898889598427296),(504,8301904129063793213597),(505,9334921797191528104096),(506,851279847053607069),(508,1139514621251829917),(518,77380587593317786634698909),(519,9076811512392852299977),(520,9298023808193998979227),(521,1135012671898681500),(524,2596309380212937400788363063328790),(528,139103321989303),(529,106115691282594),(534,532369531816799009435353890975),(537,8523220018653901873302),(546,2535581005434108737882547497992209),(549,1139534415212847257),(550,279808000370424893023302664236),(552,999917328065093785),(554,11437445230550093045801),(555,76471790025011701868167220),(559,633901773675085733208218075309),(567,8449437548707872800916),(568,8523224525002509721750),(569,999917328669024391),(570,1013430877135978650),(571,8892362091551219982469),(572,887298196832829572),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(580,1085491219684073617),(585,125358017413317),(586,112163609419908),(587,125357748953220),(588,125358017388676),(590,8302034753246343700625),(591,12027664488512367419398),(599,72845197051658139086430341),(602,963883583378350214),(603,1035941177416278150),(604,1035945575865442438),(606,70126220757662197494333593),(607,100065759141941),(609,8707894637619850805385),(611,100067638968377),(615,574473094674898860917516206212),(619,1080990364607520792),(621,923326993851793540),(623,623997346186962259453308027039),(624,932334193106534532),(626,114852675792886373586526293),(627,986377388634980484),(628,2393596711173106243296563449634854),(629,119860593524899),(631,98966516703367),(643,111225898279994892218916912),(644,13208332683068297371689),(653,139103322169534),(657,111225787599526599590420497),(661,1035953271506542656),(675,594281344819589377503037358216),(677,120410953269398),(678,6789217058628868120709),(679,7932928713543084351635),(683,119861130453138),(685,886420382720331327734381584408),(687,517280375594122134879188884912329298714674),(691,1035937877538447412),(692,9445872506202152755387),(699,122060220711062),(702,8892371098750474723463),(725,69823768085953089964859545),(726,85770296369245),(728,14698602694),(739,138553499295900),(741,9445746397715132653728),(748,4990042282019698233650276585357446),(750,74356870862035935812698265),(753,1139531116677685405),(756,80273342496865),(759,1008928926440464542),(763,1153060609405583580),(775,77379554490089513994674333),(781,15436906723),(783,7895873069415834067001),(785,107598678058758090038738980),(786,107599010140684363212816420),(787,609136020754357694537387278535),(788,14362542164),(789,13423018069),(796,1062977070777794724),(799,574474000705090703345956733090),(802,74357830281905344760897734),(806,134705074331846),(812,9445746396616157946057),(814,1071984270166769830),(824,9261130317297867784340),(846,8265145769249180598430),(847,4706091021332848757699276466045081),(848,911162559152462536124544712745),(849,112163609419913),(850,576517933686521911),(851,17614319630945720442027993338986151940),(852,1080990367291875392),(857,881448370804924730888380129353),(858,131956697792617),(869,70125999540869394259697826),(870,1135039063399170220),(871,1135037413527748780),(875,74357461157846294518292615),(878,74357830281905344559308966),(881,77380144830928721678827695),(886,1080995317645164718),(889,14362787959),(891,3407764237611097366052571850383401),(893,609138438975003871658447847592),(894,911162558709727164256689332265),(901,9445746393866841956512),(902,4564081967666118052877509807964262),(911,794796195201341814464148070422),(912,14020102025498287898684),(913,39380975815746614669622635987409960998),(916,127244165367368531422249016),(918,63140865368410444705342629295335899156),(921,576525630469611576),(924,21270183520995355678836889636072554532),(930,138003139313814),(932,1026938374059794518),(950,792320313167227027618051383325),(956,968389381894627481),(974,1040457421494231175),(975,93091014622876103306788905),(976,1022576255735541137062188507191),(977,69823804902881143901438114),(979,119861130412236),(983,74357940935341590908985522),(986,126037490086533300331364372),(989,1044962122311327951),(990,7932969247039242313876),(991,72845197002109745213046920),(993,76473118411307575621886121),(994,131956832010345),(998,1153060608667254972),(1000,8449478080004806123673),(1012,140753462083774),(1013,113260906135695),(1020,309521886338924824917369618461),(1036,107598235323386772274356229),(1037,3481897),(1038,74357239909495853668155524),(1039,139103120662711),(1040,1153045214430617760),(1041,262463237855265752723526688774),(1042,1153054011261960382),(1043,8458081755156015546082795113062420),(1044,3514653),(1045,8781690632659889864870),(1046,9445602263833815408807),(1047,1008926177124515936),(1048,1013428127752831126),(1050,1108010317802823878),(1051,3547421),(1052,1085487370991116421),(1053,792320314938127972792055300137),(1054,77380587593335931865243849),(1055,1107986675685154966),(1058,3449129),(1059,138000387637410),(1060,3547433),(1061,77380476935390587122335950),(1062,3187015),(1063,1107989974287311011),(1064,1139543212379906212),(1065,576525630469242933),(1066,77380144799411770892746909),(1067,1040453574143393993),(1069,31737914835015870252031139877736415252),(1070,3121461),(1073,3547445),(1074,633901471333153050184327233708),(1077,1080987620593991792),(1078,3547447),(1083,76473413563732300138209486),(1084,1126035161873916063),(1085,4503227301542266204636248473313425),(1086,132506655170695),(1087,1085494518957400233),(1088,139104194666711),(1089,756685010740740136),(1090,684627416702812245),(1091,932341340871843994),(1092,569519520464782982939780833430),(1093,1085494516742758562),(1095,3514709),(1096,70126220825223339737153670),(1097,8449622213886123122823),(1098,77380144857966262831538351),(1099,8302034745000006516893),(1100,900800198816596040),(1102,21269940112270350741262677988163846176),(1103,8523427204579471057065),(1104,80273342496852),(1106,3416421),(1107,3449189),(1108,3481957),(1109,1035941177416278153),(1111,2941225),(1113,21270041536699583187071434083579330598),(1114,3481959),(1115,633901773564567400001813487778),(1117,67103500276667713489936531),(1118,8302034746649542385821),(1119,9224241334949502181530),(1120,1153060607929049303),(1123,3481969),(1124,828750302635278469),(1125,123709488251078),(1126,124826092412252981700476978),(1127,864771401797632064),(1128,1134987379439861884),(1129,1080944183911415920),(1130,9445858998152788189403),(1131,963850593599782998),(1132,819735405523927094),(1134,1108016365116547231),(1135,1035908187637710950),(1138,1059715363866613566029454286868),(1140,684627416702812184),(1143,5756032705080064180249),(1145,7932928714643804070023),(1146,657604719426961424),(1150,123709487759507),(1151,76473450466229844425744546),(1161,8301958157414907936913),(1167,1040435979809628329),(1168,1008886589873487968),(1176,9076653868811761819798),(1180,13208364209366676987945),(1181,1013428126947205273),(1184,1013398437112578076),(1185,792319408243763260720394084384),(1186,810728206269186100),(1192,10201235529),(1193,569520426900938313425690534038),(1195,7084401001952498221200),(1200,1135039063399170237),(1201,711649014467035166),(1207,13423018068),(1209,1080995317645107374),(1211,7932991765588678590617),(1213,9298244508218461790415),(1214,101166009729078),(1215,1139516820744904852),(1217,69823878703367138647023751),(1218,64986552030352146263359623),(1219,72846082535909921343643801),(1220,70375723950133),(1222,9335137990865302495394),(1224,8892371087755358773410),(1226,77380587588827933520355534),(1228,633901773785923822537653264552),(1229,1139516820946182196),(1230,9482513769128321556613),(1232,8892199939423304171680),(1233,5192923329040788697481500962652232),(1234,569517405582540486678446145689),(1235,122060220588179),(1237,8191322731717166416004),(1242,576524530957688887),(1243,69291202203611429338598358900841717780),(1244,109962437763112),(1250,117657945423957),(1251,53803323994527478711566364),(1256,7416419872882147139734),(1257,77380107892408975294390422),(1264,122060220711091),(1265,8892402623949275848863),(1269,1108007568822427783),(1270,125357748199465),(1277,1013428127618572448),(1278,5608368697541545656344),(1281,4612217506962071887928),(1282,604183654732200676539210301577),(1290,106115154485383),(1293,762601591975068479025706147860),(1294,8892362091551219843205),(1295,8523364151435908800665),(1296,2535581000597409294706705229414429),(1298,855784546461073558),(1300,8560329705973257527462),(1301,1139545961830031567),(1302,15033172055),(1303,824256599485046934),(1304,7708197101385844351988185782845500),(1305,1031424932129874068),(1306,77380144857964065217847501),(1307,123710025072775),(1308,69822882502617717389164677),(1309,633901773896676373164203933900),(1310,619041958920279965994392551591),(1311,77379443638467942919012514),(1315,126459139653737),(1317,74357129229031411410845828),(1318,8264573720276410548248),(1326,604182445769487560017512808544),(1333,8892371098750475092164),(1339,1013428126947483831),(1343,76169742915970285777748092),(1344,131956832239721),(1346,968354193227153521),(1347,9335137994716411928752),(1350,4612217506962072150072),(1351,1139511323186667673),(1352,8892199938873414262946),(1353,6752323575429251383431),(1355,792320313167218020418930860061),(1356,633893309312767021187264168093),(1357,1638497),(1358,1835095),(1359,1835222),(1360,828761848849604741),(1361,9076653869361651949718),(1362,6936804533563372576901),(1363,6383316631413488566420),(1364,131956697530473),(1365,8449545647194900054152),(1366,118211594543302),(1367,3383607),(1368,3416445),(1369,140753462083795),(1370,544759509646406076895413289100),(1371,11437512784544503603222),(1373,1153045214430683344),(1374,122060220809366),(1375,118211594150041),(1376,963870386419851397),(1377,56826191963905616159858828),(1378,689133764974641182),(1379,1013428127551529110),(1380,869295344537772182),(1381,108202919607636518030991401),(1382,74357461319993474833260710),(1383,7895918115861831000198),(1384,8301863582922177691784),(1385,833265441161150488),(1386,7121271962204766388360),(1387,108203214782563847118823494),(1388,139102986444981),(1389,3121473),(1390,869283249036984350),(1391,9445818456959444811977),(1392,1139543211641372853),(1393,21270183525932607028830885930422501398),(1394,77380144826433366442393759),(1395,576525630469595192),(1396,64987179143083960426365063),(1397,1108013067185733795),(1398,855785096552530070),(1399,76171551048213166906933438),(1400,828762948696793238),(1401,8597047484457519939624),(1402,76473561187226685007274180),(1403,1387138925356941332),(1404,76473634974183185817444514),(1405,74357498236005668642955430),(1406,559594840701660380353788182552),(1407,9335137987016877424799),(1408,93391917921215851992055840),(1409,160950945412874526877777371156),(1410,55617155459319096339251224),(1411,1040449725517078678),(1412,9076811512392851906713),(1413,1153060609204256956),(1414,118210990170247),(1415,8560104494653659881605),(1416,1044962120633180246),(1417,1013428127148458119),(1418,9335151503312847913117),(1419,1035953273654026336),(1420,12544200348022960848916),(1421,3121511),(1422,21270041417842225924247655639490469910),(1423,1004420928095289396),(1424,106115691282516),(1425,122060220457095),(1426,9445818456959310438560),(1427,1153060608666992819),(1428,1135011022027219100),(1429,8560316181430479790216),(1430,7933005284632488460420),(1431,57732960210173972947640468),(1432,1013431426018992285),(1433,9445602261634255151257),(1434,596755108429326488274870673543),(1435,855784545856987271),(1436,126459138875433),(1437,4722897971404329115701),(1438,1099005867796832419),(1439,105564056264806),(1440,7896039713597162946600),(1441,689132662241525788),(1442,833250047327371304),(1443,1044947826982305928),(1444,105015844151461),(1445,3416373),(1446,9445872508950931939516),(1447,9445872508949925167261),(1448,1139544861982818492),(1449,1080989265095893016),(1450,571989053461507392895953584260),(1451,8781695141206178586793),(1452,792319408243763261819905810480),(1453,105015642783906),(1454,2596428234244067602451461721817108),(1455,6641553030194527731764),(1456,725163659089313856),(1457,76473561133181838802059428),(1458,72846340790327503502999688),(1459,8560316185279173566662),(1460,725165861937872960),(1461,76473782561664169179316385),(1462,968380035038994585),(1463,76473560971029159586537625),(1464,7674750867053080682629),(1465,74356870735921949959045252),(1466,3383655),(1467,77380587593335931865440464),(1468,950360688727212182),(1469,1139534415481462938),(1470,9445872500154973159629),(1471,118211393142934),(1472,828762948696850582),(1473,1153045213624918169),(1474,7564052382712339865754),(1475,9445818460806728720560),(1476,77380144857964063808397509),(1477,9445746390018014355616),(1478,1080969473886789656),(1479,1139516819536814132),(1480,14362787894),(1481,2287643992258964013076),(1482,869294244422164616),(1483,689133764974657566),(1484,7932928714643804045462),(1485,569517405619501529370367164550),(1486,65894058146370255682830449),(1487,1080995317645164711),(1488,174244179294968467740556672152675085967385),(1489,3121509),(1490,93394242494730004807254076),(1491,7416311777694326096017),(1492,563014831587205176),(1493,70124486732196270763475077),(1494,9335137996365679403184),(1495,21270183535851542844455005678278737952),(1496,13134545706772720951337),(1497,7416419867934143488133),(1498,711652310518341665),(1499,89466598545432033873960998),(1500,1153060609338491102),(1501,122060220211335),(1502,1040455223679312073),(1503,623995533130310267332200071364),(1504,623994324093810174514053849224),(1505,1139514621721690274),(1506,93091568025198314727579684),(1507,126035239624324992524451900),(1508,633901773564567404400195633314),(1509,1013429776952729733),(1510,76473561146694288360972489),(1511,76473634987712128721838227),(1512,93696104730989123407880230),(1513,93696104744503220824875046),(1514,7748447747163028619411),(1515,5071206585475893846501901630660791),(1516,732891939054749636707565772838),(1517,89464680070542517336350758),(1518,89467041542035768988737574),(1519,76473634987712128990462130),(1520,139104396026044),(1521,8855464076159572877366),(1522,21270000853023623231395072899421569044),(1523,633898146676441616215547707565),(1524,9445818464106941382829),(1525,633901471333153050184327495884),(1526,80273342496881),(1527,563013732075577399),(1528,4503148070659668846165739286274198),(1529,74357940935341591244529842),(1530,9002857885867559002276),(1531,1040433780048076967),(1532,517288350962096842560927001475288666964036),(1533,869298644079460514),(1534,9297978754048064987190),(1535,968375087236792479),(1536,9002839869819446468756),(1537,1335383),(1538,93393320049403090404974596),(1539,1153060609338491070),(1540,21270041417842830534735921893637144608),(1541,114852675792886372512530483),(1542,126035239624304647532355613),(1543,7674552683927042113669),(1544,139104396026076),(1545,93696104744499372399837215),(1546,114852675792889672457035868),(1547,497709930947489951444236419220),(1548,900800198816596053),(1549,113260906021007),(1550,9445746393866908999839),(1551,5111771392894879038909064716451988),(1552,4990067045656777596600438381658295),(1553,19275996696640531701629421660118761508),(1554,75566940623001156840734867),(1555,6789226075725002719382),(1556,4722897971404329197621),(1557,9445818464106941358256),(1558,105014636109975),(1559,963859941059395735),(1560,8892344063958369771673),(1561,1638487),(1562,2150128559605231334346751075393563),(1563,1139537712271302818),(1564,1071983720276877513),(1565,9335160519309470965922),(1566,596759340850327303037004316812),(1567,66497856833787026402869393),(1568,17614360195764928077432756408097587204),(1569,5192891141994123632034088530215056),(1570,1108009218089869510),(1571,118210789040275),(1572,557131355396702527567445622932),(1573,77380144848956314797605031),(1574,1126023616330735799),(1575,9076811512392852299911),(1576,869298643609600157),(1577,9445859000901164318879),(1578,73752887558569537844977832),(1579,633893309312739995191453434013),(1580,9076694401758298259591),(1581,633901470742785174533660311708),(1582,8781695141208258961583),(1583,1867893),(1584,569516195697485668369336287366),(1585,828754151395762311),(1586,9335047910074916995096),(1587,73751264213560904599675013),(1588,8744747577974843482260),(1589,633883637574137181230851162269),(1590,9445872500153832251552),(1591,9076622342514455814294),(1592,9076811514592211124359),(1593,1573027),(1594,9445818456958974943392),(1595,9445746396066401747101),(1596,77379738826905519119466656),(1597,633898145016036472505312231584),(1598,8523251547150365376687),(1599,10201260056),(1600,14362542104),(1601,77380587359119061139497122),(1602,106115154485398),(1603,633883637721715641268445642897),(1604,869295895434641574),(1605,8781695141207319584934),(1606,8523224525002509566087),(1607,846777897163235461),(1608,1135012122142826652),(1609,75566940564452161588019367),(1610,126457259827241),(1611,117657945415704),(1612,2064501),(1613,100617461948569),(1614,9076843046387410083975),(1615,1040449724912705683),(1616,9445804949457486725286),(1617,1022420481855627428),(1618,837766848812695697),(1619,1022418282630906004),(1620,55315034761450421757214855),(1621,109963377287222),(1622,8191322730618124664967),(1623,77380144857962415681773744),(1624,10201341976),(1625,132506722295971),(1626,633898146602546539784750620832),(1627,123709488152726),(1628,8892371099301170454694),(1629,8892371100950437871782),(1630,139103322226907),(1631,940873120095352198416231268381),(1632,9298023808193663434908),(1633,8449437547608159715461),(1634,9076874545743393079471),(1635,8191322753158112985223),(1636,9076626847213997645974),(1637,626473526762809314453939830934),(1638,14362869824),(1639,62871706577752443885592712),(1640,869295345343078550),(1641,8523251547150365401238),(1642,8560329696077853819015),(1643,74357940935336641697374386),(1644,123709488251030),(1645,7933050317332106633369),(1646,6789226077374270161046),(1647,8707908163811694452869),(1648,7416460411875863240837),(1649,9076883582630132850850),(1650,69218419633349396719222920),(1651,85772108734599),(1652,9445872507299181199522),(1653,77380513720764852942020770),(1654,12080308276),(1655,623995533130310267332200112324),(1656,1139516821281816738),(1658,77380329338910101019656354),(1659,1153058960070918207),(1660,138554572283969),(1661,131954817966121),(1662,9003051565391755419781),(1663,77380144655275690485457056),(1664,9261364533069014925476),(1665,9002857885317668872356),(1666,77380329338910099811614879),(1667,100067638255673),(1668,9445818463007362384041),(1669,633901773749003314991627419806),(1670,4353954081081615982648),(1671,4722897971404329197623),(1672,73751264213560905203613829),(1673,8560329705974398263431),(1674,1080989266974941236),(1675,1031424932129742981),(1676,131956697014356),(1678,810733703222796349),(1679,9224444015624163000482),(1680,1067476821644779680),(1681,7379517371482253041727),(1682,15302295669),(1683,1085494515803168934),(1684,130302598054029),(1685,6752319063033396625460),(1686,93090424349583742737989661),(1687,1085494519158726825),(1688,8302003213204404322463),(1689,9002857885867424759941),(1690,9445602261634255282336),(1691,13423149096),(1693,4624934140076169162931527503552660),(1694,1032480683002407281767987511332),(1695,1080994217999442085),(1696,138551351058545),(1697,1153060609338359998),(1698,14362001481),(1700,14362935382),(1701,1753288),(1702,125359158239381),(1703,792320314938127971692275114016),(1704,74357498236005667501957255),(1705,74356059178275094828253334),(1706,1153060607727689918),(1707,609136019573626447386241253544),(1708,833236307727515752),(1709,9002880406064719110308),(1710,1080994217999442092),(1711,4422030815271789737242769252040844),(1713,139102650900639),(1714,4722897971404933103657),(1715,9445872513900344877244),(1716,118211594543305),(1717,981897982156210240),(1718,141304223498304),(1719,8892344059559652229279),(1720,7932969250889076744342),(1721,828750302635253896),(1722,107599010140684363347304516),(1723,9297992278594801811480),(1724,968387732626989206),(1725,1126030763626258622),(1726,1139544861982597308),(1727,604172774547398091968487817364),(1728,1139545961830138078),(1729,8560226109437932413073),(1730,1139543211775811774),(1731,8892330548760434614434),(1732,767558489734897463724165423142),(1733,1085473625552068770),(1734,114852675792886372512440365),(1735,9445602263833815474352),(1736,9445818460808339390640),(1737,107598678076773038438522948),(1738,1153060608667033781),(1739,123709487751315),(1740,1153058959735447742),(1741,1085494518957662409),(1742,1135012121739755550),(1744,122609975590942),(1745,108312969494662),(1746,132506655170726),(1747,824258248752439446),(1749,74356870835014338048475289),(1750,134702322122836),(1751,8892371097102147199144),(1752,119860593524820),(1753,1008928926910218396),(1754,9445872510601608528045),(1755,1085494517279801510),(1756,132506655170758),(1757,9076653868811560337447),(1758,65894390187793823386845316),(1759,77380144799410671112659097),(1761,576517933820739637),(1762,139104395632813),(1763,981902380337037398),(1764,4219251282054889266484086431613062),(1765,968389382095954055),(1766,1108016365452378302),(1767,6752310066280509128768),(1768,9076883573834039787682),(1769,4722897971404262015017),(1770,604186074354943536044875063464),(1771,981897982156275784),(1772,8191322743814277611670),(1773,55616491367525793297137797),(1774,1153058958460068023),(1775,15100870713),(1776,77380329325404802447556806),(1777,2941239),(1778,124825944802264998271033414),(1779,819750800968704151),(1781,8301904127414525771936),(1782,9261364504478491115668),(1783,7932928714642595979400),(1785,108202698242201285109932073),(1786,40546078726349731936860903593536077972),(1787,1080983771162443888),(1788,21270041417842830534735921893435768854),(1789,8560226111637156855941),(1790,1040453574143320214),(1791,8560226109437932347527),(1792,8560316181430479683716),(1793,609136625549358428175966994566),(1794,1044949476249747589),(1795,869295345343185049),(1796,9335097462319832539309),(1797,492749102924242514252317917318),(1798,767589927672916080866598772774),(1799,923348437818286213),(1800,999917328266616967),(1801,8523395679379461947524),(1802,968375087236817055),(1803,815235655193903188),(1804,9445859000902238060719),(1806,1040432681274720431),(1807,7674638256168252850309),(1808,702630266984210493),(1809,1076486768202145926),(1810,981886983952621719),(1811,9445746389468392448153),(1812,609136020865038158979241525385),(1813,77380144830940816776732848),(1814,9445602259984517972128),(1816,9482765963555997745204),(1817,7416419879479216906373),(1818,117659019157544),(1820,11275001896),(1821,14362673192),(1822,9076798001593969991833),(1823,1080989269927731296),(1824,77380587552798586611278025),(1826,131404995559591),(1827,1139545961628442814),(1828,9003096605238333579460),(1829,68009198643311589585002644),(1830,63778253305456582278062212),(1831,9076653871010986516646),(1832,828750302635262087),(1833,132506655170599),(1834,76473081499819325693460592),(1835,73753367372096930460377261),(1836,9003096605238333579428),(1838,633901773896676362166604251298),(1839,1013429776953188487),(1840,89617714692196),(1841,869296445055221784),(1842,11275534376),(1843,11274756136),(1844,1035925232349929606),(1845,77380144848956865694474416),(1846,8449437547608159789189),(1847,107598678099293235598630948),(1848,9445818456959444656288),(1849,869283249036984348),(1850,981897982156111924),(1851,1153054010657718447),(1852,8523251547150365376678),(1853,77380587633871627650564301),(1854,1013431976714576025),(1855,72241878047169870420320452),(1856,1387141674270367764),(1857,6678424000340991131676),(1858,1049465172316979241),(1861,1031427681043259561),(1862,1085494517078237350),(1863,9076883578784056991945),(1864,76473634974202979778215990),(1865,576525631073591352),(1867,9335178535360133865692),(1868,1035947774888738918),(1869,7932955736241568268438),(1870,1044962122311262409),(1871,141300197097568),(1872,8449455562006065258644),(1873,1153058959735447774),(1874,4462669916623847844076646281920645),(1875,9445818460806795878576),(1876,1040457421293019305),(1877,609136020754357694537387278470),(1878,8560226109437798326425),(1879,114852675792881974466060341),(1880,8523301086745326813319),(1881,1153054010859184318),(1882,135254628819094),(1884,1108007568822427798),(1885,1139544861244358813),(1886,8892344063958235553945),(1887,8449545644995674964101),(1889,711647912471830561),(1890,1139545958608519279),(1891,134705275658390),(1892,7416419872881677353108),(1893,9076838540037729075366),(1894,8264848494286016135264),(1895,9003096601389706879145),(1896,1108003719927685270),(1897,7416307274094698725521),(1898,8892375602350102446216),(1899,127008023134415),(1900,792320313167227027617246085137),(1901,108207678930658481849253958),(1902,981897982156013608),(1903,77379554490089513994952861),(1904,1108007568553951367),(1905,792320314347832159134479155231),(1906,604184865318429934081275101316),(1907,1085469776657326242),(1908,93091900089111838659616788),(1910,138003609215111),(1913,968373436022988947),(1914,7416419867933875028103),(1916,981897982155882520),(1917,981889732597473426),(1918,1049409089841299512),(1920,9445746397715199369361),(1923,76473450434699697889493151),(1924,94000955637065344941948960),(1925,105014904504479),(1927,999917328065290393),(1928,131957436235919),(1929,2941281),(1930,2941237),(1932,77380587507742246755000478),(1933,59243416400319521383055493),(1934,9335137981519319343266),(1935,576524530958000184),(1937,1098979476296196244),(1938,1013428126947401881),(1939,619042563678369188839767138457),(1941,123157584486551),(1942,77380144848953015792959657),(1943,100065759207481),(1944,76471347307691621823561876),(1945,5608458752490387791896),(1946,9445859000900963131591),(1948,70124486754712069675851909),(1949,1139534415615606868),(1951,77380476935385088490266758),(1952,1085494519158989001),(1954,609140252142277762736704553122),(1955,77380587539282836839481501),(1956,73753035317191153793925269),(1958,6678405983748827086872),(1959,141302344679536),(1960,77380144857960215047700649),(1961,576524530957615159),(1963,4722897971404329115689),(1964,869299743725289634),(1965,1040432131384615062),(1967,619027450555899340452879679642),(1968,594283460661206683532781674650),(1969,633898145016045481903791554720),(1970,5111761501465224958596606862622853),(1971,40877594701418502638571593429832450184),(1972,3833831032339546779526326211854472),(1973,8301958181607116439685),(1974,9335097462319832473769),(1975,72845197051657589062140040),(1976,9445818456959310102673),(1977,9335178533710396661980),(1978,77380587539285585618550941),(1979,8523422693281114529927),(1982,55617266207344130883035289),(1983,1044949476249239621),(1984,596757225045675537248810188957),(1985,1013431426018943123),(1986,1126035160665809055),(1987,9335128966624020021405),(1988,8744801640414845673608),(1989,139103724904655),(1990,1085493418036633764),(1992,65894242622850078675615876),(1993,9335065932723052249140),(1994,70126184003803232857030790),(1995,5071211539956281692137301686345878),(1996,1062975419631083653),(1997,1112516666678870180),(1998,609126650177158998776142250116),(1999,1035927981732978822),(2000,69823915520293541906776200),(2002,9445818456959310471328),(2003,77380144848956864352297136),(2004,633883637574105654933947916441),(2005,69822882502625414171885704),(2007,1139536612759691426),(2008,633901773896685374315741847714),(2009,9076883579881353781410),(2010,1153060609338237118),(2011,42540285907390561996526975170991505576),(2012,8818399452329718177942),(2013,9335137999114860945570),(2014,8560320698774204096645),(2015,70126220762173494240026786),(2016,1026913084218613784),(2017,1080962877890568244),(2018,1080990365681262694),(2019,19608222563472465505014597166687494185),(2020,1080995317645164721),(2021,77380587593332631518388400),(2023,9039904516195933970589),(2024,8264843959344669401113),(2025,77380587615855029379383470),(2026,4868293345967529398097962876371080),(2028,9445746396615687774361),(2029,7084410015749225414812),(2030,93090424349583742872231965),(2031,18278994567678179608431527191204118550),(2032,1044962122512392367),(2033,4949482416688578006461015777263749),(2034,1004404982089474194),(2035,8302034753246343667857),(2036,77380587633871627314897093),(2037,1130507972356915350),(2038,1013429776953188485),(2039,67103463518288104782012566),(2040,68916926115773679280496776),(2041,4624936622001504097633719058374792),(2042,1153045213558153376),(2043,702645111263600673),(2044,13208945173718607781929),(2045,5903647236803349586053),(2046,7379508363184359145493),(2047,7084410015749359648926),(2048,348491185552474727788463116577266635882652),(2049,126459139391593),(2050,1035920283473354776),(2051,131952670482535),(2052,114912321380484),(2053,9445872500154771439775),(2054,1035953270701236276),(2055,6752283043033209053334),(2056,124809201172684),(2057,98966247579705),(2059,1035953268822188056),(2060,65894058146376852752597022),(2061,131956428775489),(2062,1080990366486569012),(2064,10201260116),(2065,1245271),(2066,860289795288826018),(2067,1139534415614607388),(2068,75566055071188231870718099),(2069,609136323133350497794323972231),(2070,1076480171736342663),(2071,1013398437112741916),(2072,93091014622876103441031209),(2073,77380144655278989490069657),(2074,77380144655278989490167977),(2075,77380587593335930254500013),(2077,864796144030818462),(2079,8892344073304957108308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2081034 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae607580f311ad 0x187a549c1111525 0x27641cf892701e6 0x44446b461f872e) (w 0x16345214cf3820e 0x294c0758ec91a37 0x2a4c30f88d719e6 0xe5c49389f313b2)) (q (w 0xe041cf8323071a 0x19403888d68c3f 0x1c8456d89429a73 0x2ac4605879e95b7) (w 0x6d4224479f9696 0x2b9c3244c0b85ea 0x1912573c84116ea 0x185c6114645895a))) (q (q (w 0xc146284c23846e 0x351e17b8b58860b 0x354e6a983350539 0x358628a85190aed) (w 0xa7a6cfc3b31d91 0x3340bf4da98c2e 0xfb419e4dc1818a 0x167c0b44de981ba)) (q (w 0x22ee0e388ba8b3f 0x6060c08411030d 0x10461f381bb0891 0x36a24c2c3ab1309) (w 0x173c75c4da98412 0x29ae2538a6a8b9f 0x2f020c5c18b06c9 0x123c7cc84d50a62)))) (q (q (q (w 0xc4064847a9783 0x1cc14484b88193 0x6d476c42898006 0x386e4048d909be3) (w 0x3e9a68ecd1d15b5 0x4242bd4e2f8d82 0x36f425080089c6f 0x25145e78bf69b7b)) (q (w 0x344c3c68f6d159a 0x40743b8861919fa 0x2b363308d151f86 0x39d25e7c6ef0326) (w 0x14362cc850d09e6 0x2fde26e85bd1d49 0x2c2689c0ef0281 0x4dc5634e4385ca))) (q (q (w 0x1fdc68e4e5b8e16 0x24f42d981ab16be 0x2b6a68ec5f103b6 0x310c3f24adb8fee) (w 0x3a1e0f28f709887 0x3a2608981091289 0x184274ac2e30539 0x4645254ea58332)) (q (w 0x39d208fce13023e 0x230463a8f931f4a 0x14b429b8e749d6f 0x48c08d89449d83) (w 0x3bae70289449db3 0x3a52777c49b15ad 0xf1438e871b057a 0x3bc62c889189d2b))))) (q (q (q (q (w 0x3f242324ef783ce 0x2a442324eff8fca 0x76469a8fa89523 0x31ac1828c869a6b) (w 0x276c5af89fa860b 0x16344ea4c6b887a 0x3c0e2c489da990f 0x22da715c5331c55)) (q (w 0x35245bc30719e2 0x1e3432240d58672 0x3c1635c8e488c8b 0x12da786cb1f1579) (w 0x390a78bc5b113d6 0x3bc44eb4e438a3a 0x159c29e901c9e43 0x275433c89e49e53))) (q (q (w 0x3cf62c489d69e6f 0x16344eb4f4393b6 0x1e4471e4f4b93aa 0x149c5de8e749c7b) (w 0x16044ec8f031eab 0x170a7aec4f313ae 0x3c944e64f7189c6 0x3d767ae8f4a9ef3)) (q (w 0x26d27bdc80b1d45 0x15cc4254f8f8eba 0x16742cd85b119b2 0x275473885271cea) (w 0x275c2c0858d13b2 0x3cf44ed86010c06 0x14367ae84f30a1a 0x32b22b9cf610fd9)))) (q (q (q (w 0x2acc556459b89de 0x277422288f68b3b 0x143c285859c9ebb 0x35663fe8d589ec3) (w 0x79420d868f1eb9 0x35640a3837918c2 0x36f4298848d09aa 0x2fb43ab855100e6)) (q (w 0x27344d38e3d022a 0x1ff44bc81af1f1e 0x1dec2d983e70eba 0x175c3c484a913be) (w 0xb02630c58113b2 0xa740158031194a 0x305c69083b70346 0x232421c8efb0862))) (q (q (w 0x11f47cb8f271b7a 0x43c3a785530aa2 0x31844ad81d1157e 0x1bbc4bc87890bae) (w 0x10f43d8816b0826 0x16044ec84a90942 0x10c67c78f788347 0x16044ec87fd0346)) (q (w 0x276a0d1cef11e06 0x68c25385890862 0x1ff4778858113b2 0x14940de41a3990e) (w 0x10c63488eac837b 0x2f2258fcb1f1d45 0x2c7a60bc81119e2 0x1e9440186d9107a)))))) (q (q (q (q (q (w 0x40340c98acd0cc2 0xac61588e74963f 0x38ac38e86e30a1a 0x25e440888b7182e) (w 0x2b3458f86b70cc2 0x14a415846e38326 0x1984715871d0a1a 0x64c5668b1f0d6e)) (q (w 0xac60c98acd1006 0x123c4d7866d08ad 0x1adc30e8bcf1f32 0x115e0c98acd163e) (w 0x3754336861913bd 0x230260bc661135e 0x31860c989db1c62 0x7ac5dd81191289))) (q (q (w 0x134c6188519158e 0x14f44bc8dbd1cea 0x3dcc3898eb70b76 0x38c4630853d1eea) (w 0x1b8c5e7866113b6 0x1ea4181831708ae 0x1dc435b8c171dce 0x64c5668979163e)) (q (w 0x4664eb85890562 0x64c7b98ac71f25 0x3a243d48f430563 0x64c4bc8f991dce) (w 0xac478144578d6e 0x3a2423b8f028563 0x22da158c1930562 0x1d3415845199022)))) (q (q (q (w 0x1adc3b884571baa 0x275c77889d70d16 0xac45438f028563 0x3ebc7da42b193ae) (w 0x1e247d844578f12 0x16444eb46e3900e 0x276c2258f208f53 0x273c45bc1931e7a)) (q (w 0x2b364038456950f 0xdbc4488cfd17d9 0x152c3ac804b019e 0x1b945e68e750aa2) (w 0x30e430c86810cb6 0xac44f28771094e 0x22463d281930f12 0xdbe3ab836f0afd))) (q (q (w 0x1d4c31c848b1e19 0x403c3628f6d042e 0x341c19181150d1e 0x2a1c0c989792026) (w 0x1b141ec879a8d8b 0xac44f28a870ffa 0x46444889df0ef6 0x1b1603384cc8563)) (q (w 0x4544e68d071ea5 0x349408c81931e42 0x21da08cc7fd0562 0x13ec7f442b18bae) (w 0x21de3a0856b099a 0x562448c0731c99 0x2b1c66c8f9305c6 0x276c440851b100a))))) (q (q (q (q (w 0x1e940c989791e7a 0x45466841198232 0x46608c8a8682b3 0x1822543c7891b01) (w 0x276c718853d1f26 0x3d0a58fc11913ca 0x175c58f4bcf8bae 0x64c4ed87891456)) (q (w 0x46679e811913ca 0x2a1e36f85e7150d 0x1822322c67f0c89 0x3e4c2eb8cbd1d82) (w 0x21ea58fc8030326 0x143430641c98392 0x202c38e450d8c22 0x305e3c48dd090f7))) (q (q (w 0x1e4419b811b06f5 0x32963fa8f8e98c3 0x33c62eb880d0a19 0x2092683c7ab1095) (w 0xb8c5dc48259016 0x34863d287e71cba 0x28c64528ab11461 0x76c00280ef17ed)) (q (w 0x36c429b86089a4b 0x2a1c2eb8f3b029e 0x295452f800114a6 0x1fd43ff87fd14c2) (w 0x1a247004d598fde 0x22826c0c07b094e 0x375606280250082 0x7e256ac10f15a9)))) (q (q (q (w 0x38c61c4877f0eba 0x393608881071141 0x3ab61e282af2049 0x15d465b85530249) (w 0x22aa75bc7890bae 0x1326768857b0992 0x22ae3c784ab1aa1 0x2f5a3d7c5550f5d)) (q (w 0xb8c1bf4ed196b6 0x3bee3c7824d18ba 0x1e3c1bf83c51da1 0x443ba832f0c32) (w 0x3442a9874f051e 0xf141b483549da3 0x3a3c0094f03865e 0x18dc27d84950d9a))) (q (q (w 0x334c1fb834b0c76 0x1dd430c878f17ae 0x154c3a7828f000a 0x3b422aac55501a2) (w 0x1dd406585551e06 0x1e3c30c832f1e8a 0xa3c14a80110eea 0x15567108a08852b)) (q (w 0x1d6474e87ab0025 0xaf41ac80cb1e92 0x88431d863709f6 0x18643c7824d053a) (w 0xa540088775065e 0xdfc3ed875897af 0x1dd419780c50196 0x1e3c30c8bd70cae))))))) (q (q (q (q (q (q (w 0x18dc15e83588197 0xa723edc7750442 0xa5406587db1fc2 0x32e19786190022) (w 0xd6414e855719ad 0x12d47a486bb09c6 0xc1128fbd0c6e 0xfdc14e42958eea)) (q (w 0x12443ed83590d9a 0xa5431d86371e92 0x94423d82251f7a 0x195c32a8c5d03fe) (w 0x1dd419786190f1e 0x2f0c7af42958196 0x1e943738b5b01a6 0xcbc30c8e09059e))) (q (q (w 0x1252069c2950eea 0x18dc1128da31156 0x155c26e86cd177e 0x18643c788470eb2) (w 0x34c0658775065e 0x11e2069c2950db2 0x18ec0198f491156 0xcbc30c82210fb6)) (q (w 0x34c167c0cb0eea 0x11ec7de84b481a7 0x1ba477d8a29009a 0xcbc30c80d3049a) (w 0x3982069c2950196 0x190430e80d30322 0xa563ba8e5681a7 0x354224acbed11a5)))) (q (q (q (w 0x1b3225ac78f0966 0x18dc00483f70db6 0xcc6d1849106b2 0x155e3ba861908f2) (w 0x89454286d911a5 0xa745f985570c76 0x1954575824d059e 0x1dd4197878f0cb6)) (q (w 0x186406984b50196 0x1b743e086cc8aaf 0x154414e8759049a 0x12441ac800917e6) (w 0x89431d86371e92 0xcbc3c782cf08f6 0x186425a80cb0eea 0x34c2ab84ad094e))) (q (q (w 0x7f459e8ee48197 0x155c25380cb000e 0x32e3ba861901a6 0x293a069c1911351) (w 0x19fc34082cf8b1a 0x15445ef44b58196 0x242488b628aaf 0x19fc25a8a5e8c3b)) (q (w 0x89430e44b58196 0x1a04315461d8eea 0x124431e46db8196 0x2a12374c775044a) (w 0x1f0668b83a718c2 0x12d43e086db12dd 0x32c32886810966 0x32c3408d4a896b))))) (q (q (q (q (w 0x160453644b5896a 0x290a36dca5f0ca3 0x1eb43d147c18b2e 0x1f6e0d78d4e8f47) (w 0x356a36bc78f0dad 0x1dd47ac8bfb0442 0x234e191891c8443 0x3232514c1b3126d)) (q (w 0x33e450b4a858222 0x1ff45054aeb9a82 0x2a1424a4b3d94da 0x19fc1978d17074e) (w 0x1a043158b638196 0x16345218c470196 0x32c2c084b50d02 0xcbc6008c26896b))) (q (q (w 0x29045b18950977f 0x352a5ebc0cb0d02 0x32c3408bd70236 0x2efc1d3895097af) (w 0x1dd425a8a4117ae 0x32c33f80d30d02 0x25be315896e896b 0x25ba5b1c0eb16c5)) (q (w 0x12d45b180cb0d02 0x3b407a84948197 0x197c3f0837e896b 0x241c0da896a96c7) (w 0x1e3c2588eca97af 0xcd45a444b184a2 0x11c41ba82851693 0x1a2425e83ad00f6)))) (q (q (q (w 0x125434284d097bf 0x135262ec47b08f2 0x91c5ef4cd38a66 0x5ce364817297bf) (w 0x1adc724820d10a1 0xd541998bec841b 0x21461a88775044a 0x74c44c8d9b133d)) (q (w 0x444c785910b1a 0x26a4101800d000e 0x1a146594cd78322 0x2c820c8c1911352) (w 0x108c66b89930b02 0xf60ef803c9353 0x386c75182d5108d 0x335e25b857a83bf))) (q (q (w 0x682659ccb301a5 0x401c7e241a185c2 0xbae17580d285c3 0x32f2679c11519e5) (w 0x7f40644cbd8ba2 0x84614782108193 0x625e6c7711799 0x20541054019870a)) (q (w 0x35064018db48417 0x6526a8c1e713f5 0x1e442ee41958f56 0x31c62a88c708bbb) (w 0x38da6adc68b1c55 0x179c7b04db58aa6 0x88621282209c13 0x2f22272c76709c9)))))) (q (q (q (q (q (w 0xe5450d4bc99022 0x1ace3b586b29437 0x47a3b5c00517ed 0x3ab474a411f8f1a) (w 0x2616088898497ef 0x1672710c5311ea9 0x1d343d1459d8bce 0x6e194801a8f47)) (q (w 0x1bda47fc68b11fd 0x1dfc38f46f784ba 0x1c36275870c8e3f 0xa6234fc1ff0d3d) (w 0x1dec57342998cde 0x36a63338da895cf 0x3f1a5dfcf23177d 0x203c4d14e2b8f06))) (q (q (w 0x38de3bd8dd29347 0x1e7a610c78f1841 0x199c611479f8eca 0x22e1c2808a8ccf) (w 0x21da5e0c0751781 0x400420948778e9e 0x2260d680888827 0x2fc05b82d70161)) (q (w 0x308e67e8c5c85af 0x308a67ec53d1c35 0x19ec54a4c239d62 0x31a40c04e499396) (w 0x79c738418183ee 0x122c78241f7902a 0x20243d588d498d3 0x7dc2cc8b2491ab)))) (q (q (q (w 0x398640a8e5783ce 0x183e2db85d30c1d 0x393a74acb5b19e9 0x1e2c74a4e4f96b6) (w 0x26a46398b5a9d2b 0x3b2e7c0846898e7 0x3b4654186771395 0x386a5c4cb8917d5)) (q (w 0xb4c32b4beb9116 0x3b963c3874d108e 0x125276fc80d1dbd 0x19f44e54efb8012) (w 0x122c3864f0394a2 0x19045358645177a 0x19b44dd46458dde 0xa2c660470d94b2))) (q (q (w 0x3c164048b829983 0x11ec23e877911b1 0x29c45d88a728ef3 0x20143268d209763) (w 0x160452b4f238bae 0x1b042824f4594ca 0x2c08d85d89eab 0x3d641bb45d98f22)) (q (w 0x2c0404f5d8746 0x36241304081800a 0x3d7e2c68a449b13 0x3d86340848f0c75) (w 0x3db608481131241 0x1e3430c868115f5 0x3dd6079823295f7 0x3de63c485d71dc1))))) (q (q (q (q (w 0x3e06533858114b1 0x14dc1584f8f8bae 0x16fc26c8f8f0c12 0x38243044f8f9f02) (w 0x23047c78e990baa 0x3a664028f810b7e 0xa727c7c3d7169d 0x48c74d4ecf9d9e)) (q (w 0x1d5419a8ece9d37 0x17940e38fee9d9f 0x3e4e7048610838f 0x3e6630684f30c21) (w 0x2f92313c6270c99 0x2fa7d1c3290706 0x1cc6894fa58a02 0x132c27c8b669a27))) (q (q (w 0xd0c070801a9f4f 0x22d440d88671696 0x3b5200dc36510d2 0xe9468840e19716) (w 0x225c6de4d11865e 0x5542db85a69f53 0x1c1c39d87e48b4f 0xf2c19083570e1e)) (q (w 0xabc75684150662 0x33044d68b0f04fa 0x10f4079821906a2 0x33e43438286882b) (w 0x21bc21f8a9705d2 0x33041af825b155e 0x10541a8822f07ae 0x255407980030432)))) (q (q (q (w 0x2864500841d071a 0x33e46cd8a50882b 0x2a2c76889b50b1a 0xd7c19382371986) (w 0x10fc4378aaf06c6 0x1d84653835107ae 0x272c20e838d0efe 0x24e4457826086c7)) (q (w 0x1f8c54586d1046e 0x19c43c485d71d46 0x3b446868a951012 0xd8c10282251506) (w 0xe3420a89cb05ea 0x29bc08a8a010efe 0x6ac07d87610b02 0x7444b881e5121a))) (q (q (w 0x5240ed81e71432 0x1e0c274436381e6 0x1d45d54415846e 0x3cc07588d08e1f) (w 0x24e610e8286915f 0x3012416cb291059 0x5542b94487890e 0x1cc53f41558f56)) (q (w 0x310c1f5831e8ae7 0x109c2358467055e 0x1eac2f287e6863f 0x29fe34284b887d7) (w 0x1d8c5e2882315ed 0x202c6c848238712 0x16046cd8a6e961f 0x18647818e4914c2)))))))) (q (q (q (q (q (q (q (w 0x3b444e5866d1516 0x2f162538d829757 0x3016537858114c1 0x310e089810911a1) (w 0x3e7218dc2d50635 0x33e619780f301d6 0x1e6a6c1c58914c1 0x29ea6c8c77f1756)) (q (w 0x3b461b18e499b06 0x310c0398d910766 0x29843b0858114de 0x16245898a7a9b23) (w 0x29bc62180eb11a2 0x3c0e0798a610b02 0xecc6cf8ed11885 0x1ec530858114de))) (q (q (w 0x1cf46f64d9f9e06 0xf3e3a083ce9bdb 0x367c528858d14c1 0x3b462c68a509b3f) (w 0x2e6277ac1131de9 0x153c4684b99865e 0x29bc1d88ce11dea 0x23f2781ca610b02)) (q (w 0x22bc0a04fad8212 0x39247d685731626 0x15ce530858114de 0x3ebe3f78e7115d5) (w 0x3ebc08a8d911401 0x367c6ef8f030ae6 0x16045378e490bae 0x15ce5308ed114c2)))) (q (q (q (w 0x29bc621813506c5 0xd8e2b98a610b02 0x3b42621cf531401 0x2bc457813915d2) (w 0x39146b082e3183e 0x1d3c3ab8ab30fce 0x76c1b18cd9196e 0x367c2b981e50bae)) (q (w 0x29842c08a6f0f12 0x21245db48af9c92 0x2b2c1e288b906b2 0x1b44370843b046e) (w 0x3a8c55987e71516 0xbd46868a951e9e 0x24343a787570936 0x7942eb8cd9196e))) (q (q (w 0x2eac19187890ec2 0x29bc6cf89cb0ae6 0x28643bf8a610b02 0x15cc09b8362952b) (w 0x2a5409d88ae86c7 0xd743bf8d0d1e9e 0xd8c66c87410ec2 0x29ec0e8858114de)) (q (w 0x2eac50c83231b06 0xc8e5308d9f0ae6 0x28046bb8cf9177d 0x336465b87410646) (w 0x360c53d878906c6 0x1604537812b135a 0x79c724432394c2 0x134a191c5730646))))) (q (q (q (q (w 0x81439c4363894a 0x1ab41aa835707ae 0x117e201845e894b 0x299a2b9c68b1fe5) (w 0x14f478247398196 0xafc28186ce915f 0x276c2eb8192857f 0x3b045f481de935b)) (q (w 0x25e436c88d50fd2 0x11f478641df9012 0x122c2548fad1d12 0x16042188c3113b2) (w 0x19b423b89d7135e 0x277c2b38f29201a 0x77e4bc866103be 0x123475e8ddf0f35))) (q (q (w 0x38442e787790b92 0x1fd465289cd022a 0x46429e89e70c12 0xf643c48fad12f2) (w 0x20242eb850d03b6 0x31c42398e748863 0x1fdc17d84108acf 0x9746ef8f428823)) (q (w 0x279c08c8c86952b 0x2eca5dbc9d71757 0x3c9468e8e89076e 0x175c2bb85911232) (w 0x129c21e86ad04ba 0x24f42c689d50326 0x19cc54a8bb70346 0x307e4ef89d71e86)))) (q (q (q (w 0x31aa68ec4ab1bfd 0x307c4e785210b12 0x3c8467689d913ae 0x15743938c1499db) (w 0x231455887290542 0x1fc435686731186 0x157467686fe8abb 0x1ab454a867313ae)) (q (w 0x33c22aecbb70fe2 0x157417c88f703c6 0x307c4e781931e42 0x1dec150455d9e86) (w 0x15745db8a950e53 0x23166628d568abb 0x1352313c7410c4d 0x37ea54ac48f00ea))) (q (q (w 0x2441c8bb780ea 0x12a403c8e0a982b 0x33b62998dfa983f 0x28e26bbc4d91ee1) (w 0x1d0c7674d83842a 0x38846238eea9b23 0x12b42ea8f0e9b3f 0x1a0c10b84bc9bff)) (q (w 0x30843f0857e897b 0x25140c984b31c8b 0x12f45ef878f042a 0x1e3c7224e4992f2) (w 0x9f40ce8dd89c8b 0x3914259894500e2 0x349c72484bd17be 0x2de45c08755066e)))))) (q (q (q (q (q (w 0x25e4139824706ea 0x2de62c289d8833b 0x25e45ef89d5033a 0x24642cb89d4833b) (w 0x360c5aa419d833a 0x25e4139819d048e 0x1f40148cde833b 0x3e8418582b30986)) (q (w 0x3efc10b84bd04fe 0x91c7548683009a 0x246408a8b788053 0x1f64ea819d0b2e) (w 0x246408d858713b1 0x3efc6c18d2b128a 0xa403e86891306 0x1f61238979033a))) (q (q (w 0xd7403e8b451e41 0x20340ca407d84ba 0x287c2c58918833b 0x366c2eb875313b6) (w 0x9ce4eb807d1b5e 0x27743408d9f1e85 0x129c13989e50aba 0xc03e89af13aa)) (q (w 0x9ce649857e80fb 0x64c4eb858d00f9 0x3b644bc8e1280fb 0x64c5e7819300fa) (w 0x64c5438b1e80fb 0x77c2188c86897b 0x1f44ef877b1de2 0x10c60c98f430bae)))) (q (q (q (w 0x3c940ed85cf1f51 0x24644ea85d7022a 0x16242c8858d13b6 0x27944bc81a3127a) (w 0x10c480e81930f22 0x3fea03ecbab00fa 0x1f44eb443181de 0x157666d8e3c80fb)) (q (w 0x2ea4c1c8111ec5 0x1d449c49af8126 0xfc4182831e9273 0x33c40c94305901a) (w 0x3cf44ed8ef7063f 0x1f64eb807d139e 0x2c3a1f8c22f15f5 0x14324eac3150d0e))) (q (q (w 0x275c2c089d90bae 0x279a286cf431012 0x26b40ef8ca5097a 0x3d0c2f8807d139a) (w 0x256a0efcf21139e 0x2d7c28644bd81fa 0x77c21e87a91232 0x273a0efcf430be2)) (q (w 0x131c1c68b5f063e 0x3d0c2f8807d139a 0x131e3bf8d0c863f 0x3884286cf370f35) (w 0xc7c03e89cd0efe 0x1fc43ae81931e86 0x1e6a4d6c1df13ca 0x27343bf89ad203a))))) (q (q (q (q (w 0x27943f8875d00fa 0x341a4d6c31f03be 0x3c0448c49d989c6 0x3d0c0c985d70f52) (w 0x2a5468a49db935a 0x25143308fc31e6e 0x279449e859b0346 0x3d0c7d685d703be)) (q (w 0x124a2cdc19313ae 0x1b3401b87530c6e 0x9dc556864d1c0a 0x145c1db830b04e2) (w 0x2346078149017e 0x39d44a2806b01de 0x166c2de85b70ace 0x1f47d681e50c16))) (q (q (w 0x1e247a185d703be 0x3c844e787b10326 0x26b47a189db101a 0x175c4d6817484ef) (w 0x10620bacf430326 0x3cdc80e8d1507e2 0x131c0da83f1883a 0x273c17d817512b6)) (q (w 0xc7c03e89cd1dbe 0x1d747a181930bae 0x26b40ef89e50fe2 0x32920bac27711ee) (w 0x1f44e682fb07e2 0x77c4f287f1063e 0x18220d6c93d035a 0x3d0c0c985d7101a)))) (q (q (q (w 0x2a5408f43f1935a 0x3f0c79b901d1a2a 0x6b43cd895b0cc2 0x25e40ba83f1139e) (w 0xc7c03e89cd0efe 0x1d747a181930bae 0x26b40ef89e50fe2 0x256a08fc27711ee)) (q (w 0x3d0c0d6859b03a2 0x9dc47b89ad0326 0x381433084c682eb 0x16dc2b38dbd128a) (w 0x25e47d681750b7a 0x77c4f2807d139a 0x1d743c485d7063e 0x64c7a1811f135a))) (q (q (w 0x1dfc3d489190a1a 0x1d7418f807d139a 0x47e0ef89e50fe2 0x47c4e78c6b1e41) (w 0x64c7a185f1135a 0x47c45b89e6823f 0x273c1ec84c682eb 0x279403e89cd02ea)) (q (w 0x77c08c8f37063e 0x246208fc11f13ce 0x76c0e58175897a 0x6b67a1807d139a) (w 0x3d2c75c8fa9196d 0x3d0c2eb8979035a 0x47c07d81930f12 0x40740d189ce835b))))))) (q (q (q (q (q (q (w 0x46425389e719e2 0x64c4eb81df13ca 0x321c0d6893d1e86 0x7540ba427793ae) (w 0x1f44e689cf16be 0x3d2a03ecf430be2 0x129c80e41198232 0x4644f381a31e6e)) (q (w 0x77c4f2827700fa 0x24f40c9811f13ae 0x47c07d8577035a 0x1f67a181930bae) (w 0x362a08cc4eb1b79 0xffc3b9851918aa 0x377c150411f862a 0x1bcc3bd873882eb))) (q (q (w 0x68e4078b768327 0x8c443688491b11 0x31b48058dc6835b 0x1fc44578a6c83bf) (w 0x1fbc71381df14de 0x8c61d889a083bf 0x11ac67187071cfd 0x9de213878b0756)) (q (w 0x2abc414818b06c1 0xca4740885910c2 0xfb413b89f3046e 0x252c118807d01ce) (w 0x16f427c8a6f14ce 0x176c6e385bb1322 0x14f472b8e711326 0x82c4de8b250b52)))) (q (q (q (w 0x294c3c987990fde 0x352c54f81df12d2 0x32f47fa87a68317 0x1fc453781df98da) (w 0x352c54f818b14da 0x176c3d3418b8fde 0x32f46a58c6d1ce2 0x1fd43ff8a6f14c6)) (q (w 0x1fbc0c58a0b167a 0xc7e2c88a528317 0x62e0c583d9924e 0x16ec38986df1b8d) (w 0x3dcc35b853d0b6a 0x19943358a651486 0x1c621f8c7a50cc2 0x14b43f484bd9d5a))) (q (q (w 0x16ec6e385db0dbe 0x3dcc35b81790b6a 0x1f32286c7a51326 0x1f225ec6bd097a) (w 0xfb474042318462 0x2f746ad451981ce 0x19fc37d45679f1a 0x166e3c386d90c32)) (q (w 0x271235bcbfb00f9 0x2a7c529818b03ce 0x14f43428bea8df7 0xbc404382aa8e0f) (w 0x229435882a3040e 0x17f42fd84bc810f 0x1b647c58ea31b8e 0x1e944c9826b11aa))))) (q (q (q (q (w 0x255c74389c4840f 0x3ab42fb8c070dc2 0x1af452987cd1326 0x1ffc53185bb167a) (w 0x282c3fa8a6f0fde 0x218c74042a38df6 0x2b5c59b88b913e6 0x1434532849b0972)) (q (w 0x81c53383f10ef6 0x298c3fa8a6f0316 0x1bec59e8a0b0ffe 0x30c468d42ab8fde) (w 0xa8c18b81eb0556 0x1b841fc894b01ce 0x301c629807d0da2 0x294c1eb8ead0ee6))) (q (q (w 0x1af43e687c70bee 0x1e944c984d90b76 0x298c3fa8a6f0316 0x1bec59e8a0b0ffe) (w 0x1c142fb42a38fde 0x17442da87e91a86 0x2ee2155ceb31b8e 0x39743e6873b0e0a)) (q (w 0xb543d285d10b6a 0x2c041a042f19d5a 0x352a25ec32907c2 0x1f45a08f31069e) (w 0x9742ed82d50a1a 0x3504785831703d6 0x371c515873b1d76 0xa8c1558ead05e2)))) (q (q (q (w 0x1fbc59e87f514de 0x282c3ff8a631326 0x12f216ac18b0df6 0x38c1dd434f81ce) (w 0x1f416a89990636 0x35044f9894b069e 0x28ac39d878b1d76 0x294c1788dc70bb6)) (q (w 0xa8c155841b1d5a 0x62c0d5899305d2 0x1434532875f0c3e 0x1fd453787ff14c6) (w 0x1fbc37d8b3d1416 0xd6409d83ba8547 0x199c51582051332 0x16ec3558f191b8e))) (q (q (w 0x2b845858b6b0b6a 0x299c2868a650f4a 0x26f41ae8773040e 0x40419686a68557) (w 0xd8440c826101fe 0x2abc452884506be 0xb0c437887110e6 0xaac1eb8bc3087e)) (q (w 0x288c534899312d2 0x299430b8a0b0356 0x299c4de82370a1a 0x16ec6e342ab840e) (w 0x3c1c75982c38b6a 0xb566e289931e16 0x1d7c30f82ab14a5 0x81c53383f10ef6)))))) (q (q (q (q (q (w 0x10742868a650316 0x1ffc53182d512d2 0x1fbc59e87f514de 0x1aca155c6fb1416) (w 0x10fc5218871114a 0x1b841eb86ab1ea2 0x264c1e087cb0f8e 0x1dcc2868a650f4a)) (q (w 0xc6e7a88d1a85e3 0xcb62da8dc70dbe 0xaac78e8a5305e2 0xfc430f81ab1326) (w 0xa8c0c5820714ce 0x298c16a8969083a 0x2cf43fa8a6f0ffe 0xaae37d8a0b0fde))) (q (q (w 0x298c3fa832d14dd 0x1bec59e8a0b0ffe 0xc6a16ac2a30fde 0x298c16a83c10dc2) (w 0x3c7415187ef0ffe 0x282c3fa8a6f1326 0x1f452986fb167a 0x24140f283d885ab)) (q (w 0xaac16a89bd05ea 0x1ffc531807d0316 0x2daa155c6fb1416 0x33a474a86e11786) (w 0x1dcc6e282ab13e6 0x62c3f7899300fa 0x1e943ff8a63167a 0x1bec50587f514de)))) (q (q (q (w 0x17ec73d8dc68557 0x264c69087a50ba2 0x371a16aca2b0586 0xb0c65e86090a6e) (w 0x1ffc531878b1456 0x1fd453787ef167a 0x13a2178c6fb1416 0x26f467982f51b76)) (q (w 0x24146a48f2d091a 0x187c2c8892703ca 0x299c3bd850d14ca 0x1d0c15582a3040e) (w 0x1af40c582d514a6 0x1ffc5318b3d0f16 0x1bec50587f514de 0x3bbc266431b8fde))) (q (q (w 0x26dc1de813d1162 0x29944de88c50d2e 0xc6c368833b14ce 0x1c6479686d10fc2) (w 0xfe44a580e71a92 0x371c35e8bad0f9a 0x294c17885d10bfa 0x28ac16182d50e86)) (q (w 0x143430f89930f16 0x81c53383f10ef6 0x298c3fa8a6f0316 0x1bec59e8a0b0ffe) (w 0x4f615582a30fde 0x1af45c38c150931 0x26f479686911d7a 0x7444b4841d1c56))))) (q (q (q (q (w 0x35242c88927197a 0xfc42868a650c3e 0x29bc0c5820714ce 0x282c3ff8a630fea) (w 0xa8c3f786fb167a 0x62e4f98a530556 0x33a40c5413d827a 0x29bc09e828b0dc2)) (q (w 0x1bec5058b3d0fea 0x1f209ec9930fde 0x176c6e3418b87fe 0x313c00742a38ba2) (w 0x19fc14a42ab98e2 0x1eac3f342958c32 0x16bc53042d58f0e 0xc6e36c89e285e3))) (q (q (w 0x2efa196c80f16f9 0xa721dec741074e 0x1bc52543c18796 0x14fc62384cd1c22) (w 0x11c21e5c78d094e 0x19c403e40298052 0x13a62c68a0887e3 0x1252085c0670215)) (q (w 0x37da082c10b020a 0x2762085c86b0b96 0x121c6d445af8bc2 0x2962243c3290686) (w 0x8dc00d45cb846e 0x5f40228ed48037 0x96a0bec53d1716 0x1e0c00d45f785b6)))) (q (q (q (w 0x297a00dc329070e 0x174c2d343878b22 0x17ee2c08a5e8b4f 0x12522fec58914bd) (w 0x199e64f84a70d8a 0x2adc1b282cb1881 0xb2e19483890efe 0x344c0a080670929)) (q (w 0x1a9e3c48eb48ce3 0x3a7c29885af1bed 0x1ac653c8d510f12 0x14641f685b31749) (w 0x128435846b38ec6 0x29b2358c6db094e 0x1b1652f85810b62 0x3a7c6a885310215))) (q (q (w 0x1b140f3858114da 0x297c53c89330d62 0x42e52783870bfa 0x38cc2a78ef50929) (w 0x17f62c88932870f 0x73c1c346b194be 0xec41c346c58762 0x26a442383d48db7)) (q (w 0x4247644705853a 0x34fc1a8473981d6 0x1d7e1ff8d7d15b2 0x56603e832f02b1) (w 0x26923c9c07b19c9 0x125419b8c9f0aa6 0x45477a89d11192 0x1ea61d1807c8f33))))))))) (q (q (q (q (q (q (q (q (w 0x1252435c4a714ed 0x1b3a45bc1230236 0x39ac49c8bb70e1e 0x377c387c3150d22) (w 0x23de29e88150702 0x205421083a90e1d 0x175c74a470f8a7a 0xdd44168d529233)) (q (w 0x20b67ac87911ae2 0x381249cca911f6d 0x196249ec685094e 0x175428f46598b92) (w 0x1d44462451f8942 0x109c2eb8c4d0fd2 0x24f438788150f22 0x16444a445d58a7a))) (q (q (w 0x16445304945921e 0x16f40044957926a 0x78463b8c750c26 0x138c32c495b902a) (w 0x3744a2465989b2 0x37a44a240dd825a 0x37606e88331696 0x16444dd80571205)) (q (w 0x2b5a06ec07d01ba 0x37c19e812d9e2a 0x249449583ed0ef6 0x1f406e890f125a) (w 0x30f407d820512ae 0x356c2808cd90cc2 0x6ac0f4845b1c5e 0x126c3a786d10622)))) (q (q (q (w 0x246473886090012 0x65453b8c4d0fd2 0x256c32c84270bae 0x24f42ea83a30756) (w 0x205421088f70e1e 0x299a06ec0070a7a 0x38ba22dc77d0ef6 0x161c18f45d58622)) (q (w 0x3daa387c0dd063f 0xc0398ed514fe 0x3202419c48d09b2 0x37606e88330e1e) (w 0x109c0ca8eb30011 0x1664309470f902a 0x37438748338c22 0x16044a440dd8216))) (q (q (w 0x1a2c735470f9296 0x65475987a691ef 0x256e0858815084e 0x345b68885131d) (w 0x173c6de49798022 0x26663c8811b188e 0x48c6388ac7001d 0x266440e49a58f22)) (q (w 0x256c4bc89a50f22 0x1a14588481d81ba 0x26960918b1292b7 0x269426d811b11f9) (w 0x46c26d48fd92f2 0x269618f8c8092f3 0x2c9427c899104ed 0x205418f8c8103ce))))) (q (q (q (q (w 0x207447e83c90a7a 0x290206ec10b01ba 0x38a213bc0dd0c56 0x154c63085371896) (w 0x1de46eb8311057a 0x23240a385cf105a 0x4544c28c7518f6 0x9dc0f383ab130e)) (q (w 0x29042c08a430f22 0x108440a80dd1316 0x291206ec35d0216 0x9de52080dd0b12) (w 0x95a40ec3231269 0x87c7ba482d993e 0x1de6416877891fb 0x119481a888b1cd1))) (q (q (w 0x261e5168a62905b 0x2e42f7806f12f1 0x1c6434582bf0d9e 0x3cac0f685410e36) (w 0x26846c38c850336 0xfec1fe83a31016 0xb7412583ef1b16 0x32240ff8bfb05be)) (q (w 0x20b20cdc32f0746 0x202c50a8c89109e 0x42c0cd878b084e 0xcbc1d1827701ba) (w 0x47c6c7419b80fa 0x66c4cd881107fe 0x47e085807d0746 0x4a0cdc5951961)))) (q (q (q (w 0x17947f7424b8f5e 0xafe248800884ef 0x16721d1c5d105a9 0x2fb21ffc6e5095a) (w 0x3cc0758cf3191a 0x6bc51045ef865e 0xc160f083048d9f 0x99a3d7c42518f9)) (q (w 0x353c2238bdb0072 0x19cc10488711086 0x109c22f403985ee 0x282c1e98a6e84cf) (w 0x19ce2cf817e88bf 0x20462de85b70011 0x295a070c53d01c1 0x1a82416c7670eca))) (q (q (w 0x17c23e46a185ee 0x2fe202fc1410862 0x1ab43b288a51562 0x210e4ce807c8863) (w 0x134432e902d09a5 0x148e29188ec92f3 0x259a4c5c1130929 0x120c518499b8b02)) (q (w 0x4c5ce44838d5a 0x26762dd8009001e 0x384a4c5c98b1c25 0x35e24c5c98b0212) (w 0x327466a49ad821e 0xa262478288939b 0x69a1c5c38b1ccd 0x54a21cc0a50872)))))) (q (q (q (q (q (w 0x273e21c817f0122 0x27464088f8308f5 0x3e424ebcfed1c09 0x12c4bc49db8012) (w 0xf9c4a549798082 0x3c77d49dd9416 0x16f47c185b713bf 0x277e00989de93c7)) (q (w 0x279637285e71771 0x92c4edc00f13b5 0x16e42e089de93cf 0x92e19c824a942b) (w 0x2b8a19cc53113bd 0x3a946b04a21883a 0x175c15888811c12 0x193479a86269447))) (q (q (w 0x143c62d4a318e7a 0x276442587e309b2 0x18440ed85c894ff 0x2a4627184d90c12) (w 0xd8a477c1b911dd 0x27621b1c9df1cbe 0xff403e4a958f12 0x35a42eb884a87fb)) (q (w 0x35d2570c7410e7a 0x14545dc46638cc6 0x2ab63c485e7155a 0x1cca580c5891375) (w 0x1aec34b4b118cca 0x142c2568be70e32 0x77418c8cce8a17 0xc66699807c83bb)))) (q (q (q (w 0x29a162c5ed0589 0x27ec4df40a78bda 0x26e22f6ce3b1602 0x382476e85af177a) (w 0x17b4377880d09e6 0x26fc2c089bd0f12 0x26f42eb860d1602 0x2c044df880d0b02)) (q (w 0x164448b45ed9376 0x26fc2f681e70d2f 0x38ea2f6c9bb1602 0x272469b853d1aa2) (w 0x1a5c58089bf0bda 0x12844d645ed9376 0x27ee3428c8a8d2f 0x33f2569cad300f9))) (q (q (w 0x2fbc4d94b1f8d0a 0x182259bc9cb0eba 0x12a45dd8e5f1fe2 0x14dc1964b3d98e2) (w 0x175c5438edd1683 0x2d143fe89c8968b 0x1fbc3fa89cb1182 0x26ce2f689b29393)) (q (w 0x1fd44d949c99392 0x44e489bc968b 0x26ca4e4cb451396 0x26ce4e489bf0ffe) (w 0x225637088950fc9 0x1e943f290371fb5 0x2d162f58d049393 0x37642bb804f1735))))) (q (q (q (q (w 0x1f25aac1151c7a 0x1da441344a5894a 0x3c6078807c8ed3 0x209e27185e11e2d) (w 0x3402199c33300f9 0xec403e4b5f8e7a 0x2dae42a8db08763 0x2dde6a8880d1c11)) (q (w 0x1f2203c40700f9 0x84c03e421f843e 0xd4e1a9807c8427 0x1f21abc35700f9) (w 0x2a8c03e4aa19542 0xd561aa807c9547 0x1f21f7c3ef00f9 0xd6403e43fb87f6))) (q (q (w 0xd461a8807c86b3 0x1f2561cac300f9 0x3d403e4aa5954a 0x3e619d80f881eb) (w 0x1f2076c0ed00f9 0x3cc03e40eb81d6 0x1dce3b9807c81e7 0x1f23bbc33b0eed)) (q (w 0xebc03e47758eea 0xece1d9807c875f 0x1f210cc21900f9 0xe9c03e43a5874a) (w 0xcbe197807c874f 0x1f220bc33b082d 0xcc403e43498692 0xfde1fb807c8663)))) (q (q (q (w 0x1f210dc21b00f9 0xcec1dc4225844a 0xede19d83b68773 0x8aa113c33b044d) (w 0xcec116422b8676 0xd2e1a5807c845b 0x1f2205c40b00f9 0x2e5403e44098812)) (q (w 0x2df65fa807c96f3 0x1f21fac3f500f9 0x321403e4b8199fe 0x2e6e647807c972b) (w 0x1f25cecc9b00f9 0x2f0c03e4ba59802 0x2eb6641807c9757 0x1f25dbccdd00f9))) (q (q (w 0x319c03e4bc39992 0x2f76661807c979f 0x1f25efcca300f9 0xcec5944beb994e) (w 0xd161a2807c9653 0x1f2502ca0500f9 0x35c403e4bed9b5a 0x26364c6807c97df)) (q (w 0x1f25facdc500f9 0x35fc03e4aff95fe 0x2b6656c807c97f3 0x1f25fdcc4900f9) (w 0x34ec03e4af995f2 0x303e6fa807c9803 0x1f2618ce3300f9 0x385403e49a19342))))))) (q (q (q (q (q (q (w 0x3126750807c9883 0x1f2625cef300f9 0x385c03e4c4f9cda 0x316e79c807c98ab) (w 0x1f25eacbd500f9 0x11bc03e4a339466 0xc96192807c88df 0x1f22a7c54f00f9)) (q (w 0xcec277454d8a9a 0x319e670807c89df 0x1f2635cd0300f9 0x345c03e4c6f98de) (w 0x24c6498807c98eb 0x1f263bcccb00f9 0x297403e4a8f951e 0x31ee725807c94bb))) (q (q (w 0x1f263ecda700f9 0x3c6403e4c839cc6 0x31e663c807c990b 0x1f23e8c7d100f9) (w 0xcec06f4c8799ca 0x322e7a6807c81bf 0x1f2646cf5b00f9 0x54c03e434d869a)) (q (w 0x323e745807c82a7 0x1f2649cdeb00f9 0x2cbc03e4c9b9c5a 0x328e741807c965f) (w 0x1f24bfc97f00f9 0xcec7fe4ca59efa 0x32c67de807c994f 0x1f2209c33b0825)))) (q (q (q (w 0x23fc03e47c38f86 0x247e48f807c91ff 0x1f21f2c3e500f9 0x8cc03e43018602) (w 0x2a4e549807c8467 0x1f2654cca900f9 0x2efc03e42218442 0x1ba6374807c977f)) (q (w 0x1f230ec61d00f9 0x214403e44b5896a 0x32e065807c90a3 0x1f20c0c33b0301) (w 0x2e6403e4cc39eba 0xc8e191807c9733 0x1f2664cded00f9 0x344403e43cf879e))) (q (q (w 0x333e67c807c9997 0x1f22f7c5ef00f9 0x64c03e46db8db6 0x207640e807c8327) (w 0x1f21c3c38700f9 0x2ae403e46c58d8a 0xef61de807c9573 0x1f247ec8fd00f9)) (q (w 0x1ce403e4cd59b2a 0x1e4e3c9807c8e73 0x1f214ac29500f9 0x273c03e475f8ebe) (w 0xcee19d89c880fb 0x2ddc0fb8827207d 0x27262eb87891aa2 0x24941dc859701b9))))) (q (q (q (q (w 0x272612e8a5f1392 0x2124131820506b1 0x126c6cb864b1172 0x3bb43688575024a) (w 0x15c39e874f0ea2 0x114c48187e70fd2 0x165c5208e7103d2 0x1adc4f88d6f046e)) (q (w 0x202437789c90f52 0x3744188828b0256 0x1dec2eb8789131e 0x15e52c866d0702) (w 0x114c325ca031411 0x39c466c874f0fce 0x1d7440485d70f12 0x165c52049c98702))) (q (q (w 0x19b43bd89c9139f 0x15c32549c994b2 0x1dec3ae866d1392 0x288202bc38114b2) (w 0x19c55c464b8206 0x65a4e4c143028e 0x33cc379880d1936 0x1bec1d88c311392)) (q (w 0x352c3b08a6d1326 0x294c2c8892703ce 0x1cc3298f6a832f 0x1f946798e070dda) (w 0x105c4238d53078e 0x11ac23382af1652 0x278c63684270f16 0x20340f385310c26)))) (q (q (q (w 0x135403d89bc9443 0x27cc4c486610cf6 0x14c430984f91442 0x264c37d85db0546) (w 0x249c0f38d4b14da 0x20340cb8a530b22 0x2f046b98c5c9443 0x26f4532807b0f3a)) (q (w 0x19a433d866f14ce 0x6544f989890cc2 0x14c44f182c30b92 0x288473e86110a4e) (w 0x29b44c986fb101a 0x164449381e71a96 0x235a0cac19714a6 0x50c0a380e900ce))) (q (q (w 0x176c7c141979766 0x6540fb8815164a 0x79c6a58bb311ae 0x7de5298591124e) (w 0x2054592857309a5 0x6542b9c1e70a7a 0x65c0fb8041009a 0x164449381e71a96)) (q (w 0x20540ef419794a6 0x16444938d4b03ce 0x166c53341f794a6 0x262465a866d0e92) (w 0x1bec0fb85c909fe 0x79c592853d032e 0x82c2f688151cae 0x27cc2c889271a96)))))) (q (q (q (q (q (w 0x16340ca86ef01ba 0x264c0ca89a114a6 0x294c2c8892703ce 0x19b43838a66832b) (w 0x352c4c986fb1312 0xeac4f983b5137a 0x164449381950762 0x3594536419794a6)) (q (w 0xeac4de86f3032e 0x249c0ca8381076a 0x294c3b086fb0b22 0x65e30c8f60832b) (w 0x1ae438e84f10c71 0x1d4c51e865c83ef 0x1eec3728b570e9a 0x4062105c4ad0bce))) (q (q (w 0x2b6a2cdc00f0012 0x16044b4466f87ce 0x104c5d546fb92ce 0x126431684571616) (w 0xc5dd8363099a 0x288c46085d71d6e 0xac428a852709b2 0x20143c48ae1162a)) (q (w 0x146c44082e301a6 0x1eb4198875886c7 0x115e356866e8827 0x1fdc4a1876910e1) (w 0xce629383388c5b 0x19be1fa8c3f02a5 0x12523a4cb2f123d 0xddc55280cd0096)))) (q (q (q (w 0x2cbc19783a51262 0x1bb23b4c0d30f16 0x2ef454a46ed998a 0x175c3088e710672) (w 0x129c5b886668f3b 0x13cc27a87cc8ccf 0x11462f584509287 0x1a244158c2d0fd9)) (q (w 0x1d3c2bb8e9d0dca 0x129c3c685750ea6 0x1fb43278e049443 0x15dc5918c2d1496) (w 0x1e342ba85530e9e 0x10e41fa4a23894e 0x2e8c396407d80fa 0x1ee221cc7651b26))) (q (q (w 0x1cb61f387670fee 0x15ea51ec0c50249 0xaac09285cf0232 0x127c6f94119881e) (w 0x127e0858a168557 0x221c7cde3071d 0x9c7c68f9b0b9e 0x36f254aca1d091e)) (q (w 0x307258ac5b50b76 0x21525d1c53d102a 0x2d840ef41cb8396 0x294c2c28a412046) (w 0x2f06409843d0be2 0x129c7c58f3b1e45 0x2f0452c878d131e 0x3cc1d983509783))))) (q (q (q (q (w 0x183c2ef8b6a983b 0x3b6c559460f9012 0x175c65b8cd90936 0x2acc2bc4b6b9012) (w 0x841074c3f8f12 0x2ac469e843107ba 0x227444d82f305da 0x8629286ad037a)) (q (w 0x6f63f184590fd9 0x1d447768c550949 0xf5c119420f8e7a 0x228455882190e42) (w 0x1be466388c318aa 0x83c0de86d11e22 0x14943c480210b9a 0x2d840f185ad1206))) (q (q (w 0x1b6c3f886ad0356 0x190421e8a5b14be 0xec439c825d105a 0x199403d8b791292) (w 0x12a4700402194ae 0x1a4414382191142 0x1ec39c8021062a 0x1ba404e40218762)) (q (w 0x7640f183fb1a52 0x123c119803717d6 0xec41128c6700e6 0xbb60f18230841f) (w 0x2644179c70d0f35 0x263c3ae87f31536 0xf761c8877f04ba 0x6416383bf0045)))) (q (q (q (w 0x105414e80e508aa 0x1b443708cd514ae 0x1af40bc8a591292 0x9ac61d8b4f180e) (w 0x202c4c78a610f4a 0x36c41ee84ed14be 0x175c2f085e714aa 0xe444c78c171642)) (q (w 0x1f8a00cc78914be 0x8e3c487ab0bc2 0x5e6194838906c9 0x462163c4c30ae9) (w 0x4663a587570666 0x291453d8bc914e1 0x277a1eec997141a 0x10563858c6d029e))) (q (q (w 0x10c6253868916ad 0x27842bb813706ad 0x4541de44598c9a 0x190c70643bd9c7a) (w 0x7942a646438936 0x1cec3a583568dd3 0x1d9c1f68cbe8e17 0x20b62eb8f928e1b)) (q (w 0x1004339c673030d 0x201c1334401851e 0xd940c68bd084cf 0x1724410418d8652) (w 0x39f2410c4d909c6 0x226e2eb8d5109e6 0x122c35c868b0c69 0x19c0898140913b)))))))) (q (q (q (q (q (q (q (w 0x3bc07484da9643 0x2f260ca8a9e96af 0x2f4619483e11bf1 0x11925caccf31729) (w 0x1352183c80b060e 0x2322633c68b1072 0x31d46794ac19582 0x30261f18c0898eb)) (q (w 0x1c566038ead0e29 0x1e0c11b838b06c9 0x26f4193832f13e6 0x1e0e3bf82a08717) (w 0x235c65ac33306a9 0x299c23b857d1572 0x1e6c33d866d14da 0x1dd40c9813d153e))) (q (q (w 0x32fe30f8a530ec2 0x1e4662c0f10291 0x6d40d789051296 0x32fa66aca430356) (w 0x32fe6a28a4307ae 0xf9407889dd14dd 0xf5c62483251a72 0xf9465f89bc87cb)) (q (w 0xf9621e8d451486 0x2e5c537cad1153d 0x6241928d3901e6 0x32fe0e6854c9893) (w 0x1e6c3308cb11a95 0x1d840c9813d172e 0x2fac0c4861f14a6 0x34e4537821b1892)))) (q (q (q (w 0x2cd45364a6f864a 0x5145338ab90cd2 0x1e6c6a58a9f1846 0x1dd40c9813d1326) (w 0x86c30f8a530ec2 0x4a24c9c3251a72 0x110259acab908de 0xba4330841d0e3e)) (q (w 0x44413e828313e6 0x264c07d8b350096 0xc9469c8a6f12d2 0xf9430f813d0436) (w 0x264e2be8a9e864b 0x19b45368a4314ce 0x4f438f867b0cfa 0x29b405e8a6294df))) (q (q (w 0x20ec48282e9036e 0x29bc60584410886 0x11c0208b97083a 0x3ec30f813d0006) (w 0xbd465f8904808f 0x352a537c325137a 0x21bc22481ab1862 0x299c0cb8d4a966b)) (q (w 0x29bc59a8aaf0716 0x187c09e88d70252 0x11c55c835701f6 0xf9419289bd13e6) (w 0x2ae41ab83330eea 0xf943ba89f3008e 0x29b2023c325137a 0x4f441d81299b4a))))) (q (q (q (q (w 0x8945cb841d0c3e 0x299c11783e5008e 0x26f463a89f3046e 0x19ec094438b864a) (w 0x8dc533838b0e3e 0x187c09e835f045e 0x107407d8325137a 0x27cc0238225172e)) (q (w 0x19f466a412998ea 0x2abc43784430f36 0x8945cb841d0252 0x4f463a89f3008e) (w 0x187c52987610326 0x11e19289bd07ca 0x734094c9c91a95 0xbd420e890512d2))) (q (q (w 0x187c09e84490886 0x11c19289bd07ca 0x7340d58128839b 0x394c12f41cd808e) (w 0xbd40298357040a 0x235c48281450666 0x15f423b81e51572 0x2a7c0948a6d14ce)) (q (w 0x1e6c33d866d1a96 0x4f40e68873108a 0x294c3b087750326 0x11c19289bd0c3e) (w 0x32c6e98a66808f 0xc944de804713e6 0x1d840c9813d0c3e 0x2f24505404794a6)))) (q (q (q (w 0x17d2023c0470253 0x40cc49c41939e26 0x19c23d41cd8756 0x399a12fc4d50996) (w 0x1340b843258742 0xe2e3a38dcc82e3 0x3862192c32511a5 0x2d6c3f243e59016)) (q (w 0x15f645b8bee8893 0x189a2fac3d71a9d 0x202475946278e76 0x211610f83588e8f) (w 0x2f42439c3390c11 0x3482469c41d0206 0x1dc440287890bae 0x1cb249cc9751c76))) (q (q (w 0xb843cd472d8b66 0x272c3b389b31cce 0x26e2533c9bb1272 0x175c4dd8a6715be) (w 0x3c7a533c6410ef6 0x399c533880905c2 0x272c3b386411366 0x2c044df89bb1272)) (q (w 0x61a3b3c9bb1c6a 0x288a49cc08d01ea 0x272e5de85d70672 0x327c5de89d71105) (w 0x162448b89bf1126 0x129c34089bb0b22 0x380c24589989447 0x275c4e684cb1106)))))) (q (q (q (q (q (w 0x25d45de86450672 0x129c3c686810c32 0x34dc5118e3a8c8b 0x36f23b3c7671386) (w 0x2eaa262c4c50a0a 0x16dc76e4505912a 0x2c044df87670b7a 0x288e1708b36939b)) (q (w 0x26f432289b11012 0x2c044df8d371c72 0x11f477e8fe294cf 0x4544d387410ea6) (w 0x17e43028a671c7a 0x1d9c4d98e6712ea 0x26ec3b08e651126 0x26f432289c30ef6))) (q (q (w 0x34dc58089bf1c72 0x2a5415682268bf3 0x198417086391cd6 0x172427f84f90f36) (w 0x399c08a83a70b9e 0x26ec3b087671366 0x396c32289c30ef6 0x38e44de8b01137e)) (q (w 0x288a170cd371cca 0x19147d6888308ee 0x2c044df8e651126 0x181669b8e39137a) (w 0x18144d8879105c1 0xb8671c89bd0bf2 0x399432285d716a9 0x38e44de8b01137e)))) (q (q (q (w 0x18144d845f99a6e 0x2dc2170c2e10bf2 0x2b1c0848883091e 0x2c5476e85278a4e) (w 0x1d9c4ba85bb0b6a 0x2c044df8e651126 0x17e669b8e39137a 0xb862fc85ed05c1)) (q (w 0x16dc4e68dbd0a4d 0x399444982e10b7a 0x2c044df8e39137a 0xb864ba87671a6e) (w 0x1d4c80885330d3d 0x16c46db8d9b0bce 0x149e34284a71b5e 0x1af45a7889507f1))) (q (q (w 0x1b7c2ce45ed8a66 0xb8455445f99b7a 0x146c7c387cc8c0b 0x19162df88051102) (w 0x1cbc696885d0e19 0x239444785630e6e 0x1cde3bd87328dbf 0x175c6d789c32006)) (q (w 0xb844e089b31cce 0x279a3b3ce39137a 0x186c2098bf30b76 0x321436c8d0b1a42) (w 0x22044c68aff0ee6 0x104e2eb87891456 0x26fa3b3c7671a6d 0x3daa3b3c7671602))))) (q (q (q (q (w 0x28844c58edd00e6 0x1d9c4ba8bbd094e 0x217671c89bd0bae 0x175c4028cbd10e5) (w 0x217439b89c290e7 0x26cc7338591122e 0x181417089c11376 0x26e458089bf0ece)) (q (w 0x16d44ce42e19376 0x1cde2dd8b4c8c0b 0xd8c2dd86e513bd 0x292a3b3c8731102) (w 0x4c275800f0012 0x1e242eb8a87065a 0x1d9c40988c10a7a 0x4ac409835d1182))) (q (q (w 0x220e2c0819490bb 0x4ac42e90230329 0x24940f381de90bb 0x3be20efc8831026) (w 0x1d9c29e8a87065a 0x204c22585d71182 0x77e1ae885d03be 0x77c491858d1249)) (q (w 0x1d9e1da82e0865b 0x77c196844b1a95 0x204e3c689e4865b 0x290242ec5970659) (w 0xcb40ef885d0b22 0xcb62c6895083bf 0x21761d7821906a1 0xe0c3c281af11a5)))) (q (q (q (w 0x1f246ae87ca91a7 0x23963c88c448f97 0x84c4748c771849 0x323c5be83190c36) (w 0x11c448a87731756 0x1e445e1832f11e6 0x130e2618c4688e3 0x16244d385d71251)) (q (w 0x1a9c0b249179e5e 0x247448b892492a3 0x1634257892292eb 0x24541e28ead053a) (w 0x1a4476a8928895f 0xcc2c689230b12 0x12bc1a88b9b133b 0x25d447489250432))) (q (q (w 0x1e4447983791786 0xe041cb832f064a 0x12be640891d1e5e 0x2e6c492899d06a1) (w 0x23cc08d88e90432 0xc941c08c7f0c3e 0x24747978397065e 0x20244194975895e)) (q (w 0xc5c1fa8c1503d6 0xa1c7b786cb0a7a 0x162434880751252 0x4844ba891512de) (w 0xe0447988e90432 0x12bc797811b065e 0x187c48e8397064a 0x23a2257c581123a))))))) (q (q (q (q (w 0xdda365c8f30236 0x20ce197878b165e 0x347a257c4af1249 0x1b4416b81ef0bae) (w 0x10b445984d909ea 0x258415e82e90642 0x8fc3a686150d56 0x18e43e18287045e)) (q (w 0xac0128c5b0c76 0x1dd425a89330066 0xa4496821b191e 0x3da015c915065e) (w 0x12d45c6802b122e 0x160430f892d0ef6 0xc941c0802909ae 0x12bc48a8397065e))) (q (q (w 0xa648e8f2f124a 0xc94014868f12dd 0x8fc1a683768053 0x22dc18c80251756) (w 0xcbc48a877308e2 0xa9461a402b8f22 0x1b540f7c16f02da 0x24442ad81af0da6)) (q (w 0x39bc2428bff1ed2 0x7cc7d5892d0872 0x20dc3b0892f122a 0x229c46d8b7511ce) (w 0xf9c2d9872111c2 0x365c07b42a58d5a 0xb3436981ee81ef 0x24443248ad7035e)))) (q (q (q (w 0x12144658bff0936 0x185c21c8e6f0e82 0x3eac152892d0632 0x229c07b8219004a) (w 0x2384494883716ea 0x16243ca88e711b6 0xf9c2d9872112de 0x187c01589350d5a)) (q (w 0xa44958b530b02 0x24bc0f98c8b096a 0xe5c19783250702 0x2e34499891d1e5e) (w 0x35c4928761095e 0x135c0658b528053 0x230c03685228057 0xf5c756848304fa))) (w 0x28e41a889351246 0x91c45b8219068a 0x24cc48a891f191a 0x7bca331256))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979599447),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,64986884022179484223856681),(13,31133566345106709893292054),(14,312048138983750226415136510217153922166210054813007878),(15,93091014604860055328366597),(16,37887359095645120186107542627349594164),(17,140753462059223),(20,7084234353370437459992),(21,8855261397682324144152),(28,4638729244643728762382942219832883711492562976),(29,1139545961628704990),(30,8892344075504718160017),(31,138547122937940),(35,8449572657244570042420),(36,1035923583082487951),(43,4888630234908134133606983519248409),(44,869278299288141848),(45,5192923328738667914020240177209492),(46,221503179748899274914430253670477879878238814957780996),(47,4279989567306056674019465418129553),(62,4503096072946298853675777553211444),(64,900812294652584073),(65,900812294652559497),(66,1080969475564830864),(67,69288544868722721246115820953237954577),(68,386578382959305066761281567924922548912145),(69,42540427933790799723709891247849513001),(79,66800826099900788803485832),(83,7637807818416556523665),(94,72846082459332233862955144),(96,1153060606586691772),(97,124824616379946375282081811),(100,896314743211597958),(101,127008962437172),(105,1966243),(106,7748474768760792842387),(110,1013416031312281672),(111,702645110458195989),(112,633898146455049152787792527496),(113,9445818456959444263057),(114,93997782959210404992327709),(117,84122639949876),(118,86321663205428),(120,86321931657268),(121,84122639835188),(122,86321663090740),(123,179610424022690902573364663549622602704668319380045848),(124,702643465285042229),(130,594271974168540649554546188420),(133,131954348261448),(140,4564074536701151770123606389096500),(143,869295340913229876),(148,14362001472),(150,93393873492284639728672838),(152,1491011),(158,14362353750),(165,9335138000213970231380),(166,633898146676441610717452755106),(167,1153060607929073883),(169,6420241645857945133108),(170,4990067043238593875425662720008349),(172,968380035038912564),(175,711647910324084761),(176,864777999537676313),(179,12886237208),(184,9076694405056833142919),(185,9445872497405053116589),(186,8301791506634092978217),(188,11437512780696078565398),(190,42540184500305487750577539494706733216),(192,5111761502976050173704969630416949),(197,139101174472756),(198,767558489734897465372694536219),(199,9445818464107209818161),(200,15503794339),(201,108505815113796685151207456),(202,123709421002838),(203,9003051565391755378821),(205,1245281),(206,123709756547255),(207,557121078272726585324201902213),(208,122608365469839),(209,76473450493253093336817872),(214,8782575543664582236356120462827556),(216,80273342496855),(222,9224480053219892404385),(227,8080529675635695755414),(228,549710363957796167558068674705),(229,77380144799411770892738717),(230,42540285934636425535326250379173445785),(233,10939588632),(238,72845455400660107969831048),(239,139103321989175),(249,548888),(250,1139543210634780829),(251,77380144830940816575168676),(252,4722897971404933488696),(253,139103590424749),(256,968374537145335967),(259,633901773564576424794998972502),(261,1044962121573064887),(262,76473561187227784720392392),(263,69218419633334002146910260),(264,7121222419309793493125),(265,95119098552372),(268,92919806599220),(269,125905424130100),(271,95118829854772),(272,8449478085502699847732),(274,125905155432500),(275,774711505958502453),(276,1026915284316102788),(277,1026913085091250229),(278,1026915284114505781),(280,8892199927327266906164),(281,7121289979352054923316),(282,2150098843603716459575852614696964),(284,7181353014),(286,8302025738897511932049),(293,74357940935334443680751763),(297,819750800968704134),(298,1035927981531660455),(299,1035923583082487942),(300,1035927981128999046),(301,1035927981531652230),(303,574467049787510320499193430148),(306,10920936392637465042952),(307,9335151485721333129389),(309,139104396042430),(313,5071211537235903418585006428446870),(315,8080529676185585819798),(316,1004398385019617423),(324,567041223198826935265331978373),(328,1108003719927357575),(329,80273342496793),(330,1085494519158644788),(331,14362542165),(332,37783101282028116576272440),(333,1153058958661312671),(334,102266259734690),(335,2109620692288900960889202582781972),(336,563014832191111209),(337,1013432526067826774),(338,48629180863768398775256289298098661212798826336783875506867264250988030263316),(339,1085493417432424617),(340,7932955736791659626649),(341,487338517581237759051095552266591724183558),(344,9335133491666540486862),(347,125355601207437),(351,1031444175261311109),(353,9335065932723589333078),(354,75566940456348175727583382),(355,4990057139416048119476405591638153),(356,139103321907359),(357,421967749342159459622661977496996930535428),(359,131954818023509),(360,55616491349508640773226512),(362,1153048513099817150),(363,515045321926098099812703469702),(368,1376296),(373,869287647755051080),(374,8892199927326797078580),(375,7379386719812851236894),(376,1134975282328608797),(377,69519433310375575229726776),(382,277330607695589446404865884176),(384,6235706646177697013812),(386,609139043179488102065584226461),(387,8892199942722308997295),(396,9002857885867223064628),(397,8892371098751884255391),(399,1753113),(401,138548733771828),(402,105564391800889),(405,8560329695528098078856),(406,1245257),(407,12282388532),(408,12550823988),(409,12013690932),(412,1080987620258488521),(413,42540427923886377696164994615732305973),(414,11363464596172608667668),(417,93091014604860055328464916),(418,9334876752947507666996),(419,132506252443855),(420,101716839407668),(421,103916265316404),(423,19275530104648536072677763754773184541),(424,846777896022474804),(425,9002857885867223318580),(426,9002857885867223187508),(427,9002839868169239298100),(428,9002857882567748780084),(429,1612345298226036774),(431,11437260579666835849238),(433,626470203914094998882981691544),(435,1126030763625996447),(439,74357129229051205103542439),(441,15099961385),(442,855785096552431766),(446,554664542999747723825853546654),(451,72543482182154136499462196),(453,130857119236286),(455,108504892618945568815964185),(461,4722897971404329099289),(465,1153048513301143742),(466,101717107875892),(467,101717107744820),(471,106115288604724),(472,106115288473652),(473,101716168220724),(475,864792845495894069),(476,833265997897203765),(478,8191322743262508384308),(480,1130507421997170850),(484,1753251),(485,4685793758564530282950423479599249),(487,950360687451996212),(488,1153052361591603359),(489,4612194980714980483113),(492,14362542166),(494,596754805717985984785771200576),(495,7933032301282316247190),(498,9224480054867213664431),(501,1153056759235461279),(503,106115557187636),(504,9261130317296189997108),(505,9334921797191528104096),(506,851275997957562420),(507,139100906020916),(508,1139514621251829917),(509,106115557072948),(510,106115556941876),(511,140752992264399),(512,477897147109524877472645136524),(515,103915459944500),(516,139100905906228),(517,139100905775156),(518,77380587593317786634698909),(519,9076811512392852299977),(520,96718677764131257143500817),(521,5192923329040899391456741162238004),(522,633901773527655913400615641248),(523,9298010295745312423989),(524,2596309380212937400788363063328790),(528,139103321989303),(529,106115691282594),(536,8781690628810659520681),(537,8523220018653901873302),(546,2535581005434108737882547497992209),(548,77380476935389484456181922),(549,1139534415212847257),(550,279808000370424893023302664236),(552,118210788843673),(554,11437445230550093045801),(555,2535581005434108737879247688040477),(556,549710364511162460422177718324),(557,15436791927),(559,623986464415239727803475075113),(567,8449437548706731819060),(568,5131981999558105302572690907234328),(569,999917328669024391),(570,1013430877135978650),(571,8892362091551219982469),(572,887298196832829572),(573,896305396087570564),(574,950348591616016516),(575,124804368744580),(579,255046176605932330365764313108),(580,1085491219684073617),(585,125358017413317),(586,131951194325124),(587,125357748953220),(588,125358017388676),(590,8302034753246343700625),(591,131948912115776),(594,2720941391621114853762618561380517195583029300),(599,1085473073513570328),(600,1040455772629557383),(602,1080950232232017972),(603,1035941177416278150),(604,1035945575865442438),(606,19275124449027009377925083120063979540),(607,100065759141941),(609,584376917478877703109168226441),(610,39216952221852180765612690868226244748),(611,4280153589037476020279),(612,74357535124984168784773257),(615,574473094674898860917516206212),(619,1080990364607520792),(621,923326993851793540),(623,623997346186962259453308027039),(624,932334193106534532),(626,14020102025498287890517),(627,986377388634980484),(628,12885499968),(629,119860593524899),(631,85771907293237),(642,42540427933791409278529129129310437428),(643,111225898279994892218916912),(644,13208332683068297371689),(645,348489191548167299690793469059296006611112),(646,77380587593330983593230422),(652,11363757346091440709661),(653,139103322169534),(655,71939388270291888180371598),(659,8892371093252916707481),(661,1035953271506542656),(675,594281344819589377503037358216),(677,120410953269398),(678,6789122479187865673780),(679,7932928701997742448692),(682,864776898751397949),(683,76473634987712128990503090),(686,8191322748762549837977),(687,517280375594122134879188884912329298714674),(691,49186628737656739627865972672712482854),(692,9445872506202152755387),(697,596755108429389551865135571080),(699,122060220711062),(702,72543482146128639558713396),(717,981897982155931678),(718,1153052360920654022),(719,995397782834733202),(723,9224385467181551575197),(725,69823768085953089964859545),(726,85770296369245),(727,9445840983204455735511),(728,14698602694),(739,138553499295900),(741,1035874097474904103),(743,1108009218089869462),(746,77380144830927622167339181),(748,569519521387309359252769267859),(750,7932955736241568268441),(753,1139531116677685405),(756,80273342496865),(758,5192923331761646640428407432954013),(759,571983915489745423587315728436),(762,792338751610495592529368784928),(763,1035932929870848134),(764,633898145938495286026522140834),(765,16107044951),(766,131951596798037),(770,1139534415615606897),(775,596755108687679979550468710484),(781,15436906723),(782,76473007717344430653481012),(783,117653516066873),(785,107598678058758090038738980),(786,107599010140684363212816420),(787,9039940546092196282568),(788,14362542164),(789,13423018069),(790,20771479574225137639820119225892339732),(796,1062977070777794724),(799,574474000705090703345956733090),(801,6288096687493318985646183213891639),(802,9335115474518580412573),(805,21270183525939256231519230833140695071),(806,134705074331846),(808,131955757547605),(812,77380550627777544346738844),(814,1071984270166769830),(817,13134644792563942072388),(819,72544072541028086879649945),(823,4462560964904438174258791158259764),(824,594271973283083419918869364882),(825,465521675725584822268471689356),(843,968387732828315801),(846,8265145769249180598430),(847,574474001627545014367587459225),(848,911162559152462536124544852009),(849,112163609419913),(850,576517933686521911),(851,14698602646),(852,1080990367291875392),(856,16107372656),(857,38690238463172448453304349),(858,131956697792617),(859,869298643609600052),(866,72543482182159084234678324),(869,4361173682034490210541257291235352),(870,1135039063399170220),(871,2535581000597409294706705229406237),(875,8523251546600273862791),(877,72543482182159084301787188),(878,74357830281905344559308966),(879,1427417853165092481325194583332488320259432468),(881,76473782494108524964487330),(884,8301863579623105798196),(886,609139043696163581410359566514),(889,14362787959),(891,319424197616734829433634332713),(893,14362591262),(894,911162558709727164256689332265),(898,58337607573913975198597274),(899,8892371098750475051170),(901,1112490274037334068),(902,114852675792889670577594397),(903,14362574876),(906,5192923330552536339879286791446690),(911,97021019858965310780923926),(912,14020102025498287898684),(913,39380975815746614669622635987409960998),(916,563012082740953129),(918,114852565098909481635946525),(921,576525630469611576),(923,9445872508951267483836),(924,64987179224159199817785396),(930,138003139313814),(931,132506252337342),(932,69822218352273220539940916),(943,626471413208862993689460506676),(947,106115288473640),(948,594268045122773945159578189876),(949,68009641239055924328562821),(950,792320313167227027618051383325),(953,16980549684),(954,16443547700),(955,138554908639285),(956,35727079581903862787723366113033093174),(961,563012079586828329),(969,69218419633342799179620404),(972,72543482182154138043023513),(974,1153045214095024288),(975,8458081755155462143760583826513961),(976,1022576255735541137062188507191),(977,9261305965379312730274),(979,119861130412236),(980,106115288719412),(983,8523265057949247488175),(986,126037490086533300331364372),(989,1044962122311327951),(990,7932969247039242313876),(991,72845197002109745213046920),(992,117661166649369),(994,131956832010345),(997,633901773896676373164203671724),(998,1153060608667254972),(1000,8449478078354129362996),(1005,6490688019973144344103117734010909),(1012,140753462083774),(1013,113260906135695),(1020,309521886338924824917369618461),(1032,1013431426018943109),(1033,1153060608331669711),(1036,107598235323386772274356229),(1037,3481897),(1038,138546787024920),(1039,139103120662711),(1040,9445867996554338762908),(1041,6247244621162348395399592877989894),(1042,1085494518689046718),(1043,1108011966868938952),(1044,3514653),(1045,8781690632659889864870),(1046,1153045214095073440),(1047,1008926177124515936),(1048,1013428127752831126),(1049,455617249049014493970571624500),(1050,1108010317802823878),(1051,3547421),(1052,1085487370991116421),(1053,792320314938127972792055300137),(1054,77380587593335931865243849),(1055,1107986675685154966),(1057,9482513769126442344500),(1058,73751411773999945809436724),(1059,138000387637410),(1060,3547433),(1061,77380476935390587122335950),(1062,3187015),(1063,1107989974287311011),(1064,69217939977452939333476404),(1065,576525630469242933),(1066,77380144799411770892746909),(1067,1040453574143393993),(1069,31737914835015870252031139877736415252),(1070,7121289982100498325556),(1073,3547445),(1074,633901471333153050184327233708),(1077,8523409190180961657015),(1078,3547447),(1081,9335133488917425873097),(1083,5192923323600253524790751226568840),(1084,1126035161873916063),(1085,8892393620597372362928),(1086,132506655170695),(1087,1085494518957400233),(1088,139104194666711),(1089,123709421002837),(1090,684627416702812245),(1091,932341340871843994),(1092,569519520464782982939780833430),(1093,1085494516742758562),(1095,3514709),(1096,7785431311701242953865),(1097,8449622213886123122823),(1098,77380476935391137280688303),(1099,8302034745000006516893),(1100,900800198816596040),(1101,1013428127417245849),(1102,9003096601389707141321),(1103,8523427204579471057065),(1104,80273342496852),(1106,3416421),(1107,3449189),(1108,3481957),(1109,8560329705973458854023),(1111,1085491218744598681),(1113,21270041536699583187071434083579330598),(1114,3481959),(1115,1080982120351064196),(1117,8191345248066774179987),(1118,8302034746649542385821),(1119,9224241334949502181530),(1120,1153060607929049303),(1122,609138741132487128346504085672),(1123,3481969),(1124,828750302635278469),(1125,123709488251078),(1126,124826092412252981700476978),(1127,864771401797632064),(1128,1134987379439861884),(1129,38688836253901174958448669),(1130,132506655138011),(1131,963850593599782998),(1132,819735405523927094),(1134,1108016365116547231),(1135,1035908187637710950),(1138,1013430327111631031),(1140,684627416702812184),(1143,702640711069343769),(1145,7932928714643804070023),(1146,657604719426961424),(1147,77380144848955216427032752),(1150,7121289984299857125428),(1151,9335137994714800996404),(1161,8301958157414907936913),(1164,77380144799407921125752994),(1167,1040435979809529908),(1168,1008886589873487968),(1176,9076653868810956357684),(1180,66497856775238581174181940),(1181,1013428126947205273),(1182,8892371093253386739845),(1184,1013398437112578076),(1185,1153060606855192764),(1186,10470227996),(1192,7932937708097686954134),(1193,569520426900938313425690534038),(1195,16912679036),(1197,1085494517279514710),(1201,711649014467035166),(1207,1638552),(1209,1080995317645107374),(1211,7932991765588678590617),(1212,70126220915305778919956615),(1213,9298244508218461790415),(1214,101166009729078),(1215,1139516819939426356),(1217,626470504780333200254396809376),(1218,7932969247039242313863),(1219,15034138720),(1220,70375723950133),(1221,72544072572557129944342660),(1222,9335137990865302339636),(1224,8892371087755358773410),(1225,8892371092703160770695),(1226,77380587588827933520355534),(1228,68010010372119423368839315),(1229,10603913246),(1232,8892199939422029086772),(1233,626470505961068951004633432136),(1234,1753240),(1235,122060220588179),(1236,12953575596),(1237,8191322731717166416004),(1238,968387732626989209),(1239,62871706577752443885592718),(1242,576524530957688887),(1243,69291202203611429338598358900841717780),(1250,117657945423957),(1251,53803323994527478711566364),(1252,529899092125700871961054986292),(1253,594281042625068494387796041890),(1255,13422460953),(1256,68010231742054406217244806),(1257,77380107892408975294390422),(1258,1085494517749522601),(1259,8560302679977648242821),(1260,9445840983204455760091),(1261,981900731069595794),(1262,7896071240446439505981),(1263,131956026753228),(1264,122060220711091),(1265,1080987620459790493),(1269,1108007568822427783),(1270,125357748199465),(1277,8892402627247341117606),(1278,5608368697541545656344),(1281,4612217506962071887928),(1282,604183654732187160241427783732),(1290,1139542661952815261),(1293,93091014645392451370721300),(1294,8892362091551219843205),(1295,8523364151435908800665),(1296,1040453574143369417),(1298,855784546461073558),(1300,5829873724570430832665),(1301,1139545961830031567),(1302,15033172055),(1303,824256599485046934),(1304,77380329356928899723485384),(1305,1031424931324395572),(1306,77380144857964065217847501),(1307,123710025072775),(1309,633901773896676373164203933900),(1310,6715326495144419696774),(1311,77379443638467942919012514),(1315,126459139653737),(1318,8264573720276410548248),(1326,604182445769361457575457718324),(1333,8892371098751414640836),(1339,1013428126947483831),(1343,5192920855881568065178003513786524),(1344,131956832239721),(1346,8523224525002509590663),(1347,139104395911375),(1350,4612217506962072150072),(1351,1139511321576022068),(1352,77380550627781392704594073),(1353,824251650810110004),(1355,792320313167218020418930860061),(1356,633893309312767021187264168093),(1357,1638497),(1358,1835095),(1359,1835222),(1360,828757449729155124),(1361,9076653869361651695668),(1362,6936804526965497307188),(1363,6383316631413488566420),(1365,8449545647194900054152),(1366,1153060607257886927),(1367,3383607),(1368,3416445),(1369,140753462083795),(1370,544759509646406076895413289100),(1371,11437512784544503603222),(1373,1153045214430683344),(1374,122060220809366),(1375,118211594150041),(1376,64684320570944889677881477),(1377,56825417196149820548546612),(1378,689133764974641182),(1379,1013428127551529110),(1380,869295344537772182),(1381,108202919607636518030991401),(1382,9335083943823094063266),(1383,7895918115861831000198),(1384,8301863582922177691784),(1385,833201118925619224),(1386,7932969247588931018888),(1387,108203214782563847118823494),(1388,139102986444852),(1389,2535581007549728922207048773738528),(1390,869283249036984350),(1391,9445818456959444811977),(1392,633899658092006586929783693513),(1393,21270183525932607028830885930422501398),(1394,77380144826433366442393759),(1395,89767464941300076660588582),(1396,64987179143083960426365063),(1397,138554572800129),(1398,855785096552530070),(1399,76171551048213166906933438),(1400,828762948696793238),(1401,8597047484457519939624),(1402,76473561187226685007274180),(1403,1387138925356941332),(1404,76473634974183185817288756),(1405,1040457422434017446),(1406,559594840701660380353788182552),(1407,9335137987015602331700),(1409,160950945412874526877777371156),(1410,55617155459319096339251224),(1411,1040449725517078678),(1412,9076811512392851906713),(1413,1153060609204256956),(1414,118210990170247),(1415,8892375605649107067056),(1416,576525630402502712),(1417,1013428127148458119),(1418,76472860120872193237770402),(1419,1035953273654026336),(1420,12544200348022960848916),(1421,3121511),(1422,21270041417842225924247655639490469910),(1423,1085494518890438832),(1424,7933005263191407755399),(1425,122060220457095),(1426,9445818456959310438560),(1427,1153060608666992819),(1428,1135011021691519029),(1429,8560316181430479790216),(1430,7933005284632488460420),(1431,57732960156126928792879156),(1432,1013431426018992285),(1433,9445602261634255151257),(1436,126459138875433),(1437,4722897971404329115701),(1438,5192905993951229788410107221155975),(1439,105564056264806),(1440,1139543211977195725),(1441,689132662241525788),(1442,77380329338906251520917663),(1443,1044947826982305928),(1444,860288146155643045),(1445,3416373),(1448,1139544861982818492),(1449,1080989265095893016),(1451,7563894739682481840262),(1452,792319408243763261819905810480),(1453,105015642783906),(1454,2596428234244067602451461721817108),(1455,1130533264211607716),(1456,725163659089313856),(1457,4990044759108997717874793522708630),(1458,72846340790327503502999688),(1459,8560316185279173566662),(1460,725165861937872960),(1461,7261699393216243693945025794465890),(1462,968380035038994585),(1463,76473560971029159586537625),(1465,74356870735921949959045252),(1466,3383655),(1467,1013428127551463577),(1468,869281050014056500),(1469,1139534415481462938),(1470,9002857885867558862900),(1471,118211393142934),(1472,77380144655275689948479540),(1473,1153045213624918169),(1474,7564052382712339865754),(1475,9445818460806728720560),(1476,633901471333153050184327495877),(1477,9445746390018014355616),(1478,1080969473886789656),(1479,1139516819536814132),(1480,14362787894),(1481,2287643992258964013076),(1482,7121267455305194324020),(1483,689133764974657566),(1484,7932928714642998607924),(1485,846777894210412596),(1486,100615985504308),(1487,1080995317645164711),(1488,174244179294968467740556672152675085967385),(1489,8892344071655152689311),(1490,9002839868169843277876),(1491,7416311777694326096017),(1492,563014831587205176),(1493,1139514621251829812),(1494,77380587359119061139341364),(1495,21270183535851542844455005678278737952),(1496,881482829618542753614930550825),(1497,7416419867934143488133),(1498,711652310518341665),(1499,6789226072425796649012),(1500,1153060609338491102),(1501,122060220211335),(1502,1040455223679312073),(1503,9002839870917078843444),(1504,9335065921727062917204),(1505,9076626847213594787892),(1506,70126220901798828529885329),(1507,126035239624324992524451900),(1508,14362878038),(1509,1013429776952729733),(1510,9335097462319832735945),(1511,73751264200040209642987572),(1513,93696104744503220824875046),(1514,7748326147773932134452),(1515,8264852992934283845665),(1516,732891939054749636707565772838),(1517,89464680070542517336350758),(1518,8449437545956878884916),(1519,1022420481855488052),(1520,139104396026044),(1521,8855464076159572877366),(1522,21270000853023623231395072899421569044),(1523,633898146676441616215547707565),(1524,9445818464106941382829),(1526,134698496589876),(1527,7932969250889076490292),(1528,4503148070659668846165739286274198),(1530,139104395567156),(1531,77380144830929270763659426),(1532,604172774547339542973503406132),(1533,557131355396702517121950842932),(1534,9297978754048064987190),(1535,968375087236792479),(1536,4624934140076169104380334099824692),(1537,1335383),(1538,16913186940),(1539,1153060609338491070),(1540,21270183525932607028830885930422550560),(1541,792320313167218020417991335953),(1542,126035239624304647532355613),(1543,40546078726348824873525280700976234548),(1544,139104396026076),(1545,93696104744499372399837215),(1547,8892330560855733534882),(1548,900800198816596053),(1549,113260906021007),(1550,6936736970222039244852),(1551,532374972757682964120619630737),(1552,594283158466672309414565298359),(1555,6789226075725002719382),(1556,4722897971404329197621),(1557,9445818464106941358256),(1558,105014636109975),(1559,963859941059395735),(1560,7416419867933874888756),(1561,1638487),(1563,1139537712271302818),(1564,1071983720276877513),(1565,9335160519309470965922),(1566,596759340850327303037004316812),(1567,1153052361390481558),(1568,968375087236636724),(1569,76169041827093398093103160),(1573,968358592548855860),(1574,1126023616330735799),(1575,8449437545957482864692),(1576,869298643609600157),(1577,9445859000901164318879),(1578,689132665597231156),(1579,633893309312739995191453434013),(1580,9076694401758298259591),(1581,70124486700667223738982452),(1582,69822882403525879189782660),(1583,1867893),(1584,968375087236694163),(1585,828754151395762311),(1586,9335047910074916995096),(1587,72846230222462399590498437),(1588,9003096602489420095689),(1589,9002857885316863524916),(1590,9445872500153832251552),(1591,9076622339214444511284),(1592,1108009218089869447),(1593,12819292332),(1596,77379738826905518246985780),(1597,68009198643301143620517940),(1598,824250001542791220),(1599,10201260056),(1600,14362542104),(1601,869296436532379672),(1602,77380587507742246620610612),(1603,69218419633342799179481140),(1604,869295895434641574),(1605,5608481308422950846488),(1606,1040432130579152948),(1607,1031427681043161140),(1608,1135012122142826652),(1609,8301904120816986226740),(1610,126457259827241),(1611,117657945415704),(1612,2064501),(1613,9445602253386978426932),(1614,9076843046387410083975),(1615,1040449724912705683),(1616,9445804949457486725286),(1617,5756073231430671646748),(1618,55617007907890002828402740),(1619,7379400237759766896661),(1620,55314850262481736611979316),(1621,109963377287222),(1622,8191322730618124664967),(1623,77380144857962415681773744),(1625,15571148963),(1626,9002857885865209913396),(1627,123709488152726),(1628,8892371099301170454694),(1629,8892371100950437871782),(1630,16980386011),(1632,1135012671898640540),(1633,609124836751513567388557918260),(1634,6789122481387425824820),(1635,8191322753158112985223),(1636,1130504672546816052),(1637,9002835359620735737908),(1638,14362869824),(1639,609126650177158989979445272628),(1640,869295345343078550),(1641,8892375591354986168456),(1643,609136020496080757307890385030),(1644,123709488251030),(1645,7933050317332106633369),(1651,85772108734599),(1653,77380513720764852942020770),(1654,8892375591354985676933),(1655,623995533130310267332200112324),(1657,824242854582845526),(1658,77380329338910101019656354),(1659,1153058960070918207),(1661,131954817966121),(1668,9445818463007362384041),(1669,633901773749003314991627419806),(1670,4353954081081615982648),(1671,4722897971404329197623),(1673,7416311779893550694533),(1676,131956697014356),(1677,117661166649429),(1678,8560329696077853892743),(1679,9224444015624163000482),(1680,77380587615857227866013858),(1681,7379517371482253041727),(1682,8301958157964865118341),(1686,93090424349583742737989661),(1687,1085494519158726825),(1688,8302003213204404322463),(1690,77378373727307818400456857),(1694,1032480683002407281767987511332),(1699,792319408243763261819905810473),(1701,1753288),(1702,125359158239381),(1703,792320314938127971692275114016),(1704,1013428127618572441),(1705,609124836788429574634028155030),(1706,1153060607727689918),(1707,609136019573626447386241253544),(1708,8657731649),(1709,9445818459157327061168),(1711,4422030815271789737242769252040844),(1712,131406069620886),(1713,139102650900639),(1715,9445872513900344877244),(1716,118211594543305),(1717,981897982156210240),(1718,141304223498304),(1721,828750302635253896),(1723,138553499295951),(1725,1126030763626258622),(1726,1139544861982597308),(1728,69823878766426878540718212),(1730,1139543211775811774),(1733,1085473625552068770),(1734,114852675792886372512440365),(1736,72846230064824316528500898),(1739,123709487751315),(1740,1153058959735447742),(1741,1085494518957662409),(1742,1135012121739755550),(1744,122609975590942),(1745,108312969494662),(1746,132506655170726),(1749,74356870835014338048475289),(1751,8892371097102147199144),(1753,1008928926910218396),(1754,1108003719121936531),(1755,1085494517279801510),(1756,132506655170758),(1758,8043748802220925706402),(1759,77380144799410671112659097),(1760,6936696433976968110220),(1761,576517933820739637),(1763,981902380337037398),(1764,4219251282054889266484086431613062),(1765,968389382095954055),(1767,6752310066280509128768),(1769,4722897971404262015017),(1770,83023128240212),(1772,8191322743814277611670),(1773,55616491367525793297137797),(1774,1153058958460068023),(1775,15100870713),(1776,77380329325404802447556806),(1778,124825944802264998271033414),(1779,819750800968704151),(1783,7932928714642595979400),(1784,792320313167227027617246076945),(1785,108202698242201285109932073),(1788,21270041417842830534735921893435768854),(1789,8560226111637156855941),(1790,1040453574143320214),(1791,8523409190181364228249),(1792,8560316181430479683716),(1793,609136625549358428175966994566),(1794,1044949476249747589),(1796,140751918473423),(1797,492749102924242514252317917318),(1799,923348437818286213),(1800,999917328266616967),(1801,8523395679379461947524),(1805,8892375605650248040624),(1806,1040432681274720431),(1807,7674638256168252850309),(1809,1076486768202145926),(1810,981886983952621719),(1813,2109625644956379683443027552411689),(1816,4722929494952386158645),(1819,576524530890506281),(1822,999917328870596761),(1823,1080989269927731296),(1824,77380587552798586611278025),(1825,131402243891334),(1827,1139545961628442814),(1830,824242854582845524),(1831,74355837817346209910931618),(1832,828750302635262087),(1834,76473081499819325693460592),(1836,9003096605238333579428),(1840,8892344073854175944857),(1844,1035925232349929606),(1845,77380144848956865694474416),(1847,107598678099293235598630948),(1848,9445818456959444656288),(1849,869283249036984348),(1851,1153054010657718447),(1852,8523251547150365376678),(1856,1387141674270367764),(1858,1049465172316979241),(1862,1085494517078237350),(1863,9076883578784056991945),(1864,76473634974202979778215990),(1865,576525631073591352),(1866,9445818455307559731362),(1867,9335178535360133865692),(1868,1139537164662710374),(1869,7932955736241568268423),(1870,1044962122311262409),(1871,141300197097568),(1873,1153058959735447774),(1875,9445818460806795878576),(1877,609136020754357694537387278470),(1878,105016045478050),(1879,114852675792881974466060341),(1880,8523301086745326813319),(1883,68010010345087378566348934),(1884,1108007568822427798),(1887,8449545644995674964101),(1889,711647912471830561),(1890,1139545958608519279),(1891,134705275658390),(1892,7416419872881677353108),(1893,42540184500304882106927471781666357405),(1894,8264848494286016135264),(1896,138551887888469),(1897,7416307274094698725521),(1898,8892375602350102446216),(1899,127008023134415),(1904,1108007568553951367),(1905,792320314347832159134479155231),(1906,75868876875959185482023074),(1907,1085469776657326242),(1908,93091900089111838659616788),(1910,138003609215111),(1914,7933005276386017091719),(1916,981897982155882520),(1919,42540367076657264214541907287900389560),(1924,94000955637065344941948960),(1925,105014904504479),(1927,999917328065290393),(1928,131957436235919),(1933,59243416400319521383055493),(1935,576524530958000184),(1938,1013428126947401881),(1939,619042563678369188839767138457),(1943,100065759207481),(1945,5608458752490387791896),(1951,77380476935385088490266758),(1952,1085494519158989001),(1954,15302574180),(1955,77380587539282836839481501),(1956,73753035317191153793925269),(1961,576524530957615159),(1962,72845898136035275568423052),(1963,4722897971404329115689),(1967,123158724870229),(1970,5111761501465224958596606862622853),(1971,40877594701418502638571593429832450184),(1972,3833831032339546779526326211854472),(1973,8301958181607116439685),(1974,8265109703064537825376),(1979,8523422693281114529927),(1980,123709488251015),(1981,1126032413497737409),(1983,1044949476249239621),(1984,15436791910),(1985,1013431426018943123),(1986,1126035160665809055),(1988,8744801640414845673608),(1989,139103724904655),(1990,1085493418036633764),(1991,9445872508949924913213),(1994,70126184003803232857030790),(1995,5071211539956281692137301686345878),(1996,1153045214564819104),(1998,609126650177158998776142250116),(1999,1035927981732978822),(2001,2596435651003860257738106603831316),(2002,66800826302577616448790664),(2003,8560316192426267582662),(2006,123709487784083),(2009,9076883579881353781410),(2010,1153060609338237118),(2012,8818399452329718177942),(2013,9335137999114860945570),(2016,1026913084218613784),(2021,77380587593332631518388400),(2023,9039904516195933970589),(2024,8264843959344669401113),(2025,77380587615855029379383470),(2026,4868293345967529398097962876371080),(2028,9445746396615687774361),(2030,93090424349583742872231965),(2031,18278994567678179608431527191204118550),(2032,1044962122512392367),(2034,1004404982089474194),(2035,8302034753246343667857),(2037,1130507972356915350),(2041,4624936622001504097633719058374792),(2043,702645111263600673),(2044,13208945173718607781929),(2047,7084410015749359648926),(2049,126459139391593),(2050,1035920283473354776),(2052,114912321380484),(2059,1035953268822188056),(2061,131956428775489),(2064,10201260116),(2067,1139534415614607388),(2068,75566055071188231870718099),(2069,609136323133350497794323972231),(2071,1013398437112741916),(2072,93091014622876103441031209),(2077,864796144030818462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2081034 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158447088a70cc5 0x243c2d982a50e42 0x1d47b3823f07ea 0xf5c356858d1246) (w 0x8641a28351126a 0x24ac3c8832f122a 0x266440b41ef9466 0x2cbc0b284dd0b5e)) (q (w 0xf342c68923160a 0x11c41bc855317aa 0x24b40f786cb11d2 0x1e44479802901ee) (w 0x245449285810c3e 0xcbc1c683250702 0x12bc0158b8d1266 0xa648e8f2f072e))) (q (q (w 0x2eba015c17505c1 0xf9c0d7879b0e4e 0x182207bc7f50eba 0x288441588110fae) (w 0x175c19c8371116e 0x129c49488e5196e 0x1604493896f0b12 0x1ab407b890f124a)) (q (w 0x2474014841b1256 0x1bbc21b8911084e 0x2bec4e5892881ef 0x24544b78589113e) (w 0x24943778581124e 0xa478f40f781ee 0x5d648e87f50eba 0x24b20f7cc8f05c1)))) (q (q (q (w 0x109c07b817582ea 0xa9678f892c81ef 0x19e430c8c7f15f9 0x19ec3348b5309ae) (w 0x3de1ae86ef01ee 0x19f44918d9b1901 0xb3630c8d2f05c2 0x248c58f84a7153d)) (q (w 0x19d41238ee71d1a 0x2454166892b1f82 0xc9626188e8859b 0xd1624788f3050e) (w 0xda414080690649 0x248c64b848f068a 0x85c15386bb124a 0x405c3358d911dce))) (q (q (w 0x1984166892d200a 0x24545ad842f086a 0x1e6a153c0f71266 0x109c0ba42cd8eba) (w 0xa41664175854e 0xa9c213891d0fea 0x3be42998be8854f 0x82c616854b0fb2)) (q (w 0x10c44fd84a71b5e 0x1b6448a8b5b0d0a 0xa9c3be892712de 0x3de0ba80f71266) (w 0x25520bac3b516c9 0x3332105c5ad05e2 0x129c46542a78bae 0xc9615f8f6485e3))))) (q (q (q (q (w 0x17121a2c6771e89 0x3a5a1a6c4d909c6 0x116c3cd43b58f4a 0x10c607386de885b) (w 0x2c9221cc80f0a19 0x116c588447183ca 0x203c10344839f02 0x187c21c8a650906)) (q (w 0x144c1614207827a 0x39c45928c6d16ce 0x203c29e8685040e 0x187c21c8a650906) (w 0x20ba103cd4b027a 0x2912161c4931ad2 0x1b842468a790532 0x29543f285e10586))) (q (q (w 0x1f9c170839114e2 0xb7c3f242c38646 0x113c161848384fa 0xf5c0c586b708ba) (w 0xd441e78cc90e16 0x52400380351086 0xec40a2811513ea 0x2be43af42c381e6)) (q (w 0x20e426644858ee6 0x15c42f08f5f0927 0xe441508a79182e 0x86417080070efe) (w 0x13347af44af843e 0x11843c487e70ae2 0xfec227809d09ee 0x12bc1a88cc9006e)))) (q (q (q (w 0xb0c3c484850646 0x78c5bc8a55000e 0x51408a89f50292 0xc9204ec0f30762) (w 0x1b842f0827d0d32 0x1f9c37582df0dce 0xa1c17042c38fca 0x113c23082c2850f)) (q (w 0xd440c586b708ba 0x2f74112874b0ea2 0xec40a4809d041e 0x3d7a04ec0f3000e) (w 0x2f2452a809d00e6 0x20345fd87e6813b 0x9c664870b0bae 0x3cc04e81e70292))) (q (q (w 0x2765e483b1000e 0x26a441281d311bd 0x2e0409585d70462 0x79c2a78495102a) (w 0x153c490420f8762 0x2f2404e820f0762 0x305c16a89d88587 0x5942d182d58f12)) (q (w 0xfec1f7844f08c2 0x3b247af4325932e 0x8cc7b683b10452 0x8a414789508453) (w 0x73c19283550eea 0x3db421e82c316d2 0x3ac1998c4b14aa 0x2745e4820f1242)))))) (q (q (q (q (q (w 0x13fc6be409d8762 0x1332107c18b15b2 0x3d5a114c4fb09ea 0xc963f882c38efe) (w 0x238c6c684e50899 0x22a437f86f90f42 0x34f431088c31146 0x29c453986170d5a)) (q (w 0xc941708c871b02 0x14842998a790fe2 0x3409581f3099a 0x29543bf87610006) (w 0x19c5a3866109da 0x29cc6cd8a78864b 0x223445486230c4a 0x12043188b1914e2))) (q (q (w 0x29543b08205064a 0x83c19187530a92 0xec40a280d70e82 0x276c0338b470cc2) (w 0x1a9c00585770bce 0xc9608987890af6 0x1f9416f82e500a1 0xd4c35b8461089e)) (q (w 0x341d88067064a 0xc8c2d987570e8a 0x15dc2f389db041e 0x15ec3a086a70016) (w 0x39cc52a81130f12 0x83a192ca551ebe 0x12a47af420f8ee6 0xc5ca89f5064a)))) (q (q (q (w 0xc9652a8bc9013a 0x40ac32f82e5015d 0x3bd47af405180a2 0xb82057ca550762) (w 0xc94057421b8436 0x2eea057cbc9013a 0x2bc0f381470bae 0x2f241d8809d0226)) (q (w 0x1d043ab8354813b 0xb960e9899e815f 0x153c23f8cb911bd 0x73e1d881cf0d8a) (w 0x1dfc3ae8a8d0139 0x1a8a192c2e10722 0x186472c863b0d72 0x19844f68c950eea))) (q (q (w 0x10f433d867d093e 0x129c23f8e02889b 0xd5a227c78d193e 0x237c3ba80eb0666) (w 0x1cc033844f2006 0x19b433083b1089a 0xfbc4a8444d85c2 0xccc62587d106aa)) (q (w 0x1dd40e7810901d6 0x113c801825911be 0x19b433083b100ce 0x73e226802705c2) (w 0x1e3464e82ed00fd 0x73c4f68c950c32 0x127c22681fd004e 0xc94330867b0cfa))))) (q (q (q (q (w 0xb845e4843d06ba 0x5642c989ee80ff 0x73e2c489f082b3 0x2e645f784250ef1) (w 0x19c0e78b6d022a 0xec403f815900e6 0x380203fc09d1792 0x3cc66785ef0d2a)) (q (w 0x47c0a282210dde 0x2db43c8811517de 0x5665e484bb0762 0x1332110c3fb11f9) (w 0x44c08484591b46 0x31744ad849485db 0xa84293849e864b 0xb841c8877f0976))) (q (q (w 0x1d743f982f28667 0x1dfc1c883330b12 0x2f2421e8159039e 0x2a6c03f82e1013a) (w 0x8844c5407f813a 0x36cc2d78d551352 0x83c5b7834d13be 0x1e2457c880715b2)) (q (w 0x1fc1918773171e 0x2742f88bc90762 0x277c6d98eb880ff 0x83c5b7812f069a) (w 0x1dcc4bf83f315b2 0x56606987890762 0x2962179c6db1535 0x321c6c085890042)))) (q (q (q (w 0x26a4110802181a6 0x5641918a9b00f6 0x3cc01042218be2 0x1174241402180f6) (w 0x217466486b708c2 0x3b2408984950432 0x1ce403d82210042 0x56419182f31536)) (q (w 0x1e242f883b101a6 0x8645968e008043 0x1a441758175190e 0xec425d873900f6) (w 0x1fc5e480211536 0x3ac65a4021813a 0x27608a8c6e80ff 0xf520accb2d0af5))) (q (q (w 0xf3c66b41758662 0xc0a2802700e6 0x2bc2bd422181e6 0x1160898145008a) (w 0x2f1a057c8a50c45 0x37e443887250e62 0x1d441aa42eb8886 0x2a7401042f38e7a)) (q (w 0x8cc0fe8c7b0667 0x52401384948467 0xac52f43cf9ca2 0xc8c4c7823107ab) (w 0x1bcc0f382330316 0x842c080210aca 0xfbc6018c9287df 0x821f7c02103ce))))))) (q (q (q (q (q (q (w 0x64417243f38b02 0xfbe1f783328323 0x31e2082cc310209 0x1ebc212c80d1936) (w 0x79c2c0898f0d6e 0x8cc1f7832f0666 0x1092119c3b10042 0x79c09581d30c82)) (q (w 0x8c464d83d48763 0x27c40ef8323101a 0x4ac0e985810762 0xccc0f380210f02) (w 0x19603282e08763 0x3dda1eacff30c25 0x29644c78c550f26 0xc8c01583b10466))) (q (q (w 0xec4010877d1782 0x8461983f30666 0x263c0f382308667 0x8c61f9833314be) (w 0x2904118859314a9 0xccc52f899307e6 0x15941f98c5514b2 0x8c61d882330042)) (q (w 0x5b6414818d02d9 0x84405f85110161 0x1ac0f1828b061e 0x2184557816c80d7) (w 0x11843e740bf90b2 0xa0c170416d8f8e 0x159464f8324831b 0x8ce27987188423)))) (q (q (q (w 0x3dea141c58d14a9 0x20bc2f387bb0e9a 0x34244ea868709ea 0x202c01189971116) (w 0x379c32f430f8db2 0x10a4213874d0afe 0x12b44128f7b1566 0x202c3c386d90bce)) (q (w 0xde408a81ec864b 0xa0c522433388d6 0xc9441789910507 0x202c36c830f0046) (w 0x20d2187c987132e 0xc963c38d9b094e 0x24a41bcc59114a9 0xaa61d582a88763))) (q (q (w 0x38fc5398afb1489 0xfce53c86690cf2 0x3a3c212cb47105d 0x265c3a985a11122) (w 0xe9c5db444d8d0a 0x1424155444f822a 0x224443b42ab8c2e 0x20bc6da857b0a66)) (q (w 0x1b442d8859d0f12 0x191c3f7849b0c86 0x1c9439a879b1be6 0x261c4cb841d06c2) (w 0x219c11b83910efe 0xaac1ee445d9162 0x23ac3c4884d1876 0x843b1879b1002))))) (q (q (q (q (w 0x265c377845d141a 0x29143bf89870f62 0x40407d88b10722 0xaae51680fd1252) (w 0x36d42bd88910999 0x2b2c3e3849b09e6 0x20bc36886c30916 0x1a9c7da8e470ee2)) (q (w 0x1bdc53887a50f12 0x11543cd841b0fde 0x28b44cb80210ec6 0x219c1c8877f130e) (w 0x1c943cd40219162 0x283420e901b06c2 0x24a41558a790042 0x29143bf80fb01fa))) (q (q (w 0x8643382370722 0x283432387891d89 0xd9420d841d0e6a 0x1dfc4c3802106be) (w 0x22c443382370722 0xf8c1c184428043 0xd9618882c08557 0xf76405842308d1)) (q (w 0x70c4b4829b14c5 0x13fc6e3429b8366 0x8fc1fa445d8b32 0xe94197884f06ee) (w 0x259c2c682d088c3 0x328c0788b9d074e 0x310464042d186ba 0xa2c05082568907)))) (q (q (q (w 0x10dc2f581c90352 0xcbc1bf8c810393 0x121621b81670f16 0x1214257c1211901) (w 0x23b47fb8483074a 0x6dc0e282d1176a 0xb4621e81ab037e 0x12bc498888906fd)) (q (w 0x6ac19785df086e 0x120e16889290f16 0x1e6a242c539135d 0x1dec3fa875d200a) (w 0x6bc4fe8ddf125a 0xb4449484831222 0x2446e08672895f 0x5d2261c28f080e))) (q (q (w 0xbcc14e88e9019a 0x118411f84c3154a 0x322c59788331546 0x5d61d2890f0f16) (w 0x2d6c18582131951 0x5d4122806106ee 0x6d447684af074a 0xcbc2418911035e)) (q (w 0x10f40b3878b0356 0x16046f7894a80c3 0x25a20bac3a71292 0x6bc4b385811bde) (w 0xa2c1098ca502ea 0x5d603b83a70356 0x6ac0d7854d12c5 0x5d45db81071526)))))) (q (q (q (q (q (w 0x10f40b383a7173a 0xc04387430b80c2 0xc5c3f580bc8603 0x1dc24a892109c2) (w 0xddc083830b0602 0x5d45ad844f176e 0x10f40b3878b065e 0x2a4c1d38b9d05a2)) (q (w 0x118438740bd80c2 0x4fc7b4811506e2 0x3cc10c8071183a 0xe9c3c581ab065e) (w 0x23d40da896282eb 0x41c07581428603 0x2e740d581750602 0x23c20baca93074e))) (q (q (w 0x2f40ba81bb035e 0x1845ce843d02ce 0x13c79286fa817b 0x1e2c6378c7d04ae) (w 0x45437d4175973a 0xb440d7896b02ea 0xc0605e8061173a 0x258c5d9858505dd)) (q (w 0x454088810712d2 0xd744b5893702ea 0x240a0bac3a7173a 0xc2e1d38e4d0a9a) (w 0x1604482854d11ad 0x44408a83a70616 0xc040ba81b5020e 0x1840d582d1017a)))) (q (q (q (w 0x2534792870e82eb 0x10c027813f01e2 0x5d46378c7d04ae 0x1841d380bd0602) (w 0x10e3c581ab05a2 0x6a449880a50091 0x24dc4e385df086e 0x6ac197835d11de)) (q (w 0x10c0dc81b30f16 0x25c43f782cc8093 0x166a01dc03b0fd2 0xec2e885db090a) (w 0xb7416f866d0ef6 0x1e2c12b8e69086a 0x254c4b68ddf05c2 0x266c14d403b865e))) (q (q (w 0x6cc3ec85d70fba 0x61c01e84b480c3 0x12d40408d5e807b 0x101c05b80bb0626) (w 0x145c2bb40818122 0x16044b48ac70102 0x16f42cd89670a5e 0x244030803d0b6e)) (q (w 0x28945ad842f080e 0x57c09581ab0076 0xcbc024895312b2 0x259201dc0430366) (w 0x27c031803d8b1e 0x259c0bf852f0146 0x16dc2de859f001e 0x18e04884070016))))) (q (q (q (q (w 0x16942c08ee112d1 0x6144b38fe502d2 0x10bc203809100c6 0x254c4ac878b16b6) (w 0x2c8a031c00b065e 0x259c2c089690bae 0x57c01d806306fe 0x1e2c0d5832f12a6)) (q (w 0xee02480430366 0x91455080ed12c5 0x20fc1bd8bb7165e 0xec1d2893115e2) (w 0x6cc3c5832f0092 0x7244c3403b8086 0x25ac21b8a2f1262 0xec4a68997120e))) (q (q (w 0x7043c581ab065e 0x10c0dc81b30386 0x54c1fa88448077 0x25ac09089868093) (w 0x314c39e8c6a80c7 0x12540a988090426 0x213c1bb8aa5047e 0x1e2c19783a508c2)) (q (w 0x16043074081886e 0x125446b87470a86 0x2204fc43711ea 0x20243a381cb07d6) (w 0x3e6400440a38bbe 0x2dc3758048816f 0x177c62983d10e7a 0x212024c0f5000e)))) (q (q (q (w 0x303c05582e7033e 0x87c013822502a6 0x2de07a800706b2 0x221c04281770479) (w 0x2dc1fa80ab05ce 0x216003873d0fa6 0x1604055c58f1485 0x2dc71b8a58816f)) (q (w 0x1d6c3ba86951f4e 0x25410f818717f2 0x54c1fa850f0a2a 0xb840428f850fda) (w 0x2bac07a80071bbe 0x28c0aa8049087a 0x1260d5812b0bbe 0x14e42788083006d))) (q (q (w 0x20e04b80f5117a 0x21648285811205 0x20c246803700de 0x204404b81870696) (w 0xcbc1b680490012 0x55407a80810592 0x47408b809f0146 0x18c2ef878b0242)) (q (w 0x7040e181b30076 0x10dc0d580430256 0x28140cf80848093 0xd9c16e873d034e) (w 0xddc4628d57189e 0x20404f80f50092 0x10dc090811d022e 0x18c3c5832f0bbe)))))))) (q (q (q (q (q (q (q (w 0x7040e181b30076 0x2ad2024c1ab0086 0x3d42eb849d104e 0x147c01e4081811a) (w 0x387a01ec0a90dd6 0x1fb43b48e43063a 0xf41fa884702fe 0x16dc4088bcb0e8e)) (q (w 0x2342618b5b0102 0x48c4b3896301ea 0x256437d85d70236 0x18c3c5804902be) (w 0x10c0e181b30076 0x1c3a01ec43d0356 0xec01e89370242 0xee02181b30372))) (q (q (w 0xaa01ec1b90e1d 0x249c499802b8efa 0x177c18d803d103a 0xec21b891f0592) (w 0x10dc48f802a807b 0x30142ef831b0bf6 0x1bc3e0402b8592 0xac482807d033e)) (q (w 0xf425a8c810382 0x45c18d80d3092a 0x177c21b86d70242 0xec0d5832f021a) (w 0xac0d986fa8057 0xf3c65240439902 0x10c1d380f11c3a 0xec0d5832f01a6)))) (q (q (q (w 0x389414784488087 0xfd415b817f05e6 0x2cfc0788e1d194a 0x19043c5832f074e) (w 0x14dc7aa40498196 0x28dc5c285bd0136 0x10bc3f184071c4a 0x197c650874d16b6)) (q (w 0x30bc093804b009a 0x1b6446a88090092 0x1e2c0d5843d0086 0x332a021c02b0076) (w 0x1cfc1018f9d18b6 0xcbc43f8e8d0d0e 0x12612383a50f16 0x1f843eb89e30c19))) (q (q (w 0x3ac45ef8c210962 0x3d425a82131f3a 0x34c5978b5b07ea 0xe9448f8e1d0092) (w 0x1e2c0d5832f0086 0xd42021c03b0196 0x10d45ad83f5154e 0xadc1a8404986d6)) (q (w 0xcbc70e83f51b82 0x4406287490196 0x1b942ed87ec809b 0x303c0c1873d1f06) (w 0x128c44b801280c7 0x1e8c32b88090d36 0x1fb41c587e90f56 0x3ccc488407d8022))))) (q (q (q (q (w 0x176c009891302c2 0xfd4373807d0ba2 0x1341b68063080e 0x41c06687490092) (w 0xcbc0218011018a 0x32c3c581ab087a 0x2442021c02b0076 0x243a024c1b9035e)) (q (w 0x1c3a026c0491452 0xac37d8043035e 0x2e6c3008fd48087 0x28fc1fa88091802) (w 0x1d24065832f1c3a 0x1eb43f64063811a 0x5fc408859f0dca 0x277a03ec08d1272))) (q (q (w 0x1eac3d18809095a 0xfd437387ed0fd2 0x18e031836d00fa 0x23b43b580f70986) (w 0x59c47489fd1916 0x6ac21e81b3036a 0x175c2f8803b0f16 0x13402481230236)) (q (w 0x1260158043022a 0x1dac2618b5b00c5 0x25644b1815f01ea 0x48c02680491222) (w 0x10c08a85d70236 0x1e2c0d5843d0056 0x6cc494402b8076 0x484021cbb512d6)))) (q (q (q (w 0x70c4c34049822a 0x124640802b0092 0x10bc2cf40638056 0xadc34e817f15de) (w 0x32941798c011aee 0x3c470e874907ea 0xe9c59f8107151e 0x10f41978063173a)) (q (w 0xec06586410356 0x24da024c02b0092 0x2532031c1bf036e 0x2e740318a4d035e) (w 0x124015835d0256 0x3fdc7e8892880c7 0xac024806300fb 0x249414c89228057))) (q (q (w 0xf449981ff1396 0x6e4495881d07ce 0xe045178c8d0196 0xc6c015832f15e2) (w 0x13403e82c90bbe 0xb1201ec9450076 0x61c1ac88110e7a 0x54424a8095043e)) (q (w 0x6945f883f5096a 0x28bc2ef81ff0636 0xcbc21b86d70866 0x272c4b240498f16) (w 0x259c2c0858d12d2 0xf2c4b2406392b2 0x16042c6849912d2 0x16f42cf8967000a)))))) (q (q (q (q (q (w 0x32c4ac817f030e 0x163c589896480fb 0x12d44b3858112d2 0x1841fa809100fa) (w 0x2894217843516b6 0x57c646832f00c6 0x6ac015804912b2 0x166a030c03b0366)) (q (w 0x215418988310a16 0x175c48c8daf1566 0x202446a86d912b2 0x6cc0af80610df6) (w 0xec0158049191a 0x36bc4e540498356 0x1604493896f0bae 0xdfc21e8167124a))) (q (q (w 0x27f4197878b01ee 0x12464685f102d6 0x12601e803b0056 0xd64493873d09bd) (w 0x23a4492821f0b02 0x2443378ac318ca 0x322c0e288ed014e 0x6ac0b5843d1252)) (q (w 0x1861fa804302a6 0x160457785eb0155 0x3c6c52a873d00de 0x87c2e084f906b2) (w 0x2b0c49080f51272 0x241c0538091105e 0xfd403081c10386 0x28bc13b81ff02a6)))) (q (q (q (w 0x10c21b86d70866 0x10f4197803d0092 0xf601d802b0356 0x10e1d380f10285) (w 0xac01e83a70285 0x6bc4b140498356 0x12407980eb002a 0x2e741d38a850086)) (q (w 0xcbc01d802b007a 0x160472640158356 0x3b0c5eb402b99e6 0xf615c8b7c8077) (w 0xa72021c59112cd 0x203c39b4049877e 0x18e3d28d6680c3 0x1f62f085e713bd))) (q (q (w 0x2bd2040c5891241 0x164417240838ee2 0x1254450856512b6 0x40245c5409188f2) (w 0xb9440a81e71976 0x1254149891502ce 0x236204dc47903fe 0x2aea04fc42103be)) (q (w 0x26c24b40a39012 0x6c446b409b8122 0x26e45080810136 0x2482053c29302cd) (w 0x9aa04fc09f0b16 0xa3424a82e51352 0x263c46880a7013e 0x29e3ff86a4813f))))) (q (q (q (q (w 0x2dca054c69105c1 0x14f419c40ab8f12 0x27e008809e816f 0xa8a02cc23100b1) (w 0x1d2c1b740bb8bae 0x3163bf8ab6817b 0x209a076c7890b5d 0x2cc44e840f58f12)) (q (w 0x46e1c29030822f 0x3f7208ec53b03b9 0x179c51041278706 0x5463bf8178827f) (w 0xf920a9c429060d 0x1dc410641558852 0x5863d286e282bf 0x17620b4c32f1985))) (q (q (w 0xe9c66741758aa6 0x5e61c2848682ef 0x354a0c1c7f70d41 0x202448c4185907e) (w 0x67e1ca8d46830f 0x2d120d3c0d31315 0x123c63341b98f12 0x7067388414837f)) (q (w 0x1aa0e1c78b0891 0xe34053406b8006 0x7161c28e2a814f 0x28c20e4c38d098d) (w 0x108c16a41cb8e76 0x80e3c3827283bb 0x17a106c3830979 0xe0c1a7405f83ae)))) (q (q (q (w 0x21e3b28086847b 0x2b8a139c7850c95 0xe0c60442778706 0xa6626084c48527) (w 0x18b214dc8030e29 0x201420942a3872a 0xb16401833a856f 0x1292166c3ed0861)) (q (w 0xe5401c42d18eca 0xd744be8c268073 0xf0417942d5865e 0xb763a8873d174a) (w 0xb82173c30905c1 0x85417042f3861a 0x84e10982e0842b 0xb8217fc2ff05c1))) (q (q (w 0x1a341704301862a 0xc2634182e0860f 0xb82185c68f05c1 0x1a24170430d8d0e) (w 0xc561d482e08627 0xb8218dc3af05c1 0x9a41704317862e 0xc0e18182e084d3)) (q (w 0xb82136c26d05c1 0x1ec170407780ee 0x1c603882e080f7 0xb82036c06d05c1) (w 0x864170406980d2 0xc761d682e08433 0xb8219cc3a505c1 0x9d4170427b84f6))))))) (q (q (q (q (q (q (w 0x9be13782e084eb 0xb8211fc23f05c1 0x90c17042418482 0x92612482e08487) (w 0xb82123c24705c1 0x8741704217842e 0x1d603a82e0843b 0xb82138c27105c1)) (q (w 0xecc1704245848a 0x9fe13f82e08677 0xb8213ec27d05c1 0xa041704285850a) (w 0x96612e82588503 0x94a12ac25d04a9 0x97412b425384ba 0x89e12e822684af))) (q (q (w 0xeea115c25d0455 0x97434a42e184ba 0xd3e12e83b88697 0x132a12ec25d076d) (w 0x86c31d4367816e 0xc04142436b8eea 0xe0e03d84d086df 0x139c1b38595105d)) (q (w 0xe0c47484db09c2 0x11ec44c84950152 0x91446743678136 0x2a4268438593d2) (w 0x4ec143438b80f6 0xc3413f41398272 0x74c59f82e50ece 0x4ee09581fd03fe)))) (q (q (q (w 0x4ea0e6c4270399 0x4ee09581670602 0xdaa0b3c2db04a5 0x29ac60c41d3860e) (w 0x4ac04d849505ca 0x26e0d888d71142 0x235c04d85d71355 0x20645080810362)) (q (w 0x11ec32a409b910a 0x11fc24a86d91966 0x22820d8c495061a 0x1e1c0d841fd8136) (w 0x7fe4d484668363 0x63216dc31506dd 0x36aa172c31d00f6 0x6921b5c791063a))) (q (q (w 0x7f20aec15d0ba6 0x1d44101436f848a 0x80e66d8ac919a2 0x1e3c51287570af1) (w 0x194c7874395886e 0x15e21d2c78f0fda 0xe544ab83a50e9e 0xc321cac78f086e)) (q (w 0x1d3432a865f04a6 0x11921d4cea30db2 0xc0c14e43ad8636 0x9144bb43af85e6) (w 0xede1f18ee88767 0xee610e848f1ec9 0xeee03d80a909a5 0x95a1dfc8030819))))) (q (q (q (q (w 0xb431e40a18142 0xdcc150402d8a06 0x51c08881fc8783 0x1940fe43cb9ae6) (w 0x3a40fe43cb8796 0x7643de88c9130a 0xdd21e7c1150756 0x25221e8c2450246)) (q (w 0x281a1f2c9470b1a 0x3f400d43eb89d2 0x29e41878a0c8037 0x52207ec7f10fea) (w 0x10365068b690ece 0x8dc456886d02a1 0x3d4a209ca731762 0xe9c19d89f50cf6))) (q (q (w 0x34321aac3550702 0xd2402288511c7e 0x27d41c6877f14f2 0x1161188a0d065e) (w 0xd4419d867b1369 0xd5419789f5008a 0x283480d8a790f12 0xa8453c40458462)) (q (w 0x38fa1a4c38d0efe 0x86401b879b091e 0x5141c38f6d02f6 0xe341a4807b0676) (w 0x29ec22789f50efe 0x406c4cb840b080e 0x26d20bdc231141a 0x8c4506901b0ec2)))) (q (q (q (w 0xd4412b82128693 0xe9c2278bc31732 0x27d46e58115143e 0x1d043ba8e3f0692) (w 0x1e244cb817b008a 0x10d412b40458ec2 0x327c19b8c6115da 0x1cc03d806703fa)) (q (w 0x29ca0bdc115028a 0x19ec1cb83499e3e 0x406c53c817b063a 0x30a21aac3cf141a) (w 0x101e1e78a0d2036 0x1d5c3a98b630aed 0x4543c48a1f094e 0x29cc3bd84068817))) (q (q (w 0x5ec18e867b0816 0xfe45a8440794f2 0x1f94333881709e6 0x20bc327848d0452) (w 0x1d04448805f0a8e 0x4fc12689210e9e 0xd5464f8a1f094e 0x1e244cb840706d2)) (q (w 0x5ec08a86a7079e 0x406c1288348849b 0x6845744355941a 0x1d5c02f83551d36) (w 0x2c6e580671c22 0x5ec18e867b049a 0x4541e78a0d072e 0x2da2126ca79132e)))))) (q (q (q (q (q (w 0x406c3cd43698392 0x27d41c4877f07f3 0xb647a3805a880f 0x301c7da8469142a) (w 0x254200405b880a 0x1fbc53d805b1352 0x1cc206879b0542 0x1e244cb81091eda)) (q (w 0x101c50683890efe 0xfcc53c89f506d2 0x29543b08045049a 0x2561bc8929153e) (w 0x115453d841b00b5 0x2b9c55787ef0fe2 0xbe411b82651082 0x36d44838a730936))) (q (q (w 0x2e9c3b38053193e 0x265c0a181410ce2 0x14e1c48a790f12 0x2834029810f0129) (w 0x29e41f98369080e 0x1d84022824d13ea 0xde44948a9f14aa 0x1fbc6038a7a80b7)) (q (w 0x1e6c150842905be 0x3db4039840d04a6 0x2c842038a0d00a6 0x1dfc53c878906d2) (w 0x14e12689f50712 0x4fc04ac5b10849 0x19a403d8a73094e 0x16a126c6610cf6)))) (q (q (q (w 0x29543b0804500a6 0x24a454f8a79049a 0xda44fa404586f2 0x14e137824518c6) (w 0x122c14582270c79 0x29ea02dc34b04aa 0x31446be82538542 0x3bd412e805b049e)) (q (w 0x265c1ae877f06d2 0xd5202dc39914f2 0xe6402d89f5079e 0x1d0453c824d00a6) (w 0x8a43c4857b0ea6 0x15dc2f3800f168e 0x12a403381130d4e 0xd2c29a8aaa80a7))) (q (q (w 0x179c1be840b0342 0xa2c13c405b968e 0x133431e8535044e 0x94a127c2290916) (w 0x197c29a87d510ee 0x1dfc127834b00a2 0x29e41cc805b13ea 0x15ec3a98741161a)) (q (w 0x179c0078b470f12 0x2ba425486a70aee 0x2832028c11300ce 0xda477a87670392) (w 0x14c028836b13ea 0x44c254857b0eae 0x11476680ef01e2 0xde44948a79049a))))) (q (q (q (q (w 0x29543b08a9f0f12 0x1460ab80d4808b 0xebc38b87d50e39 0x7f42a98abd00a2) (w 0x2d5c24684fb1eda 0x2d1c29984a909aa 0x14e054807b132e 0x7f43538dbd1b69)) (q (w 0x16e3c489971eda 0x19e6de88390775 0x56c0628f0902fd 0xebc19d81370076) (w 0xa040c682e9062e 0xe3407d802f006a 0x1c44384802281ab 0x219c2b080ae82af))) (q (q (w 0x3145c98a71162e 0xa0419d8205043a 0x35426a8157050a 0x25ac53989f5083a) (w 0x2afc25380fb022a 0x19c2a885b10d4e 0x265c766840d00b6 0x2a403d8a550ec2)) (q (w 0x24a454f804500a6 0x14a4417406786f2 0x44c25486a70776 0xde4494805300ce) (w 0x1162033c045153e 0xd44fa8ab50826 0x4543458481005e 0x13344908ecd01f6)))) (q (q (q (w 0x170c239857709a6 0x179c2948db51122 0x26b46b4813f150e 0x1e244cb882f1b7a) (w 0x1b4420d8fde805f 0x1fbc01180358fce 0x19b41c882370f36 0x45453989f50ef6)) (q (w 0x1eac24d84a701f6 0x1e242d886a70bc2 0x106c10f8cf4815f 0x21b43f7835f02a2) (w 0x8dc6f988b90f36 0x29cc24d85710c2e 0x124c01b8a71162e 0x6fc49e877f0722))) (q (q (w 0x2d5c039848d012e 0x4540898f6d13ea 0x2bc3c4899701f6 0x1d3c01a40978a66) (w 0x126c3c48579187e 0xd6c5384035846e 0x19b440d88b50ace 0x3b2a06ac2370722)) (q (w 0x1441138d8b03ee 0x344c26481fd0baa 0x28345b483ef0282 0x129c3c4841b083a) (w 0xd744cb84a916ae 0x1462f5896b0ad6 0xbd421f8f8f1039 0x8c4506803b0fea))))))))) (q (q (q (q (q (q (q (q (w 0x241c2f5805108aa 0xe444948997183e 0x129c53980d510ea 0x2c2c40e403b8936) (w 0x13543fa83f50e02 0x12347398b6904ba 0x1b844908141028a 0x30fc3a085531122)) (q (w 0x5ac3cd803b0af2 0x2d5c04b85330f12 0x1dec49489970952 0xd742538a730cda) (w 0x26d4506403b8722 0x14633687ef1d3e 0x14406a88690075 0x129c539849b0dde))) (q (q (w 0xe045018a7a8077 0x5ec1df8051941a 0x19b401d89f5079e 0x129c5ab8a730ef6) (w 0xee49489970952 0x31cc0d081d70f7d 0x97407840d59d36 0x75c08e805f1dea)) (q (w 0x1fbc4da405f9122 0x4760aa8895141a 0x3544fa805f04f2 0x123427e81fd15d2) (w 0x22443368229099a 0x15dc3a28a730eae 0x11446da8db70af6 0xbc29980970076)))) (q (q (q (w 0x24a44cb8067015e 0x1d8454f878906f2 0x95201dc04514aa 0x280a02fc9f5023a) (w 0xefc5068a7b073a 0x1e244cb805f079e 0x8a458b8a730ef6 0x1d4c448844d113a)) (q (w 0x15ec2bb87450e82 0x14cc3c489971b6a 0x14202fc053012e 0xf3c1df877b0cda) (w 0x2d5c12c8a7302f6 0x14c02f84a9094e 0x15444174051932e 0xeea029cabf0d2e))) (q (q (w 0x20bc02fcdbd0a52 0x35ea017c997005e 0x45412d85f70dc2 0x17843d58291094e) (w 0xbc2a885b10d4e 0x1d84022803b00a2 0x24a454f8a550f12 0x3e8a017c28306f2)) (q (w 0x2dfc417403b883a 0x11635389971b7a 0x287c08a874114b9 0x36e453840518c82) (w 0x19e33d867714f2 0xa8a04bc7610585 0x366c5068a79035e 0x1d4c07383ed19a2))))) (q (q (q (q (w 0x287c08a80510eae 0x3f42d9809713ea 0x29c206ac4a700ce 0x1a041f081af16ba) (w 0x2d1c5068a792036 0x22440738cd11b36 0x45402887570ea6 0x20bc64f8997143e)) (q (w 0x25ac3b080af027e 0x20f2028c4a708a2 0x1fbc80d86850db2 0x250c33340fd8586) (w 0x35b41878c370182 0x1444fa80fd141a 0x25ac03380d514f6 0x4fc253882f08a2))) (q (q (w 0x1d842c68a45015e 0xbc4a68997153e 0x1ed4031405194aa 0x19b46b687710042) (w 0x159a033c3290722 0x1fc442f8a791036 0x29ec04b85190fde 0x2914336876100ce)) (q (w 0x5e45388391046e 0x19e506823101ce 0x29ec4338b4b0a31 0x20bc07d8acd02a2) (w 0x3e5a04bc997008a 0x1d3c3a08753113a 0x2afc2f5810f0856 0x25c033896b15ba)))) (q (q (q (w 0x8c4073817914e2 0x29140578789141a 0x19e53982370ec2 0x2624538889d2035) (w 0x25e33680e702f2 0xb60168225006d 0x406c3fa8aff14f5 0x3cc0168a710e66)) (q (w 0x2244055848d012e 0x14c3a087530aa6 0x1dec4cb8abf161a 0x1412016c3910cda) (w 0x406c03185330d7a 0x1e944cb82c30fde 0xbdc20c40538ee6 0x3ec5438a792036))) (q (q (w 0x49c0298045105e 0x2ea453d80211696 0xb44b581af083a 0x1dec11b839100ce) (w 0x2bc3c48a730cda 0x18a010c761148a 0x1f643a08a7b175a 0x95c66382911752)) (q (w 0x2e746378aa30fd6 0x1dec4cb83a718fa 0x13643c48a730cda 0xe744fa8115008a) (w 0x126c0968a1a805b 0x224404184cd14e2 0x14e4cb87530aa6 0x20c42c8de514e1)))))) (q (q (q (q (q (w 0x177419387551a5a 0x38f412b849b0fc2 0x1b440298dcb0af6 0x18c3e382c509f2) (w 0x2534073843d14e6 0x11429986bd112a 0x14e3c487a5022a 0x289458187e1031d)) (q (w 0x38f453882570412 0x1d043a187711b96 0x14cc35e889500a6 0x1d843cd87ef2036) (w 0x1e24539866d0ef6 0x39c1ce8115008a 0x1772033c7a5129a 0x14c44a874304ae))) (q (q (w 0x1e2440185330d7a 0x20e3d28115008a 0x372a04bc39d07f1 0x200c02980830e82) (w 0x25c1ce80670836 0x1d84539877b0cda 0x19e3fa885280a7 0x17ac21b8d851e4d)) (q (w 0x14c0d581af12d6 0xb40338a7b0f4a 0x19b43bd894d073a 0x214a016c9f514e6) (w 0x95c16f87e50fde 0xe640bd875109de 0xeac2138ac919a2 0x4540168a0d0462)))) (q (q (q (w 0x1e24522802113ea 0x2a7c2c6877b0cda 0x29cc52a802f129a 0x33b4596402180a2) (w 0x29142a98891008a 0x163455f810f08a2 0x3d7a016c997153e 0xb6010802d0152)) (q (w 0x884028c98913e9 0x1d5c087878917fe 0xc740284053957e 0x1a5c59680530676) (w 0x154c2c6901b148a 0xb44c38abf08a2 0x29543208021132e 0xb452a405192d6))) (q (q (w 0x25ac028866914f2 0x12ac124865c805b 0x11442538a4480a3 0x29cc52a8a9f0b1a) (w 0x7c2016c96b005a 0x14e0a2814300ee 0x107442c8aaf0189 0x3ec08a89f5024e)) (q (w 0x1fac27e80b880ef 0x2a418b828509aa 0xd22041c53509b2 0x93480d8535178a) (w 0xc4c1a4409794f2 0x1141cb876f012e 0x20c53c824d2036 0x1ec022814703e2))))) (q (q (q (q (w 0x10f4010858d148a 0xb452a80770312 0x3f2a04bc02f129a 0x1fd480d8a7b0152) (w 0xec02282e90fde 0x27d4522841d041a 0x1dc04b831d0b1a 0x6bc010876f01ce)) (q (w 0x2954017894d005a 0x51c04181f080ef 0xa1a041c07b008a 0x8640f88097862e) (w 0x2a40418f6d1862 0xbc2c68a4500f6 0x29540168189087a 0x26d2041c0210676))) (q (q (w 0x29e43b0901b049a 0x3ac12289208157 0x4540bd8b9901e6 0x3d7c19d80ab13ea) (w 0x295401080770106 0x4bc3ab815880ef 0x1fc1a8835301e6 0x133410d8d4c8157)) (q (w 0x11411485350f9e 0x8647b68b2d00a6 0x1ec1c381f10156 0x1dcc03f858d148a) (w 0x29ec19d80830f4a 0x1dc1eb83e707c2 0xbc4a689970f12 0xb40c4843d0042)))) (q (q (q (w 0x2b22016ca9f14aa 0x112029c111048a 0x10a412d85d50226 0x202c18784271352) (w 0x2d1c254825a80ef 0x17841e3882f0666 0x78c5948c17082e 0x11942358c3b056a)) (q (w 0x2e1c142828700ee 0x8c44cb807b0152 0xc04599830f0f12 0xbc14187671016) (w 0x2a7c0168a0d0042 0x8403d828280ef 0xc4c253809480ff 0x3b5c52a858d148a))) (q (q (w 0x20e03f8a9f0042 0xc4c253813f0849 0x154452a858d148a 0x1fc54f80210106) (w 0xcc0de81488107 0x20bc7b6856d0a1e 0xe0c5a384d3008a 0x15443a787890ece)) (q (w 0xc42318138812b 0x15ac0a281471096 0x2542b784a1165a 0x1d3c3c48767132e) (w 0x2e7c13e40958aa6 0x212c01881bd08c6 0x2cb42b58145028e 0x1e243b3856f0942))))))) (q (q (q (q (q (q (w 0x38c2057c5530e9e 0x27d4060ca7b0fe2 0x8c40a38cd102da 0x1d5c3a0874f0ece) (w 0x212c3f7898881ab 0x8c408a856d13ea 0x29e453986690f12 0x21da07ec74f141a)) (q (w 0x3542e384f31ada 0x20bc11480fd0aee 0x2bc2a88a7314f2 0x28ea057c997141a) (w 0x4544fa80c11ada 0x2bc26c834d008a 0x1d3c3a080950616 0x29cc53c8a0d0462))) (q (q (w 0xd6c58d8720812b 0xa6453886ab015f 0xb9c04c82870616 0xcdc064818501f2) (w 0x3344117823f0936 0x2b2435380450af6 0x27d408a817b00a6 0xfb43f885b31312)) (q (w 0x1d9c4cb8a7b0b8e 0x253452a86690f12 0xf0c16540458462 0x1abc06188cd1726) (w 0x514737855901f6 0xc455788a9053e 0x216442f8617002e 0xca47408a71045a)))) (q (q (q (w 0x27d4102830b0712 0xf5c154827d050a 0x391c77f82ff05be 0x29d451389a91fa6) (w 0x2b544b587890ec6 0x39c334877b0ece 0x1e946b48231129a 0x291404a80451ada)) (q (w 0x20c5398a550b1a 0x2a7c03b8a7900fe 0xb40178021141a 0x39bc378879a802f) (w 0x217c5ba88a915ae 0x126c57b838910b2 0x109c266820513ea 0x14042798a710582))) (q (q (w 0x7ec3648fd309f2 0xa2c17381730806 0x35b4076882f002e 0x291404a8d69008a) (w 0x253452a80e70b1a 0x8c43b18021005e 0x1dec03f8a9f0f12 0x29e40418a730cd2)) (q (w 0x5e0168a0d00ee 0xec2010c4270af9 0x3fe40544017802e 0xeca016c71d0e32) (w 0x1a2c669402f965a 0x97407940318916 0xd42022c141028e 0x2cb203bc0f30432))))) (q (q (q (q (w 0x3e7c0c6407f8aa6 0x2d241424083850e 0xa7204ac37506f6 0x2d6c19a8375047e) (w 0xbcc1434099984e 0x30e10d846e8183 0x3342035c08f00d5 0x393a064c107066e)) (q (w 0x2540c640d58f16 0x9fa07ec24500d2 0x25a08ec3771d5a 0x15417e406d80da) (w 0x36411a8bd904c6 0x6b41f483db1046 0x212408d82090686 0x7e1948863003e))) (q (q (w 0x95a02ac7891875 0xc4406a81850096 0x11940a983011b16 0x8fc0b44097884e) (w 0x225206cc3fb0d6e 0x18c3e38bab09e6 0x46e3b987a50d7a 0x178c6858fcf1a41)) (q (w 0x49e3c485e10b72 0x2822096cbe10c35 0x2f8402a81438b12 0x1c006809e828f) (w 0x25e18a8096813f 0x55e23287e10395 0xd9405c81ed07b9 0x55c3b3827504f6)))) (q (q (q (w 0x1c6438e86d90152 0x644f840b98602 0x33412b8dcf0b12 0xd944d4870504d6) (w 0x13cc28080b90456 0x83c03187cd164e 0x7f40a386bd03ea 0x554058809f00aa)) (q (w 0x50c6b187890f4a 0x4240cd4157950e 0x7f40ab80130d4e 0x1cc2494157950e) (w 0x15c40048a9b091a 0xb20acca870bc2 0x295c41c8c170622 0x1af454d8a0914b2))) (q (q (w 0xb62c48a870012 0x126c52c8ad714ad 0x21a445a802d0b62 0x2ee420d86d1018a) (w 0x16243bf87891aaa 0x17ac0ac8124805b 0x1fbc07d8797005a 0x4f43f9809f0ffe)) (q (w 0x1352016c0050002 0x2e203ac0a900ea 0x35f43e684f30a02 0x2e635e805503ea) (w 0x154507808b1421 0x15e4004874100c6 0x2a1c3c487a51d72 0x37ea045cd550836)))))) (q (q (q (q (q (w 0x2a475c80091072 0x27c04580711536 0x2822045ca870f12 0x3ecc5078a11038a) (w 0x56620d87e10e32 0x295c0fa801f1291 0x22e42c48a0914b6 0x296200fc3890efe)) (q (w 0x1b4400f8acb0b12 0x2ce424d8159180e 0x123403a849309aa 0x1af43c480731072) (w 0x7e54385e10012 0x1e940aa80b10171 0x2a6a03aca870f12 0xb40cd808b003e))) (q (q (w 0x4f40ab809f028e 0x1ffc3fd87f30002 0x73c09887ef002e 0x154471e401f802e) (w 0x37740a1402d8bc2 0x3a12045c7a50bc2 0x1c740f685711c1e 0x13cc6c5898306fe)) (q (w 0x1f3459388bf04ae 0x109c0e6807502c6 0x358c0aa8055103e 0x2435e83bf0286) (w 0x1e243d2801f0116 0x1404f8147150e 0x1fcc000813d02ae 0x1fbc00b87ff0ff6)))) (q (q (q (w 0x155c60b8c84800b 0x2fd408d80090bc2 0x186c0028aff0ee6 0x27c0a38a870f12) (w 0x1fcc000813d02ae 0x1fbc00b87ff0ff6 0x222c11987cc800b 0x2435e814300aa)) (q (w 0x55c00286d90046 0x409e8a870ff6 0x5c3ff87f3013e 0x2a454d40058fde) (w 0xd94188822b0e3a 0x58c27985010e0a 0x46c0fa87cd164e 0x358c0a384dd0d7a))) (q (q (w 0x1543c487a502aa 0x3c2f089ea803f 0x2c5438789003e 0x409e80050006) (w 0x5c3ff87f3013e 0x5c3ff81430fde 0x7e10989a8800b 0x305c02086bb099d)) (q (w 0x2cb400785e10a96 0x1c0c380800b0006 0x109c18a83d08007 0x1d62c480168017) (w 0x1a4054824505b5 0x2a436c80508117 0x1403a803e80a3 0x1b6412b4005802e))))) (q (q (q (q (w 0x33443a881550fca 0x1e2421382a9022a 0x26a4109827e807f 0x1adc04b83ad04b6) (w 0xd4204bc3010636 0x2c618d83ad003e 0x1b7205ccb2902a5 0x127a098c30d0486)) (q (w 0x5c3fd87ff0b26 0x1ff41674005800a 0x154c02080908287 0xc2c26984cb13ae) (w 0x143c0a1840f158e 0x16ec2da89df0a2a 0x27c3f787711a42 0x22043c485d70f62))) (q (q (w 0x2460028001027a 0x10ec81d83c50f95 0x5562c88b8c828f 0x19340cc81471e4a) (w 0x7044398b15196e 0x27c3f780910286 0x175c52f843d0f62 0x146c44082e30f4a)) (q (w 0x14000813d0ffa 0x224475f81fc8123 0x5540a1c553198e 0x143c2c68a4f1196) (w 0x39544ef8f110a2a 0x1dc469085bb0b6a 0x10f43d8809f0fde 0x1ff444087890bae)))) (q (q (q (w 0x5560028001027a 0x16d45b38e550695 0x21cc58a86030b76 0x5542c68a4f0382) (w 0x1fbc52f85d70122 0x4f43d8809f000a 0x7f2048c7fd0002 0x3e004800f0026)) (q (w 0x3482009c5bb0b6a 0x3a8c0098adf0c4e 0x1e943c48155950e 0x27c00287ef0bae) (w 0x244000813d0f62 0x55e0bb83bc8123 0x2e3421381df1235 0x16345034159800a))) (q (q (w 0x2445bb83ea82b7 0x14000813d0562 0x10844f8416392de 0x15a20b4ca0903be) (w 0x18240048d0b09ea 0x69c5848e3d1182 0x34843a0851b0896 0x27c3c488130026)) (q (w 0x25bc004c5d70f62 0x409e87ef02c6 0x50c0a34163800a 0xb8c3d28b771e4a) (w 0x4c28e8aad1c12 0x6642eb864d1102 0x27c4398b15196e 0x50e3ce851b0f62)))))))) (q (q (q (q (q (w 0x58c0a1859102b1 0x146c04881690fde 0x5540028001027a 0x1fbc2eb87a50f12) (w 0x409e87b1013e 0x14dc6b54001800a 0x1aec179871c8123 0xd1c0484155860e)) (q (w 0x3b42048c0f50146 0x5666ac80010fea 0x3aaa0b1c52d1521 0x5b63c485d71ef2) (w 0x24720b9c15907d5 0x224c0fe417f8b22 0x4dc041418588ee 0x12342e4802d1d72))) (q (q (w 0x12a45968ed51b46 0x175c05483bb00f6 0x76c7d6853d0f12 0x2dd408a8b6a805b) (w 0x5e442c8a01031f 0x1e5c54186171436 0xc8c4aa877b01ce 0x76c3fa8d591516)) (q (w 0x6440168fad030a 0x1e742eb8adf0256 0x457581730fde 0x63c4f44199800a) (w 0x39c19e817910b2 0x185c1b9820907da 0x5e67d68185141e 0x4bc09a849b05d9)))) (q (q (q (w 0x14f42eb8b6b1be6 0x1ecc059816e826b 0x2ce310826304c2 0x5be0798b3d03f9) (w 0x1d5c3f38fff06b1 0x3364370874f0e82 0x63e3c485d7187e 0x4dc1af83f119ed)) (q (w 0x12402e413781f6 0x40410f86e1040a 0x233c559818f01fe 0x2c4c66c8cb7006a) (w 0x22940438819026e 0x22e4458886d1092 0x12ec4f48237026a 0x284c1b981db0256))) (q (q (w 0x22bc4af848911f6 0x5e40b78a0f0c2e 0x3eb40c2879d1282 0x5bc1de85d70f12) (w 0x28444a0877b02f2 0x6642958a091432 0x3eb40c88185005a 0x2b7c3ce87890256)) (q (w 0x175c57587ef02e6 0x255a01ac0050002 0x12601a80010fea 0x12402ec17f1411) (w 0x1fd46664035806a 0xd60008035180a 0x3b943f185d71809 0x14f43428b1f17d2))))) (q (q (w 0x1fbc3fa809f02b2 0x1e1c57586d9000a 0x28d2024c001006a 0x2fa477240878cfe) (w 0x40636c8e1b01ff 0x1a1408082a70fc5 0x1244c081730a7a 0x2bac01a86d90f0e)) (w 0xd600080050fde 0x126076889b13bd 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072705),(1,40047841455764429405510450910518853767),(2,1835137),(4,77380587588828483477495961),(5,968380035038765096),(7,14631420108),(9,139103322218702),(10,100609676443681),(11,1835104),(12,64986884022179484223856681),(13,31133566345106709893341209),(14,312048138983750226415136510217153922166210054813007878),(15,869299742516346920),(16,8855405535415623516212),(17,140753462059223),(20,105563317280792),(21,100615582834820),(22,343044673515190340420399989083039063023656),(23,35727079606667196860746549488455286824),(24,1085493418036633736),(26,1572993),(28,566251128496548921189324001443344233603104),(29,2596435651003786448242712707850260),(30,73753219599961215282290740),(31,633898145827715729194900045865),(33,10603446297),(34,475423987114025727991257014313),(35,8449572657244570042420),(36,633897844149807280532712071321),(38,711654513232584737),(40,1085494517279285288),(41,869295343665209384),(42,9335137987017682952354),(43,4888630234908134133606983519248409),(44,106111194005528),(45,554662124889831539193179832416),(46,12886147136),(47,4888600521324581673148813247979560),(48,1139543211977056444),(49,1153060609204003004),(50,84121834545192),(51,4612217500362384801845),(52,110510113611816),(53,7121222422059109458053),(54,72846340749784110129520680),(56,84121834528808),(58,1835093),(59,6936804518167793008680),(61,110511187370024),(62,131956362371276),(63,7933050321730756952196),(64,84122438516868),(65,574473698252265853157117050920),(66,14362476560),(67,77380144857963515462033613),(68,386578382959305066761281567924922548912145),(69,8892235973168259457064),(72,596756620472206876977166549056),(74,4990047222293879299030754662613032),(75,348490022376546560928224233465109052555304),(76,6789226072425796649000),(77,80273342496853),(78,9076766458802043297844),(79,1335420),(80,69519654846967387146805289),(81,1085491220020125904),(83,468429893093826615),(84,132506789158952),(85,334878394865290661489288706233473407590452),(87,2596457946922032773122289427775526),(88,77378373745322215969554472),(89,1199839408287811244154128969002385781438386524588959507494908473802769),(91,123709689569481),(92,76171218835661060907958325),(93,123710025072726),(94,8191322751510859112615),(95,3445625761737506993090683910066415808744235028),(96,72846340749789059206938664),(97,8449437548705657290792),(98,1396149973036736534),(100,106115154256019),(101,127008962437172),(105,1966243),(106,6899911046515666501794),(108,74356059200793091890380840),(110,1013416031312281672),(111,702645110458195989),(112,633898146455049152787792527496),(113,9445818456959444263057),(114,93997782959210404992327709),(117,84122639949876),(118,1153053461439013079),(120,86321931657268),(121,84122639835188),(122,126458535796936),(123,860288144343277592),(124,702643465285042229),(126,609136624442364624320559374376),(127,5192918377281111216351110315253922),(128,633901169101671124379312455842),(130,594271974168540649554546188340),(133,131954348261448),(139,8302030241950000717958),(140,4564074536701151770123606389096500),(141,77380587615855577457246260),(142,40878466857411162469216502701664518184),(143,869295340913229876),(147,633901772752847609813651439773),(148,14362001472),(150,1139543212312780988),(152,9076883578784056729640),(156,70124191530241297738801192),(157,132502091145256),(158,14362353750),(159,127008023109833),(161,77380587588825184271409305),(163,348491185633614272747026809440881677287582),(165,9335138000213970231380),(166,633898146676441610717452755106),(167,1153060607929073883),(168,1396146124611698710),(169,1085473625686343855),(170,9445818459157528158248),(171,609133602644391975806706065460),(173,109964048375872),(174,68010157882999076662984851),(175,9335137995816192155848),(176,9335083947671921631394),(177,77380550699840636949487769),(179,860287595594170409),(180,139103321096256),(182,8486515702034146640072),(184,9076694405056833142919),(186,69521425950597087592112275),(187,74356280534688833165500468),(189,7933005276387560595604),(190,42540184500305487750577539494706733216),(191,105563317510208),(192,5111761502976050173704969630416949),(193,111225787599531549271793705),(194,72846230253995293899169938),(195,8892344071653944557730),(197,139101174472756),(198,8560118003803140194344),(200,13490216984),(201,108505815113796685151207456),(202,123709421002838),(203,9003051565391755378821),(205,1245281),(206,123709756547255),(207,96718677764131257546350633),(209,76473450493253093336817872),(211,8855477608954727702660),(216,1040411787265081384),(220,9445818451458530754719),(225,9445858996500299088034),(227,8080529675635695755414),(228,522479686161801271),(229,9445836474106733322440),(233,8892362092100639424552),(238,77379443796111523069657250),(247,1031427681042202664),(249,548888),(251,77380144830940816575168676),(252,4722897971404933488696),(254,9798992004),(255,9445602263833815384224),(256,968374537145335967),(257,571995401465803549811668099222),(259,9335137992516649533505),(261,138548934877277),(264,69823399088004176815374468),(265,95118829191208),(266,95118829854760),(267,125905692565544),(268,90718635196456),(269,125905154768936),(270,125905155432488),(272,4990042279903745890808618032341044),(276,1067465825119158408),(280,12953264180),(284,7181353014),(286,2352969983477604496554597858672669),(287,100617059360808),(288,96218475716648),(290,100616522227752),(291,127005875298344),(292,127004801294376),(293,74357940935334443680751763),(299,1035923583015108649),(301,1035927981531652230),(302,864792845494951977),(303,574467049787510320499193430148),(307,9335151485721333129389),(308,97317987590184),(310,101716705206312),(312,101716705189928),(313,2596457940573770064913558996779039),(315,2596457949942945193948532864974870),(318,6789194543930004275240),(319,8560118009300832780328),(322,8560118009300832550952),(323,8560118009300698333224),(324,567041223198826935265331978373),(329,2596457949942945193948532865024032),(330,1085494519158644788),(331,14362542165),(333,626472017708711348790462226594),(334,102266259734690),(336,563014832191111209),(338,69518843014564116206911512),(340,7932969250889076621465),(341,792320315380849830560748970016),(344,9335133491666540486862),(347,626470506071762926244833017908),(351,1031444175261311109),(355,4990057139416048119476405591638153),(356,139103321907359),(358,21270183520989007969576039661682728989),(359,131954818023509),(360,332146165969374371797194635089723590934580),(362,828762948294066228),(363,515045321926098099812703469702),(366,9261094283002015547444),(368,864792845495762985),(370,70125113953016125653721128),(371,106114751766568),(373,174245343444546380530476908405167799664662),(374,302206469047418984472669723915337593847860),(375,7379386719812851236894),(376,1040455223410835657),(377,132503030833192),(383,106114751782952),(384,132504104607784),(385,132503030849576),(386,609139043179488102065584226461),(387,132506789388328),(388,128108608659496),(389,128108474212392),(390,132506789404712),(393,128108608430120),(394,106115288719400),(395,132503030603816),(396,9002857885867223064628),(397,106115287646248),(398,101717107744808),(399,1753113),(401,138548733771828),(402,1085494518689226953),(405,8560329695528098078856),(406,1245257),(407,12282388532),(408,12550823988),(412,101717106917416),(413,101715093651496),(418,125358687723561),(421,1080992019110461481),(423,833265996822650921),(424,846777896022474804),(425,9002857885867223318580),(427,9002839868169239298100),(428,9002857882567748780084),(429,1612345298226036774),(431,11437260579666835849238),(433,626470203914094998882981691544),(435,5977402679103628836904),(437,7932924208294592192552),(439,824250550828695592),(441,15099961385),(442,855785096552431766),(450,58034601211620937035071528),(451,72543482182154136499462196),(453,8892235975917911089192),(455,108504892618945568815964185),(458,623991603457237146646908944508),(461,4722897971404329099289),(465,1153048513301143742),(466,619039843300095629397213896857),(467,101717107744820),(468,5192905997880460063077189429870726),(470,77378373754336014173110312),(471,1085469776657268776),(474,1139544861982859484),(475,11363757335096324431892),(476,5111761501465224981105808101122088),(477,8892267502764704342056),(480,1013378643554869289),(484,1753251),(485,55617339931263982550155304),(489,4612194980714980483113),(490,42539920811642829751302501847222395016),(492,14362542166),(495,7933032301282316247190),(498,13423050780),(501,13423345728),(504,9261130317296189997108),(506,851275997957562420),(507,139100906020916),(509,106115557072948),(510,106115556941876),(511,140752992264399),(516,139100905906228),(517,8523364146486898376857),(520,96718677764131257143500817),(534,8486466114603180687416),(540,9335137994716412035158),(546,2535581005434108737882547497992209),(551,7932924204995788873780),(552,118210788843673),(555,2535581005434108737879247688040477),(556,549710364511162460422177718324),(557,15436791927),(558,8744761115165628940374),(559,623986464415239727803475075113),(568,77380144799410671112626321),(570,1013430877135978650),(574,950348591616016516),(580,1085491219684073617),(586,131951194325124),(590,8302034753246343700625),(591,131948912115776),(602,1080950232232017972),(603,1035941177416278150),(604,1035945575865442438),(607,100065759141941),(619,1080990364607520792),(629,119860593524899),(643,111225898279994892218916912),(652,11363757346091440709661),(653,139103322169534),(682,864776898751397949),(683,76473634987712128990503090),(686,8191322748762549837977),(687,517280375594122134879188884912329298714674),(691,49186628737656739627865972672712482854),(697,596755108429389551865135571080),(699,122060220711062),(723,9224385467181551575197),(725,69823768085953089964859545),(728,14698602694),(741,1035874097474904103),(743,1108009218089869462),(746,77380144830927622167339181),(750,7932955736241568268441),(756,80273342496865),(758,5192923331761646640428407432954013),(762,792338751610495592529368784928),(764,633898145938495286026522140834),(766,131951596798037),(770,1139534415615606897),(781,15436906723),(782,76473007717344430653481012),(783,117653516066873),(785,107598678058758090038738980),(788,14362542164),(789,13423018069),(796,1062977070777794724),(799,574474000705090703345956733090),(802,9335115474518580412573),(806,134705074331846),(808,131955757547605),(812,77380550627777544346738844),(817,13134644792563942072388),(819,72544072541028086879649945),(843,968387732828315801),(847,574474001627545014367587459225),(851,14698602646),(852,1080990367291875392),(856,16107372656),(857,38690238463172448453304349),(858,131956697792617),(859,869298643609600052),(870,1135039063399170220),(871,2535581000597409294706705229406237),(884,8301863579623105798196),(886,609139043696163581410359566514),(889,14362787959),(894,911162558709727164256689332265),(899,8892371098750475051170),(902,114852675792889670577594397),(903,14362574876),(911,97021019858965310780923926),(912,14020102025498287898684),(913,39380975815746614669622635987409960998),(916,563012082740953129),(918,114852565098909481635946525),(921,576525630469611576),(931,132506252337342),(947,106115288473640),(950,792320313167227027618051383325),(953,16980549684),(954,16443547700),(955,138554908639285),(961,563012079586828329),(972,72543482182154138043023513),(974,1153045214095024288),(975,8458081755155462143760583826513961),(979,119861130412236),(980,106115288719412),(989,1044962122311327951),(994,131956832010345),(997,633901773896676373164203671724),(998,1153060608667254972),(1005,6490688019973144344103117734010909),(1012,140753462083774),(1013,113260906135695),(1020,309521886338924824917369618461),(1037,3481897),(1038,138546787024920),(1040,9445867996554338762908),(1042,1085494518689046718),(1045,8781690632659889864870),(1046,1153045214095073440),(1048,1013428127752831126),(1051,3547421),(1052,1085487370991116421),(1053,792320314938127972792055300137),(1059,138000387637410),(1060,3547433),(1065,576525630469242933),(1067,1040453574143393993),(1069,31737914835015870252031139877736415252),(1073,3547445),(1074,633901471333153050184327233708),(1077,8523409190180961657015),(1078,3547447),(1081,9335133488917425873097),(1084,1126035161873916063),(1085,8892393620597372362928),(1086,132506655170695),(1088,139104194666711),(1089,123709421002837),(1093,1085494516742758562),(1095,3514709),(1096,7785431311701242953865),(1097,8449622213886123122823),(1099,8302034745000006516893),(1101,1013428127417245849),(1102,9003096601389707141321),(1106,3416421),(1107,3449189),(1109,8560329705973458854023),(1111,1085491218744598681),(1113,21270041536699583187071434083579330598),(1115,1080982120351064196),(1117,8191345248066774179987),(1123,3481969),(1129,38688836253901174958448669),(1130,132506655138011),(1134,1108016365116547231),(1147,77380144848955216427032752),(1151,9335137994714800996404),(1181,1013428126947205273),(1184,1013398437112578076),(1195,16912679036),(1207,1638552),(1209,1080995317645107374),(1212,70126220915305778919956615),(1213,9298244508218461790415),(1220,70375723950133),(1222,9335137990865302339636),(1224,8892371087755358773410),(1226,77380587588827933520355534),(1232,8892199939422029086772),(1233,626470505961068951004633432136),(1234,1753240),(1235,122060220588179),(1236,12953575596),(1242,576524530957688887),(1243,69291202203611429338598358900841717780),(1250,117657945423957),(1252,529899092125700871961054986292),(1255,13422460953),(1257,77380107892408975294390422),(1259,8560302679977648242821),(1262,7896071240446439505981),(1263,131956026753228),(1264,122060220711091),(1265,1080987620459790493),(1270,125357748199465),(1277,8892402627247341117606),(1278,5608368697541545656344),(1294,8892362091551219843205),(1295,8523364151435908800665),(1298,855784546461073558),(1301,1139545961830031567),(1310,6715326495144419696774),(1311,77379443638467942919012514),(1315,126459139653737),(1339,1013428126947483831),(1343,5192920855881568065178003513786524),(1344,131956832239721),(1347,139104395911375),(1355,792320313167218020418930860061),(1356,633893309312767021187264168093),(1357,1638497),(1359,1835222),(1361,9076653869361651695668),(1367,3383607),(1368,3416445),(1369,140753462083795),(1375,118211594150041),(1376,64684320570944889677881477),(1378,689133764974641182),(1383,7895918115861831000198),(1384,8301863582922177691784),(1385,833201118925619224),(1389,2535581007549728922207048773738528),(1391,9445818456959444811977),(1392,633899658092006586929783693513),(1394,77380144826433366442393759),(1398,855785096552530070),(1401,8597047484457519939624),(1407,9335137987015602331700),(1411,1040449725517078678),(1413,1153060609204256956),(1415,8892375605649107067056),(1416,576525630402502712),(1417,1013428127148458119),(1418,76472860120872193237770402),(1422,21270041417842225924247655639490469910),(1423,1085494518890438832),(1426,9445818456959310438560),(1429,8560316181430479790216),(1430,7933005284632488460420),(1433,9445602261634255151257),(1436,126459138875433),(1437,4722897971404329115701),(1438,5192905993951229788410107221155975),(1440,1139543211977195725),(1441,689132662241525788),(1443,1044947826982305928),(1445,3416373),(1452,792319408243763261819905810480),(1453,105015642783906),(1455,1130533264211607716),(1456,725163659089313856),(1459,8560316185279173566662),(1467,1013428127551463577),(1469,1139534415481462938),(1470,9002857885867558862900),(1473,1153045213624918169),(1475,9445818460806728720560),(1476,633901471333153050184327495877),(1480,14362787894),(1483,689133764974657566),(1484,7932928714642998607924),(1486,100615985504308),(1488,174244179294968467740556672152675085967385),(1489,8892344071655152689311),(1490,9002839868169843277876),(1492,563014831587205176),(1493,1139514621251829812),(1494,77380587359119061139341364),(1497,7416419867934143488133),(1500,1153060609338491102),(1502,1040455223679312073),(1503,9002839870917078843444),(1510,9335097462319832735945),(1511,73751264200040209642987572),(1513,93696104744503220824875046),(1517,89464680070542517336350758),(1521,8855464076159572877366),(1522,21270000853023623231395072899421569044),(1523,633898146676441616215547707565),(1524,9445818464106941382829),(1526,134698496589876),(1531,77380144830929270763659426),(1534,9297978754048064987190),(1538,16913186940),(1541,792320313167218020417991335953),(1542,126035239624304647532355613),(1544,139104396026076),(1545,93696104744499372399837215),(1547,8892330560855733534882),(1549,113260906021007),(1555,6789226075725002719382),(1557,9445818464106941358256),(1560,7416419867933874888756),(1561,1638487),(1564,1071983720276877513),(1566,596759340850327303037004316812),(1568,968375087236636724),(1569,76169041827093398093103160),(1573,968358592548855860),(1574,1126023616330735799),(1578,689132665597231156),(1579,633893309312739995191453434013),(1580,9076694401758298259591),(1583,1867893),(1588,9003096602489420095689),(1590,9445872500153832251552),(1591,9076622339214444511284),(1592,1108009218089869447),(1593,12819292332),(1598,824250001542791220),(1600,14362542104),(1601,869296436532379672),(1602,77380587507742246620610612),(1604,869295895434641574),(1608,1135012122142826652),(1610,126457259827241),(1612,2064501),(1615,1040449724912705683),(1618,55617007907890002828402740),(1619,7379400237759766896661),(1621,109963377287222),(1622,8191322730618124664967),(1623,77380144857962415681773744),(1627,123709488152726),(1630,16980386011),(1632,1135012671898640540),(1634,6789122481387425824820),(1638,14362869824),(1640,869295345343078550),(1644,123709488251030),(1645,7933050317332106633369),(1651,85772108734599),(1653,77380513720764852942020770),(1655,623995533130310267332200112324),(1658,77380329338910101019656354),(1661,131954817966121),(1669,633901773749003314991627419806),(1671,4722897971404329197623),(1673,7416311779893550694533),(1676,131956697014356),(1677,117661166649429),(1678,8560329696077853892743),(1679,9224444015624163000482),(1680,77380587615857227866013858),(1681,7379517371482253041727),(1682,8301958157964865118341),(1686,93090424349583742737989661),(1688,8302003213204404322463),(1690,77378373727307818400456857),(1701,1753288),(1703,792320314938127971692275114016),(1704,1013428127618572441),(1709,9445818459157327061168),(1712,131406069620886),(1721,828750302635253896),(1725,1126030763626258622),(1730,1139543211775811774),(1733,1085473625552068770),(1739,123709487751315),(1740,1153058959735447742),(1741,1085494518957662409),(1742,1135012121739755550),(1744,122609975590942),(1745,108312969494662),(1746,132506655170726),(1754,1108003719121936531),(1756,132506655170758),(1758,8043748802220925706402),(1759,77380144799410671112659097),(1761,576517933820739637),(1764,4219251282054889266484086431613062),(1765,968389382095954055),(1769,4722897971404262015017),(1770,83023128240212),(1772,8191322743814277611670),(1773,55616491367525793297137797),(1776,77380329325404802447556806),(1783,7932928714642595979400),(1784,792320313167227027617246076945),(1785,108202698242201285109932073),(1788,21270041417842830534735921893435768854),(1790,1040453574143320214),(1791,8523409190181364228249),(1794,1044949476249747589),(1797,492749102924242514252317917318),(1800,999917328266616967),(1801,8523395679379461947524),(1809,1076486768202145926),(1819,576524530890506281),(1822,999917328870596761),(1824,77380587552798586611278025),(1825,131402243891334),(1830,824242854582845524),(1840,8892344073854175944857),(1845,77380144848956865694474416),(1848,9445818456959444656288),(1851,1153054010657718447),(1852,8523251547150365376678),(1858,1049465172316979241),(1864,76473634974202979778215990),(1865,576525631073591352),(1866,9445818455307559731362),(1868,1139537164662710374),(1870,1044962122311262409),(1873,1153058959735447774),(1875,9445818460806795878576),(1878,105016045478050),(1879,114852675792881974466060341),(1883,68010010345087378566348934),(1887,8449545644995674964101),(1891,134705275658390),(1896,138551887888469),(1897,7416307274094698725521),(1898,8892375602350102446216),(1905,792320314347832159134479155231),(1910,138003609215111),(1914,7933005276386017091719),(1919,42540367076657264214541907287900389560),(1925,105014904504479),(1927,999917328065290393),(1935,576524530958000184),(1938,1013428126947401881),(1951,77380476935385088490266758),(1952,1085494519158989001),(1956,73753035317191153793925269),(1961,576524530957615159),(1970,5111761501465224958596606862622853),(1973,8301958181607116439685),(1980,123709488251015),(1983,1044949476249239621),(1984,15436791910),(1988,8744801640414845673608),(1989,139103724904655),(1990,1085493418036633764),(1994,70126184003803232857030790),(1995,5071211539956281692137301686345878),(1996,1153045214564819104),(1998,609126650177158998776142250116),(2002,66800826302577616448790664),(2003,8560316192426267582662),(2006,123709487784083),(2009,9076883579881353781410),(2012,8818399452329718177942),(2013,9335137999114860945570),(2028,9445746396615687774361),(2032,1044962122512392367),(2035,8302034753246343667857),(2037,1130507972356915350),(2059,1035953268822188056),(2064,10201260116),(2067,1139534415614607388),(2068,75566055071188231870718099),(2071,1013398437112741916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2081034 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30142c087f114bd 0x1ac2095c001027a 0x12400089570fe2 0x1fbc002812b006a) (w 0x29842c78934826b 0x4d45bb896e826f 0x4d6002812b006a 0x1eb437382e70539)) (q (w 0x5663f387e908d2 0xe8c0ee842b00d5 0x226c0d389df0a8a 0x175c0698b771aa2) (w 0x4ac09a896f00d7 0x4d63f78005006a 0x1b1c111849116bd 0x1265bb804882df))) (q (q (w 0x5ce5bb80f5001d 0x5e6002803512de 0xd40bc889b12dd 0x226c0b94179800a) (w 0x5e60bc8d4a82e7 0x1d1c3f387ab001d 0x243a0c7c7890bae 0x24946c5851918ae)) (q (w 0x143f78915126a 0x1ada0ccc0350002 0x1f9c1d687ab09d6 0x1e242eb87471cee) (w 0x14b400741a18602 0xc341808b0f1856 0x352a0d6c6d911aa 0x4d40bc88250bae)))) (q (q (q (w 0x20c20dec005006a 0x1e1c1d4865f0096 0x3a8c3a686d91566 0x1b0438c404b8bae) (w 0x12b400781bf8a6e 0xc446a5804b8096 0x1fbc0de89a90852 0x1b6400288d5006a)) (q (w 0x352a0bcc13502f2 0x1d1c00785371aa2 0xd40bc819d084e 0x7f209ac135000a) (w 0x20c2003c007001a 0x5bc0fe812302e2 0x61c360887b1d0a 0x5d43a78751000e))) (q (q (w 0x14dc3c585d7189a 0x6742138747001e 0x4d609a896e801b 0x282003c011000d) (w 0x1bbc0954011814a 0x12ec01a800501ba 0x5f41dd40a1826a 0x14f473887070152)) (q (w 0x160401a812b124a 0x4d43f7879d027a 0x295a052c007000a 0x21a4072881b0ace) (w 0x40c2de81510e1e 0x259c3d382370cda 0x22bc73085db1f02 0x24945928e710e0e))))) (q (q (q (q (w 0x1c01a812b1722 0x1e74050813d0b02 0x2941b981350fde 0x1e7409e8587000a) (w 0x28609a80050fde 0x1fa425387510dd9 0x109c53b8315189a 0x255a052c7890bae)) (q (w 0x4072c49f0fe2 0x79c09a84bb087a 0x4ae00280350142 0x5be48d859113e1) (w 0x63c12d845304fd 0x305c2ea82b90006 0x39ac00387070bae 0xc0438d86e1170e))) (q (q (w 0x32020bac0a90a7a 0x5d409ec13d0b0e 0x1fbc09586ef01ba 0x2840f381350976) (w 0x5ba0bcc005006a 0x1bbc06e80a103ce 0x4d425d80050256 0x8dc05f417d806a)) (q (w 0x24b40cc80df07da 0x7844928911121e 0x1bbc06e834f06e6 0x255c3bf81350976) (w 0x1401a81d503ce 0x2fe00080a10356 0x259c52c801b14ad 0x49200dc68b0b22)))) (q (q (q (w 0x1ddc30d8759019e 0x1aec3d585510b9e 0x2fa473580030b92 0x5f405f801b0baa) (w 0x28c14783110b52 0x175c3c48c170cb2 0x1c1c29e81d50fde 0x3741a780b9000e)) (q (w 0x79c09a84bb0dde 0x1405081e102f2 0x4f40958001006a 0x1401a80a103ce) (w 0x12ec21e80e48037 0xd400d8231026a 0xa3404b40a18002 0x17240d08c711352))) (q (q (w 0x1e7405181e109fe 0x6b400d80010f12 0x2a438d86e11cd6 0x4d4002853d0fde) (w 0x2e605080350602 0x2c43ef8ce7012d 0xf2435b8c57075a 0x6b438d86e10172)) (q (w 0x28429e80a90602 0x4d400287ef0636 0x25e01a801b0462 0x1d5c3f384531749) (w 0x2cf47bc8eed0e82 0x2c63ce87890bae 0x30f43d58501001d 0xd4a05cc7e90fce)))))) (q (q (q (q (q (w 0xd7c19380fb1d8e 0x2e420d845306c2 0x2e61fd87890bae 0x81431185610165) (w 0x212441b88a50172 0x37cc45c88b110da 0x185c0588eb70936 0x2e8c1b9868b1256)) (q (w 0x14f405185a90356 0x23b40f0890f00b2 0x305c3f7879d03d2 0xc9449682370322) (w 0xd4202cc2310bae 0x1f9c09284531b2e 0xc15c87ab0b9e 0x1c6c2ea8e6b0b92))) (q (q (w 0x19b418883fb00b2 0x644492892d182e 0x14f40518ba31932 0x1dfc00087890cb2) (w 0x1fbc3ce81e102de 0x1bbc06e85d7064a 0x1409a84bb0142 0xd400d8231012e)) (q (w 0x8c4000895680b3 0xe3a059c0350036 0x126c232835b0836 0x3ecc1fd80b11d6e) (w 0x6c11887ef182e 0x175c25d86ef01ba 0x1401a8ba30f12 0x263c11b81350d16)))) (q (q (q (w 0x259c02b8a5914ae 0x5bc5d1868b0b22 0x1bbc06e85d7064a 0x1409a84bb0142) (w 0xd400d8231012e 0xd42058c0b300b2 0xc15c85cf147a 0x17545f48e6b0b92)) (q (w 0x6402b831107f6 0x2cc0588591131e 0x78432c816f00b2 0x1e745d180a3064a) (w 0x43f785d70f12 0x14f404b801b0462 0x1405086ef01ba 0x269401a81350976))) (q (q (w 0x601a801b0462 0x194001c07103f9 0xacc15c8286800b 0x5e54d80168033) (w 0x6e04a821506dd 0x2eac01ac21316f9 0x1e2408a8c6f05aa 0x2efa02bc33b0ee6)) (q (w 0xf2a02cc10701d6 0x196197833b179e 0x2efc63e80f306dd 0x3e5a04ac33b00b2) (w 0x25e3c585eb086e 0xce412281231731 0xce420480348143 0x7bc3e540358ee6))))) (q (q (q (q (w 0xa1a058cbad006a 0x7f40388077055e 0x329434981651896 0x25414782130eea) (w 0x454227809d0142 0x1e2419d80d3173a 0x10dc09089d280e3 0x1dcc058409d8bd6)) (q (w 0x2c619c80d30f4a 0x15d2014c39f0051 0x1fa43a78eed1c46 0x4b2059c7890fce) (w 0x3214685875907ee 0x46c00785e10aa2 0x1dcc02b880315fe 0x1e2409d87a5150e))) (q (q (w 0x164097806480af 0xc743ba80c3012a 0x25608d800e80cb 0x51a05cc3391881) (w 0x72c375882d03a2 0x1e94158851b1102 0x37ba05fc5d7100a 0x3a644a740c3863a)) (q (w 0x29241cb8f1e819f 0x1f14000858d140e 0x4bc22c40df8ec2 0x20b428a8d610436) (w 0x20141588881017e 0x175c07a832300e2 0x39619d8046817f 0x76c65680030291)))) (q (q (q (w 0x27ba001c33b01e2 0x407a8071136a 0x25bc5218a070f8a 0x16342c080df0ec2) (w 0x41e000879a81bf 0x4ae1cb81238ec6 0x4b652c877b0f8a 0x1d7409ac9b513e1)) (q (w 0x407a80bf00e2 0x37c504812d0f8a 0x294a038c96f002e 0x37c52080710b0a) (w 0x2fe5a0800e80e3 0x2444322876d121d 0x146c16486bf0836 0x37e0038187126a))) (q (q (w 0x4b66908a2b0025 0x16345288a2b1345 0x5c03885d70f12 0x4c3e6413b9a96) (w 0x4f64048a870d7e 0x3c14e83cd16f5 0x2a1c030813d0dc2 0x3a030c51b1102)) (q (w 0x3d40b181db1f32 0x12da09ec5d71012 0x58c0a3c75718b2 0x59618e8e3d1e1e) (w 0x2f920bcc5911259 0x251c653841b0376 0x122409e80b31202 0x419485911246))))))) (q (q (q (q (q (q (w 0x175c1cb87611012 0x27bc0b2896e8167 0x175c3c4858d0166 0x1ec400b80711012) (w 0x2ce6a5813b07c6 0xada02bc0570645 0x27c3c48a011d22 0x1c402b896e813f)) (q (w 0x26d465540578166 0x28c27c81d3148e 0x5b400787530a6e 0x407a816502c6) (w 0x2cc3b080711012 0x1ec43c480170bae 0x14b4753405780ae 0xc1c10d81f7001e))) (q (q (w 0x15c4b740b39012 0x2a1c0a340579a96 0xc740b28e3d1e1e 0x3d63c485d71012) (w 0x4b209dc0131a41 0x4b63c485d71012 0x4b44f88c991a1d 0x175c19681cb01ea)) (q (w 0x5c03888090002 0x1dec520866b131e 0xfac6a5805714b2 0x1c617381fe80af) (w 0x4540fe80051bb5 0x7643b3800b0192 0x26400d82868017 0xff4038846c81eb)))) (q (q (q (w 0x1c618d880d03c2 0x182096c0071a61 0x25ba02ac00700aa 0x15e02b801702e6) (w 0xb9c17f89a91531 0x4f63b3880d1a6a 0x3a02bc0571a95 0x200c54381270bda)) (q (w 0xbc2f441278f4a 0xc740bd80e901de 0x36f46da85e8805f 0x18e4245848f00b6) (w 0x49a02dc789042e 0x1a9c00740e98f12 0x50a077c697021e 0x2a1c0094127900a))) (q (q (w 0x478f8a8a8287 0x51e09383970ec6 0xe5c4fc877b00cd 0x35c42d8aec80cf) (w 0x5ec3ab872b0356 0x45471e812b0186 0x175c3b18001063a 0x19a0b1c07b072e)) (q (w 0x51c1f181631312 0x4cc00c40678002 0x2dc29886cd0b9e 0x123c10e84d50c72) (w 0x2a0444983670772 0x3eb409380670cc2 0x1e2400384bb00f6 0x24b426b8f1e8033))))) (q (q (q (q (w 0x16443b180010032 0xb43084019872e 0x202456f81430a7a 0x8ec00e402d8bae) (w 0xaac14980db10e2 0x244420d83290076 0x61c0dc8cf51236 0x4ac80b866502aa)) (q (w 0x24b449a877b07c6 0x16a40a181ab005a 0x14f44048adf0c22 0x1d8c00083970032) (w 0x1d42eb8789000e 0x662c881f300ae 0x135457986ad015d 0x2dc11785b307da))) (q (q (w 0x126c59689410066 0x30c0bd85cf1bb2 0xe244f481151e4a 0x1c25d80010702) (w 0x3eb403d85d70f12 0x285c0938a190f36 0x24743bd802d0d52 0x1d42c880191422)) (q (w 0x1c3b180570002 0x40fc8a5e8033 0x1dec50483970ec6 0x252200ec01914b2) (w 0xf8c1f08a6101d2 0x2822019ca09000e 0x16a033c77b0256 0x1a9c04c80fd0d76)))) (q (q (q (w 0x2a43c4831d022a 0x295400389f10336 0x17c007405b94ae 0x10746fc80fb0d4e) (w 0xc40778967036e 0xca4019819b00f6 0x199452b805b06ba 0x452a801d00ce)) (q (w 0x28241cb800700ae 0xce00c8a590ef6 0x27c44b3841b1741 0x5540c381b919ea) (w 0xf8c095866514ae 0x24940a181ab14c2 0x202401680a30f3a 0xcc2eb801d0a7a))) (q (q (w 0x282452c83970ef6 0x15c00087890032 0x7654f8019800e 0x48a019c1db0e1d) (w 0x17e1cb805b88b6 0x182438785a90599 0x38424080bb03b6 0x1ec1dd8ed50062)) (q (w 0x14f41cb87630002 0x160421c8c051012 0x19945368a65138a 0x160402f86610cd2) (w 0x6402b801d1f02 0x26200ec019199a 0x6402d40319c9a 0x16e00e8a09072e)))))) (q (q (q (q (q (w 0x17e608814b0345 0xebc138826901a9 0x17443d38d5b1f1a 0x5546398e950e8e) (w 0x9ca033c53d1012 0xeec4b380e10356 0xc7c640807b115e 0x17c530806713e2)) (q (w 0x295c54f853d1012 0x1984334866514be 0x2964529839700b6 0x1c00c801d1412) (w 0x2eaa00cc0570002 0xa1c055818d05a6 0x1ec3b9830b0436 0x8fc5d5401d8676))) (q (q (w 0x31cc45b83770632 0xcbc19c8035184e 0x155a01ac7730f12 0x186c00785e1190a) (w 0x2a1c40188ff0236 0x16e3c48aff0ee6 0x424041821903f9 0x2caa02fc33b0226)) (q (w 0x1ec032817b02ee 0x302033c3390f12 0x3ac1c240a38426 0xcbc0bd836b01e6) (w 0x1fa055c9e90672 0x43c2288abf0442 0xe1a03fc7890d2e 0xd8a00ec33b003a)))) (q (q (q (w 0x1c02b8127006a 0x3060ab8f24815f 0x2ff449f85b30e41 0x1e247d680030182) (w 0x20a06ac0070bae 0xc2c032821b1126 0x30206dc33b00f6 0x30600385d70f12)) (q (w 0x198c28385610111 0x107c41b88a7118e 0x111447388e111c6 0x2f8c2d982fb01aa) (w 0x2ff449f88f913ee 0x36c06089f912ba 0x1fc00181ab03ca 0x175c7d6833b070e))) (q (q (w 0x20740f986ef000e 0x356014879a8113 0x1d8400082390112 0x15c0008d0f0b02) (w 0x1d437780af0ec2 0x30449640898032 0x2243bd877f13f2 0xd62044c0750032)) (q (w 0x164404440e987ea 0x2ae055817e8113 0x3cc0978b1303f9 0xc8413e40eb9f5a) (w 0x330401b825b0576 0xbb410c80770982 0x44c02f860706ce 0x3ac1f8814514fe))))) (q (q (q (q (w 0x3eb41c3800303ca 0x12ec48e8ad300f6 0x15c00385d70f12 0xd742c88019015e) (w 0x6437780890156 0x2ba001c05700ea 0x1c00c805700b6 0x27fc0608932806f)) (q (w 0x45c03681ea80bf 0x2a44bd8fa71f3a 0x269c10981550a7a 0xcbc05c81870672) (w 0x2b7c48d879d0142 0x17c016853d1012 0x17e00385d70f12 0x17c3bf80011a1d))) (q (q (w 0x17e02b8019006e 0x17c50b802d1239 0x3a02fc00700ae 0x1c2de85b70bf2) (w 0x2262eb880915be 0x7ac109806d06cd 0x2e40c38339134e 0x1b600385d70142)) (q (w 0x1d84001859100bd 0x76c662400380ea 0x333430f879a80bf 0x116c00087610b02) (w 0x164426b40038006 0xd62055ca8101b6 0x2fdc63886a7147a 0x6e467a81190b92)))) (q (q (q (w 0x86c3ba81551f1a 0x2b7c044853d0f12 0x405a05cc5d71012 0x1e7403680b90b22) (w 0x2ac01688090112 0xc33080190976 0x1d401b8057000e 0x63412080828157)) (q (w 0x36e03d833b194a 0x2994072c0e5052d 0x2ac2c08f810cca 0x1e6a001c0190006) (w 0x740cd40ab98be 0x27c41c680ab131e 0x6402b8001006a 0x19a43c4877b131e))) (q (q (w 0x282452a8a5914be 0x31540bd401d8006 0xcec4da89f10142 0x295400e8c990336) (w 0x282400c80570002 0xc52c8a5f0cd2 0x3040e489f0803b 0x297c3348a090032)) (q (w 0xdc64c800314b2 0xdc64c80d5003a 0x452f8669003a 0xc52c877b1412) (w 0x44c0848080803b 0x3c406d81450432 0xbe03d833b005e 0x40cd80670269)))))))) (q (q (q (q (q (q (q (w 0x16c64c80a91412 0x15c00c898f003a 0xbc0cd40358006 0x644c7801d0152) (w 0x3bd2017c00300ae 0xa1c041831703e2 0x1ec19d807f00ce 0x86c017819b0152)) (q (w 0x295401a866514ae 0x644c7801d14b2 0x295a017c00300ae 0x1b405c80359622) (w 0x202404480290f3a 0x2a402d802f005a 0x15c25d8001003a 0x1dec504898f0032))) (q (q (w 0x2a7c00ec00314b2 0x1ec19d805e8053 0x15c0149021005b 0xc00e8a530032) (w 0x32f464c81c8805f 0x20c02784d3016e 0x2824185821b031a 0xcec03d8a590cd2)) (q (w 0xc4f880570032 0x7440828ad0806f 0xe3401b80aa80bf 0x1dec504800113e2) (w 0xa452c8a5f0cd2 0x201405840378006 0x84c10c803080cf 0x3152018c33b131e)))) (q (q (q (w 0xcec63e8145048a 0xdc4756827c80db 0x1f942ff87ec80ff 0xddc11788b30da2) (w 0xfc404282fb00fe 0x315403b8c310dd2 0xc403681111c9a 0x185c0338a610d5a)) (q (w 0x1e2c197806514ae 0x1ec19d8029006e 0x263c00c80570002 0x19a400e877b1412) (w 0xbc0018a5914be 0xc00e8a532042 0x6340278082805f 0xdc10d8034806f))) (q (q (w 0xe34014853d0776 0x1dec504800113e2 0xbc054800314b2 0x6419d805700f6) (w 0x202479f83ba8053 0x315416e8a9f0a7a 0x26414381110606 0x28c014878b0062)) (q (w 0x263c00c807b0676 0xbc054801d0006 0xc00e862900ae 0x160402481948007) (w 0x660018075101a 0x246a00ec30b0c69 0x2a047a980298b22 0x13fc3a684f9003a))))) (q (q (q (q (w 0x7843048a7f0b92 0x3b43ce8ae1016e 0x6543c483630bae 0x12fc03a880d0b02) (w 0xc02b80010032 0xb9c09c40198ec2 0x1e640bd80990036 0x34c03d80c9022a)) (q (w 0x29200dc3150f16 0x1d44068a770942 0x6600c800300ae 0x1d2017c48f1f29) (w 0xc00c80319106 0x1dec3bf89f88033 0x24b4168892a806f 0x746cb859112ae))) (q (q (w 0x16a427f84f9024a 0x2944ef860919b2 0x1d343a787511dda 0x29fc5708659016e) (w 0x175c057812d01da 0x1e2403a880d00e2 0x15c25d810b0002 0xc00c831b0462)) (q (w 0x7f200cc0030062 0x324029801b005e 0x2cea00dc30b00f6 0x296433480010ef6) (w 0x12ec001810b0032 0x249200ec76300ae 0x27c400d802f8736 0x19a43bd8001003a)))) (q (q (q (w 0xc085801914b2 0x6e3b180570976 0x2954005858314a5 0xc00c801d13e2) (w 0xd6c10581928017 0x1d0c24d852504ce 0x17342bd822f1206 0x6ac0f18cd10132)) (q (w 0x4542ae8cdb0552 0x109c0058a9f0186 0x1d9c00e89f10f16 0x42c069800100f6) (w 0x296402b84bb0006 0x6452a801b14ae 0x2e00c8a550336 0x14c1ea88210971))) (q (q (w 0x203403d804903ce 0xc54069878b060a 0x27c4017819d016e 0x6c0058169003a) (w 0x1dec21e80010ec6 0x42c00c8a590cd2 0x2e02b84bb0006 0x2c118819b14a9)) (q (w 0x1e6a00dc0190006 0x6c0b4801d9932 0x10f400089f10726 0x42c52c86690ef6) (w 0x8c449280570976 0x6e00c80030016 0x3bfa017c2310335 0xb9c4238a3f0bb6)))))) (q (q (q (q (q (w 0xbc52a880d08ca 0xcbc06c8c89047e 0xc6c00d878b084e 0xc06980190016) (w 0x1aec16382868017 0x17842a88c17042e 0xc045c38d5b001e 0x663c4880b0152)) (q (w 0xa1c13f806904b5 0x6e18080a902a6 0x1ec064811501e9 0xe2a017c3150f16) (w 0x1ec06482871b46 0xc54180808b0152 0x1260ba879c8063 0x12ec03a888301ba))) (q (q (w 0x2c40586ef00ae 0x6401a404f8006 0x2c02b80010ece 0x29643bd80070006) (w 0x27c40cd8389009e 0x6654f804f14aa 0x1d9c0f380e10ae5 0x12431480a900f6)) (q (w 0x2c40580570032 0xc200cc04f0006 0x1654492802f0972 0x6404580dd14aa) (w 0x1bbc25d8007009e 0x15c0548301170e 0x66001800b1016 0xc041d6801f0035)))) (q (q (q (w 0x1bbc08f831b1016 0x17940f6401b8976 0x1c6c657800f0a82 0x1b8473b88651856) (w 0x2e1c4d086b71922 0xff40c582311016 0xc0418d801b07f6 0xc00580190152)) (q (w 0x390a001c00700ae 0x1fac32b865b0966 0x1d0415f863a8017 0x2200cccd90d4e) (w 0xba405a4009900a 0x21bc4808b59011a 0xf9455781ab036a 0x2c58e80c504ee))) (q (q (w 0x3ec08789651a46 0xc2410e87bb0032 0xc3c380010c32 0x1dfc7d68005072e) (w 0x161f189ef0652 0x1dfc00286b50f35 0x2452789ef14a2 0x4315858d034e)) (q (w 0xe5c2eb87610006 0x166a5815b002e 0x25bc08a831d1bb1 0xc123800b8bae) (w 0x160468d8017000a 0x4fc5a389de800b 0x129c189807b0b62 0xab4639863e8033))))) (q (q (q (q (w 0x1ec18e82e5050a 0x11f200dc2470626 0x32dc4eb855312f2 0x7e5de84a705e2) (w 0xbe65e8bcd0f4d 0x33424584750f4d 0x5040d8863901a2 0x278c0ed83b90302)) (q (w 0xcfc38780d7040a 0xe5c3b08d2d076e 0x6c5c8832900f6 0x3a740178c0507c6) (w 0xc4c03a801f0c32 0xc60038003000a 0x1c3c0da8e0b0109 0x1c0008a970076))) (q (q (w 0x344c0d84035872e 0xee0e889e31176 0x1cbc2b1853f1efd 0x104435985b3010a) (w 0x25a42ef803b1296 0x29b43b08001006a 0x2e4403d83970b02 0xbc60283e30036)) (q (w 0xc4c00f86191d3a 0xd600184ab000e 0x35c07380330281 0xc189801f006a) (w 0x632019c07b000e 0x123c10e8f650266 0x3ec062841d172e 0x2abc44788710066)))) (q (q (q (w 0xc442c88611696 0x16043c3865b0956 0xbc00d8b9100f6 0x1c00f86191d3a) (w 0x14001831300ea 0x6a429f8c1a805f 0xcc2ef81d109a6 0x304c07d841b12d2)) (q (w 0x223c438815117a6 0x21644308b4b155e 0xbc11782490062 0x1ec2c086191d3a) (w 0x7c00d8b910de6 0xc002831300ea 0x3a4c532402f800e 0x6c379802f0063))) (q (q (w 0xc4c00f8a6d0002 0x16040038003000a 0x7c4e2839700ea 0x1c00180050626) (w 0x7c66680750b02 0x1c002831300ea 0x57c60840058006 0x3eec14d8b0a805f)) (q (w 0xce36c87871006 0x1a7c10885b11071 0x27ec028830d00f6 0x366c3a984a70db2) (w 0x1eec29b800e806b 0x175c751874d0202 0x6fa01dc8d51012 0x1f8c0e180bb05e6))))))) (q (q (q (q (q (q (w 0x1e1c12386570e9a 0x126404830d0db2 0x13e003803b1a95 0x11743878dbf07b1) (w 0x176c4b481b5047a 0x1f8c78589050836 0x1c4c17483170fca 0x14f458f810117d2)) (q (w 0x1b643b08787009e 0x160402489f31012 0x1418680750076 0xec66680070006) (w 0x1c002830d00ea 0x6403540058006 0x7a024c80d035a 0x14e4b7804f8626))) (q (q (w 0x1403a88830092 0x3a002c003000e 0xcc41ab40238046 0x1dd40988f49053a) (w 0x1c30c82950436 0x1e1c6f04057861a 0xd440348ace80cb 0x10dc109811d031a)) (q (w 0x6c1bd8e7916b6 0x1e1c1978339048e 0x92c0d840678626 0x65c0988e9d053a) (w 0xa5410d877518d2 0x14418687870c32 0x175c402813a80a3 0x29442cb881c80d3)))) (q (q (q (w 0x1dcc7c5813a80db 0x1c62eb8787100a 0x1d4038804f00d9 0x1b60038003000a) (w 0x18ac2c680c113dd 0xc03a804f000a 0xcec4b74077800e 0x13ec36682bd06a2)) (q (w 0x1dd431b863b1e92 0xc30c83090436 0x281c1c68ba880ff 0x1dfc03f86b50b1a) (w 0x13c038806d00ee 0x1d40028003000e 0x1c0338d4a80db 0x392033c0050006))) (q (q (w 0x1bcc0188581000a 0x3334536861f00ce 0xc62c0800100da 0x19e4048a2b0129) (w 0x2cc028826d00ad 0x23543c380071b4a 0x135403d892680a3 0x14dc5c48d4b063e)) (q (w 0x19c028897b001e 0xc3446a88090076 0x1e1c00380310db2 0x1d42c080050006) (w 0x8c402988828063 0x1c00280750062 0x6454d40058006 0x295454f80030336))))) (q (q (q (q (w 0xd454d4019800a 0x6454f80318336 0xd6002800314aa 0x282452086790255) (w 0xc0038049009e 0x562024c035000a 0x10ac43c8b3319d6 0x1d9c40687870bbe)) (q (w 0x1c027800a80a7 0x2492005c003048e 0x2c18f8d4b0036 0x2e0028003000e) (w 0x1c027804912dd 0x27c43bf8a5f0006 0x6e00280350016 0x4ac0078e411a31))) (q (q (w 0x5a47c58605197a 0x27c43bf8a5f100a 0xc4c00280350016 0x126001801b1a96) (w 0x24c30585d10f4d 0xcac68e82d713c6 0x6ac4a489030a7e 0x62413988d3036a)) (q (w 0x2c4f883890002 0xc1898a53006a 0xc7c4928d4b00f6 0x140248a610036) (w 0x295c68c873280af 0x35c0a08ac50772 0xe243bf8001076e 0x71a036ca6100f6)))) (q (q (q (w 0x2d64247841b158a 0x240c3a082fb19de 0x182c7f387ab0b4e 0x297c44b89e30f4e) (w 0x259c0e885df14c2 0x57420d8b5880ef 0x6c456287a70dea 0x16a4144848b1d5e)) (q (w 0x3f9c68e84d309aa 0x1c3c20889030a7e 0x346430c8e9d00ee 0x218c43888e70f36) (w 0x177c0e8806d1696 0x1d8c000805712ce 0x27c41c4877f14be 0xc18980350016))) (q (q (w 0xc7c4928d4b00f6 0x140248a610036 0x52456080f88093 0x1d9c09e80531ae6) (w 0x1ec0248a0916c2 0x6c18f8d4b124a 0x1400180070016 0x2f9a00dc0350be2)) (q (w 0x23745728065075e 0xc3436c87870bbe 0x382024c80911aa 0x1ec46983bb205e) (w 0x352c4f889250a7a 0x1244b3800b063e 0xec0d68a531412 0xd400d830d1012)))))) (q (q (q (q (q (w 0x1400180070002 0x2e00580188037 0x290464c86790f35 0x1c000804f00e2) (w 0x6452f801b0006 0x2c4f8838d0efe 0x3e243d34035800a 0x181465e87c7016e)) (q (w 0x20143d287731f16 0xc4c00c8a5f0036 0xc7c492807b0006 0x12601a8d4b000a) (w 0x186410d87750c6d 0x2ea41758d190d56 0x10740248a610aaa 0x1c3c4b381af0206))) (q (q (w 0xcec03d802d00be 0xc7c6a589250626 0x10f41c6803514a6 0x6400d80030002) (w 0x1400589f10efe 0xc02789ce8017 0x282400c8231124a 0x14003801b0016)) (q (w 0x28241188925063e 0x2e00d80050016 0x1c01d803114a9 0xc005830d000a) (w 0x19c5c484d48033 0x144492853d00f6 0xc7c6a588d51012 0x1b641868019153e)))) (q (q (q (w 0x1e1c002801b0016 0x347a001c0070006 0x1614584351f72 0x2bb46bd89730179) (w 0x2d9a002c00506ea 0xd2c26c84a10a1e 0x1c0b089951772 0x306a005c8070f12)) (q (w 0xf7c0d48feb0022 0x4621b8121012e 0x1fb451282df04ad 0xf84067401982e2) (w 0x106c0cf883b1516 0x1d5c62680191422 0x3c9471e81150e9e 0x280200dc5d70f12))) (q (q (w 0x3c7a016c9ef024e 0x19ec1cc87610002 0x10dc69240318006 0x303400c8dbd129e) (w 0x1d3c3ab855110e2 0x3c9408a8a8b0136 0x49c7088e3d0036 0x24b452489f91f5a)) (q (w 0x401885d70f12 0x16342c88399000e 0x19ec7a9800300ea 0xc1cc87610002) (w 0x6c71b8a888037 0xc1cc87610002 0x116c6e98f808037 0xe643b080010036))))) (q (q (q (q (w 0x109c101401b8006 0x1e740354031822a 0x3b4201ac80d03ce 0x46218f25094e) (w 0x12633d83990ec2 0x7a027c3a50bb9 0x27dc4f780518d02 0x349436783e480a7)) (q (w 0x45425386a7001e 0x16340298dff1e4a 0xe6400382f707a6 0x14e00180490312) (w 0x27a479284a707d5 0xe64024878300a6 0xe5412e40498006 0x175c4b885ab021e))) (q (q (w 0x9742d5895c80a7 0x10dc2c6896480af 0x129c3a78757009e 0x17e2eb8f251c7a) (w 0x14c02f878300ad 0x240d380350092 0x175c00d8399000e 0x18aa004c00300ea)) (q (w 0x6c7c5801310e6 0x244ab800900ea 0x25bc028892a806b 0x6c1e980070b22) (w 0xd4004800300ea 0x246c435891c8093 0x1d400d859112de 0xd43c180490012)))) (q (q (q (w 0xb3a004c0030732 0x33ea01acf25094e 0xc0038661003e 0xd47a989fe803f) (w 0x241cc87610002 0x6c03a801f0006 0x2f32004c0090bfa 0xed201ac6190d02)) (q (w 0x26da024c7710d86 0x2994387803901ce 0x184c02481ab03b6 0x352c65e80b70f4e) (w 0x29a433d83990002 0x220c5058605100a 0x3e2c7a980030b02 0x19041cc87610002))) (q (q (w 0xb5a01cc0030cf6 0x12603c80bb0126 0x123c05d902903f9 0x18dc31c873d0916) (w 0x8140ed89e30302 0xd0419f870f01ae 0xf8c1cc87611a5a 0x1a0474e8a0b180a)) (q (w 0xe422f8a650c32 0xc2c080751106 0x1272029c01b0012 0x1c3c2d4853f0092) (w 0x1c343dc81ab010a 0x21c44738d4f1816 0x1c9c0298b4b10c6 0xe643b080010e56))))))))) (q (q (q (q (q (q (q (w 0x6245058c0507c6 0x18646a586811d3a 0x220c01c845f14ca 0x24001858100ea) (w 0x1a04455879b0036 0xe643b080011a96 0x117c53286190cf6 0x160403a88830072)) (q (w 0x12600d80090006 0x31c269828903f9 0x2b4769853f00f2 0x1a047f08e9d1156) (w 0x10dc0d281a91a96 0x25a42ef81d1021a 0x117c53286190092 0x160403a88830072))) (q (q (w 0x6e00d80090006 0x400d89891721 0x271400180090cf6 0x2432880090b02) (w 0x3844079847c8013 0xe9c71e817b134e 0x3042c6802c8037 0x2ff43ed893e805b)) (q (w 0xb401b83c08073 0x2403a80030182 0x2ef409f800e8093 0x304692858d13de) (w 0x1240d381890012 0x1cb2024c0750bae 0x21c43cd8ab10e4e 0x1d84000893f0072)))) (q (q (q (w 0xb402487b10cf6 0xdcc060823113d2 0xb600480750006 0xbbc59680730089) (w 0x24ec0e8810f0b1a 0xc003802d12ba 0x1d40608fad0462 0x47a9402d8012)) (q (w 0x3d4c016403986e6 0xdcc33d87610002 0x18ac016c00300ea 0x42c882a4808b) (w 0xc1b9867b0ec2 0x277a024c02d00ea 0x11444b8bbd027e 0x14e03a85d70092))) (q (q (w 0x255a02bc0010549 0x1c9c4388ab10f72 0xd641eb879b1a9e 0x10423e8027004a) (w 0x1342d484f9099a 0x2dc007805d0c16 0x278465b864d0aa6 0xbc45de813f101a)) (q (w 0x1c4022879d094e 0x40c480530092 0x19ec0048761000e 0x1d42eb800306e6) (w 0x10c4884049805a 0x1d42eb80030022 0x1240168029005a 0x4842c889108023))))) (q (q (q (q (w 0x94013835705c2 0x13e4266804103fa 0x154c05b800f0c16 0x20344f08cb70c9a) (w 0x129c1788bbd027e 0x12400880450f3a 0x1d42eb80090006 0x433d8f53005a)) (q (w 0x1d84001807506e6 0x32dc3a780188023 0x662eb878919b2 0xdcc33d876100ad) (w 0x1b9c01380e8804b 0x1d3c0078d7b1ed6 0xbc45de813f0c9a 0x12d424a8025094e))) (q (q (w 0xcbc70880f7134e 0x5ac4fe89b51236 0x243b080070002 0x175c2f880030cf6) (w 0xa603a8045005a 0xb4001802500e9 0x24ac2d98456804b 0x9403880cb126a)) (q (w 0xdcc00480071236 0x440d5800300ea 0xb448e8029121e 0x19ec3b080011ea6) (w 0x1644001807506e6 0x1cf41fd83188023 0xcbc6268021147e 0x20342eb891b1906)))) (q (q (q (w 0x1d8400380011ea6 0xc1b9867b0012 0x4603a8011005a 0x322451f828b04ad) (w 0x5bc3a88eed0f52 0x1e24003800b14fe 0x2e40685d70006 0x17f2008c5910021)) (q (w 0x4400480750182 0x46e98a888043 0x963bf83730ec2 0x4012801f0f35) (w 0x1d400183730ec2 0x4401089ff0efe 0x2ecc01589c88023 0x1f2a00fc3a703b6))) (q (q (w 0x1dcc5d68b0b007a 0x2b6a010c8050f4a 0x30144ee86ad0b66 0x299400f894b0042) (w 0x352c49383a7008e 0x1c4f980150b22 0x220c50583730012 0x44001858100ea)) (q (w 0x2dc05d86108013 0x7e4028cbd18da 0x1d41b98f530011 0x1d8400180010cf6) (w 0x2962004c0110ca2 0xe7433d80011e3e 0x1d8c001800914be 0x1f3c43a85f48023)))))) (q (q (q (q (q (w 0x199c5ed84f31036 0xd4114848d14ae 0x368403e8211036e 0x8bc12887411122) (w 0x102c50f84a71bfa 0x1c0008011193e 0xc1ce800914be 0x18a008c1150f4a)) (q (w 0x2a8c204807d0fb2 0x2fb41d3844f0036 0x66c54d81150022 0x27c43c4800714c2) (w 0x1bf2008c00914aa 0x29642f98c390da2 0x1dec55888c70f72 0x295c43888750e4e))) (q (q (w 0xf8c1e98d4f0f36 0x1d741ce867b0002 0x1c9c3fc401b9536 0x5ec20d8b430542) (w 0x45400d83a71546 0x259c0db819b1536 0x1ec43ae8817013a 0xc21e839d0022)) (q (w 0x29544f8878914be 0xc400240118012 0x33443a883ab084e 0x370c52c4005822a) (w 0x45466d8399160e 0x109c0cd8a9b0462 0x452a80111412 0x27c40018a5f0cf6)))) (q (q (q (w 0x358403440118012 0x6200dc7891102 0x29840cf841b009e 0x1d3c3a087570036) (w 0x4540028e3d1412 0x175c52f80070182 0x384c15f863c8033 0x296435582051bfe)) (q (w 0x1dec3db8a57067e 0xf8c1e9872b0e4e 0x2d2c5588a610782 0x1d043a988710036) (w 0x38f400c87630d4e 0x1c00080c1022a 0xdcc00489f114be 0x6600885d70006))) (q (q (w 0x7ac1a5806f1d7d 0x16fc58a8e051f16 0x7c43980b70026 0x12542b282c9197a) (w 0x4e2eb89a71c22 0xf043bd805114b1 0x298452f83d314ae 0x10f400c896f0026)) (q (w 0x1c00189f10022 0x1ca452c401b8012 0x297c1b98cb7094e 0x644b7801314c2) (w 0x1c0018011087a 0x297a00fc00913e2 0x231c0c140258e52 0x20ac6a786d110ea))))) (q (q (q (q (w 0xd5c1ac836d07ae 0x3c7b58dd5004e 0x129c5de8a570e82 0x29640658857027e) (w 0xcbc00a801f004a 0x12540098a610036 0x10f400c896f1c22 0xdcc52f80070002)) (q (w 0x442eb89a70006 0x2a009c00913e2 0x29640f0877b0736 0x24944b788570f3a) (w 0x31340028c990e9e 0x4c5048169101a 0x44f880110bae 0x2452f867b000e))) (q (q (w 0x19ec09140058006 0x297c00283910efe 0x2aa005c0030012 0x154c59684a10c3a) (w 0x15e435385770ea6 0x297c33d80070002 0xe443bf87890012 0x1c7a008c003000a)) (q (w 0x43c4b38ee3083a 0xd82009c00101f6 0x295c39280350b96 0x21bc55780a70f36) (w 0x368403e8ee3083a 0x2c54d80130022 0xe443bf867b0002 0x297c17b8a55000a)))) (q (q (q (w 0x66c0048a610006 0x297c150800914aa 0xc00283910efe 0x214c11840118012) (w 0x1dfc52f867b0002 0x282400180050722 0x29540cd80090022 0x1c8c58540118012)) (q (w 0x29645d582370f36 0x1c417b86d105c6 0x20140b488810a36 0x1c0008a6117da) (w 0x1dfc0048a5f0cf6 0x4400180050722 0x1dfc1c882a10016 0xc0048a5f000a))) (q (q (w 0x3f62005ca9f000b 0x97a008c949204e 0xc643e4862f0c66 0x8402c8bad16fa) (w 0x1e94402832f074e 0x111a009ccbd016e 0x27c420e81030e3e 0x4ac0d78bed0026)) (q (w 0x2dc5c189670022 0xc7c6198cbd124a 0x2984402816905ee 0x297c33d80070002) (w 0x240028a530efa 0xa84001800b06e6 0x294c3be800b06e6 0xc0048a5f000a))))))) (q (q (q (q (q (q (w 0x27e47a089f6800b 0x2274007400993de 0x27e471e892c8017 0x1b642c88e370023) (w 0x175c3f387e90e9e 0x20243b080010f12 0x1d4009c00306e6 0x3fa00ac41b000a)) (q (w 0x1b646cc8b1f0d0a 0x10b400cc53d1012 0x400a801b9a96 0x1420d8761000e) (w 0x5603a800306e6 0x37418884bb0019 0x1bbc0018a011432 0xe4001400d800a))) (q (q (w 0x5603a8761002a 0x1cf43a687ab0015 0xec3f38b39192a 0xc00387890bae) (w 0x198400287471012 0x3e0400c8a428017 0x1c336867d0016 0x33d2005c0050006)) (q (w 0x7e40487890bae 0x1400380010035 0x5200dc00306e6 0x106c03a85810016) (w 0x866ce8a00802b 0x9650084271431 0x9e6d2887d02cd 0x28043a78e3d12ad)))) (q (q (q (w 0x144048d850fce 0x37a014c5d70f12 0x37c40d9890d0912 0xf5c0308a010042) (w 0x861b984470882 0x2024515814f017d 0x2552015c5d70f12 0x34b40158a510112)) (q (w 0x2d2c3cd858d0e56 0x4014802110e2 0x543b08005000e 0x86001807506e6) (w 0x27c060898d12ad 0x1400385d70042 0x3012010c43d00ea 0x16040108029840e))) (q (q (w 0x157a010c075000a 0x2ac43cd872b0e4e 0xf8c22088711696 0x42016c7610002) (w 0x1f9c3f4874f0db2 0x462eb87891012 0xc601b832513dd 0x4401880c101ed)) (q (w 0x1e6c2c8858d0ef6 0x1d8400280010bae 0x1d41b98021005a 0x2fa200ac0150006) (w 0x2d6c29e86d90d0a 0x1e6c00d8d4b08b6 0x1c00080151722 0xdcc00288090ec2))))) (q (q (q (q (w 0x47a9800300ea 0xc03a83730ec2 0x1fa436c800c802b 0x20240038d85003e) (w 0x242006c5d7000a 0x1540a18ea315be 0x6e2eb88090f4a 0x1400d80250019)) (q (w 0x540098128801b 0x4e03a8581000a 0x1dec01b84271421 0x109c1928a06803f) (w 0x16343cd8031003e 0xdcc3b080010026 0x5409485d70006 0x3d4c03a8581000a))) (q (q (w 0xc000807506e6 0xbc52840138ec2 0x1cfc01940159e82 0x544f68a831b36) (w 0x19f43308005000e 0x27da00ac0030cee 0x1bc50e4021804e 0x269c0c281fd03d6)) (q (w 0x1e7406e84371c22 0x32544fc85d70112 0x19b43778f811672 0x1440480030cfa) (w 0x1d400985810016 0x290c05b814c804b 0x1b6401d88d50042 0x19f43308007004a)))) (q (q (q (w 0x1440480030cee 0x1d400985810016 0x5e47d681848043 0x19b47c08b39192a) (w 0x1d40098003000a 0xec0138a64804b 0x2c010835d004a 0x198433b80750b02)) (q (w 0x1400180070026 0x4e3b880328017 0x16c434f8533001d 0x1400a80088043) (w 0xc33b867d0c82 0x30140098a648013 0x14003800913e6 0x2600186770cc2))) (q (q (w 0x1e6c3bd802b1515 0xdcc3b080050002 0x4da009c00300ea 0x2acc5288a011c7a) (w 0x4c36c8b1f1102 0x1d440482e90bae 0x14014800b000a 0x4a2009c0750b02)) (q (w 0x3603a8581001a 0x3e0453e81431821 0x19b433b80091516 0x14001800d0026) (w 0x2432004c0750b02 0x164401589350912 0xdcc3b08106801b 0xc004877f0027)))))) (q (q (q (q (q (w 0x34002401580ea 0x2c00182f500ea 0x10e41a2879a801b 0x1d84000800d180a) (w 0x1d41b980050b02 0x36004877f0006 0x202436c88d50095 0x19b400a40258516)) (q (w 0x286460b80251516 0x3409485d70036 0xc003800906ba 0x160400582e9000a) (w 0x1aec47b400980ea 0x23e4244891a801b 0x25bc2448900802b 0x1224495401b800a))) (q (q (w 0x61c00d800d1212 0x1c2c8858d002a 0x1403a880905d2 0x9e005800305ea) (w 0xa6047806f1b91 0x1e6c20d877b0021 0xf8c3cf88710886 0x241b987610002)) (q (w 0x1e740d58591004e 0x163400d8adf0b52 0x175c005800305ea 0x9e00280751012) (w 0xcbc47682010051 0x95c0fe80270182 0x14f4708828b0cb2 0x6c0c389a70112)))) (q (q (q (w 0x1c2c8858d002a 0x1ec4002880905d2 0x2c00182f50012 0x6a004c0750bae) (w 0x140048b1f0b1a 0xc17a807505d2 0x340c340098016 0xec4fc8a4914fa)) (q (w 0x1984336867d0cee 0xba400180070012 0x1403a88090016 0x1d400980028013) (w 0x5e2004c0090efe 0x19b401d890b0912 0x1400380090cc2 0x2c00182f500ea))) (q (q (w 0x38c7d280ba8013 0x249c03c847103ca 0x160417485911a96 0x2404285431012) (w 0x1d4005800305ea 0x7c0084009800a 0x1d84000879b0ef6 0x24094800306e6)) (q (w 0x164403a8581000a 0xdcc3b080011ea6 0x305a008c0750006 0x1b643f48427004a) (w 0x56c009c8090bae 0x2c1748007163e 0x160400280090252 0x3460b401580ea))))) (q (q (q (q (w 0x19b459c8c951422 0x4a42eb80150022 0x1d42c088090012 0xc003800b05d2) (w 0x214c02d4009800a 0x10f400280070002 0x29643bd8003073a 0xe74000801d0012)) (q (w 0xc0048a590ef6 0x2a7c0048a551536 0x129c3a980208017 0x4fc34289fb1b36) (w 0x1b640cd8a9b153e 0x240028a550016 0x19c2e8898c8017 0x2c003812b0f16))) (q (q (w 0x29643bd801d000a 0xc1ce80090002 0x2acc71e896e801b 0x1b6440485d7064a) (w 0x53400c4011800a 0x446a5853d0d0a 0x2024003800d0db2 0x72006c0050016)) (q (w 0x1dfc00280010056 0x317c47f8c988023 0x446a5879b0ec6 0xc1ce80070002) (w 0x27c43bf80050016 0x3a005c009001a 0x1b6440488d5010e 0x36e47a084a3153e)))) (q (q (w 0x19dc52c8a4114ae 0xc005866d0cfa 0x2492005c009000a 0x361cc83a10462) (w 0x109c01f8cdb1b95 0x46e9400f9016 0x1dfc1188763001a 0x29540cd800f13e2)) (q (w 0x2c5048a9f002e 0x3e0048003000a 0x1b641ff89910045 0x2a7c00b800f14b2) (w 0x2c504880b000e 0x7c0050012 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,129),(1,40),(2,240),(3,163),(4,85),(5,65),(6,106108509691945),(7,224),(9,72846304040971588200693922),(180,139103321096256),(899,8892371098750475051170),(1093,1085494516742758562),(1612,2064501),(1701,1753288),(1769,4722897971404262015017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2081034 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0x3c0b48c991ba5 0x2c504800d0002 0x29643bd80030012 0x4c6a540018012) (w 0x3c00087071116 0x14004800b1412 0xe 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h60 h106 h127 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2081034 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3288 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4063,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1540,Z2475⟩,⟨⟨Z191,Z3642,Z191,Z191⟩,⟨Z1038,Z4144,Z1038,Z1038⟩,Z1712,Z2676⟩,⟨⟨Z529,Z3906,Z529,Z529⟩,Z1214,(R u101 Z1940 101),Z2886⟩,⟨⟨Z719,Z3988,Z719,Z719⟩,Z1394,(R u60 (R u44 Z2226 44) 60),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,(R Z4082 u106 106),Z927,Z927⟩,Z1580,Z2563⟩,⟨⟨Z331,Z3763,Z331,Z331⟩,(R u21 Z1080 21),Z1796,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z557,Z3927,Z557,Z557⟩,Z1232,Z2011,(R u57 Z2915 57)⟩,⟨⟨Z770,Z4006,Z770,Z770⟩,(R u60 Z1414 60),(R u101 Z2313 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3508,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z968,(R Z4103 u106 106),Z968,Z968⟩,Z1628,Z2594⟩,⟨⟨(R u1 Z408 1),Z3826,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1128,Z1847,Z2795⟩,⟨⟨(R Z613 u108 108),Z3946,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1311,Z2056,(R u121 Z2933 121)⟩,⟨⟨Z794,Z4026,Z794,Z794⟩,(R u21 Z1449 21),Z2375,Z3193⟩⟩,⟨⟨⟨Z173,Z3569,Z173,Z173⟩,⟨Z1011,(R Z4122 u106 106),Z1011,Z1011⟩,Z1648,Z2647⟩,⟨⟨Z473,Z3876,Z473,Z473⟩,(R u85 Z1169 85),(R u101 Z1894 101),(R u127 Z2841 127)⟩,⟨⟨(R Z665 u69 69),Z3967,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1363,(R u44 Z2132 44),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z819,Z4044,Z819,Z819⟩,Z1512,(R u127 Z2420 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3298 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,(R Z4068 u106 106),Z898,Z898⟩,Z1544,(R Z2482 u108 108)⟩,⟨⟨Z262,Z3668,Z262,Z262⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4150,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1734,Z2683⟩,⟨⟨Z542,Z3910,Z542,Z542⟩,Z1219,(R u37 Z1970 37),Z2895⟩,⟨⟨Z724,Z3993,Z724,Z724⟩,(R u60 Z1398 60),(R u60 (R u44 Z2235 44) 60),(R u127 (R u121 Z3037 121) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,Z4086,Z932,Z932⟩,(R u127 Z1588 127),Z2573⟩,⟨⟨Z336,Z3780,Z336,Z336⟩,(R u21 Z1085 21),Z1800,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z564,Z3931,Z564,Z564⟩,(R u57 Z1239 57),Z2043,(R u57 Z2920 57)⟩,⟨⟨Z775,Z4010,Z775,Z775⟩,Z1425,Z2329,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3515,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z972,Z4107,Z972,Z972⟩,Z1632,Z2618⟩,⟨⟨(R u65 Z440 65),Z3830,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1133 21),Z1854,Z2799⟩,⟨⟨(R Z617 u108 108),(R Z3950 u106 106),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1316,Z2064,(R u121 Z2937 121)⟩,⟨⟨Z805,Z4030,Z805,Z805⟩,(R u85 Z1481 85),(R Z2380 u106 106),Z3206⟩⟩,⟨⟨⟨Z177,Z3577,Z177,Z177⟩,⟨Z1016,Z4127,Z1016,Z1016⟩,Z1656,(R u60 Z2652 60)⟩,⟨⟨Z486,Z3881,Z486,Z486⟩,Z1182,(R u101 Z1901 101),Z2851⟩,⟨⟨(R Z670 u69 69),Z3971,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1372,Z2196,(R u57 Z2953 57)⟩,⟨⟨Z823,Z4050,Z823,Z823⟩,Z1517,Z2426,(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3305,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z4072,Z906,Z906⟩,Z1548,(R Z2486 u108 108)⟩,⟨⟨Z287,Z3715,Z287,Z287⟩,⟨(R u85 Z1064 85),Z4158,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1757,Z2692⟩,⟨⟨Z546,Z3919,Z546,Z546⟩,Z1223,(R u101 Z1988 101),Z2905⟩,⟨⟨Z749,Z3997,Z749,Z749⟩,(R u60 Z1403 60),(R u60 (R u44 Z2239 44) 60),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3401,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,Z4090,Z941,Z941⟩,(R u127 Z1595 127),Z2583⟩,⟨⟨(R Z352 u69 69),Z3786,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1105 85),Z1810,Z2771⟩,⟨⟨Z593,Z3935,Z593,Z593⟩,(R u121 Z1268 121),Z2048,(R u57 Z2925 57)⟩,⟨⟨Z782,Z4018,Z782,Z782⟩,Z1432,Z2345,Z3158⟩⟩,⟨⟨⟨Z139,Z3524,Z139,Z139⟩,⟨Z982,Z4112,Z982,Z982⟩,Z1637,Z2630⟩,⟨⟨(R u65 Z447 65),Z3841,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1145 21),(R Z1868 u108 108),Z2806⟩,⟨⟨Z645,Z3955,Z645,Z645⟩,Z1335,(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨⟨Z810,Z4036,Z810,Z810⟩,(R u85 Z1490 85),(R u127 Z2411 127),Z3210⟩⟩,⟨⟨⟨Z181,Z3615,Z181,Z181⟩,⟨Z1026,Z4133,Z1026,Z1026⟩,(R u37 (R u1 Z1666 1) 37),Z2659⟩,⟨⟨Z497,Z3897,Z497,Z497⟩,Z1194,(R u101 Z1932 101),Z2861⟩,⟨⟨Z698,Z3979,Z698,Z698⟩,Z1384,Z2214,(R u121 Z2977 121)⟩,⟨⟨Z827,(R Z4054 u106 106),Z827,Z827⟩,Z1529,Z2435,(R u60 Z3275 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3317,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,Z4077,Z923,Z923⟩,Z1552,(R u121 Z2516 121)⟩,⟨⟨Z292,Z3756,Z292,Z292⟩,(R u85 Z1069 85),(R Z1763 u106 106),(R Z2698 u124 124)⟩,⟨⟨Z551,Z3923,Z551,Z551⟩,Z1228,(R u101 Z1998 101),Z2909⟩,⟨⟨Z756,Z4001,Z756,Z756⟩,(R u60 Z1409 60),(R u101 Z2304 101),(R u60 (R u44 Z3071 44) 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z946,Z4095,Z946,Z946⟩,(R u127 Z1599 127),Z2590⟩,⟨⟨Z402,Z3792,Z402,Z402⟩,(R u85 Z1109 85),Z1817,Z2791⟩,⟨⟨Z602,Z3941,Z602,Z602⟩,(R u121 Z1280 121),Z2052,(R u57 Z2929 57)⟩,⟨⟨Z789,Z4022,Z789,Z789⟩,(R Z1444 u124 124),Z2365,Z3181⟩⟩,⟨⟨⟨Z160,Z3563,Z160,Z160⟩,⟨Z986,(R Z4117 u106 106),Z986,Z986⟩,Z1642,Z2643⟩,⟨⟨Z465,Z3868,Z465,Z465⟩,(R u85 Z1159 85),(R u101 Z1889 101),(R u127 Z2837 127)⟩,⟨⟨Z651,Z3962,Z651,Z651⟩,Z1339,(R u44 Z2119 44),(R u121 Z2945 121)⟩,⟨⟨Z815,Z4040,Z815,Z815⟩,Z1501,Z2415,(R u127 Z3247 127)⟩⟩,⟨⟨⟨Z185,Z3620,Z185,Z185⟩,⟨Z1034,Z4137,Z1034,Z1034⟩,(R u101 (R u65 Z1692 65) 101),(R u60 Z2664 60)⟩,⟨⟨(R Z510 u106 106),Z3902,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1201,(R u101 Z1936 101),Z2880⟩,⟨⟨Z709,Z3984,Z709,Z709⟩,Z1390,(R Z2219 u108 108),Z2999⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4058,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1536,Z2464,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3292 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4065,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1541,Z2476⟩,⟨⟨Z192,Z3661,Z192,Z192⟩,⟨Z1039,Z4146,Z1039,Z1039⟩,Z1726,Z2677⟩,⟨⟨Z531,(R Z3907 u106 106),Z531,Z531⟩,Z1215,(R u101 Z1941 101),Z2888⟩,⟨⟨Z720,Z3990,Z720,Z720⟩,Z1395,(R u60 (R u44 Z2229 44) 60),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,Z4083,Z928,Z928⟩,(R u127 Z1583 127),Z2565⟩,⟨⟨Z333,Z3775,Z333,Z333⟩,(R u21 Z1081 21),Z1797,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z558,Z3928,Z558,Z558⟩,Z1233,Z2030,(R u57 Z2916 57)⟩,⟨⟨Z772,Z4007,Z772,Z772⟩,Z1421,(R u101 Z2317 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3509,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,Z4104,Z969,Z969⟩,Z1629,Z2613⟩,⟨⟨Z429,Z3827,Z429,Z429⟩,Z1129,Z1848,Z2796⟩,⟨⟨(R Z614 u108 108),Z3947,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1312,Z2057,(R u121 Z2934 121)⟩,⟨⟨Z796,Z4027,Z796,Z796⟩,(R u21 Z1462 21),(R Z2376 u106 106),Z3199⟩⟩,⟨⟨⟨Z174,Z3570,Z174,Z174⟩,⟨Z1013,Z4124,Z1013,Z1013⟩,Z1652,Z2648⟩,⟨⟨Z475,Z3877,Z475,Z475⟩,(R u85 Z1170 85),(R u101 Z1895 101),Z2842⟩,⟨⟨(R Z666 u69 69),Z3968,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1364,Z2142,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z820,Z4045,Z820,Z820⟩,Z1513,Z2421,(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3299 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z4069,Z899,Z899⟩,Z1545,(R Z2483 u108 108)⟩,⟨⟨Z265,Z3710,Z265,Z265⟩,⟨(R u85 Z1060 85),Z4152,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1750,Z2685⟩,⟨⟨Z543,Z3911,Z543,Z543⟩,Z1220,(R u101 Z1985 101),Z2897⟩,⟨⟨Z730,Z3994,Z730,Z730⟩,Z1399,(R u44 Z2236 44),(R u127 (R u121 Z3038 121) 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z933,Z4087,Z933,Z933⟩,(R u127 Z1589 127),Z2574⟩,⟨⟨Z346,Z3782,Z346,Z346⟩,Z1102,Z1801,Z2753⟩,⟨⟨Z565,Z3932,Z565,Z565⟩,(R u57 Z1245 57),Z2044,(R u57 Z2922 57)⟩,⟨⟨Z777,Z4013,Z777,Z777⟩,Z1426,Z2335,(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,Z4108,Z979,Z979⟩,Z1633,Z2619⟩,⟨⟨(R u65 Z441 65),Z3832,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1140 21),(R Z1865 u108 108),Z2802⟩,⟨⟨Z619,Z3951,Z619,Z619⟩,Z1325,(R u57 Z2070 57),(R u121 Z2938 121)⟩,⟨⟨Z807,Z4032,Z807,Z807⟩,(R u85 Z1482 85),(R Z2381 u106 106),Z3207⟩⟩,⟨⟨⟨Z178,Z3578,Z178,Z178⟩,⟨Z1019,Z4128,Z1019,Z1019⟩,Z1657,(R u60 Z2655 60)⟩,⟨⟨Z488,Z3887,Z488,Z488⟩,Z1188,(R u101 (R Z1904 u69 69) 101),(R u127 Z2852 127)⟩,⟨⟨Z671,Z3972,Z671,Z671⟩,Z1373,Z2207,(R u57 Z2954 57)⟩,⟨⟨Z824,Z4051,Z824,Z824⟩,Z1518,(R u127 Z2427 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3306,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,Z4073,Z920,Z920⟩,Z1549,(R Z2487 u108 108)⟩,⟨⟨Z288,Z3718,Z288,Z288⟩,⟨(R u85 Z1065 85),Z4159,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R Z1759 u106 106),(R Z2694 u124 124)⟩,⟨⟨Z547,Z3920,Z547,Z547⟩,Z1224,(R u101 Z1995 101),Z2906⟩,⟨⟨Z751,Z3998,Z751,Z751⟩,(R u60 Z1404 60),(R u60 (R u44 Z2240 44) 60),(R u60 (R u44 Z3058 44) 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,Z4092,Z943,Z943⟩,Z1596,Z2586⟩,⟨⟨Z365,Z3787,Z365,Z365⟩,(R u85 Z1106 85),Z1811,Z2772⟩,⟨⟨Z594,Z3936,Z594,Z594⟩,(R u121 Z1271 121),Z2049,(R u57 Z2926 57)⟩,⟨⟨Z783,Z4019,Z783,Z783⟩,Z1434,Z2348,Z3173⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,⟨Z983,(R Z4114 u106 106),Z983,Z983⟩,Z1638,Z2639⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1156 85),(R Z1869 u108 108),Z2812⟩,⟨⟨Z647,Z3956,Z647,Z647⟩,Z1336,(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨Z812,Z4037,Z812,Z812⟩,(R u85 Z1493 85),Z2412,(R u127 Z3239 127)⟩⟩,⟨⟨⟨Z182,Z3616,Z182,Z182⟩,⟨Z1028,Z4134,Z1028,Z1028⟩,(R u37 (R u1 Z1672 1) 37),Z2660⟩,⟨⟨Z499,Z3898,Z499,Z499⟩,Z1198,(R u101 Z1933 101),Z2863⟩,⟨⟨Z700,Z3981,Z700,Z700⟩,Z1387,Z2216,(R u121 Z2979 121)⟩,⟨⟨Z830,Z4055,Z830,Z830⟩,Z1530,(R u44 Z2446 44),(R u60 Z3276 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,Z4079,Z924,Z924⟩,Z1553,Z2537⟩,⟨⟨Z293,Z3759,Z293,Z293⟩,(R u85 Z1073 85),Z1765,(R Z2699 u124 124)⟩,⟨⟨Z554,Z3924,Z554,Z554⟩,Z1229,(R u101 Z1999 101),Z2910⟩,⟨⟨Z757,Z4002,Z757,Z757⟩,(R u60 Z1410 60),(R u101 Z2307 101),(R (R u60 Z3074 60) u188 188)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z956,Z4096,Z956,Z956⟩,Z1600,Z2591⟩,⟨⟨Z403,Z3810,Z403,Z403⟩,(R u85 Z1110 85),Z1818,Z2792⟩,⟨⟨Z603,Z3942,Z603,Z603⟩,Z1288,Z2053,(R u121 Z2930 121)⟩,⟨⟨Z791,(R Z4023 u106 106),Z791,Z791⟩,(R Z1445 u124 124),Z2369,Z3182⟩⟩,⟨⟨⟨Z161,Z3564,Z161,Z161⟩,⟨Z988,(R Z4118 u106 106),Z988,Z988⟩,Z1644,Z2644⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,(R u85 Z1166 85),(R u101 Z1890 101),Z2838⟩,⟨⟨Z654,Z3964,Z654,Z654⟩,Z1340,(R u44 Z2121 44),Z2946⟩,⟨⟨Z816,Z4041,Z816,Z816⟩,Z1506,(R u127 Z2416 127),(R u127 Z3252 127)⟩⟩,⟨⟨⟨Z187,Z3632,Z187,Z187⟩,⟨Z1035,Z4139,Z1035,Z1035⟩,(R u101 (R u65 Z1698 65) 101),(R u60 Z2665 60)⟩,⟨⟨Z512,Z3903,Z512,Z512⟩,Z1202,(R u101 Z1937 101),Z2881⟩,⟨⟨Z711,Z3985,Z711,Z711⟩,Z1391,(R Z2220 u108 108),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4059,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1537,Z2465,(R u60 Z3281 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3293 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z4066,Z883,Z883⟩,Z1542,Z2477⟩,⟨⟨Z193,Z3663,Z193,Z193⟩,⟨Z1040,Z4148,Z1040,Z1040⟩,Z1729,Z2679⟩,⟨⟨Z539,Z3908,Z539,Z539⟩,Z1216,Z1957,Z2889⟩,⟨⟨Z721,Z3991,Z721,Z721⟩,Z1396,(R u60 (R u44 Z2231 44) 60),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,Z4084,Z929,Z929⟩,Z1584,Z2567⟩,⟨⟨Z334,Z3776,Z334,Z334⟩,(R u21 Z1082 21),Z1798,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z559,(R Z3929 u106 106),Z559,Z559⟩,Z1234,Z2031,(R u57 Z2918 57)⟩,⟨⟨Z773,Z4008,Z773,Z773⟩,Z1422,(R u101 Z2320 101),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z970,Z4105,Z970,Z970⟩,Z1630,Z2615⟩,⟨⟨(R u65 Z434 65),Z3828,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1130 21),Z1850,Z2797⟩,⟨⟨(R Z615 u108 108),Z3948,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1313,Z2060,(R u121 Z2935 121)⟩,⟨⟨Z797,Z4028,Z797,Z797⟩,(R u85 Z1475 85),(R Z2377 u106 106),Z3204⟩⟩,⟨⟨⟨Z175,Z3572,Z175,Z175⟩,⟨Z1014,Z4125,Z1014,Z1014⟩,Z1654,(R u60 Z2649 60)⟩,⟨⟨Z476,Z3878,Z476,Z476⟩,(R u85 Z1171 85),(R u101 Z1896 101),(R u127 Z2849 127)⟩,⟨⟨(R Z668 u69 69),Z3969,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1365,Z2170,(R u57 Z2951 57)⟩,⟨⟨Z821,Z4046,Z821,Z821⟩,Z1514,(R u127 Z2424 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3300 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z4070,Z903,Z903⟩,Z1546,(R Z2484 u108 108)⟩,⟨⟨Z284,Z3712,Z284,Z284⟩,⟨(R u85 Z1061 85),Z4154,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1751,Z2686⟩,⟨⟨Z544,Z3916,Z544,Z544⟩,Z1221,(R u101 Z1986 101),Z2901⟩,⟨⟨Z736,(R Z3995 u106 106),Z736,Z736⟩,(R u60 Z1401 60),(R u60 (R u44 Z2237 44) 60),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,Z4088,Z934,Z934⟩,Z1591,Z2579⟩,⟨⟨(R Z349 u69 69),Z3783,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1103 85),Z1808,Z2764⟩,⟨⟨Z586,Z3933,Z586,Z586⟩,(R u57 Z1248 57),Z2045,(R u57 Z2923 57)⟩,⟨⟨Z779,Z4014,Z779,Z779⟩,Z1428,Z2341,(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3519,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z980,Z4109,Z980,Z980⟩,Z1634,Z2620⟩,⟨⟨(R u65 Z443 65),Z3833,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1142 21),(R Z1866 u108 108),Z2803⟩,⟨⟨Z621,Z3952,Z621,Z621⟩,Z1326,(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨⟨Z808,Z4034,Z808,Z808⟩,(R u85 Z1487 85),Z2382,Z3208⟩⟩,⟨⟨⟨Z179,Z3579,Z179,Z179⟩,⟨Z1020,Z4129,Z1020,Z1020⟩,Z1658,(R u60 Z2656 60)⟩,⟨⟨Z491,Z3895,Z491,Z491⟩,Z1192,Z1905,Z2855⟩,⟨⟨Z694,Z3974,Z694,Z694⟩,Z1375,Z2209,(R u57 Z2955 57)⟩,⟨⟨Z825,Z4052,Z825,Z825⟩,Z1519,(R u127 Z2428 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3310,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z4074,Z921,Z921⟩,Z1550,Z2488⟩,⟨⟨Z290,Z3721,Z290,Z290⟩,⟨(R u85 Z1066 85),Z4163,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R Z1760 u106 106),(R Z2695 u124 124)⟩,⟨⟨Z548,Z3921,Z548,Z548⟩,Z1226,(R u101 Z1996 101),Z2907⟩,⟨⟨Z752,Z3999,Z752,Z752⟩,Z1405,(R u60 (R u44 Z2242 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z944,Z4093,Z944,Z944⟩,(R u127 Z1597 127),Z2588⟩,⟨⟨Z400,Z3789,Z400,Z400⟩,(R u85 Z1107 85),Z1813,Z2777⟩,⟨⟨Z596,Z3938,Z596,Z596⟩,(R u121 Z1274 121),Z2050,(R u57 Z2927 57)⟩,⟨⟨Z785,Z4020,Z785,Z785⟩,Z1437,Z2358,Z3179⟩⟩,⟨⟨⟨Z147,Z3528,Z147,Z147⟩,⟨Z984,(R Z4115 u106 106),Z984,Z984⟩,Z1640,Z2641⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,(R u85 Z1157 85),(R Z1870 u108 108),Z2813⟩,⟨⟨Z648,Z3959,Z648,Z648⟩,Z1337,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨Z813,Z4038,Z813,Z813⟩,Z1496,Z2413,(R u127 Z3245 127)⟩⟩,⟨⟨⟨Z183,Z3617,Z183,Z183⟩,⟨Z1030,Z4135,Z1030,Z1030⟩,(R u37 (R u1 Z1677 1) 37),(R u60 Z2661 60)⟩,⟨⟨Z502,Z3899,Z502,Z502⟩,Z1199,(R u101 Z1934 101),Z2872⟩,⟨⟨Z704,Z3982,Z704,Z704⟩,Z1388,(R Z2217 u108 108),(R u121 Z2981 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4056,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1532,Z2459,(R u60 Z3277 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3319,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z925,Z4080,Z925,Z925⟩,Z1559,Z2541⟩,⟨⟨(R Z297 u69 69),Z3761,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),Z1785,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z555,Z3925,Z555,Z555⟩,Z1230,(R u101 Z2000 101),Z2911⟩,⟨⟨Z760,Z4003,Z760,Z760⟩,(R u60 Z1412 60),(R u101 Z2310 101),Z3105⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z962,Z4099,Z962,Z962⟩,Z1606,Z2592⟩,⟨⟨Z404,Z3817,Z404,Z404⟩,(R u85 Z1111 85),Z1822,Z2793⟩,⟨⟨Z608,Z3944,Z608,Z608⟩,Z1309,Z2054,(R u121 Z2931 121)⟩,⟨⟨Z792,Z4024,Z792,Z792⟩,(R Z1446 u124 124),Z2370,Z3183⟩⟩,⟨⟨⟨Z163,Z3566,Z163,Z163⟩,⟨Z989,(R Z4119 u106 106),Z989,Z989⟩,Z1646,Z2645⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,(R u85 Z1167 85),(R u101 Z1891 101),Z2839⟩,⟨⟨Z657,Z3965,Z657,Z657⟩,Z1341,(R u44 Z2128 44),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z817,Z4042,Z817,Z817⟩,Z1510,Z2417,(R u127 Z3253 127)⟩⟩,⟨⟨⟨Z189,Z3635,Z189,Z189⟩,⟨Z1036,Z4141,Z1036,Z1036⟩,(R u101 (R u65 Z1703 65) 101),(R u60 Z2667 60)⟩,⟨⟨Z518,Z3904,Z518,Z518⟩,Z1206,(R u101 Z1938 101),Z2884⟩,⟨⟨Z715,Z3986,Z715,Z715⟩,Z1392,(R Z2221 u108 108),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4060,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1538,Z2470,(R u60 Z3282 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3294 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4067,Z896,Z896⟩,Z1543,Z2481⟩,⟨⟨Z261,Z3665,Z261,Z261⟩,⟨Z1041,Z4149,Z1041,Z1041⟩,Z1732,Z2680⟩,⟨⟨Z541,Z3909,Z541,Z541⟩,Z1217,(R u37 Z1961 37),Z2892⟩,⟨⟨Z723,Z3992,Z723,Z723⟩,Z1397,(R u60 (R u44 Z2233 44) 60),(R u127 (R u121 Z3036 121) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3331,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,Z4085,Z930,Z930⟩,(R u127 Z1586 127),Z2568⟩,⟨⟨Z335,Z3778,Z335,Z335⟩,(R u21 Z1083 21),Z1799,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z560,Z3930,Z560,Z560⟩,Z1235,Z2042,(R u57 Z2919 57)⟩,⟨⟨Z774,Z4009,Z774,Z774⟩,Z1423,Z2325,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3512,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z971,Z4106,Z971,Z971⟩,Z1631,Z2616⟩,⟨⟨(R u65 Z437 65),Z3829,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1131 21),Z1851,Z2798⟩,⟨⟨(R Z616 u108 108),Z3949,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1314,Z2061,(R u121 Z2936 121)⟩,⟨⟨Z804,Z4029,Z804,Z804⟩,(R u85 Z1478 85),(R Z2378 u106 106),Z3205⟩⟩,⟨⟨⟨Z176,Z3574,Z176,Z176⟩,⟨Z1015,Z4126,Z1015,Z1015⟩,Z1655,Z2651⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,Z1180,(R u101 Z1898 101),(R u127 Z2850 127)⟩,⟨⟨(R Z669 u69 69),(R Z3970 u106 106),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1366,(R u44 Z2175 44),(R u57 Z2952 57)⟩,⟨⟨Z822,Z4048,Z822,Z822⟩,Z1516,(R u127 Z2425 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3304,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,Z4071,Z904,Z904⟩,Z1547,Z2485⟩,⟨⟨Z285,Z3713,Z285,Z285⟩,⟨(R u85 Z1062 85),Z4155,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1754,Z2689⟩,⟨⟨Z545,Z3918,Z545,Z545⟩,Z1222,(R u101 Z1987 101),Z2903⟩,⟨⟨Z747,(R Z3996 u106 106),Z747,Z747⟩,Z1402,(R u44 Z2238 44),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,Z4089,Z936,Z936⟩,(R u127 Z1592 127),Z2580⟩,⟨⟨(R Z350 u69 69),Z3784,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1104 85),Z1809,Z2766⟩,⟨⟨Z592,Z3934,Z592,Z592⟩,(R u121 Z1265 121),Z2046,(R u57 Z2924 57)⟩,⟨⟨Z780,Z4017,Z780,Z780⟩,Z1431,Z2342,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z981,Z4110,Z981,Z981⟩,Z1635,Z2627⟩,⟨⟨(R u65 Z446 65),Z3835,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1144 21),Z1867,Z2804⟩,⟨⟨Z622,Z3954,Z622,Z622⟩,Z1331,(R u57 Z2083 57),(R u121 Z2940 121)⟩,⟨⟨Z809,Z4035,Z809,Z809⟩,(R u85 Z1488 85),Z2409,Z3209⟩⟩,⟨⟨⟨Z180,Z3614,Z180,Z180⟩,⟨Z1024,Z4131,Z1024,Z1024⟩,Z1659,(R u60 Z2658 60)⟩,⟨⟨Z496,Z3896,Z496,Z496⟩,Z1193,(R u37 Z1911 37),Z2859⟩,⟨⟨Z697,Z3975,Z697,Z697⟩,Z1381,Z2211,(R u57 Z2956 57)⟩,⟨⟨Z826,Z4053,Z826,Z826⟩,Z1527,Z2430,Z3264⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3316 u124 124),Z35,Z35⟩,⟨Z922,Z4075,Z922,Z922⟩,Z1551,(R u57 Z2490 57)⟩,⟨⟨Z291,Z3724,Z291,Z291⟩,(R u85 Z1068 85),(R Z1762 u106 106),(R Z2697 u124 124)⟩,⟨⟨Z550,Z3922,Z550,Z550⟩,Z1227,(R u101 Z1997 101),Z2908⟩,⟨⟨Z753,Z4000,Z753,Z753⟩,(R u60 Z1407 60),(R u60 (R u44 Z2243 44) 60),(R u60 (R u44 Z3069 44) 60)⟩⟩,⟨⟨⟨Z87,Z3458,Z87,Z87⟩,⟨Z945,Z4094,Z945,Z945⟩,(R u127 Z1598 127),Z2589⟩,⟨⟨Z401,Z3791,Z401,Z401⟩,(R u85 Z1108 85),Z1814,Z2790⟩,⟨⟨Z597,Z3940,Z597,Z597⟩,(R u121 Z1277 121),Z2051,(R u57 Z2928 57)⟩,⟨⟨Z787,Z4021,Z787,Z787⟩,(R Z1442 u124 124),Z2359,Z3180⟩⟩,⟨⟨⟨Z158,Z3545,Z158,Z158⟩,⟨Z985,(R Z4116 u106 106),Z985,Z985⟩,Z1641,Z2642⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,(R u85 Z1158 85),(R u37 (R Z1888 u5 5) 37),(R Z2830 u63 63)⟩,⟨⟨Z650,Z3961,Z650,Z650⟩,Z1338,(R Z2112 u106 106),(R u121 Z2944 121)⟩,⟨⟨Z814,(R Z4039 u106 106),Z814,Z814⟩,Z1500,(R u127 Z2414 127),(R u127 Z3246 127)⟩⟩,⟨⟨⟨Z184,Z3619,Z184,Z184⟩,⟨Z1033,Z4136,Z1033,Z1033⟩,(R u37 (R u1 Z1678 1) 37),(R u60 Z2662 60)⟩,⟨⟨(R Z507 u106 106),Z3901,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1200,(R u101 Z1935 101),Z2874⟩,⟨⟨Z707,Z3983,Z707,Z707⟩,Z1389,(R Z2218 u108 108),(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4057,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1533,Z2463,Z3279⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3321,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,(R Z4081 u106 106),Z926,Z926⟩,Z1561,Z2562⟩,⟨⟨(R Z298 u69 69),Z3762,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1078 21),Z1787,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z556,Z3926,Z556,Z556⟩,Z1231,Z2009,(R u57 Z2914 57)⟩,⟨⟨Z761,Z4004,Z761,Z761⟩,(R u60 Z1413 60),(R u101 Z2311 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z967,Z4100,Z967,Z967⟩,Z1627,Z2593⟩,⟨⟨Z405,Z3820,Z405,Z405⟩,(R u85 Z1112 85),Z1845,Z2794⟩,⟨⟨Z612,Z3945,Z612,Z612⟩,Z1310,Z2055,(R u121 Z2932 121)⟩,⟨⟨Z793,Z4025,Z793,Z793⟩,Z1447,Z2371,Z3184⟩⟩,⟨⟨⟨Z172,Z3568,Z172,Z172⟩,⟨Z1010,(R Z4120 u106 106),Z1010,Z1010⟩,Z1647,Z2646⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,(R u85 Z1168 85),(R u101 Z1892 101),(R u127 Z2840 127)⟩,⟨⟨Z660,Z3966,Z660,Z660⟩,Z1362,(R u44 Z2130 44),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z818,Z4043,Z818,Z818⟩,Z1511,(R u127 Z2418 127),(R u127 Z3255 127)⟩⟩,⟨⟨⟨Z190,Z3639,Z190,Z190⟩,⟨Z1037,Z4143,Z1037,Z1037⟩,(R u101 (R u65 Z1704 65) 101),Z2674⟩,⟨⟨Z524,Z3905,Z524,Z524⟩,Z1213,(R u101 Z1939 101),Z2885⟩,⟨⟨Z718,Z3987,Z718,Z718⟩,Z1393,Z2222,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4061,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1539,Z2471,(R u60 Z3283 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
