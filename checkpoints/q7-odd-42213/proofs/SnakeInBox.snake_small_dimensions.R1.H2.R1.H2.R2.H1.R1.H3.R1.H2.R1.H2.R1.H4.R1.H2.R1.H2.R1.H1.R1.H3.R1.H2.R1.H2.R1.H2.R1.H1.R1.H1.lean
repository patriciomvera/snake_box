import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2350030 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12819226783) (lf 69825364418591) (lf 3187075)) (node (lf 1946329107) (lf 7969930299079227113608) (lf 9076870068535266394310) (lf 3457353)) (node (lf 10805829777) (lf 132505178579145) (lf 140203907735727) (lf 3252619)) (node (lf 11879702671) (lf 119311441764553) (lf 7986798679) (lf 11879702671))) (node (node (lf 13221666949) (lf 55531042054213) (lf 140202699579551) (lf 3178773)) (node (lf 10256777031044682629126) (lf 5167947789) (lf 13282160193960349040712) (lf 3424599)) (node (lf 385063) (lf 14698586323) (lf 111225898279995991730552880) (lf 3506559)) (node (lf 11879686289) (lf 16846119067) (lf 8389615675) (lf 11879686289))) (node (node (lf 4899020807) (lf 1630279) (lf 1013431976714764496) (lf 3244331)) (node (lf 85837127663781805736280084) (lf 5302181903) (lf 68727060930605) (lf 3342691)) (node (lf 1333122667527831560) (lf 119311307415701) (lf 811091) (lf 2064508)) (node (lf 1396180759831953430) (lf 139103322218715) (lf 114852675792889672658288700) (lf 1396180759831953430))) (node (node (lf 7674566190327676371080) (lf 127008023044231) (lf 107598678076773038304034852) (lf 3506487)) (node (lf 86441664369572614550798358) (lf 62128917192783) (lf 1080994217999302828) (lf 3342701)) (node (lf 11611185293) (lf 122610110882003) (lf 8389566565) (lf 139653278580836)) (node (lf 12685107357) (lf 8265136760400524181660) (lf 115457138711704186634616894) (lf 12685107357)))) (node (node (node (lf 9798992004) (lf 140200551768223) (lf 123710025195679) (lf 3260675)) (node (lf 5704425477) (lf 8560262142083443753096) (lf 9076870068535266164902) (lf 3244363)) (node (lf 15100813469) (lf 8855446076609906966728) (lf 1080995317645164718) (lf 3375485)) (node (lf 16040452263) (lf 14564384969) (lf 2023655) (lf 16040452263))) (node (node (lf 4764852231) (lf 11953868503918762827780) (lf 9371954918371161129118) (lf 3490079)) (node (lf 32437673631771) (lf 15906513101) (lf 132506789404873) (lf 3391835)) (node (lf 6912532487) (lf 981902380739747986) (lf 1085498367919587536) (lf 86871082516496)) (node (lf 12483715218) (lf 68725987057755) (lf 17114833147) (lf 12483715218))) (node (node (lf 4899086345) (lf 47833655336967) (lf 1013430876934635680) (lf 3457327)) (node (lf 121506840682637) (lf 14966989007) (lf 13429734148748914294828) (lf 3457381)) (node (lf 1532079) (lf 9002984002601856041108) (lf 2007267) (lf 117658348077086)) (node (lf 12819341499) (lf 139103053766813) (lf 139105067180253) (lf 12819341499))) (node (node (lf 7674638256168252833928) (lf 48933166964805) (lf 8707908163813707907236) (lf 3277119)) (node (lf 7010483411371519295630) (lf 62128917192781) (lf 69826572574823) (lf 3342703)) (node (lf 8707709976289488437388) (lf 9076798002144061571270) (lf 958565) (lf 139654889193596)) (node (lf 16980091053) (lf 1826911) (lf 140204578824415) (lf 16980091053)))) (node (node (node (lf 2483200005) (lf 1564833) (lf 140202833862863) (lf 3416479)) (node (lf 85771907383428) (lf 1794255) (lf 7047274597) (lf 3375445)) (node (lf 303109) (lf 1728595) (lf 70926084202605) (lf 3473789)) (node (lf 3288719377) (lf 15101272265) (lf 16577781975) (lf 3288719377))) (node (node (lf 10134560903) (lf 125907840344261) (lf 106390194929471084095537184) (lf 3375401)) (node (lf 120407194837147) (lf 13758931085) (lf 15638241481) (lf 3375457)) (node (lf 11678310534) (lf 102762974726248130400632900) (lf 1007733) (lf 1294366)) (node (lf 169332575797268) (lf 53332555767885) (lf 17114816699) (lf 169332575797268))) (node (node (lf 95118293082253) (lf 12027736546106405347334) (lf 15504023779) (lf 3424565)) (node (lf 8117414157133615939724) (lf 13893165199) (lf 132507057823949) (lf 3424615)) (node (lf 7315267629) (lf 48934106488855) (lf 2023651) (lf 125358553464916)) (node (lf 9224227824150620029082) (lf 139103322218701) (lf 1139548160517701820) (lf 9224227824150620029082))) (node (node (lf 10134659219) (lf 99135754527523827993837576) (lf 1892455) (lf 3227973)) (node (lf 1318945) (lf 62127843385361) (lf 69826572574767) (lf 3457393)) (node (lf 7449485359) (lf 9076798002144061472918) (lf 2007253) (lf 7449485359)) (node (lf 4228341791) (lf 53332690001999) (lf 1148555359906676926) (lf 4228341791)))) (node (node (node (lf 13221568645) (lf 104466222547104) (lf 122610245099679) (lf 3547567)) (node (lf 5838659603) (lf 6241787981) (lf 62129454227529) (lf 3490133)) (node (lf 125905692565637) (lf 6107619411) (lf 70926084186161) (lf 3383707)) (node (lf 7583703057) (lf 14832853147) (lf 135256306680024) (lf 7583703057))) (node (node (lf 11208417415) (lf 125908377182341) (lf 123710025212121) (lf 3506473)) (node (lf 33537051025429) (lf 5436465223) (lf 68727060930661) (lf 3490145)) (node (lf 1333091880531165192) (lf 102762974726246480931749908) (lf 974947) (lf 1835104)) (node (lf 170428463366166) (lf 68725987057693) (lf 70926889492541) (lf 170428463366166))) (node (node (lf 927837190414786694) (lf 127008023060679) (lf 59930162520133) (lf 3359031)) (node (lf 52231030448159) (lf 8781650092566125265038) (lf 139104127590605) (lf 3342697)) (node (lf 7315234829) (lf 103367511432038939215151126) (lf 1859795) (lf 139652339056726)) (node (lf 4094009373) (lf 121510330736797) (lf 69827243532351) (lf 4094009373))) (node (node (lf 10403111059) (lf 119311039013063) (lf 108203214782563847118569510) (lf 3342663)) (node (lf 1297054836638056464) (lf 132506252353743) (lf 140203907735783) (lf 3391859)) (node (lf 7449600047) (lf 48934106603593) (lf 2023543) (lf 7449600047)) (node (lf 8523341855) (lf 53332689936415) (lf 70927023841377) (lf 8523341855))))) (node (node (node (node (lf 1106053) (lf 17114325167) (lf 105785658228184424664121374) (lf 3195139)) (node (lf 5704425491) (lf 8560226109437932765320) (lf 9076870068535266394278) (lf 3490121)) (node (lf 15100813471) (lf 132506252353741) (lf 140203773452495) (lf 3449251)) (node (lf 16040468655) (lf 14564384981) (lf 974951) (lf 16040468655))) (node (node (lf 13221798021) (lf 46734143692805) (lf 140202699514015) (lf 3277079)) (node (lf 118208171532423) (lf 7315628109) (lf 132506789404901) (lf 3473751)) (node (lf 6912598055) (lf 14295916691) (lf 111225898279994892218925104) (lf 3539327)) (node (lf 16174686381) (lf 9224371956933029675162) (lf 8523833435) (lf 16174686381))) (node (node (lf 1140924421) (lf 47834058006599) (lf 1013431976714764448) (lf 3260715)) (node (lf 85837127663781805736230924) (lf 7449731087) (lf 62129722466349) (lf 3375461)) (node (lf 163831125229612) (lf 9003002018649834406084) (lf 13651140118578578866258) (lf 2080894)) (node (lf 4228358203) (lf 123709890977949) (lf 114852675792889672121417788) (lf 4228358203))) (node (node (lf 7674638247921714299016) (lf 963883583378350214) (lf 130307766132933) (lf 3522871)) (node (lf 86441664369572614550765582) (lf 53331750412305) (lf 1135039063399170220) (lf 3211631)) (node (lf 15906218149) (lf 122610110881991) (lf 8389566549) (lf 131956831289446)) (node (lf 16980091067) (lf 9298167940976811344028) (lf 115457138711704186097745982) (lf 16980091067)))) (node (node (node (lf 1089541) (lf 1144019321196232862) (lf 123710025162959) (lf 3293443)) (node (lf 10182981046450943836164) (lf 181425459019852) (lf 1908841) (lf 3293515)) (node (lf 15100813457) (lf 8265082710607389065360) (lf 1144046262788145326) (lf 3391869)) (node (lf 16040583343) (lf 123709622493385) (lf 2023639) (lf 16040583343))) (node (node (lf 2617434119) (lf 11953940561512800755716) (lf 1843297) (lf 3211553)) (node (lf 10404224882845128286226) (lf 14027432077) (lf 15638257865) (lf 3440987)) (node (lf 6912598055) (lf 1744981) (lf 1085498367919587504) (lf 125353990062096)) (node (lf 4093943829) (lf 53332555816989) (lf 16980599003) (lf 4093943829))) (node (node (lf 9740205138888510980100) (lf 56629748359175) (lf 1859683) (lf 3178801)) (node (lf 6936696433977169445004) (lf 16040730831) (lf 13429788193594314162220) (lf 3539301)) (node (lf 12483674284) (lf 9003002017000365523092) (lf 2007251) (lf 139648580960286)) (node (lf 12685107355) (lf 123709890928845) (lf 1139548161054703836) (lf 12685107355))) (node (node (lf 1543675923) (lf 40136939708425) (lf 9003056068993060733092) (lf 3350935)) (node (lf 8191210140627843104918) (lf 53331750395921) (lf 62129856897103) (lf 3375473)) (node (lf 1433647) (lf 8191327264458147414166) (lf 958549) (lf 1433647)) (node (lf 16980091037) (lf 53332690034775) (lf 1148555360443678942) (lf 16980091037)))) (node (node (node (lf 4630683653) (lf 1548465) (lf 123710025097375) (lf 3449251)) (node (lf 116558232961156) (lf 14631420108) (lf 62129454243913) (lf 3391829)) (node (lf 827429) (lf 5839167571) (lf 62129856946257) (lf 3506557)) (node (lf 7583703087) (lf 1008925627905638600) (lf 2023641) (lf 7583703087))) (node (node (lf 11208302727) (lf 125908377215173) (lf 106390194929471084095471648) (lf 3408169)) (node (lf 981886983952621714) (lf 15906611405) (lf 16175145161) (lf 3408225)) (node (lf 2617548809) (lf 102762089264516544363790356) (lf 958563) (lf 1638472)) (node (lf 169332575600660) (lf 68725987057749) (lf 1144052860663316666) (lf 169332575600660))) (node (node (lf 87420906365063) (lf 12027736550504854511622) (lf 15436906723) (lf 3473717)) (node (lf 8117414155484147122316) (lf 16040845519) (lf 132507057823917) (lf 3457383)) (node (lf 4094009381) (lf 52232641372183) (lf 2023635) (lf 126458065109076)) (node (lf 1548349) (lf 123709890863261) (lf 1139544861982818492) (lf 1548349))) (node (node (lf 10403094675) (lf 99135754527527676485877768) (lf 108203214782563847118798918) (lf 3293509)) (node (lf 53328528793629) (lf 62128917192721) (lf 69826438291535) (lf 3482023)) (node (lf 3154436111) (lf 9076798001593970114710) (lf 16980549861) (lf 3154436111)) (node (lf 8523341883) (lf 69825498701911) (lf 1148553160883421374) (lf 8523341883)))) (node (node (node (lf 11074117765) (lf 1613893) (lf 140202699612319) (lf 3383707)) (node (lf 2080563207) (lf 7315529805) (lf 7584161893) (lf 3539285)) (node (lf 11544076420) (lf 5839151123) (lf 111225898279995991999184976) (lf 3408255)) (node (lf 11216124826914795126800) (lf 16846151899) (lf 2056315) (lf 11216124826914795126800))) (node (node (lf 13355901063) (lf 954875284611965060) (lf 123710025212113) (lf 3522857)) (node (lf 33537319477269) (lf 6376005711) (lf 62129722662989) (lf 3514795)) (node (lf 1333122667527847972) (lf 102762974726248130400518164) (lf 974931) (lf 1867876)) (node (lf 170432221659174) (lf 68725718556749) (lf 68726792364093) (lf 170432221659174))) (node (node (lf 927837191354310790) (lf 118210990497927) (lf 107598678076773038304280644) (lf 3408183)) (node (lf 34636696870935) (lf 1712209) (lf 139104127590573) (lf 3178861)) (node (lf 11879686309) (lf 103367511405016791359471638) (lf 1859763) (lf 125359358771296)) (node (lf 8389107757) (lf 139103053717661) (lf 69826438225983) (lf 8389107757))) (node (node (lf 12013756563) (lf 119311039013061) (lf 128108608413863) (lf 3375433)) (node (lf 88521357631633) (lf 123709085573265) (lf 132507192058063) (lf 3424627)) (node (lf 7449468943) (lf 53332287348809) (lf 8523800679) (lf 7449468943)) (node (lf 11732696719070832476190) (lf 69825498701855) (lf 70927023743073) (lf 11732696719070832476190))))) (node (node (node (node (lf 1204357) (lf 17114325151) (lf 123710025195735) (lf 3227907)) (node (lf 1946329093) (lf 8560262138234951729288) (lf 8781695141208057757862) (lf 3162443)) (node (lf 10805813393) (lf 123709085556881) (lf 140203773452463) (lf 3187075)) (node (lf 12819226791) (lf 123709622509769) (lf 974935) (lf 12819226791))) (node (node (lf 1543577607) (lf 55530236715013) (lf 9371954918371161194702) (lf 3293467)) (node (lf 86871553228934) (lf 14027432133) (lf 15638257893) (lf 3490135)) (node (lf 319495) (lf 14698602707) (lf 132507192107241) (lf 1179664)) (node (lf 16174686353) (lf 1810525) (lf 8523833403) (lf 16174686353))) (node (node (lf 40133315338245) (lf 56630151028807) (lf 1013431976714698912) (lf 3309867)) (node (lf 103914386186381) (lf 100949364644900102929432590) (lf 68726792429645) (lf 3391845)) (node (lf 1433773) (lf 8117540287063797563540) (lf 2023669) (lf 86871887822876)) (node (lf 4094124059) (lf 139103053766869) (lf 114852565098911132447113276) (lf 4094124059))) (node (node (lf 7674638256168252850316) (lf 1035941177416278150) (lf 9003074085041039229124) (lf 3178813)) (node (lf 105014166282391) (lf 53331750395977) (lf 1135037413527748780) (lf 3244399)) (node (lf 15906349229) (lf 119311441649815) (lf 1024117) (lf 139653412798566)) (node (lf 139100906021021) (lf 9298167940976811278492) (lf 115457138711701987074490430) (lf 139100906021021)))) (node (node (node (lf 1409359877) (lf 1564861) (lf 140202833862871) (lf 3326211)) (node (lf 117108525670547) (lf 1695949) (lf 62129454243941) (lf 3342667)) (node (lf 1351717) (lf 8855446076609906933904) (lf 1144045712428351662) (lf 3416479)) (node (lf 16040452239) (lf 15101272277) (lf 17114783975) (lf 16040452239))) (node (node (lf 4764917767) (lf 11953940565911115702276) (lf 106390194929471084095537232) (lf 3244321)) (node (lf 87421711769747) (lf 14832738501) (lf 16175145189) (lf 3211615)) (node (lf 6912532487) (lf 51133264076869) (lf 1085498367650955440) (lf 126453501706256)) (node (lf 169328817504276) (lf 68725718605909) (lf 16980598971) (lf 169328817504276))) (node (node (lf 109960357789828) (lf 56630687948871) (lf 6913040483) (lf 3375413)) (node (lf 8117288054694580748428) (lf 14966972615) (lf 13429788191944442740780) (lf 3359079)) (node (lf 3288703013) (lf 9003002018649834291348) (lf 2007219) (lf 126457259802696)) (node (lf 12550824091) (lf 139103322218709) (lf 1139548161054703804) (lf 12550824091))) (node (node (lf 1812111379) (lf 99135754527527676485877828) (lf 9003074083391570215076) (lf 3547567)) (node (lf 8191210140627843104910) (lf 62128917192777) (lf 62129856897071) (lf 3408241)) (node (lf 3288719399) (lf 9076798002144061571222) (lf 2072821) (lf 3288719399)) (node (lf 139100905906333) (lf 69825498701915) (lf 1148555360443678910) (lf 139100905906333)))) (node (node (node (lf 4630814725) (lf 1548449) (lf 140202833862815) (lf 3482023)) (node (lf 1237015) (lf 1679437) (lf 7584161895) (lf 3424597)) (node (lf 6778298373) (lf 6107603027) (lf 62129856946225) (lf 3539325)) (node (lf 3288702993) (lf 104576584825608357357961242) (lf 2007257) (lf 3288702993))) (node (node (lf 13355786375) (lf 117111478853765) (lf 106390194929471083827036192) (lf 3424553)) (node (lf 1286173) (lf 15906480269) (lf 1080992019110461640) (lf 3440993)) (node (lf 3288653833) (lf 102762974726248130400632852) (lf 958547) (lf 1736788)) (node (lf 1387172460931350548) (lf 53332555767837) (lf 2072701) (lf 1387172460931350548))) (node (node (lf 96217938927759) (lf 118211393167559) (lf 1876069) (lf 3506485)) (node (lf 8117414157133615890572) (lf 14966972559) (lf 139104396091597) (lf 3506535)) (node (lf 7315234853) (lf 103367511432038939215151174) (lf 2056419) (lf 131955623329876)) (node (lf 4094124061) (lf 139103322218653) (lf 2089087) (lf 4094124061))) (node (node (lf 12013707411) (lf 99135754527527676485861384) (lf 108203214782563847118798886) (lf 3342661)) (node (lf 53328528793617) (lf 123709085573321) (lf 69826438291503) (lf 3539313)) (node (lf 7449468967) (lf 1777753) (lf 16980549845) (lf 7449468967)) (node (lf 4228243487) (lf 53332690001951) (lf 9408965512754617893054) (lf 4228243487)))) (node (node (node (lf 13221601413) (lf 46734412161093) (lf 140202699579599) (lf 3178761)) (node (lf 5838725143) (lf 6241755205) (lf 7047258185) (lf 3359063)) (node (lf 15302172804) (lf 6107586579) (lf 111225898279995991999184944) (lf 3441023)) (node (lf 11879702673) (lf 14967070875) (lf 8523849851) (lf 11879702673))) (node (node (lf 13356032135) (lf 1026932878649892996) (lf 123710025212065) (lf 3162411)) (node (lf 51129505521685) (lf 7449747535) (lf 62129722662957) (lf 3539297)) (node (lf 1333122666856742920) (lf 119311307530437) (lf 1007715) (lf 1884262)) (node (lf 170432221659158) (lf 68725718556701) (lf 114852675792889672658419804) (lf 170432221659158))) (node (node (lf 97316511015053) (lf 127007083520135) (lf 107598678076773038304280612) (lf 3424567)) (node (lf 34636696838159) (lf 53331750412361) (lf 130307497500845) (lf 3244397)) (node (lf 15906250925) (lf 103367511432038939215052822) (lf 9224480056518695862450) (lf 126458870415456)) (node (lf 8389107741) (lf 139103053652125) (lf 115457138711704186634747998) (lf 8389107741))) (node (node (lf 14161240211) (lf 128107132035269) (lf 127008828350631) (lf 3408201)) (node (lf 10805829789) (lf 132505178595473) (lf 132507192058031) (lf 3506547)) (node (lf 91277957943850287122137102) (lf 53332287332425) (lf 8523800663) (lf 91277957943850287122137102)) (node (lf 12819325087) (lf 69825364451415) (lf 70926889525345) (lf 12819325087))))) (node (node (node (node (lf 1204359) (lf 140200551866527) (lf 140202833862875) (lf 3252619)) (node (lf 5704491029) (lf 8560262142083443769480) (lf 9076843046387410583718) (lf 3195211)) (node (lf 123705863938193) (lf 132506252353737) (lf 131407143362735) (lf 3219847)) (node (lf 11745419407) (lf 15101272279) (lf 2089207) (lf 11745419407))) (node (node (lf 4764803079) (lf 55531042021381) (lf 8265145767599913156766) (lf 3490077)) (node (lf 17044376608787) (lf 14832771277) (lf 16175145191) (lf 3539287)) (node (lf 843815) (lf 14430134419) (lf 132507192107185) (lf 85771570872336)) (node (lf 1080961229026328720) (lf 53332555817045) (lf 8255135803) (lf 1080961229026328720))) (node (node (lf 4899020805) (lf 56630687899719) (lf 1013431976446263456) (lf 3326251)) (node (lf 88521223348365) (lf 14027448519) (lf 68726792429613) (lf 3424613)) (node (lf 1532077) (lf 9003002018649834406036) (lf 2056437) (lf 116558702215196)) (node (lf 8254890043) (lf 121510733455517) (lf 114852675792886373586534460) (lf 8254890043))) (node (node (lf 7674638256168252850312) (lf 1646665) (lf 9003074085041039229092) (lf 3277117)) (node (lf 122606352326799) (lf 62127843418185) (lf 1957999) (lf 3285391)) (node (lf 15906218125) (lf 118211661586583) (lf 7852564565) (lf 138554572243056)) (node (lf 12684992669) (lf 9298167940976408625308) (lf 115457101795695841518534718) (lf 12684992669)))) (node (node (node (lf 4630585349) (lf 1564849) (lf 123710025162911) (lf 3350935)) (node (lf 117108525670533) (lf 1794253) (lf 57731273498697) (lf 3359055)) (node (lf 368677) (lf 8855446076609772716176) (lf 1974385) (lf 3441021)) (node (lf 1450033) (lf 14564368585) (lf 17114783959) (lf 1450033))) (node (node (lf 4765048839) (lf 117111747322053) (lf 106389051217826615441096736) (lf 3326241)) (node (lf 102815008792731) (lf 15906480325) (lf 132506789388489) (lf 3318163)) (node (lf 127005338427527) (lf 48933972254741) (lf 1085497268139327664) (lf 1277980)) (node (lf 169332575797284) (lf 51133398294557) (lf 17114816731) (lf 169332575797284))) (node (node (lf 86321394720901) (lf 56630687883271) (lf 194620404039779) (lf 3391797)) (node (lf 8117414157133615939732) (lf 16040714439) (lf 139104396091621) (lf 3408231)) (node (lf 4094042157) (lf 1761367) (lf 2056439) (lf 131954818023496)) (node (lf 16845856923) (lf 123709890928797) (lf 1139548161054572732) (lf 16845856923))) (node (node (lf 10109185061857406386195) (lf 99135754491495030974873608) (lf 9003074085041038983332) (lf 3178821)) (node (lf 8191210140627843072142) (lf 53331750363153) (lf 69826572574799) (lf 3441009)) (node (lf 4228259887) (lf 9076770979996205891734) (lf 2007269) (lf 4228259887)) (node (lf 1564735) (lf 53332690034719) (lf 1148555360443547838) (lf 1564735)))) (node (node (node (lf 10000343173) (lf 1450145) (lf 140202699612375) (lf 3514795)) (node (lf 2080563219) (lf 5436448837) (lf 7047274569) (lf 3473749)) (node (lf 6778298373) (lf 5704933395) (lf 70926084202545) (lf 3359103)) (node (lf 7583703085) (lf 14967087323) (lf 1908953) (lf 7583703085))) (node (node (lf 13355835527) (lf 125908377247941) (lf 106390194929469984315408416) (lf 3457321)) (node (lf 18143888236565) (lf 1695823) (lf 1941613) (lf 3473761)) (node (lf 3288637449) (lf 102762974708232082422267924) (lf 1007735) (lf 1753174)) (node (lf 4228177943) (lf 68725987057741) (lf 68727732019261) (lf 4228177943))) (node (node (lf 113810124972175) (lf 127007486189767) (lf 59930430972003) (lf 3522869)) (node (lf 34636831121431) (lf 16040714383) (lf 139104396091565) (lf 3539303)) (node (lf 7315365933) (lf 103366625961301253300994070) (lf 2056403) (lf 138552693194836)) (node (lf 8389107771) (lf 139103053717709) (lf 70927023726655) (lf 8389107771))) (node (node (lf 14161191059) (lf 119310502125765) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 53328528777233) (lf 132505178595529) (lf 13503521126143398363182) (lf 3359091)) (node (lf 4228243471) (lf 53332287348821) (lf 16443547861) (lf 4228243471)) (node (lf 8523341871) (lf 69825498701903) (lf 70927023841393) (lf 8523341871)))) (node (node (node (lf 11074183301) (lf 55530505183301) (lf 122609976598687) (lf 3522835)) (node (lf 5838659591) (lf 7315497029) (lf 7584161865) (lf 3408215)) (node (lf 1368103) (lf 14430150867) (lf 111225344864161882050265136) (lf 3473791)) (node (lf 16174686383) (lf 14698569883) (lf 8389615707) (lf 16174686383))) (node (node (lf 1122313) (lf 1026937276964839556) (lf 123709890961617) (lf 3195179)) (node (lf 51131384569877) (lf 7449731143) (lf 68727060930637) (lf 3228003)) (node (lf 1333122667527847944) (lf 121510599237829) (lf 1007699) (lf 1966192)) (node (lf 170432221462550) (lf 123709890978005) (lf 114852675792889672658419772) (lf 170432221462550))) (node (node (lf 6493974569610265067656) (lf 127008023109831) (lf 107598678058756990325784612) (lf 3473719)) (node (lf 52231030431767) (lf 62127843434569) (lf 139104127393965) (lf 3309933)) (node (lf 12684992677) (lf 103367511432038389123694614) (lf 2007157) (lf 131956697071716)) (node (lf 11658900734477227884572) (lf 9298167940976811344076) (lf 115457138711704186634747966) (lf 11658900734477227884572))) (node (node (lf 1220629) (lf 8560262142083443769540) (lf 131407143297191) (lf 3424585)) (node (lf 123705863954589) (lf 123709085556937) (lf 140203907735759) (lf 3539315)) (node (lf 11879702695) (lf 123709622509781) (lf 1040503) (lf 11879702695)) (node (lf 17114325179) (lf 69825364418639) (lf 3162371) (lf 17114325179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dae123837b06a9 0x7e43b6c59d0bc1 0xc4c1ac476f8afe 0x16f429f83308ee3) (w 0x185438786970ee7 0x118436386c90c26 0x185625c82210932 0x1dd60ff82030295)) (q (w 0x1dde29d853f0bc1 0xd5a362c70d0d89 0x17421abc35d0a76 0xda21aec5d30a8e) (w 0x1a722e8c58f083a 0x19840df45d38e32 0xd5c3bcc6a50c2e 0x1dee2c28247024e))) (q (q (w 0x1dba3bec7190cb1 0x1c2a3bfc3fb0bf2 0x1e0e35987818e1a 0x1e1e21887858b7a) (w 0x11a6234854908dd 0x11be0fb81210375 0x181430386410286 0x1623c4c57f0002)) (q (w 0x13a42ef4059831a 0x154c2ab85ea8f17 0x133c010823c8f1b 0x16ac2e58343068e) (w 0x2ca3c7c3210aea 0x72e06680d50396 0x1a9430b86610379 0xd342a583448f23)))) (q (q (q (w 0xd362ab8346868b 0x6f23c9c5750b96 0x16a42e54795813a 0x1c5a3ccc5750f2f) (w 0x1e76384879b8e32 0x274200879106b1 0x1e7e2bf831306f2 0xdae1b5855306e1)) (q (w 0x1bb21b8c40b04aa 0x1e8628d85bd0f02 0x1d423cbc56d0f2d 0x1d463aa8757099e) (w 0x52a3aac54f0b95 0x1cd23abc1fd0402 0x1ce23d1c733071e 0x1e9e39987a58722))) (q (q (w 0x1a423d4c5a90b9d 0x1ac23d5c69d0e32 0x1ebe38b87ad8e32 0x1bde30d86f70a85) (w 0x16623d8c56d0b31 0x105422147b38ae2 0x12dc28f47b58206 0x162425585988a3f)) (q (w 0x1ee638186508f6f 0x1eee36986f30d45 0x117a3dec77d0c99 0x1c3434947bf8a82) (w 0x1cea3e1c6b30f83 0x1a723e2c7330962 0x1aec35c47c78f5a 0x1f2638186948d73))))) (q (q (q (q (w 0xd543e5c53f0bb9 0x1f3e38686b28f9b 0x17323e8c22f0685 0x1c6438447d38b52) (w 0x5dc0b981ba8fab 0x5de32c81ba82e7 0xd723ebc7190dd5 0x185c31347d9899e)) (q (w 0x1f6e38686ec8c4f 0xa2c32286af0d15 0xb0c3e647dd8286 0x14d419d42c38582) (w 0x183c32343338666 0x152c1b746478286 0x1f7e10280ee8f9b 0xd1a3f0c5ad0295))) (q (q (w 0xa1a3f1c3db0aea 0x193a3f2c285054a 0x13541ae47e78e1a 0x1aec32a47e987ba) (w 0x1fb60d987eb8d32 0x1bcc34b47ef866e 0x1f0c21b47f18d92 0x1fd612d836e8fe7)) (q (w 0xcea3fbc4b90e75 0x1aec34c433b8fe6 0x1fe62b587ee8fe7 0xd723fdc3b30e81) (w 0x1c6436647fd896e 0x11dc400c6c30fff 0x20161e884409007 0x50a403c3c90525)))) (q (q (q (w 0x1f5c38b46458c8a 0x1f5e15682928e2f 0x111c22482cd072e 0x40c20a87de9013) (w 0x16642a785ce8fbf 0x1ddc1ac480b87aa 0x30e1dc80c2901b 0x4c4407c1490351)) (q (w 0x204e3dc870e9023 0xee42e048158b82 0x206612c8736902f 0x206e399837d0e69) (w 0x162440c85990ae2 0x18ca40cc37508f6 0x1cd240ec64f0e1a 0x109240cc81906ee))) (q (q (w 0x8cc2354425873a 0x434089873b103f 0xee440a81ae9043 0x206240ac56503ba) (w 0x11ec2c483750f66 0x208e1c785989033 0x11ec2c488258ae2 0x20a62c48598904f)) (q (w 0x1c92415c57108f6 0x1a82416c0f100ce 0x20c638e882f8e06 0x1c0c33f483386aa) (w 0x17aa41bc6b5106b 0x1c0c32e48398b52 0x17840dd865d8e3a 0xfc024882c9077)))))) (q (q (q (q (q (w 0x19ec3588273086a 0x184c33f8272905b 0x10d439286b50092 0x20f607780f10202) (w 0x20f441fc09d0e61 0x186c32c81bf012a 0xbb42fd849f105a 0x14b43a1873f07e6)) (q (w 0x6140bf85850be6 0x20b608f85890262 0x181241ec0490e49 0x432088418e02) (w 0x1fde23287f69087 0x1194235816309c5 0x1bbc3818634908b 0x1a22423c13b0c6b))) (q (q (w 0x210614580011082 0x212630d87090b79 0x17023c2c7850859 0x1962425c6110e16) (w 0xb3441647ad8f5a 0x1cdc13182d1058e 0x209c399882b0706 0x11fc23d803d0482)) (q (w 0xfcc1aa48279032 0x1c3433e482b8afa 0x1364233482d8d26 0x213e1fd8730909b) (w 0x7960f281ed0295 0x18320f6c3dd100d 0xe842d9460d8c1e 0x1e41b388110aba)))) (q (q (q (w 0x1e601e80ed01de 0xd9e39086b90859 0x1fda307c77f07f6 0x1aec35247f7896e) (w 0x4ea408c661100f 0x214e24d88518226 0xcd242ac5ab0ab9 0x215e2b583b5010e)) (q (w 0x16b414984df0295 0x7941ae85cf0b56 0x3f439844df83da 0x6ec10c81f910b3) (w 0x137c0c2817f03d6 0x14a439f44df823e 0x16742de84b70fee 0x137c3a085f90766))) (q (q (w 0xe4c12b827704f2 0x11ec21585890b32 0x1c241a7847d08fe 0x15ac35286170cc2) (w 0x186c34888570e5e 0xfcc2be83550d3a 0x209c39a83130482 0x11642a144df9032)) (q (w 0xecc2ce85bd0662 0x15bc3a0873b0bf2 0x1a442b584df0ada 0x1be434e861b0e12) (w 0x15f41aa869f0c22 0xc4c12083f31032 0x170222cc8270e6a 0x1c242fc83b30b3a))))) (q (q (q (q (w 0x19640f5861b0e82 0x7e407981bb0e5e 0x86407781d30e62 0x1e226fc57f01e2) (w 0x7e441d46a581fa 0x16742fc857f07f6 0x10dc3e7864e90b7 0x21c0ee82ef0362)) (q (w 0x1a94080872f0e4a 0xecc42d873100f2 0x1d0c08f87410bf2 0x4340d940798ad6) (w 0x184439d864f08d6 0xcec359821b0442 0xc2a327c56b086e 0x1cfc296852b0552))) (q (q (w 0x21c177864f0bf6 0x4043978725076a 0x1ccc21580ef01fa 0x44c24e84608617) (w 0x12dc267873b0442 0x10d2327c56b0a56 0x193c39f85fb05da 0x196430d86b10d86)) (q (w 0x1cc41fd81f90376 0x5fc26f80790616 0x4c40a48187030a 0x11fc01e811f0afe) (w 0x1ccc12f881908fa 0x16641b1836504b2 0x11ec2c484590e6e 0x209c39a87430ad6)))) (q (q (q (w 0x61e3c1843680f3 0xc2e089849d08bd 0x1a5436383310a82 0x1ccc110870f0c26) (w 0xecc22c873704b2 0x15b43a0856f0e76 0x1cd43a180790abe 0x4c222cc819104e)) (q (w 0x1cfc29584df82fe 0x11642de84b70972 0x167423f847b007a 0x15bc39d85f90766) (w 0x1e42af856d0e82 0x1e641387350e86 0x17b422cc1850261 0xf4327c5470abf))) (q (q (w 0xd8c22c85f28cb3 0xc4c39b86590b32 0x1fdc4244459807a 0x14b41aa873f0d3a) (w 0x1cdc13b82790b0a 0xb341b1859b04c6 0x5fc2f985ed07d2 0xf41208131030a)) (q (w 0x11641d9881908fa 0x11fc413873500f2 0x9de23d85890b32 0xb341b1827904c5) (w 0x6140bf85f30a5a 0x9dc2fe873f0262 0x11ec01e85890b32 0x4c213bc07908fe))))))) (q (q (q (q (q (q (w 0x193c13b4279807a 0x1e423f803d0b12 0xf42d4855e84ef 0x1d042b1827688b3) (w 0x209c39a807908b2 0xd5203cc47f0b12 0xcd213bc3130b0a 0x151c2cc44598626)) (q (w 0x11f62f985ed06c6 0x157e2b883830b31 0x52a327c5850f29 0x1aec34146598b62) (w 0x88419846398c72 0x1a963e4870e8d2b 0x12dc10d85bd0666 0x1e0e2b1846708d6))) (q (q (w 0x1a642e0853f0669 0x195430986170e1e 0x181400046138ca2 0x186c0bb46058c0e) (w 0x6c42b1861282ef 0x1192309c5630c0f 0x3f407746178ade 0x6140bf82188c37)) (q (w 0x14b415484e482ff 0x191c37446518a56 0x1e5614f85bc8d33 0x198a31dc6190c75) (w 0x127c13947cf8c32 0x2bc06847f785da 0x186630c86569033 0x50a413c8430285)))) (q (q (q (w 0x1a9419a46418c82 0x1a2414548438b7a 0xcc429f85c08d13 0x184630886930e16) (w 0x1adc378c6f30de1 0x88424c826c8e17 0x217636286329093 0x6a2340c6f30d01)) (q (w 0x136c233407b80f6 0x18042ff800090bf 0x180637986368bff 0x17b231bc77906b5) (w 0xc4c41548618b52 0x219611c846a90c7 0x219e089849d0279 0x192434c0ad019d))) (q (q (w 0x1f1c21a486b80a2 0x254077486d86ae 0x21c638c863090df 0x18da3cfc1f90f3d) (w 0x21c30346378b0a 0x9ca303c56503ba 0x12e42de4873807e 0x5e434c84f690eb)) (q (w 0x55c28981d7057a 0x170421685dd0eda 0x1c24358871d0b7a 0x1a7435087190e06) (w 0x16742b2857d10c6 0x7342ae42bd8766 0xfcc15e41cf839e 0x13040ed85be857b))))) (q (q (q (q (w 0x1a763e3842c8d33 0x16140e0881106b5 0x177438b851c8d43 0x98a3e3c4f10326) (w 0x151c16685990f4a 0x61423e85ed0be6 0x6c20c2c03d0262 0x16240c2447d8f7a)) (q (w 0x1d0c03c847f08f6 0x11ee31a813e830b 0x181a23fc63b0275 0x195c0d94607877a) (w 0x1a8231ac7150cda 0x14aa32bc1f9013a 0xe4a350c52d0552 0x11ca3d2c25f04ae))) (q (q (w 0x17723dec35b0a82 0xef419a481189d2 0x177438b852090c7 0x1c0c38e48778bee) (w 0x1294228848690f3 0x20b413a487b8b12 0xc942028368905b 0x1dc43d5833490fb)) (q (w 0x1b5635d86d48f57 0x7860f081e70295 0x1a0a3eac7d50d99 0xb3c28546838daa) (w 0x13cc27a87dc8dab 0x22062a0847690ff 0x1474377c7030ddd 0xff43ee48838da2)))) (q (q (q (w 0xa6c26081f303ee 0x14742ef85dd0576 0x1c0c375871d0a42 0x11e436686d10e32) (w 0x13a42bd859d024e 0x22162a0835e8577 0x1dba441c88308e9 0x17dc15d476f8802)) (q (w 0x21c0ee81b48577 0x170428885c4836b 0x19b433181c0910f 0x7e404e876f0e46) (w 0xf4417f84488383 0x1b1e38186c68cc7 0x17323f8c7f108b5 0x21e43684889896e))) (q (q (w 0x21de2ce887690f3 0x111a369c6f30da5 0x103c223488b85f2 0xbe42058446911b) (w 0x10141e18442911f 0x1b3643886cc9123 0x1b220dac6530369 0x1bbc33f46c98de6)) (q (w 0x12417882750a46 0x1bbe05781d08cff 0x1732418c8310ee1 0x20c43b74871899e) (w 0x1dbe2c2809d0802 0x1dba418c035090d 0x13a443b48938bee 0x225e2aa85ec912b)))))) (q (q (q (q (q (w 0x14b244cc2a90891 0x244dc4af060e 0x10341b5460d8c1a 0x227e0248274913b) (w 0x19a0e0c5f70381 0xef42e0405380a6 0x228e22684749143 0x1472349c7db0d25)) (q (w 0x113423b451d89d2 0x1cfa3edc581048e 0x17b2452c7250332 0x16140e048a78cb2) (w 0x22a61bc87708383 0x1c92368c7030da1 0xf341a342f185e2 0x7a40f1814a9157))) (q (q (w 0x15ac043886283c7 0x1eae18987aa90c7 0x1772456c24706a9 0x118c2e548af8e3a) (w 0x17bc28086589163 0x155423648b38be6 0x81c2f748b58b96 0x17ca103c6590296)) (q (w 0x1622f8c5f10a9e 0xe141b8405985ae 0x157e2c5855e86e3 0x213203dc1cd00f5) (w 0x15dc40f41cd8ae6 0x19662b9885e8be7 0x1f6a40fc57710c9 0x16043b5448f891e)))) (q (q (q (w 0xc2e2b4830a8ed7 0x6d23edc5731169 0x15fc3c841b58ac6 0x183e2fc860e909b) (w 0x185231ac5690c69 0xffc16146158ac2 0x20ee2bf883a8587 0x210a15ec3770579)) (q (w 0x66433f48438ac6 0xaee24a82ba8cff 0x2305c60b0001 0x182400046038c06) (w 0x1be30f806e8003 0x50a304c63d0285 0x190c0a1461f8c7e 0x5f6324817c8287))) (q (q (w 0xa2a31ec6850515 0x1a2c145463f8d0e 0xa2e346828a8c87 0xe52162c68f0589) (w 0x1aac1ca46498d52 0x1a1635f844e872b 0x150a227c6c1089d 0x1bec2a146878df2)) (q (w 0x1a3637f85428d17 0xb122a1c6fd0a85 0x1c3432442c58e32 0x1a1e38686868c93) (w 0x1a2a0bec6f302f9 0x1aec314468b8e06 0x1be336806e8c53 0x18f2304c7050c11))))) (q (q (q (q (w 0x1c1c301463d8e0a 0x187e383861e8c07 0x19c231fc7070c7d 0x1c0433b466d8e02) (w 0x19de38086848ce3 0x50a000c6e70001 0x1abc31241438dce 0x19ce35786728c4b)) (q (w 0x190a305c6af0c15 0x19ac31746438d5e 0x19ae147878e8c5f 0xaf2161c57d0585) (w 0x127c33f42bd8bf2 0x1a1608981b28cff 0x1a3e3c684ff0525 0xa4a354c11308c1))) (q (q (w 0xc8426a868f0822 0x15d41e683470f26 0x1aae362845c8d1f 0x16fc38a8619035d) (w 0x1abe2b281130972 0x1c8c35dc7cf0379 0x13840b285ce8d7f 0xd1415785570d83)) (q (w 0xf343c98575068e 0x54414f87dc8dcf 0x1812379c45d08be 0xd641ab831b0492) (w 0x1b0636085ca8df3 0x1dc223ec47d0c9d 0x1b2422e46fb909a 0x6bc29e86530dfb)))) (q (q (q (w 0x44c2b4849b0d5e 0x2541b746af8972 0x1c0633782288dff 0x1e0422e853d0b79) (w 0x2102381c5610d8a 0x9d2382c317062a 0x5743f0470785da 0x209a386c35d0b9e)) (q (w 0x17ba38cc1230252 0x6740a5478f8b52 0xba414547e18342 0x155c1b7485f85c2) (w 0x22d609388a290cb 0x22de32186df0999 0x10c245cc29f0665 0x163c3c748bb87da))) (q (q (w 0xeae1d588ba917b 0x179245dc12708ed 0x173a45fc1f907f6 0xf5c3e848c18566) (w 0x231609281be9187 0x1af2463c2050431 0xecc38146bb8d76 0x50c33448c98972)) (q (w 0x8620fdc1c303f6 0x28c3fa466983de 0x232e2d085c08feb 0x132a466c0fd118d) (w 0x192a31ec63d0db6 0x11820cdc19b0c12 0x7cc0dd464b8026 0x132e0a884ca919f)))))))) (q (q (q (q (q (q (q (w 0x231a468c16f0375 0xb423b48c78202 0x5c40b688a2805b 0xb6015802c82e3) (w 0x192a469c4f90a59 0xb74344464b822a 0x1172172c2e511ab 0x4409e48d78896)) (q (w 0x236e07e80b291b3 0x177a372c6e509ed 0x68c10c48dd8b4a 0x237e10280fd1166) (w 0x1b7e32186df0991 0x178a41bc83704e9 0x22d22f1c5e50a6e 0x14f42e245e58b06))) (q (q (w 0x1dd445348e188ba 0x4f2453c1a3033e 0x1134093845f10ba 0x694080821890bb) (w 0x22d415f847691c7 0x49c2c1844d0922 0x12a427c86a0916b 0x1912254c4f9114e)) (q (w 0x139c2ee48e583ee 0x254120836a91cf 0x12040c4814a91d3 0x135c2aa85ad090e) (w 0x10ba475c35d0b9e 0xab411e48ed85b6 0x1732477c3470692 0x1f5c1a448f18b5a)))) (q (q (q (w 0x155424147d7868e 0x23ce25384f90bd6 0x1e42f585550901 0x23ce25388f309f2) (w 0x22ca47ac7cf0dad 0xfb432148f78412 0xfb434448f987ee 0x5dc31848fb87ee)) (q (w 0xc7c1c1834682ef 0x1bfe12086fe91fb 0x52a47fc2c70611 0x10b2480c1a3033e) (w 0x9541494837906e 0x22ee2c188ba9207 0x16f235dc57f0d75 0x107c1b449058b3e))) (q (q (w 0x8fc142490784aa 0x62409842858fca 0x9fa484c4870902 0x9fa00cc2870032) (w 0x1f0c19a490b847e 0x62c284490d8862 0x22f645e8839121f 0x2222460c8c10fa5)) (q (w 0x1ebc2ee491183a6 0x1e6248ac4311227 0x166248bc4d507ae 0xecc30a49198b0e) (w 0x246e157823c8c2b 0xda248ec12d037d 0x614241491f882e 0x161c2ea8481030b))))) (q (q (q (q (w 0x248e16782649243 0xf8e1f3828f07c5 0x104c1f3c2f5088d 0x13a42ce87a0924b) (w 0x15c41a449278bee 0x24ae194855c9253 0x172a496c3cd0689 0x1bc4290492f899e)) (q (w 0x24ce1d284429263 0xce249ac53f0b89 0x13e445349378fe6 0xcc41848a78b1a) (w 0x24e6268852e9063 0x232249dc05501d1 0xbcc29148c98bfa 0xdb41668264927b))) (q (q (w 0x250627485e2927f 0x1c2e290870b086d 0x8ae2ff866f0455 0x1daa0c3c1870b8d) (w 0x1e4241466f9102 0x159c34a48818902 0x250e22884668d2b 0x251625284510c2d)) (q (w 0x15f43b64947896e 0x252e18f836e9293 0x1ea24a6c87908e9 0x22024a7c1eb07b6) (w 0x25462c484a508a2 0xb124a9c4ef0bb9 0x174c27782430586 0x1eec23942c38f36)))) (q (q (q (w 0x20462bd881092ab 0xd0a38bc7170a35 0x15f43d54957863e 0x256e2c3878e92b3) (w 0xe2c4aec2330685 0x174c3ff87bc92bf 0x258633d82728f7b 0x14ba4b1c3cd06b9)) (q (w 0x21e42ef4965860e 0x1134246845c92cf 0x25a61838446891b 0x841a3496b870a) (w 0x25be2b8896d8686 0x3ba3f5c7eb0361 0x11024b8c5f1031a 0xd124b9c307070a))) (q (q (w 0x6c211ac08f046a 0x16441b74975810e 0x58e0b1811a92ef 0xd224bcc1eb06b9) (w 0x108c2f8497b8466 0x64485497d89fe 0x16a40f485cc8033 0x1b2a485c4db0ae6)) (q (w 0xbec223447f88fe 0x260630c86ca92ff 0x260e1b682cd06dd 0x26162c5838306d9) (w 0x6c24c3c4b31231 0xce24c4c6f70c9a 0xe34455498b874a 0xab41a448ab8ada)))))) (q (q (q (q (q (w 0x97c2e84349868e 0x263e20e8984931b 0x26462c484a70b31 0xdb24c9c4a51051) (w 0x138201dc3690076 0xe0c01d4995855e 0x19824cbc58b063e 0xb4c28549998c52)) (q (w 0x266e2438481025e 0xdac16483250525 0xe2414387e506de 0x1f9601980390b16) (w 0x26762c583870b31 0xdba4cfc4cf08cd 0x110a4d0c4870072 0x137408d49a38212))) (q (q (w 0x15bc418828489bb 0x9742cc85490ae2 0x9762c480030956 0x1662142c0ff0885) (w 0x1e4c496855308c6 0x17ac48785ee8f27 0x25ea4d2c587121f 0x15d4461497b8aee)) (q (w 0x269e18f83811187 0x24ba4d4c4ff0be1 0x155c01d492f8ae6 0x26640de49ab8a9e) (w 0x22641ae40e181c2 0x266619183469133 0x138a478c4cf11e1 0x15cc43849ad82ce)))) (q (q (q (w 0x26be3f5833690e3 0x196a4a7c575129d 0x155c2e549b18d0e 0xa9415483431367) (w 0xc9401d49b58aea 0x26e610a85ce936f 0x121a4ddc21506b9 0x9642c589090fca)) (q (w 0xbdc29647e58956 0x26fe07e80ce937b 0xda24e0c23304fd 0x8cc4ab49c384ca) (w 0x2716192836c92af 0x58e235816308c9 0x271e2a585598ab2 0xd0a144c3070511))) (q (q (w 0x1e624e4c3cd0aea 0xa3c21449cb879a 0x5860b0811a8853 0x12024e6c1830a15) (w 0x4cc13849cf8b1a 0x1f72099c48f048e 0x1eca138c1f303ee 0x16743c347b3871a)) (q (w 0x27462b185f90766 0x57c4e9c0230235 0x172c2aa84670c2e 0x24524eac4cf0fb2) (w 0x18324ebc3b30b3a 0x18424ecc0830112 0xbfc14949db8766 0x52a4efc2f513bb))))) (q (q (q (q (w 0x173c2e581650392 0x278603a81a88393 0x247a4abc57712ad 0x205a48fc58f064a) (w 0x170240bc59d03ba 0x7ac2e649e383b6 0x1f424f2c5490aaa 0x27c46247d18796)) (q (w 0x279e322860b118b 0x14220aac1550b8d 0x6ba4f4c18d05ae 0x1e043f381db02aa) (w 0x27ae15c825082ab 0x27433088071151 0x18a454c5850c9e 0x117a063c067018e))) (q (q (w 0x1f2c1ac49ed8442 0x197c36984748f97 0x27c62c6886093df 0x19742ef49f389f2) (w 0x27de157823a93eb 0x17d62fa855706e5 0x18524fcc7ff08e9 0xfcc2ee46158bfa)) (q (w 0xecc22c49fb8b3a 0x27f6167826288b3 0x24624dec4ff1379 0x24824ffc571071e) (w 0xe442cc4a0189f2 0x1ff60e987fc9407 0x281615a816709c1 0x2512503c3d50b9d)))) (q (q (q (w 0x186436b4a09867e 0x283628081e29417 0x1122507c2c90891 0x2802508c3070716) (w 0xb2c2864a01894e 0x8ea509c52b0a5e 0xf4444c40238046 0x2fc05d84309133)) (q (w 0x1fa60f587e8817f 0x1ec05885b30ab9 0xad44d645b3839e 0x28562b687d2935b) (w 0x261247ec57111f9 0xe044ab4985863e 0x231e0d288c692af 0x2202479c58d11e5))) (q (q (w 0xc7c4c748818b12 0x257e2bb895e931f 0x17ba4dac2a71369 0x15cc4784a178b0e) (w 0x19ae1e2866a91e3 0x1aa245fc57f117d 0x16a446046a98ad2 0x205e2b288169183)) (q (w 0x27ea30ac37d0c29 0x158c30849fb8bf2 0x12a62c684a88c23 0x1ef245ec58f1179) (w 0x15bc4ea47bd8b02 0x28662b4868493ab 0xb0a42ec49110b9 0x16140df42c387fe))))))) (q (q (q (q (q (q (w 0x1f2e2be87ca9437 0xc36187828d0619 0xc3e24285510911 0x205a242c4910bc9) (w 0x15f44fd44898bf2 0x205e25689d48bcb 0xa2a161c2df0585 0x117a16fc3a70762)) (q (w 0x275622681130ad2 0x35241ec83d0e65 0x209a4fdc35d140a 0x5bc0e1806b005a) (w 0x6fc09d81b3035e 0x1f3c31d86190376 0x6ba0b7c1270b06 0x18640b7813b029e))) (q (q (w 0x4ea0b7c1270c76 0x12440b8817902ee 0x5c624281270b06 0x4c016806b0c15) (w 0x1df40d9845f037e 0x18cc31887e70d8a 0x44c2c1844d0ad2 0x6ca035c1270922)) (q (w 0x5be30c816f001a 0x8a42cf83170d19 0xa7c28a84cb0c16 0x1174379800f04d6) (w 0x9c0b786cb08be 0x1b6c035813d0276 0x15a432286090ce6 0x49c2488477116a)))) (q (q (q (w 0x44c0b8844d0b06 0xc74346406b890a 0x1c1434641718b4e 0x18f433685a10452) (w 0x1c020bbc29f0d12 0x5c434685ff062a 0x54403581770b4e 0x1174135829f0a2a)) (q (w 0x15a40b786cb08be 0x9c09d8485116a 0x49c2488477027a 0x19da0b8c44d0b06) (w 0x5e40e1864110fe 0x16f44a485dd02ae 0x1e0434386490e42 0x1b43b8869f100e))) (q (q (w 0xc4c2b1857f0132 0x55c0e188e480db 0x1e0439085bd1292 0x19020bbc69f100e) (w 0x1bdc38485bd02ae 0x9ae2bf81c303ee 0x9ac2f086870e35 0x5dc1aa8247089e)) (q (w 0x27c302860b0c1a 0x2e4055426b8afe 0x13242778643072a 0x70c0fb86090db6) (w 0x16f44a485dd02ae 0x5dc3c087210c4a 0x1dc434f8807105e 0x158c2bf806d04d6))))) (q (q (q (q (w 0x8841bc876f0626 0x1bda036c21d0446 0x26430680ab889e 0xd541ac8249048e) (w 0xcd205cc57f0ba6 0x1c2434885c100da 0x158c11082230172 0x13da036c31306f2)) (q (w 0x191c374844f0972 0x70c0fb81570a86 0x16f42e08243048e 0x1c4c1aa89490bba) (w 0x1a443f985d30f36 0x158c2bf806d0662 0xcc2036c31306f2 0x13ec44040b9905a))) (q (q (w 0x1b24099845e82ef 0x1a4434b87ff0d02 0x11341bc83130d2a 0xabc1ae41338ace) (w 0xabe3be8a1a84d7 0x119c18ec2ad0045 0xcdc4ec82de8997 0x117a28ac56b0d2a)) (q (w 0x169e2b481b31302 0x61a312c1c30375 0x11ca31ec2ed0972 0xf544fd4473848e) (w 0x1ab4201467383d6 0x12ec22d44038c7e 0x1ab62a08535043e 0x161424788f5037d)))) (q (q (q (w 0xa2c1d683308dd3 0x6fa379c60d0456 0x1e5419847018132 0x1dbe3c087c10776) (w 0x1d661fd83f50eb1 0x1d643a483f30e95 0x10040fc880c8e93 0x3dc3a2474b813a)) (q (w 0x3d439347298e52 0x110a393c72901e6 0x14ec4a94729941e 0x54445b453b8a7e) (w 0xdaa3a2c51b0a42 0x6e23acc031006a 0x17723cac1f9013a 0x942416c5a307fa))) (q (q (w 0xffc3ee487f8cf2 0xa6421848b587fa 0x162c3d84299886a 0x239616d852e916f) (w 0x1cd44a9c3830e6d 0x18762ff861c941f 0x148250dc5871071 0x16243b24a1d85da)) (q (w 0x90c1364a1f8b0e 0xe5c1494a2185ba 0x289608282189447 0x7bc102864f0e61) (w 0x27d64fa81ba944f 0x28a609584f503ee 0x2182135c2ad04d5 0xbc43994a0d941a)))))) (q (q (q (q (q (w 0x59406a42f18e7e 0x57410c4a2b82ce 0xfac344416582ca 0x8744204a2d87e2) (w 0x18560898614945f 0x7462aa855b03a1 0x502518c4a30905 0x19c41284a338226)) (q (w 0xfcc03646718d12 0x49c0dd406d8b3a 0x1e2e2ce878a946b 0x28de30b89d308cd) (w 0x162c4cb831f1385 0x28e626087dc9387 0x1aa51dc5870bd9 0x28d40d781f302ae))) (q (q (w 0x1ffc3be87e70af6 0x18cc362845d0c62 0x28f6248844d0226 0x4ea23fc47f08b9) (w 0x20740d74a3f947a 0x29062b481130282 0x21fa521c58d0bd9 0x274c232487f8c1a)) (q (w 0x291e04c8358948b 0x1ce01080730011 0x29261c3839104c5 0x49c0898569147d) (w 0x8844ea4a3f8922 0x19be123866e9497 0x6ea025c61d0095 0x1ffc337461d8f9e)))) (q (q (q (w 0x13b43ee466f8ba6 0x4ce24b8132949b 0x293e42886cd1145 0x1234035c80100d5) (w 0x1abc0ed81d70226 0x10b2528c5650972 0xbb41bd8a5387e6 0x16f4352869494ab)) (q (w 0x15ec41988108d4b 0x150436884729067 0x15ec40888330e3a 0x6ba368c24709d2) (w 0x11e252bc1130ad2 0xdc1324a5991ea 0x296e00f811a806f 0x29761fb84f30bb9))) (q (q (w 0x117a304c6090db5 0x181208ac115044e 0x16fa36dc641024a 0x190252fc5a103ae) (w 0x16744084a6189e2 0x14840a8851a94c7 0xa8e151851a94cb 0x25e23b7c3130edd)) (q (w 0x14f423a4a6787aa 0x29ae274881114d3 0x4f2536c09f0c09 0x5be089844d02de) (w 0x18123dfc2210f7d 0x27c3064a6f8112 0x29ce4f5835494e3 0x1772017c02f0279))))) (q (q (q (q (w 0x63c10c4a758b36 0x29e605780e894ef 0x50e0ef81430ccd 0x199e46f81e71165) (w 0x210611182431081 0x23620e3c1c70ded 0x440a048d9801a 0xafc28d4011801a)) (q (w 0x64432042b98572 0xafc2d1828a8323 0x1e2246fc5e30bc2 0x53c09d4789821e) (w 0x273a53dc1b703be 0x273e25184f908a2 0x29f60cb81930c81 0x29fe1dd83ad0d11))) (q (q (w 0x4f20c8c1950321 0x19040c8816d0096 0x75c0d7416d8c0a 0x1c640b6813a832b) (w 0xcdc14e822a8e33 0x15cc3d4429d866a 0x5b2540c74103c6 0x21020b6c14f0c4a)) (q (w 0xba312c21d0492 0x9409e4027804e 0x9e013835b0056 0x6b2017c01b02c1) (w 0x11e20b0c10f03b2 0x2a0e0938a350bb6 0x6f409385d90155 0x5b442840ab837e)))) (q (q (q (w 0x13e4518416d8226 0x11e22ecc58d08a2 0x15542324a31824e 0x16342828838950b) (w 0x2a262518464950f 0x46a545c0990379 0x11445444a8d89b6 0x4d446781909513)) (q (w 0x1bda09ac6050096 0x40c39841918b42 0x7c420148cf8e72 0xd6a201c2710fba) (w 0x134c2344a8f8482 0x2a4e226845c9523 0x72454ac3d10525 0x20e43c785050a06))) (q (q (w 0xd6a54bc5a90b1a 0x8244b8435b8492 0x21ce16d887292e3 0xd6a54cc0870e5d) (w 0x12e4230435b813e 0x17e02a805e9537 0x1e3c43082d3084d 0x2a7617980f890c3)) (q (w 0x192254fc15f06b9 0x13b429046498b3e 0x2a8e25b845c9543 0x209a517c223145d) (w 0x1432413c0830112 0x10241494aa585ee 0x2aa64808218954f 0x11e2555c6d50905))))))))) (q (q (q (q (q (q (q (q (w 0x112c3c14aad90f2 0x2abe27e84828f07 0x1dc2547c5d3151d 0x1bea558c09d07ea) (w 0x52a37dc09d0802 0xecc0364ab389b6 0x119c01089f680db 0x12fc51c402188d6)) (q (w 0x28e61e9829293ef 0x1fc41984ab58786 0x2ade1028a168fe3 0x2886161867b1441) (w 0xcda0bac1750bbd 0x8ec4224ab9801e 0x2af61ea82849577 0xf8247bc8f7040d))) (q (q (w 0x8843f84abf872e 0x15142a8846a8fe3 0x228e4b388a29583 0x13224b3c4e70f41) (w 0x1a743b546098c12 0x144c421469d85da 0xecc189859d0bca 0x1f043cd86b3085a)) (q (w 0xecc18983350d22 0x251e10d89468a27 0x1dac4aac53d12a9 0x13a41f986d1048e) (w 0x10d402280f88ed7 0x1f0434086b30e0e 0x276430683370d2e 0xe9c16f88410c5e)))) (q (q (q (w 0x15ac18983b50762 0x144a022c24305da 0x15ac4d742df87e6 0x2106539842c8a27) (w 0x10b2408c94d1021 0x11223e1c3350f86 0xc04297494d8606 0x25a61c88968935f)) (q (w 0x1b2142c4150509 0xef4397406d8bf2 0x239625b88e494e7 0x5614e8015066d) (w 0x15ac3f387c10366 0x2b0e1d38624853b 0xcd23c8c7910ee1 0x93c31b49339266))) (q (q (w 0x2a142e5412d825a 0x2a162b984d90462 0x70c562c1530285 0x2b26124826c958f) (w 0x29523d6c7ad0859 0x174c3598277008a 0x146a022c6910f82 0xd5213bc2c30dd6)) (q (w 0x13a4123883312aa 0x2b2428a49558afa 0x1a7c35187c10d02 0x113a351c2210626) (w 0x88c1108ac98c1a 0x2b2e2b585131312 0x2a5c54383c10391 0x81a543c5a90f1e))))) (q (q (q (q (w 0x2b44954a978846 0x136c54b40ad80f6 0x7942e785cd03da 0x7b4542492b8b52) (w 0x256c20d84230526 0x161c2b6892b0412 0x1dae2fd876a9257 0x5c2473c8e71101)) (q (w 0x19341138a858ffe 0x113451e81b30b4e 0x1e2254bc56b0226 0x1de41ac47898222) (w 0x5c447a81348ef3 0x44c51f8a3d027a 0x27c0964acd824e 0x1ffc5418354825b))) (q (q (w 0x2a0e2be877d0ba6 0x15ac08982210fdd 0x2b460f58a06959f 0x168c2e986251055) (w 0x6c42898acb0c9a 0x144e2be856b0626 0x20ac19a8ac3066d 0x193432a85d30fe6)) (q (w 0x71c3c44ac38626 0x71e34d86910f9e 0x18942a1880706a9 0xcdc0ef83a70b4a) (w 0x19940e38857066a 0x44430685ff089e 0x144c56181b302a6 0x15f42b58099013e)))) (q (q (q (w 0x54e1898acf07e6 0x18640d88ac50365 0xed40f981f70d4e 0x54c3d587910ee2) (w 0x54e1f9857d0ad6 0x6cc0888ac9038d 0x71e34d86190362 0x12dc39f85fb0571)) (q (w 0x7ac1ae867111d6 0x1cbc1d283a70762 0x20ac42b83350482 0x19542e986f10fe6) (w 0x15ac189864d0ca6 0x71c00a41df8e7a 0x27c0ef86850366 0x15f42b583130132))) (q (q (w 0x1ccc25585990f4e 0x5639e85890ada 0x43410d855508d5 0x6cc19b85cf0e76) (w 0x18643e081eb0d0a 0xed4353869f0e5e 0x543d58771074a 0xfcc2be856b0626)) (q (w 0x1ccc25585990f4e 0x5639e85890ada 0xadc0f688eb13f5 0x77e39e824110fe) (w 0x23ac1d087a50525 0x27ec06785cf0fd2 0x2a8c4f242b983d6 0x7b412b84870896)))))) (q (q (q (q (q (w 0x6bc0b6811f0572 0x1f3c31d86190d8a 0x77c1aa86a70d3e 0x1ccc39e84550226) (w 0x1cc407e809f03d6 0x1d5c075416d813a 0xf2426d82d3015a 0x7ac2e785cd03da)) (q (w 0x7b438640eb81fa 0xadc10c818903bf 0x90443f81ef10f6 0x1a7c38d882b0bce) (w 0x139c075859b0d0e 0x1cec227895108a2 0x1cc44ec80fd02da 0xcac04a809d013e))) (q (q (w 0x15f42b58313069e 0x16643d383f30722 0x16242b687330956 0x20c044807f0e7a) (w 0x121a1d0ca9903d6 0xae422581ed04ae 0x77a289c45508ba 0x254443d81830f4a)) (q (w 0x6bc0ab85130e76 0x3f43c486410432 0x1f3c30c86c50c0a 0x1a7c08f81250e62) (w 0x7cc0fc81f70d4e 0x1e443b8877903de 0x20c54c81eb0742 0xfcc00a807f0112)))) (q (q (q (w 0x12ac2cc87a70722 0x15b4189832b0e66 0x1cf42c4857d0ad6 0xd6c0228514802b) (w 0xbb43cf8a210d46 0x1cec39f82210bf6 0xe4c2cc84a5094e 0xd3c195842b07e6)) (q (w 0x99c2c4857d0626 0x141c2cb8482808b 0x52c149817f0e52 0x15542d585ad056a) (w 0xf545038a2b01aa 0x11439c810914ce 0x1fc0418a9903d6 0x5439e85890ada))) (q (q (w 0x141c0bf8482808b 0x16ac2d682930296 0x299c50384db09b2 0x12942c4856d0212) (w 0xadc14941df88a2 0xd7451785ab09b2 0xcdc1d283af0b9e 0x1cec2b581c7066a)) (q (w 0x494124863686b7 0x7140fb86468493 0x6f405581b102c2 0x1a443e7861900de) (w 0xc4c19a87ab0d36 0x18da037c57d0ad6 0x120c240811f0482 0x52c28382928157))))) (q (q (q (q (w 0x16ac2d684db09b2 0x1bc1d285cf06ba 0x15b40ef872f06b6 0x114405582490afa) (w 0x1624567873b094a 0x21ea037c3130e7a 0x6c40c4864d151e 0x2ac03781d303c6)) (q (w 0x12942c4857d0ad6 0xc4c567873b08a2 0xb1c222406f8e7a 0x242452480ab859a) (w 0x11ac26d811b0006 0xcdc1d2821b0c2e 0x27c0e388cf066a 0x16640378099013a))) (q (q (w 0x1cec39c84a508a2 0x540228acf02a6 0x16d4189873d0b12 0x562be856b0ada) (w 0x46c056801b0195 0x185c23585c909b6 0x220a00dc3c90ada 0x13a42fd8219031e)) (q (w 0x21c426d873f0eae 0x6c2aa844b13ca 0x7ac10d822b053e 0x6e07e873b0f8a) (w 0x7cc3c48a7b035d 0x1f3c31d8619146a 0x1be2fd873e808b 0xa5c2a7842d10e2)))) (q (q (q (w 0xe94198822b0036 0x15ac189834f0656 0xfcc39d81eb0afa 0x1cfc2fd8a6a8037) (w 0x1b5c391801b102e 0x1cc4022869b0d7a 0x16d41f98779013a 0x2a64043807f024e)) (q (w 0x15ac2be8acd0e76 0x4b404485ff0cca 0x1ce200dc0830626 0x1f1400d87a71016) (w 0x20c54c8acd03d6 0x15f42b5856d0112 0x2ae200dc313025a 0x4f432a81350fe6))) (q (q (w 0x7cc3c481b30276 0xa7432d8633146a 0x2b654b81270ad6 0x1e9c39c88cf1265) (w 0xfa41f984010f82 0x26438087790cb6 0x15f42b5801b015a 0x6e0938313025a)) (q (w 0x299c27484cf0e7d 0x1b5c415873908f2 0x17fc33280450d4e 0x16d404380891532) (w 0x264096857d0ad6 0x292c39d81270c6e 0xc4c1238a830d86 0x233c2cb8728808b))))))) (q (q (q (q (q (q (w 0x1dac23582930e72 0x136439f85550b56 0x86c3ed88170b9e 0xcdc0e9810d074a) (w 0x1140d881b3066a 0x1a443618a4b0e76 0x91c54186570c9a 0xc4c00a81270036)) (q (w 0x562be856b0ada 0x1e4200dc2ef113d 0x1cec0f783e902da 0x25442f688390b32) (w 0xcac39e85030956 0x1fc2c3856b0626 0x1ea40f680830112 0x2a640f58a070e72))) (q (q (w 0x161439985a90ada 0x1b0c31d8a84808b 0x1134089845d0d96 0x242c3ba8860815b) (w 0x161c3e2873b1256 0x1ea41e485a9140e 0x4d6399856d03d6 0x2242b580ad0089)) (q (w 0x15b40f587d3096e 0x1161a78a99026a 0x8141f488a90e61 0x16a42f6883903de) (w 0x5b6485877482a7 0x140c25a81c58bde 0x16640a9852505a6 0x7b402282670726)))) (q (q (q (w 0x7ac3e987a9140e 0x15b41a7832b1532 0x1ea2022c5870b52 0xe9439781df83d6) (w 0xa5e2b5833510ae 0x11440e68a230f51 0x1cec08681d30a06 0x6cc0d885ed0f1e)) (q (w 0x1f3c30c8a270d0a 0x16643d382970d36 0x15ac2b683130956 0x73639985870b52) (w 0x279c438816b0a11 0x43c08881d305a6 0x17b43c781c30e76 0x1c0434281b30362))) (q (q (w 0x1f3c30c8a27146a 0x1cf409385850b52 0x12c433184e08387 0x8340f48215141a) (w 0x1e9c3d485cb1232 0xcd414b83a50e72 0xc4c0e681c30d36 0x161c2d4856b0ada)) (q (w 0x10e41c941cd8e66 0x129428285991502 0x1a9c1aa42978b0e 0xa5c39e81c3048e) (w 0x242c3ba878f07d2 0x16140a98acf0e76 0x16d4189834f0656 0x99c2c3856b0ada))))) (q (q (q (q (w 0x543a18045039a 0x17b4169878e802b 0x1fb442b40458b52 0x1bea0a9c56b010e) (w 0x24220e1c57d03f2 0x68c297429793fa 0x185c233827b13a6 0x15b4267833788a2)) (q (w 0x29d42e7435b8956 0x256440383a50e42 0x8a1d0c57d0ee2 0x205c4a2846707a2) (w 0x280a1d7c451099e 0x7a44e944398956 0x1116438861708ce 0x15b456844e1899e))) (q (q (w 0x145627388808a27 0x11ca292c4b11405 0x15ac34344738b02 0x1e9427d830e8a87) (w 0xae424d81ed0e7e 0x2732187c48b0e76 0x21ec4a8835b0f4a 0x1cc407e8219061e)) (q (w 0x49c0f781f90e7a 0xc4c3bc8791023e 0xd3c19585990726 0xfcc2be85d50856) (w 0x15b454c81eb00fe 0x8fc141411f8916 0x4c417b80030066 0xf7403c817f0e7e)))) (q (q (q (w 0xae4187849b03da 0x15b42cc842b0e76 0x22ba019c1eb0916 0x139c2cd85fb0d16) (w 0x254407584a1089e 0x1cf4019845508a2 0x10ac2cc839304ce 0x1b6407e848b0ada)) (q (w 0x240413d852e8067 0x133c47889e50c2e 0x124424a873b0e7e 0x27c39889d90066) (w 0x7ac08f8095013a 0xe4c189807f1532 0x10ac1a7832b0b32 0x15b42b583f30afa))) (q (q (w 0xe9447540338916 0x20ac19a81eb0482 0x1cfc2e987f30e5e 0x126c326865502a6) (w 0x15ac18986850226 0x54019848b0ada 0x17742cd80ea823f 0xa7442b871b0e5e)) (q (w 0x25404f8099038e 0x15f4189834f0656 0x1cec228856b07e6 0x70c39884e70e7a) (w 0xed40f5872e81d7 0x17ec07587ab0742 0x25441ad84e70e7e 0x99c39e811f0e76)))))) (q (q (q (q (q (w 0xd3c19585990726 0x15ac1f9857d0856 0x54019848b0ada 0x18643c481b281d7) (w 0xcd451a869b03e6 0x205c14e83a50cb6 0x1cec3bc873f0132 0x12440938495025a)) (q (w 0x99c189803301d6 0xd3c19585990726 0x54245856d0856 0xce2b583f30afa) (w 0x1cf439f88a71379 0x1ea4248849b03da 0x73454c81eb026a 0x122c2b6834f0e86))) (q (q (w 0x1dd2075c267002a 0xcc075411f89ae 0xd3c19585990726 0x10ac00a848b0ada) (w 0x1cec1d7873e8067 0x1cf4133849d093e 0x122c2b687a70e72 0x15b401985990656)) (q (w 0x1e9a075c0150916 0xcc2cc80eb092e 0xce00a848b0ada 0x1244075c5890e79) (w 0x1cfa098c033002a 0x1cec24a813589c2 0x15442a7848b0ada 0x15b409a873a82a7)))) (q (q (q (w 0x3aa09ac5510a9e 0x4c4019801502a6 0xce0af811a802b 0x3ae4f9811f0fa5) (w 0x864098c6ef1201 0x27c092877882ff 0x1194546846a838f 0x47c29541cd8ae6)) (q (w 0x47e45384f913e6 0x19e213dc039090d 0xbdc297428393b2 0x16ac48082310526) (w 0x15cc4cf429d88ca 0x23c42aa829c8573 0xa76267857310e2 0x10b217bc50513e1))) (q (q (w 0x4540b8430f8d66 0x197c36286010da6 0x44c22685670cb6 0x1ffc3cd8a6a86b7) (w 0xebe55584868743 0x78c0f4877505ed 0xa76257829c85ef 0x128629989ef037d)) (q (w 0x173a270c7571551 0x13f40a543c98792 0x135c2aa85ad1102 0x52e26b814a8bdb) (w 0x2a4a312c35b1469 0x56c29746578922 0x132c25683368ccb 0x12b422889451052))))) (q (q (q (q (w 0x153c2a88444866f 0x111625684cf0ae6 0x132e51b866508cd 0x56e51b815b08cd) (w 0x185c233826b0045 0x133c2b688710aaa 0x128c4a14023895a 0x15542cd88e68947)) (q (w 0x19c62488a968ccb 0x9a21cc5890871 0x2aca013c6330d3e 0xf742e546858b5a) (w 0x254439e43dd89b2 0x28da343c4e709d2 0x2502345c5cb0aaa 0x242232eca350cba))) (q (q (w 0xaa436046a38482 0x173c342835c8db3 0x1604456468583ca 0x1b6636c85ca8ddf) (w 0xc37dc23b0399 0x136c54f86588ed7 0x57e0af846c89b7 0x1c1a32cc0410fed)) (q (w 0x13ac52646398c72 0x1e7e08781ae8f23 0xca23e9c39d0165 0x92203ec07d073e) (w 0x15b44604249813e 0xe7e2b789928653 0x20b23f4c49113a9 0x126435647ed8afa)))) (q (q (q (w 0x1c062c287008d5b 0x298a405c5851515 0x15bc292482b8bee 0xf762b983dc8a4b) (w 0x1e2a416c56513c5 0xe0c4e1478b8af6 0x227e24e8a4a90ff 0x28d2454c5fb14a9)) (q (w 0x160c51848ad8b06 0x4562b38114915f 0x297234cc5650d31 0x158454d48e78af6) (w 0x21d62b0887491e3 0x1a122f6c4a70bd9 0x158c4ed46858ae6 0x5562b281549217))) (q (q (w 0x19ba3a5c57d0e95 0x15fc514466f8b02 0x1dbe2b1876e9257 0x12821d0c57b0741) (w 0x17e44eb44a18b06 0x250609588d09267 0x29aa4a1c491149d 0x81433349598af6)) (q (w 0x1b4624986d08ccf 0x1a72056c4910159 0x124c4aa469d86f6 0x1de62c2877892ab) (w 0x71a4c9c58d150d 0x44c0b841c78b0a 0x18f62fe863c82e3 0x279a32ec57f0cb9)))))))) (q (q (q (q (q (q (q (w 0x1c14379499f8b0a 0x1e2e2fb878a8de7 0x28f2099c2210265 0x12441ad49c38ad2) (w 0x25062c1894086b7 0x18f2056c5690159 0x158c379463d8ac2 0x27362b684388de7)) (q (w 0x1d8e24f84970ec5 0x173c1ae85ad0295 0x1f1448c414b83ca 0x86c4c541e58e86) (w 0x16642a78ac10b9e 0x198c553498b8ada 0xf5407f8abd0e52 0x4340e9898a81ff))) (q (q (w 0x1f9c3e081b30362 0x1b2408a817087ab 0x193432987ff0c02 0x45650c8491089a) (w 0x18040b8498b8e7a 0x262c0f249d38ffe 0xde41bb8739139a 0x1ccc2b6801506ea)) (q (w 0x22ba0f2c01506f2 0x196c36781bf06a2 0x13a41ea898b824e 0x1f142928153026a) (w 0x273439e86710e76 0x1ce418987330ad6 0x541ba837906ee 0x193a0a9c1e50afa)))) (q (q (q (w 0xd4423b41e583f2 0x160432d86cf0372 0xf5630e869a8373 0x6ca4eac8f508ed) (w 0x10441f349d78222 0x278e1bb873893b7 0x18e40a049e5802a 0x18e627388828283)) (q (w 0x114425285031241 0x91c27488ae9107 0x12440fc86249243 0x273407f873d0e62) (w 0x1ccc39d8a990afa 0xdd44f281530e86 0x144a07fc01506f2 0x279407f8a990b52))) (q (q (w 0x153c28940ff82a6 0xde454c87330a4a 0x544f280ff02a6 0x3fe30e86a6802b) (w 0x24620a9c6f10cbd 0x102422145138ada 0x15242e7461d8782 0x1e8c2cc46a78aaa)) (q (w 0x1f9c50c49e58ada 0x173c38d866493cf 0x28241c949ef93ce 0x27c64c884cf102e) (w 0x205c4f887b3066d 0xcde2528589099e 0xc8e04683230fc5 0x1ea23f1c3db12f1))))) (q (q (q (q (w 0x7c1a249f185ee 0x1c3211cc239103e 0xa4a386c219033a 0x35240fc3c507ae) (w 0x3ba4f9c04f011e 0xf0454a49fd80ae 0x3bc16480669407 0x17b42e74a0780ae)) (q (w 0x2886173851a9413 0xff418c85a30729 0xa2c25d8a20872b 0x76432245a38fda) (w 0x1ab43444a2383aa 0x1ab61ac86f90632 0x28a62e983f30586 0x1eca434c08d10d1))) (q (q (w 0x12ac4114a358b12 0x198c1494a3d8b12 0x27c4022881e9493 0x26d41494a4b944e) (w 0x1874526c7290892 0xf342158731119e 0x196c3a181e5149f 0xe7c39d89e713e2)) (q (w 0x1cd42ba838d079a 0x183446f41e5802a 0x174c10f822506aa 0x1cec326849d0b4e) (w 0x139c3c489510366 0x14c429e85a5038e 0x17843bb85e31016 0x87e1bd83f30b0a)))) (q (q (q (w 0x4342e7833f08d5 0x14c40d881b303a6 0xe7c33284e70bba 0x1cec22884a512a2) (w 0x169a1aac5751432 0xd645148541044a 0x19342e9837b07e6 0x18122d2c6530d92)) (q (w 0x214c4338a7d008e 0x169404f8099036e 0x7cc32986010b0a 0x22022d2c49d0226) (w 0x12dc27e845d0896 0x15a44f785cb03c6 0x14b22eec4a70226 0xb6c27d8725034a))) (q (q (w 0x10b4397829301ee 0xf6c1e283d70862 0x129c33285dd074a 0xdec24e85a50e7e) (w 0x194c3648a3d0e66 0x15d41aa86550d72 0x161400a873507e6 0x22a415187448863)) (q (w 0x1fb4176849f0586 0x254419b84e70e7e 0xdec2da834f0e76 0x1bc43268a3d0e66) (w 0xd5432a86b90ca6 0x79439c83f30aea 0xa8e2c280150e6a 0xa8c3be8431043d)))))) (q (q (q (q (q (w 0xfcc2c283550c9a 0x28f439981e50e72 0x87e00a87350aea 0x12dc151c4db0d15) (w 0x127c454851b074a 0xcdc273873f05da 0x1cec22884a512a2 0x186437886b91432)) (q (w 0x87c391871f0e42 0x15d41a78a3d0e66 0x79439c80150e6a 0x140c40f81c8843f) (w 0x256c50d87310412 0x1cd42ba83e907ea 0x1aca104c5a9002a 0x220c216873b13ce))) (q (q (w 0xf5c39f829305da 0xbdc07583a5078a 0x1ccc1bd820913e2 0x1ce410f8743147a) (w 0x5439a857503ca 0x79611b829281d7 0x1f2c37c82bf0dc9 0x1dda10fc57d06ae)) (q (w 0x87c3e5835902f2 0x43c4cf41798afa 0xe341cf86e6843f 0x10c62be880c86ab) (w 0x5e62e9879b02f1 0xf6c0f58a090fc5 0x26441aa44db8ada 0x47a1aac56d071a)))) (q (q (q (w 0xa3c213411f894e 0x188404545a5851a 0x130c530408b8bfe 0x29f417385230a42) (w 0xc6c52342e78d12 0x10d41d588d48987 0x129433242998532 0x3f40f585cf13f6)) (q (w 0xb9a1d5c57507b6 0x1a1c3f685e303e6 0x1bc452b82e78e76 0x22a435e86b70c32) (w 0x127c1f980bb017a 0x295c2788a228a43 0x1bc4173849f0b46 0x10d435e86b70c32))) (q (q (w 0x183430586050a42 0x21424f82ed07e6 0x27c09282ae85cf 0x1cc41d5872f05ce) (w 0x1e6c16184c30e96 0x1cfc1f9857d0ba6 0x1fc39a83550e72 0x1a1c28d42af802a)) (q (w 0x7ac3f189fb096e 0xe9407880bd0e5e 0x1ac437588a9086a 0x1d0c1f9849f055e) (w 0x1cd41aa873905da 0x3ac39f807f002a 0xb0e51e8732855f 0x5439a8575055e))))) (q (q (q (q (w 0xe54172842c855f 0x295c32a87b90d72 0xfcc05e80b70176 0x295c2378a22816f) (w 0x2dc14c86bd0c32 0x5e404f860b0c0a 0x2141f9857d0efa 0x2fc52b409f8102)) (q (w 0x1cec04f864d0d62 0xe3c26d872f066e 0xabc28789910f46 0xfcc2ba8471069e) (w 0x5439a83550e72 0x27e3a180eb00fe 0x1ce404f837b0585 0x15d4075807f06aa))) (q (q (w 0x292a04fc0150e6a 0x163400a87350aea 0x2dc1d287ac816f 0x82439f82ed13e2) (w 0x3ac03f83550e72 0x15d404f8a3d0e66 0x27c08f80150e6a 0x104420381e4816f)) (q (w 0x264c347892d0dce 0x12ac28940bb8aea 0x2ec39c837b0e66 0x1cd404f80b706ea) (w 0x27e00a80eb00fe 0xd742d684d709c1 0x21430540b78b9e 0x8f44e440818102)))) (q (q (q (w 0x2060408a228177 0xb0a05ec5730945 0x6e205fc37b0aea 0x295c3f3898b0bae) (w 0x3ae0938491089a 0x18044c5851710a1 0x49c24a86530fce 0x285425b80ac823f)) (q (w 0x295c50c81d3010a 0x253c3e2872f023e 0x1cfc3a185810a26 0xdec03783750e7a) (w 0x754035411f817e 0xf6c25b872f0cae 0x53c0e985cf0b9a 0x4d42b48a3f01d6))) (q (q (w 0x153c3a1873d1042 0x15d441185790aa2 0x47c28784b31232 0x1ccc05f83750aea) (w 0x144423f406b86f6 0x113408985691286 0x1214400848c817f 0xf14190834281d7)) (q (w 0x2140b8411f8aea 0x1f9c30086d31432 0xa4a0a7c65b0cbe 0x2140b04179878a) (w 0x13dc37186030c3e 0xa429f85e702f6 0x38c1ab83590582 0x1f9c31488070e46))))))) (q (q (q (q (q (q (w 0x19843e780a70152 0x27432780e10cb6 0xbbc3a6402983f2 0x49c33740858e5a) (w 0xfcc0798028814f 0x3a421280ee8053 0x283202ac055140e 0x1572070c1e90eea)) (q (w 0x109c45940e38642 0x1ea426b83c50eea 0x161c2ba80e1142a 0x1dd426b8a1481d3) (w 0x1140b0c58701c2 0x161c215834f01d2 0x5ee25889fe81d3 0x6e604e877b0f45))) (q (q (w 0x27439e877b0e65 0x1b040bd81d58e62 0xfa42d283c513e2 0x15d41a7895b10c2) (w 0x8262c385a90856 0x1ae421781b90109 0x1c9c398864f0cc2 0x12d4289821100ca)) (q (w 0x59c0ae816d002a 0x1dd410181e3142a 0xbcc395408583de 0x24a410d845b0ebe) (w 0xc442a0855d13c2 0x1ae41ac842f0a6a 0x196c33086c5100e 0x1cc42c2809d0c9e)))) (q (q (q (w 0x122c10880650e4e 0x114c042838f13fe 0x5b40ff85a90aea 0x28540b3815d096e) (w 0x7bc3ba820303c6 0x10ba042c94f0b0e 0x1920dcc72705e2 0x198435c81b90422)) (q (w 0x28f439881ef0c9e 0x59c0ae83a5010a 0xb243ba81e3142a 0xf141a7842705aa) (w 0x15d42d4894f0392 0x19621582090406 0x140c16b82cb0109 0xa4c1d280651436))) (q (q (w 0x15d42d481c9078a 0x82410181e30652 0x1941fa873080cb 0xa4a032c06b01d2) (w 0x8144ad897d0836 0x3aa042c065122e 0x1cfc39d85690226 0x1e6425b89f10e7a)) (q (w 0x16a451d84e70aea 0x3ae26c829281d3 0x161c022879901d2 0x207c102895b0836) (w 0x2141028587008a 0x246c1a1406580ca 0x2162ba85cb12de 0x1cbc39d814f0f29))))) (q (q (q (q (w 0x3a639881270e86 0x236450c41b98e7a 0x195c365863b0c32 0x15a42488113015a) (w 0xa439740ad824e 0x3a42c287430e62 0x3a6056873a8053 0x25e40e4c4b70e7a)) (q (w 0x143c01483db09b6 0x80e25988228053 0x1114411833703a9 0xd3c3a48029095a) (w 0x10c30240298aea 0x5440f986410336 0x4f438088c508de 0x12440a780ad0376))) (q (q (w 0x161409389c3147e 0x12dc46b40438226 0x194c29588810d92 0x78c10981af09fa) (w 0x546253856903a6 0x10bc22586ab0d65 0x13ec07b82ef1102 0xf1447182930e4a)) (q (w 0x135c2e78757074a 0x15d425b85ed09aa 0x5dc14940f7894e 0x17341e283d70aaa) (w 0x12740a880f706ba 0x1cf4253858913ca 0xfcc2b481130086 0x543a1872f0e76)))) (q (q (q (w 0x2da021c50f0aea 0x10c1ed80fd03d6 0xb2c14940438aea 0x21c4109852f0a56) (w 0x166419f84650aaa 0x12b422283c507ae 0x2de2ba8817099e 0xa605b80430051)) (q (w 0x295a021c06500d6 0x219a035c0ad1222 0x21205bc48f0d9a 0x2162a785530b26) (w 0x49c0568519017d 0x6fc2a089d4817f 0x1943a140f78c6e 0x246a021c04300de))) (q (q (w 0x27244b682151422 0x153c2a985cb0b9e 0x1aa2032c3cd0aea 0xc0c149406f8436) (w 0x1124394866b02a3 0x5de1e682151422 0xd2a0eac5570685 0x123a104c46d14b6)) (q (w 0x8144be4299824e 0x15d44b680ba855f 0x150423940bb879a 0x242160c4e70dde) (w 0x10c39c42c380e2 0xb9646d80d28087 0x1354173c5570175 0x15d40bb89630b9e)))))) (q (q (q (q (q (w 0x8542244177879a 0xc862e786d905e3 0xd0c4da82f104d5 0x5dc19085570176) (w 0xe340bbc3cd0aea 0x272219bc04305e3 0x26d4173434b8aae 0xb9e1e685750db2)) (q (w 0x22aa1aac54f0f65 0xe341e685750f26 0x7e4250847c86b3 0x1d0c2748127013a) (w 0x246409a873d149e 0x153c2e781d3071a 0x11542ba83cd0f66 0xe341ac807f073e))) (q (q (w 0x16ac458811e826b 0x118c1a5411f8aea 0xf342ba89630b9e 0xd6410a8a4c86b3) (w 0xe341e68135023e 0x3ac4d989c8826b 0xe561e6857503ca 0xcda1d5c3dd0525)) (q (w 0xd5209ac043026a 0xf342ba85cf06b2 0x12543a64337871a 0x24bc1aac7630e9e) (w 0x28d43d9854f010a 0x10c1e681350916 0x230c03286c0810b 0xf342ba854f0aa6)))) (q (q (q (w 0x9f41a54065871a 0x15d433184490d82 0x16a40dc4135879a 0xf3419081090206) (w 0x80c4118135139a 0x2141c6857500ca 0x154c29240658086 0xf34042806512be)) (q (w 0x186403540438086 0x1cd2032c2990dae 0x5ba021c043002a 0x2fa042c63b024e) (w 0x1afc21840bf8936 0x4d60fc809d109a 0x2552045c4c30115 0x173a0b7c6d10a7e))) (q (q (w 0x19a20dcc57503aa 0x49c1d041d5831e 0xc862618a7084fb 0x29b2121c2430d59) (w 0x3c116434b8132 0x1cf2116c27304da 0x1192136c043013e 0xc24154c2a9054a)) (q (w 0x57e0af820886b3 0x1ffc3de81b708f1 0x8261218356836f 0x90e50c808114ad) (w 0x16a439e80650e75 0xa439f40658aea 0x1d0c1bd83f302de 0x19439e80430e72))))) (q (q (q (w 0x27a014c2f10e66 0xdec39940658086 0xa60328028813f 0xf7a09ac4010269) (w 0xa9c21f83578732 0xe8603480d50196 0x44c24e82210b4d 0x10461fc843287bb)) (q (w 0x2872212c1210db5 0xa7c2644427893e 0x7dc09588a2853f 0x9e424044318afe) (w 0x204c2e242798906 0x159404383bd0362 0x1fac431445b83ba 0x1fba236c563010e))) (q (w 0x1182239c1110446 0x15b44dc44618936 0xf0422185ab0782 0x135c0f4835c8783) (w 0x95612a836883d3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(8,1333122667527708677),(10,16979255381),(12,574473094970082798742581878982),(13,99135754568064471178706961),(16,604184865318429938479321612437),(17,9335137994715539505340),(19,1030001779834434152209779556359),(20,1139536064346128471),(22,108203214755541699262603271),(23,1351821),(25,12684927108),(27,1035941177416278159),(29,9076798002144061571207),(33,16979599447),(34,1148557009710866622),(37,2656412220204165152772),(41,62870636594538024132477063),(42,345764107516461582118808967110381446242440),(44,131401304367238),(47,53199193144132843315757192),(50,16980435031),(53,11364333897566137409637),(54,4686035998007800537161),(55,1603389776487841893),(57,108312298430598),(60,127006949040225),(61,1466523),(62,117661972979867),(64,274744867983368198),(66,15976492720277724913765),(69,56826890376897711427542577714248597508),(79,109957673066583),(83,124825428261901888117203017),(85,1013430876330582176),(86,7248601189),(91,3800484190580187119624),(92,19275915537287626663686616996913905672),(93,626466576952128180762808254664),(94,9335137998565105508516),(95,581029230700978277),(97,703187724824897537175839735820),(99,62870636581021727692275848),(112,1148557009711145149),(113,75566940623001157109457074),(116,15301705831),(117,1139541013222342862),(123,292185285143085369019565654038),(127,188574163517478),(138,56631627522068),(143,76473155304808919596728533),(150,463919145969926151),(152,619042864433931441465327870109),(153,3800484193329906098249),(154,4722938504899413598239),(160,2292169806060508198415108195778568),(161,4575067281746162974748),(165,9335151512112028041373),(167,170980971159581),(168,1085491219885859022),(169,3023159),(170,1878071421747036205),(173,9003074085041039229105),(175,4949492320208892375100748774015165),(176,140204713058495),(177,9003056068993060733060),(178,130304879992992),(182,140204712960191),(183,316951037621258197953403347017),(184,1612451401232588804),(185,170432221536271),(186,945824880326280696908633989159),(187,9335079445721628975304),(188,1139532216055480524),(189,140203102216393),(190,128452426897000134244352014),(191,619042864433931441464187019421),(194,74357719601440902302195838),(195,21270183520993844115684454984462073888),(200,124826203092717423957786683),(202,1387177412491960356),(205,4132331908230449299472),(218,1909594967186374685),(219,8376927353406708660923870835425343),(220,9335043411976606220476),(224,4686036006803893174303),(225,572005537026842655),(226,9408979025753060188382),(227,423386749323591687),(228,15906685156),(229,544759509646406076895413289100),(230,9335097462319832662148),(231,9076897086833086128283),(232,1022421581635739802),(234,103364830945329),(239,1148557009576755357),(240,12685000861),(241,16980091054),(242,1031444175731146949),(244,139104395952301),(246,139103053660317),(253,4648863266889523363870),(257,1108019664926712009),(259,9408947485157673500831),(260,484618917385840315334033014222412692242436),(271,93694961014836656139812868),(277,30225949719762040749342724),(278,54504919585414888494128214616442478662),(282,8117540287063193264261),(284,70126147164368727669645445),(289,1387164213654560774),(292,396364601467936775),(298,74357129233564152391917769),(302,127008090169479),(309,139101979844796),(310,16979378263),(312,4685878361574743728172),(315,174245675650138243498846137235585114955849),(316,9076870068535266394286),(317,74357498236005667501695111),(318,124826313813712613996814430),(321,179775855566854),(322,9408852908468805558429),(324,72846340934460285912645768),(325,224306412503116),(331,609138741206458775317889220742),(332,1612345298226176073),(334,1139543212245459132),(335,13429734148748914237484),(337,76473561164710336339394780),(340,9003056068993060839629),(343,140203907473567),(348,9335137996365948010660),(349,38388006967746292265566256),(350,38388006918203397829730374),(352,7261949461331324320545016308752457),(353,85772041625732),(354,124825649582289029129879566),(367,21270224108098390568119705442810765332),(370,4462669911486872354917104068214924),(371,626470203840308023138704826568),(376,1139536065151541448),(379,140204712976573),(389,1603336999258366020),(390,1080987069898621072),(391,125733008043305150890836048),(398,995412079304810661),(400,1012738319646873103806698283012),(401,1139529467276009619),(404,140204712763580),(409,12544200349672429617172),(411,1139536614907355324),(413,21270000932260853722454807573319385108),(418,990910679573102740),(420,9002984002601856114836),(421,218258896773124),(422,9261364524272049627284),(426,131956832010345),(427,9298167940976408625307),(428,4949502224636011730346007116497096),(429,170980971159637),(430,139104060407996),(435,115759370031484460199510096),(437,999917878962077846),(440,1013428127551529110),(458,76473007712840831697854670),(463,15504023768),(464,343040685466027991641699281211697637982344),(469,9335178527112588542109),(471,628947897750361596845895303334),(480,1139534415682822360),(484,9335178535358992711837),(490,187474651889702),(494,454917444139032596),(497,1135030266232471708),(499,8302034751047723458720),(513,237713202851774116047855403052),(520,871548476862218107113712123935),(530,261232970260692996),(531,111225898279995991260733488),(532,9371954918370355814558),(536,316951037953331121976131756079),(540,134155922579657),(546,139104798777573),(551,224307217989731),(556,841837009926003066741935742996),(557,563017030879059997),(560,107598678099293235464142884),(564,1062977070777794724),(566,4612082381929344106525),(567,170432826097711),(569,35062095778632272149905413),(573,1661885440325894152),(578,196819964190821),(580,1711437685778554909),(596,1148550411634450633),(609,12618104422856315822099),(613,73753367390112978438996176),(622,1067479019526856836),(623,11879637126),(649,140204712984792),(650,1044962122310475873),(654,911162559226249511320073068592),(655,111229919670204060412805168),(658,135255299989705),(669,115457138711699237221589071),(673,15385134061506068652114),(684,9003056068992054100100),(687,15571017941),(723,3837377684774584614932),(729,5152356035465265054677790669119643),(744,9408812373322977894598),(745,3383639),(748,1148550411634647206),(754,14093884498193632993367),(760,140203706269886),(761,8560320698775009566884),(762,631423777755100336306609701014),(768,3481897),(769,216055242866692),(770,218254266122244),(771,576529477686435869),(772,33853944789819433645621292),(773,222652312633348),(774,224851335888900),(775,38388006895682650980876319),(776,1032480683002335215376782622780),(777,38690238328066110912954388),(778,4612194980717128228937),(779,1062977070778040516),(780,3547445),(781,8191210140077953040526),(782,9335065931624211546271),(783,216057927548972),(786,4353900032388328235070),(787,3514653),(791,3350817),(794,209463743381524),(796,39713282814691634527534510238354243622),(797,3547433),(798,2535581005434293326934769056317472),(799,216060075294796),(800,217707194990636),(801,222657145061452),(802,222105241501740),(803,224854020571180),(804,126035128804232467466305562),(805,107598678076773038303649797),(808,76171219038349435975631020),(812,99136086609457797950652423),(814,4722938502151641219134),(818,7748501984620879872786974508851294),(819,9408947495606255083677),(821,9335137989218249908424),(822,3252549),(824,572013784303575060),(825,76473413554725096722243732),(827,218259904036963),(831,38689795678265935116402705),(832,3481929),(833,2941257),(834,1139536614571491485),(836,217709342736460),(838,15938536383718563266642),(841,3023189),(842,102762421323925919114084425),(844,14020102025499227594797),(846,2596428234849711257023324615229513),(848,1085498367650930864),(849,9076843046387410059335),(850,174245343525695838983103707213150439489609),(851,139103456428220),(852,1603340847951945796),(853,126034796825896133218549796),(855,576529479364288572),(860,3514721),(861,194072325636118),(864,76473782561672415852331212),(866,3416421),(867,3449189),(868,3481957),(873,3481959),(874,1144046262788087982),(879,33853944789827131569438764),(884,3800484190580187119638),(887,103366958029716727928602697),(888,3481969),(889,462804790228369313125336558615152981753860),(891,15237560108917600305234),(893,626467786025566783427774578820),(894,128452648465125391567962148),(895,9076770979996204851223),(896,170430141087763),(897,1032480683002407281767987511332),(898,3136320334185749331972),(899,812122821762973238486863740936),(901,21269940117222110898395189689482346528),(902,76473561092629649805279377),(907,115759370103550851404333136),(908,49183545469678077968726842425200394244),(916,1013430876934627488),(930,500916914270852575423036924143193675120716),(936,8744711522236567945300),(938,1139546511787262172),(939,12819202207),(940,999917878961578119),(949,626467786025566783427774578823),(950,115457138711705835902058558),(951,1032480683002470323365738094669),(952,103367511432038939215175702),(953,63145226135999178799926349408452124740),(954,17114325164),(955,14093889002891698135102),(956,3468384250458863353878),(958,3383607),(959,1720444885033295903),(960,3416445),(961,2721006734309716665630100867091569701932408852),(962,21270183535851542844599138460688384080),(963,21270183535851542844599138460688384032),(965,14093884498193834369086),(966,140203706269907),(967,1148557009710989502),(968,34156250045217882449068076),(970,1396185709312000031),(971,140204713017564),(973,3383679),(974,3137917),(975,169332575797293),(976,21270183535851543029125133690326450256),(977,14563311688),(978,8523404687681584226503),(979,14563409992),(981,2393611563733162676467502080507924),(983,3137889),(984,139104731594968),(985,135255501316309),(986,1148541614803320991),(987,134155922505929),(989,2941271),(991,881448370657337257603008897060),(992,3416405),(993,21270000932261458332952081026184249364),(994,15637184584),(995,2596462902913983739668796325740591),(996,3449173),(998,9076901584935490994326),(999,3547447),(1000,73752777004220180550230217),(1001,1004404982089474194),(1002,3121511),(1003,73752518749803148616515732),(1004,1139543212245614780),(1005,9335115476717939490980),(1006,3320765255823988736044),(1007,1148541610709139598),(1008,12483698833),(1009,139104060350621),(1010,127008761372873),(1011,3416373),(1012,195719982784580),(1016,19275996696640531701791573239889805385),(1017,3514709),(1018,74356907868128918866485383),(1019,99136086609457797950652424),(1020,3247009808025748013076),(1021,138544975421525),(1022,139102985756733),(1023,3383655),(1025,107900983300638041969311782),(1026,9335065933273479381197),(1027,3514711),(1028,8302007725051375820960),(1031,12013920402),(1032,174245675832699738483718444649071084552230),(1033,3121461),(1034,4722929499899785674781),(1035,139104396026076),(1036,66497856896837421320347788),(1037,116561655111769),(1038,2531625),(1039,139103053717710),(1042,135255501217993),(1043,3136207726600731664390),(1044,134155989737688),(1045,14093884498193834369118),(1046,14020102025499227422765),(1047,3449175),(1048,9076843046387410083975),(1049,21270224100669843269094320548461822022),(1050,3449161),(1051,21269757543346214512906990909785669640),(1052,1148557009711120606),(1053,4722938507098839302182),(1054,13422952457),(1055,10603913239),(1056,263428914319018307120754575414236396161091961809862662),(1057,2596457951153457568679633971986452),(1058,623995533130310267332200071364),(1059,1661885440325894180),(1060,812122821652252239999162458182),(1061,126035239624324992524320828),(1063,86869942214751),(1064,1333122671084699686),(1066,76473634987712128990462130),(1067,12544222867670566584349),(1068,10805813278),(1069,572025878662660127),(1070,4280108551392136036360),(1071,1837530776884428881),(1074,9261373529272213880982),(1075,1333121019938127880),(1076,66498779238544706425299091),(1077,62870636653085369849487502),(1078,2596388618048038957796489825615894),(1079,8191210140627843006487),(1081,99139628564472732379062342),(1082,114852675792889672457035868),(1083,2576175540341064627155384631164976),(1084,3137895),(1085,127008962560166),(1086,9076811514592278274246),(1087,8486502191235465855176),(1088,1071984270166999137),(1089,140203236565199),(1090,103367511454560235886788630),(1091,940872213290279999756806357052),(1092,1139548161054310509),(1093,8892344075504450134176),(1094,8302007728900270194847),(1095,8892344072205848141984),(1096,8302021240249377882269),(1097,38388006967738045928480799),(1098,2576175540341064600133237111128112),(1099,1148553160883462334),(1100,9335065929974206136480),(1101,8892402626148500578480),(1102,9408852906269715513494),(1103,1603338098971418697),(1104,940873120095352198416231268381),(1106,16107307057),(1107,140203907670193),(1110,20804591678),(1111,1612349146718330950),(1114,38386900045993434027507756),(1115,139103791939799),(1116,102762716471831098466869268),(1117,1612345848116297798),(1118,77078356133924276226678990),(1119,14093889002892771991583),(1120,1148557009576632508),(1121,9335025395928628043977),(1122,170432221863943),(1123,1148550408748392593),(1124,1032479775865302696979031826468),(1125,114852675792886372512530491),(1126,1148521270884950173),(1127,10805313566),(1128,1396180758959611942),(1129,9408924972660920287408),(1134,115457138711701987074228283),(1136,63145550647122476612680803369643114532),(1137,1085471976418697361),(1138,1085495065357164625),(1139,115457138711704185628008527),(1140,999917878961037335),(1141,5132058769976568396451934513971388),(1142,106393183302011025042898976),(1143,604183655912936430039030988932),(1144,107599010140684363212816420),(1145,1148550411634589793),(1146,2941239),(1147,9408947495606255190175),(1148,1824027674583752780),(1149,1783495277937418316),(1150,120960709206164),(1151,8855446076609772716231),(1152,16174760113),(1153,981902929958609095),(1154,114852675792886373586534491),(1155,74356907868128919269482655),(1156,9076843046387410583686),(1157,1032480683002357733374919475260),(1158,21270000932261458332952081026183856148),(1159,77078245480486929828659406),(1161,106692426519498125118128222),(1162,21270224100671354684636769964616515616),(1163,1148557009375371469),(1164,140204109005016),(1165,1067478469435760772),(1166,1396180762583285767),(1167,1148538315999994054),(1168,108203546837467972772749385),(1169,1076486768202145926),(1170,8302007724501753921695),(1171,2576175539736601708340871393149008),(1172,972894631594852500),(1173,576530579479912495),(1175,1139548160853319900),(1176,128453091209504457470115888),(1177,2576175540340953888138649257287712),(1178,114852565071885135562563644),(1179,129661574212671980068962324),(1180,8892375604549595537584),(1181,57430433512784046031290513),(1182,911162558709718157058575302673),(1183,4990042280206309504225034221305990),(1184,170431214919727),(1185,4353927053986092154918),(1186,129757876101316),(1187,127008961830981),(1188,115457138711705834291388478),(1189,9076770979996407218326),(1190,8892344074404938490016),(1191,140204712829085),(1192,130857387728993),(1193,14564368470),(1195,1031445275377049801),(1196,7748766872353378643851472991404070),(1198,73752924596188818204934345),(1200,124523196739434889154707464),(1202,8892393620598513279152),(1203,39713282832025515455812407327766315088),(1204,1085491220154228896),(1205,8892344075504382976160),(1206,9003002018649834406021),(1207,990910679573217413),(1208,9408839372927153725590),(1209,8892344075504718635209),(1210,1387172462609268765),(1211,8523368657784919343254),(1212,139104060407965),(1213,8449581680390569533588),(1215,8302034751047723122833),(1216,2924853),(1217,9076770979996205965462),(1218,122060220833942),(1219,1148552061573071049),(1220,36876591452319023630876692),(1222,9408879927867479834831),(1223,1148536116775346326),(1224,134156593717464),(1226,1080994217999245484),(1227,122060220833927),(1228,9003002018649833898131),(1229,5152341178370962201361577613508743),(1230,134155989688535),(1232,4990047236500344324700459673108615),(1233,1013431976714764445),(1234,9408965509455546138830),(1235,1139528917520589001),(1236,1148550411030487230),(1237,1130525566757953671),(1238,138554573168781),(1239,8892393620597171101872),(1240,11474424317880851775570),(1243,9076798003793396162695),(1244,1139548161054572705),(1245,139104060407969),(1246,9408924972659309617328),(1247,8117414156583860125844),(1248,70126147119328882568274118),(1249,163286000394341),(1250,9076798003793396162710),(1251,1044961021792911492),(1253,1148557009039925461),(1254,139103724904649),(1255,1148550411634647238),(1256,314474552895283167754157989920),(1257,1914256897696636932),(1259,169332575469573),(1260,224855832305670),(1261,9408852906269178667168),(1262,1013429776953229513),(1263,123709689569481),(1265,123151275712597),(1267,27985223700),(1268,131957436235919),(1269,12027736547755672788998),(1270,881448370657337264749968695332),(1272,1148557009576845532),(1273,66498779238544706290983045),(1274,38690312250166888924430374),(1275,37783101318059662709833774),(1276,124825944802264998271008806),(1277,626470203840285489743847989396),(1278,67103020796430335752716433),(1279,140203303542985),(1280,140203907670242),(1281,139103322218702),(1282,131957302001805),(1285,2941237),(1287,14563328084),(1289,76775681939149551442460846),(1290,140204713017532),(1291,140204511576254),(1292,20670357524),(1295,16576921702),(1296,911162558709727166457323298889),(1298,855787295105851537),(1299,170441416630359),(1301,8744747577974843482260),(1302,1783478785128718412),(1303,27203967239142594794635270),(1304,13208400242012188368966),(1305,1333122671084699656),(1307,9003074085041039229100),(1308,1013431426824650909),(1309,140204511707326),(1310,134155922481353),(1311,69825901404208),(1312,468429890610659336),(1313,1148555359906750654),(1314,73753182904656193364787365),(1316,76472860107361944447033504),(1320,576529479364304997),(1321,871548477969045276132096270416),(1323,20670357564),(1324,93998336402091954315771942),(1327,14020102025498824900667),(1330,111225898279995991730552877),(1332,108203399286036679835312166),(1335,1787975782719700998),(1337,85770296336469),(1339,104466222415921),(1340,57430876234641815261855886),(1342,217710886076465),(1343,1783494178157273166),(1348,9003096605238333579460),(1352,8892375604548789969060),(1356,10469679125),(1358,87046828413307655228211228),(1360,911162558709700142109169156143),(1362,76775681952659249403863214),(1366,115759001155155279460483110),(1367,74357830281905344559308966),(1368,103367511445549738097287199),(1370,123709890871453),(1371,140204511576223),(1373,41875631369449486008200261808541991044),(1375,8265145769249046364316),(1379,4575076290594685100060),(1382,21103888044652295365460349322900062212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2350030,get4 s2350030 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2350030 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95223ec4d906b9 0xf9a12ac40b070a 0x20e21f3c3850816 0x44c42e447f8b1e) (w 0x123e1638292891b 0x1d52250c40b12fd 0x10141e044a38a8a 0x136e2a7886489af)) (q (w 0x136c25187cd0b95 0x136e00180a48947 0x13862e185310b8d 0x13de2d785a907bd) (w 0x14462c7840d0f1d 0x162422884a50901 0x51c0a481a68a2f 0x273c01e85d8834f))) (q (q (w 0x14860ed879e8a33 0x133632386e10999 0x5be1f985fb02dd 0x5ba235c4a508d5) (w 0xff4377416f86f6 0x15bc0b143198632 0x23d414c4163895a 0xdec4364299915a)) (q (w 0x2f22c6c24705da 0x103423f40bd899e 0xb4416b85f48b27 0x29ba2d1c0ef0b1e) (w 0xfe421645a58106 0x16b60f5826a87f3 0x1d122e1c1f311b9 0x12fc3b945c78de2)))) (q (q (q (w 0x19d411445cb843a 0x17361d489048453 0x194a2ecc53d0df9 0x19722eec64d13a6) (w 0xa9c22145e183f2 0x179e1df84428bc7 0x2ac13145ed880a 0x17d61d685c08157)) (q (w 0x142a1ddc3bb0b95 0x62624384810312 0x9f2243c3831251 0x1c8c4ac427d892a) (w 0x172e32f87cf0da6 0x21122ffc3b30859 0x1a5a310c4b10ade 0x176619a88430bb2))) (q (q (w 0x1a92314c38f0685 0x102c01d46378ac6 0xee202803a8c9f 0x1fc2071c5af01c5) (w 0x195e29f853d0a62 0x1ca4224840713b9 0x6ba331c3910886 0x77423646698fce)) (q (w 0x1b143df833088db 0x6fa337c5670f82 0x2bc0e84675824e 0x12b4268846483a3) (w 0x106620c89c48d0f 0x1614093824701ed 0x121e18f84868d17 0x164424082d306d1))))) (q (q (q (q (w 0xb3c169836a8d1f 0x9ee13d89088d4b 0xf1e1ec83c70525 0x1a603180e700d1) (w 0x2532073c44d0b4d 0xe6405946ad8796 0xe660eb84248167 0x1afe093814f037d)) (q (w 0x5da073c11301cd 0xbe42204177872a 0x15bc228846a8d9b 0x1fa4093880288d7) (w 0x1772368c491089a 0x160c52b86d1044a 0xe2425988b68daf 0x287c0c285168db3))) (q (q (w 0xa441f2418588a2 0x12c44e043e5851a 0x1f4411986208db7 0x18862a985510ade) (w 0x26c202dc18d00b5 0x11218dc7010636 0x394223404582da 0x5b6001809081cb)) (q (w 0x23ba26dc00509b5 0x10412946e38586 0xbb424f88490e0e 0x25b448d87e284a7) (w 0xe0c18f83db0686 0x1b9e1e789a28dcb 0x1be64c885491401 0x143237ec4ad1231)))) (q (q (q (w 0x11e20cfc529033e 0x225c440450d8d06 0x15c410145298b0e 0x1a0e1c489868407) (w 0x18da38fc5711479 0x12b42cc46378cae 0x67e0cf852e8caf 0x1e840a284b7146d)) (q (w 0x1cae2bf89f48e4f 0x7840f384fd0ca1 0x1d160e988e28e5b 0x145c241803d0155) (w 0x162429284a508a2 0x120c01e84de8157 0x1f42d9403d8902 0xc06180893889bf))) (q (q (w 0x1d41b6839b0ab9 0x26dc132407580e2 0xb5c02d436d923e 0x273c28c826280b7) (w 0xb1c3c685d085af 0xc7c1b442c78596 0xf7c1cdc58b0706 0xa9c18488ff0522)) (q (w 0xb6016891c8a2f 0x712022c58f0089 0x103445e41c58b1e 0x10a614684288a33) (w 0x11fa3a4c1a51449 0x10b223fc4ff083a 0x25da27fc3f705ba 0x1c4004474b84c2)))))) (q (q (q (q (q (w 0x8f23a6c997130a 0x1c0b644298852 0xd0c03983a282db 0x1f840f0881880e7) (w 0x16bc487419d833a 0x18a62b886288e9f 0xe0c4b7874d11f9 0x12407c4755863e)) (q (w 0x1af430c89748ebf 0x1dce4a983468ec7 0x8ea3bdc18b0a15 0x29200ec01d0562) (w 0x10341b4889d064e 0x7f453c40a58b1e 0x17320fec0fb0fc2 0xc9442a43278ac2))) (q (q (w 0x140c07182928b9b 0x1cd400a873681c7 0x11960f284648f13 0x11923c6c31308d9) (w 0x137423544658aee 0x129422881e508ca 0xad4158894488cb 0xc541d6864889bb)) (q (w 0x192608584a0875b 0x133c544831d0179 0x6162528184817b 0x20ea057c0af01d9) (w 0x11c40c240ed83f2 0xc7620383c0830b 0x297a261c5850985 0xc9401d478f8aca)))) (q (q (q (w 0xc962b786568077 0xc0232bc56f0d0d 0xe3c36d4301895e 0x170e2bf85c2895f) (w 0x2312163c41d058d 0xf1408f46878b0a 0x4d62be8134823f 0x27b22d1c4230b45)) (q (w 0x159429045678ace 0x1a3e12f868e8a43 0x3fa368c5830da1 0x160c1ea40ff8b06) (w 0xc862c2832087ab 0x19a2310c38f0c41 0x88433746698aca 0xc6e2c2831a8cdf))) (q (q (w 0x1b9236dc49101cd 0x4140ce46e58ae2 0x18962c18624833b 0x6da151c5730545) (w 0x125c34541b78b06 0xb62c1802c8d17 0x57a07bc58101ed 0x1244042415f8aee)) (q (w 0x11ce0448472810b 0x2b322bbc5630bb1 0x26f414945d98b06 0x229c46947938e86) (w 0xc0c17c82928f33 0x148c0a6845c85f3 0x1c44378870f0d8e 0x6c20a6c5410a6a))))) (q (q (q (q (w 0x1c02645358aca 0x16742fb88748e23 0x1ea6468813a8f3f 0xa161e7838d0509) (w 0x1774007800d0b4d 0x49c4e181af027a 0x26623d6c113089a 0x12b44ce47b9811a)) (q (w 0x103c2f1888c8f7b 0x1336266851a8bc7 0x26ac1b482ff04c9 0x155c2a7828d0882) (w 0x179e20485e68f7f 0x111a3e5c2c7088d 0x28ca153c443054e 0x150449b47cd893a))) (q (q (w 0x9fc15680188fa3 0x147624a851c8033 0x2c605883c30745 0xe8e09385831285) (w 0x242414680031575 0x1dc20c4c4510312 0x193411385d30642 0x16144ec8a190ff2)) (q (w 0xc860898313038e 0x4f409d81990095 0x4ee27c85288097 0x1dc62d7841b0bdd) (w 0xdcc2ae85e91335 0x164400380390352 0xc5418b8a2e8073 0x1a5218bc333066a)))) (q (q (q (w 0xad427245918a82 0x48c23a416782ce 0xc1422442b589da 0x13962b787bc88eb) (w 0x212a2f4c56f0df9 0x220c16b46958a7e 0x1f403d855c85af 0x10b414d85bc80f7)) (q (w 0xa443a7407d876e 0xde16880368abb 0x2052168c5710ee5 0x18ec3d446fd8b3a) (w 0xa4a090c1210f9e 0x17b2327c03b0c9e 0x67402f45ed86fe 0x24ec0f0405f83c2))) (q (q (w 0x782062c0fb018a 0x14ec13840fb8402 0x1d5c057453b8eee 0x2422057c7e10342) (w 0x97421c82590a92 0x9662c583910956 0x16623a7c4170ab9 0xcd23b9c56f0962)) (q (w 0x23400447a98766 0x7c0b147bd811e 0x12cc119897b0be6 0x151c0bf401f871e) (w 0x18d42de417f8a9a 0x14bc0c58aa48a9b 0x2ada0c5c20f0a56 0x134c50945f38842))))))) (q (q (q (q (q (q (w 0x1d5e10787570402 0x56a396c2130e59 0x13e40c245278a4e 0x74c0c58218830b) (w 0x28fc3d684b7031e 0x1cf43a18491015a 0x15a4259871f13fe 0x6fc37f86d08317)) (q (w 0x160c093835b065e 0x152c3f2873d022a 0x1cdc2c585990a92 0xdd40c5873506ee) (w 0x278c39a46d18966 0x154c2c5801f0e6e 0x1b4439d83250aa2 0x20b2368c42b06ea))) (q (q (w 0x1fe237fc5211026 0x2240b1821b0222 0x1bfc320834b0016 0x20ec495877903e6) (w 0x17e41f983130766 0x1cdc3a081270b3a 0x162c222873d0e86 0xc941cf89870aa2)) (q (w 0x18644eb400b8ade 0x11643d5869b0696 0xecc2c2856b0b4a 0x1322222c313038e) (w 0xecc3e188430536 0x1dbc14d830e88b3 0x1bca14dc3b30992 0x1c3c17182eb0f92)))) (q (q (q (w 0x27442de878501f2 0x116404180890536 0x71c222862d0dba 0x17e41f981c30dfe) (w 0xc4c236856b0b3a 0x744480429b8766 0x8c418086570426 0x8143b882af0526)) (q (w 0xfd43bc41d18b0e 0x74439882e3813a 0x1d0c0c2873d024e 0x1d04236872f0536) (w 0xe2439b87890626 0x1cec368832b0016 0x7a005c73f0e66 0x61619285510aa6))) (q (q (w 0x1cec00587a30e6a 0x1cd2005c73f0e66 0x5c20e8c7330316 0x16742a180890d9e) (w 0x1d0422681151386 0x1e2439e87430626 0x162c2c485870e6e 0x1c62175c32b0af2)) (q (w 0x20ec18d808903e6 0x113424881151386 0xc060898569024e 0x1cf415e825d0d45) (w 0xc4c1f981c70602 0x17e437f85490e66 0x15b43a0859d0766 0x942ec430f8b32))))) (q (q (q (q (w 0x20c04481bf027a 0x124408a835b1386 0x1cdc3f2873d024e 0x15a4399857f061e) (w 0xc3e2cc85490226 0x139c0e98a770745 0x7bc2ee8a3b14ae 0x124408a86250112)) (q (w 0xc3c3a186f90e7a 0x12cc17585990a8e 0xbae0e887330da2 0x7ec2db81210d19) (w 0x6fc2ee809d14ae 0xd6c31284c70112 0x113424880ad022a 0xc4c0898569024e))) (q (q (w 0x59c068430f8b0a 0x1e4c2958397073a 0x12a445388f30e5a 0x1cbc187873d09f2) (w 0x115436884b308da 0x294a0b3c7430626 0x9444f582bf1226 0x71c33c8301057a)) (q (w 0xecc18983210dfe 0xfcc2be85f90b3a 0x1e243a08167038f 0xcac17583890e6e) (w 0x1ccc368800b03a2 0x115c520400b8e7e 0x77422d818f1312 0xfc3978a990a5e)))) (q (q (q (w 0xa4c14483d30566 0x115400c82cd1012 0x15ac1838449072e 0x6ac09c40198e6a) (w 0x1e0430083390b8a 0x86c32d865f0f82 0x9fc3ca818f007e 0xb34398889b050e)) (q (w 0x1344149892505a6 0x154409384cb096e 0xe7c2b785250e7a 0x1d042ce80190e76) (w 0x1cd43c4856b0626 0x11241cb83a50966 0x1cdc2bf8969060e 0x154c00f873a8033))) (q (q (w 0x4e6101818b0aa2 0x96414982b3033d 0x12cc2ea801907ce 0x25a41838449072e) (w 0xc3c39d40198272 0x149439b873d0e82 0x161c20687990a26 0x4e439a80190e86)) (q (w 0x1e9c18389690966 0x1cfc00587390e66 0x6625b845a8017 0x4e62978aa50a55) (w 0xfd439e81270ef1 0x1ce4398813b013a 0x11b4397810901fa 0x7244b241678626)))))) (q (q (q (q (q (w 0xdd44f183250df2 0x27fc39a858702ce 0x26bc3c941678966 0x17bc0568417096e) (w 0x1be42a3873b0e7a 0x161c1c48683064a 0x1d020c5c4b30e86 0x62c39b878902ce)) (q (w 0x59e259874313fe 0x62e39c89e30535 0x4244b280190e5d 0x278c0e3818a8033) (w 0x167425980190e72 0x1ccc10b821102ce 0x3b442c418b8016 0x16e40b5872f116a))) (q (q (w 0x1eb409c81dd03ae 0x124425b84c7098a 0x49c00f873b015a 0x80c39e85510aa6) (w 0x16740c587350e3e 0x59c2ea84b30aca 0x2c39982170422 0x153c44480ac803f)) (q (w 0x9b414e82030e76 0x7c3a0856d0f12 0x2c3998215069e 0x1cbc42d8858803f) (w 0x1cf42fc86fd024e 0x6408987e50e72 0x1cd439d85490b3a 0x157c19285990e82)))) (q (q (q (w 0x1cdc2c583890db2 0x85c1088167003e 0x2e00587330966 0x661c4858b0ee5) (w 0xe243f285490f6d 0x2e005873e803f 0x5f2058c4090161 0x5cc27a812b1282)) (q (w 0x1bc1a2413983ee 0x11220b3c3a50b76 0x25ca0b5c447072e 0x1e3c3ee4173880a) (w 0x119c11b84e282fb 0x1294228856f08d6 0x9844d0411b8236 0x67e0d485cc8317))) (q (q (w 0x28da0e3c03d0a59 0x4bc131828d09c6 0x9e42418481028a 0x73c069412f88a2) (w 0x28dc2f782b306c2 0x7260a381ff0b62 0x135a0e8c2cb0611 0x21a40044203870e)) (q (w 0x126431b421793e6 0x1fc0b342518972 0x44c362870313ce 0x17f41d9825082cf) (w 0x98e051874a84a3 0x1c9213fc7170bc9 0x22943e642878cfe 0x16442b34289907a))))) (q (q (q (q (w 0x194c36483b306fa 0x23f214dc6550fe6 0x15043fc429d87b6 0x13bc13b42bd87ba) (w 0x19141db83a90c86 0x15f42ce87c70f0a 0x9de2fe837b05da 0xee439880fd0e5d)) (q (w 0x3c421a843707ea 0x17ec2fe8768857f 0xb362b182de8597 0x826104826906bd) (w 0xc2a059c0b30195 0x6b436486550fa2 0x44c0ee8087036a 0x155452141ad877a))) (q (q (w 0x11220daca0109f2 0x2a0b5c16b1472 0x44c15e426984ce 0x63c47242bd8442) (w 0x44325801304ea 0x25b2006c49d001a 0xddc3d44011878e 0x543a085630626)) (q (w 0x9d61ab80ca8027 0x8ee11d81631575 0x1912065c4dd0195 0x186409081910a42) (w 0x158c2b386cb0d86 0x67a0c8c113093a 0x67e37d8293000a 0x142c484828d0ed5)))) (q (q (q (w 0x20a2169c4510daa 0x44c2d342df8ada 0x28644c088f085d7 0x77447043018226) (w 0xd0a184c5690972 0xc2e2b8831f0706 0x22187c01111dd 0x23e14e8323011e)) (q (w 0x5f213fc5f904fd 0x53429d417d8d32 0x5f4384879b0dee 0x13c427788810896) (w 0xea41db827f09ce 0xdec17684990f0a 0xfcc2ce85850aca 0xb7a0a6c4b90bf2))) (q (q (w 0x169453e417d870e 0x109443388510082 0x18ec30c8521032a 0x118404180890d96) (w 0x8842b184b90602 0x5aa14ec49d0226 0x1cfc44782df82a2 0x1cbc0848891053a)) (q (w 0x1ccc39d8221035a 0x158c39c8259073e 0x9641c3873884b3 0x14840ca882684b3) (w 0x1f3c30c81210d0e 0x158c35483010d96 0xc062c281130972 0x1cc433188930e85)))))))) (q (q (q (q (q (q (q (w 0xbfc14980b10786 0x11b4397810902d6 0x95c2a585470626 0x1624255825d1212) (w 0x198a17fc4390a92 0x285c084816b0876 0x1d0c1848a270e5e 0x194c32d879f0d92)) (q (w 0xcb450c89e70c6a 0x242412b82ff065e 0x10e412e85470a92 0xa7418087330956) (w 0x162439b849b0226 0xb7a12bc73904b2 0x5fc100827909f6 0x1cb40e187310162))) (q (q (w 0x151c2a4854b0212 0x1be44c8872f0e86 0x1cfc0d68379094e 0x158c2da85890e6e) (w 0x95c005822108aa 0x71a0bfc73904b2 0xf4c21f829309f6 0x1cb426f80cf0786)) (q (w 0x1d0c0e187310b2a 0x4240c8844b1402 0x1fc0418a990c16 0x129c15e84730492) (w 0x158c19585b50b12 0xc4c2c2837508aa 0xa7439f41918e6e 0x9640bf87a70322)))) (q (q (q (w 0x141426f417f8e72 0x33406a81cb03c2 0x13743978109156a 0x2aec236828d051e) (w 0xa5c00380030126 0x15bc22884a5025e 0xe4439b873b0626 0xcac2da858906ea)) (q (w 0x276453f8316819b 0x1f042a1844f0cee 0xe7c39d412f8ac6 0x96428780cd0323) (w 0x2aa0d6c17f0e72 0x11442c481c7087e 0x8ea055c39f094a 0xc0f080930196))) (q (q (w 0x2ac14b84fd000e 0x4240e1873109be 0xc4c1bc846d0e5e 0x11442b7832b0b6a) (w 0xb5c3a18589094a 0xe7c066873704ce 0x5fc0d6800b0e76 0x1cd2055c2590e72)) (q (w 0x148a065c7390f66 0xfa416d876d03aa 0x1cbc1e786e70892 0x59c0ee86ed0e36) (w 0x15fc2fb86af03a6 0x1f4c06840cd8972 0x11d415581a702ff 0x1b9c39484490526))))) (q (q (q (q (w 0x1cbc1e787b9050a 0x15c40e981dd0432 0x89410441a7871a 0x1cc439b809d0a72) (w 0x110c3da830b07d2 0x14f42a085c5074a 0x1c54354845d0436 0x194c30c85d30d92)) (q (w 0x15841c68a570c9a 0x5fa0d6c1130972 0xa4c0d382ab03fe 0x1b9c3948449080e) (w 0x1cbc1e787b9050a 0x1d0c0d681d303ba 0x3361c68571019a 0x229439781dd1481))) (q (q (w 0x3340858109107a 0x122c39a873b0e66 0x1ce425584a5094e 0x2ac06584a70e7e) (w 0x207450c40ab8b12 0x20f44528a990f9a 0x336399810b0212 0x112414983050511)) (q (w 0x1fcc19c83a50e52 0x194c32a85410c02 0x8842b58a1905d6 0x19cc54c410b8e66) (w 0x1cec066810b00fe 0x80c1cf89910916 0xcac3c4838702fa 0xbc2066c9cd0ada)))) (q (q (q (w 0x3340658735094a 0x2ac3a08739139a 0x251c27040ab8b12 0x1122065c7810c22) (w 0x1942066c3cd05ce 0xf601e8279028a 0x186409086870485 0x12a085c1130f9e)) (q (w 0x9c1138083084a 0x15dc0ed81d70c66 0x44c35788c90602 0x16142fe849b0972) (w 0x9e18983b306ee 0x9da025c1db0731 0x51624c84b907e6 0x2ac20bec31304a1))) (q (q (w 0x289c53b417f8b0a 0x1bb43a182bf0a46 0x59c0a2865b0d66 0x1abc0e981d703b6) (w 0x1d042b285fd0972 0x1cfc176849f00ca 0x2ac1bd85711322 0x74402941458322)) (q (w 0x4d411b82bf0e62 0x63c45289450d72 0x179443b84b70e42 0x161421583f304fe) (w 0xa5c41884e706f6 0x1144133834f12a2 0xbb42878589094a 0x14e05585fd093e)))))) (q (q (q (q (q (w 0x6a4071828f08c9 0x1d0c441811b028e 0x1c2b885b500a6 0x2ac4a882970006) (w 0x12941338451069e 0x26fa029c50f0b12 0x122439785b303c2 0x4d438d87310f02)) (q (w 0xd0419e85f90bca 0x58c27e8743067e 0x1d04029873f05ae 0x139c14b800300ca) (w 0x162422884a512a2 0x2ac1bd834f04ce 0x22a029c1450ae2 0x20bc41a8a19001a))) (q (q (w 0x1c7431d86190d8a 0x4c2006c7230e36 0x7bc01e82190ab6 0x1794332894909ce) (w 0x1d042fc85850b12 0x3f439680ab07e6 0x343e78686807b 0x1cbc398803d0e46)) (q (w 0x17e41f986fd026a 0x1584055837b0b0a 0x44c13380290e82 0x3639a80530e76) (w 0x112c25b86ab0cb5 0x280427c852b144e 0x343a188a70276 0x1d042b0849d0156)))) (q (q (q (w 0x1cec08982670052 0x1452006c73500a6 0x1bc422e851b0896 0xf632d865f0d8a) (w 0x181432183f10985 0x191419383b70c96 0x1c0c4f385d30c82 0x1bac09086c50f02)) (q (w 0x139c28d86f50dda 0xf43438a270a52 0x1abc3a181d703b6 0xbb42fe84b9029a) (w 0xdec2c2800d0e7e 0x1d042b0849d0156 0x1cec08982670052 0x5142cb873500a6))) (q (q (w 0x5f439d400d8e6a 0x1d0c37c839f0e7e 0x541c9874100da 0xd3c1bd800d0656) (w 0x3613380ab0856 0x1fc363806f090d 0x16743cf854d0e1e 0xf608984b90ac2)) (q (w 0x5a406882b30525 0x47402887d3082e 0x7fc102874d011a 0x86418780110eea) (w 0xc7c2b88267131a 0x46082800d0e6e 0x1cc41d28263042d 0x443a1877f007a))))) (q (q (q (q (w 0x148c0c788a5020a 0x59c39786ed0e36 0xc7c35781d303ba 0x12e430a8735141e) (w 0xbb400687370bfa 0x115439f849f0156 0x9bc034883c8023 0xac433e82410426)) (q (w 0x1344f384a304d6 0x86c11e82a51236 0x1d544b7807f0586 0x1b9418f82d10616) (w 0x1cdc4a9826708aa 0x97c20f839a807b 0xf41e283d70526 0x127c05582ed04c6))) (q (q (w 0x3439b831f12a6 0x14e04a8982807b 0xf5c21982930d76 0x1a618f83a5078a) (w 0xc2c3aa896f0851 0x17ec1fd81f900d2 0x2ac21585890baa 0x5e2034c731063e)) (q (w 0xbdc4f88329131a 0x1cc407980690e86 0xc7c372872f007a 0x3439b826712a6) (w 0x15b422a80ab05da 0x414143403d8e82 0x7ac1ae89fb096e 0x17ec15e807f1532)))) (q (q (q (w 0x15b422a89f10e86 0x2ac133881b0e82 0x4401e87350442 0xa0c12940698e7e) (w 0x7b438382b70082 0xaf43378a990cfa 0xe94110849f0226 0xf439a881b00d2)) (q (w 0x2ac23880110e82 0x4639f800d04ce 0x1624441850705a5 0x147c233403d894a) (w 0x6cc383810d026e 0x1a5c30c86810de2 0x127c17683330d36 0x203c1d740698ad6))) (q (q (w 0x2afc03c85cd038a 0x13642e4890907c2 0x7344a280050006 0x7b454c80690436) (w 0x157c1ba8a0f007a 0x99c2158589073e 0x15bc39f800d0e6e 0x254427384a508a2)) (q (w 0xe9405580110e76 0x10ac2af83e2800b 0x642034c0ab094a 0x63430d406f8022) (w 0xd8c36a87310ef6 0x62430787a506ca 0x99c21585890e86 0x12942b7873f05da))))))) (q (q (q (q (q (q (w 0x1d041d280ab12a2 0x4439d800500d2 0x1cdc037838306ea 0x68402c408b801a) (w 0x3f407782070432 0x13da02cc1e1040a 0x8642f7815b0566 0x229407a870a81c7)) (q (w 0x1dd208dc73f0e4a 0x414071820f10d6 0x164398805b0236 0x1144215836504c2) (w 0x7841ba83a509ce 0xab44e340e38a0a 0x9ec00183731576 0x1d042fe80e31212))) (q (q (w 0x114428183590e7e 0xacc51b40e38856 0x242401c8293028e 0xd8c1b0841710f6) (w 0xe0c045850301c6 0x99c2c4806900de 0x127c176800d0e6e 0x1294228856f0e7e)) (q (w 0x2ac008873b12a2 0x1c9c36a4005800a 0x1d040c4859d0766 0x1cfc2fd84e708a2) (w 0xa4a01cc7350ad6 0xf42e784d90b56 0x162401c81eb0546 0x254425284510ade)))) (q (q (q (w 0x22034c7430156 0xc7c11c87b90316 0x11442b7858912a6 0x414030406f894a) (w 0x164398805b0236 0x2424026836506c6 0x352045c50509ce 0x1c04981c905ca)) (q (w 0x2aec14784dd0116 0xd641cf881b0b12 0x129421584510a06 0x17f44a8850503c2) (w 0x1a44f887410766 0x99c39f82ed093e 0x1403787350ade 0x3439b80110e76))) (q (q (w 0x5c030408b8156 0x46c082804f01aa 0xd8c02c873100b6 0x22c001890906ca) (w 0xd640f085fd0766 0x140c282839f0e82 0x1cd440d806913e2 0x99c215858900de)) (q (w 0x127c176800d0e6e 0x1294228856f0e7e 0x4439d895109ce 0x181a00bc0050156) (w 0x1d041ba8a0f0bfa 0x15bc05589f1073e 0x13640a4819e809f 0xe415182d3007a))))) (q (q (q (q (w 0xbb439b82670b12 0x1294228856f093e 0x13c3a180ab12a2 0x1cec00280170e5e) (w 0x5e006873f0022 0x1a3c0f280750011 0xc2c47e82390316 0x15bc2c48953063e)) (q (w 0x1400b84a508a2 0x3439b80110e76 0x3f44278932800b 0x16cc105401181e2) (w 0xbc0104017839e 0x4ba010c0cf01a2 0x6ec27f83110056 0x1f3c35c8017037a))) (q (q (w 0x1c8c38d87210042 0x4410c81ef0bbe 0x15fc303872f03c2 0x1d0c2fc859d0766) (w 0x280427384fd0e82 0x11444a88527102e 0x162423884550ade 0x129c2af881b0e6a)) (q (w 0x99c0068737000a 0x66c42840178156 0x19f4025846f0036 0x295c0ca865b0c66) (w 0xecc14d86ff0cde 0x12742b585f90b3a 0x22404182210226 0x2aba010c57f057a)))) (q (q (q (w 0x23ac0a586a700f2 0x129c2c4856d03d6 0x1dd4515852a8057 0x6d427c88a70422) (w 0xac3a080210e86 0x1cec15e807f1532 0x206c39a850f002e 0x1cdc00284a70abe)) (q (w 0x5e0558267001a 0x23cc350841707bd 0x157c21584f9114e 0x224025402b894e) (w 0x49418b402f8106 0x1ae40dd802f09fe 0x1c843e787c10196 0x7bc2ef87230e36))) (q (q (w 0x13f400881e10432 0x11444a8852709ce 0x17e42ce873b0ade 0xac3a1857f0042) (w 0x143c215874107c6 0x15ac05582671036 0x3439b855f0e6a 0x5c1d28005094e)) (q (w 0x69417e852c8023 0x7b400d84fb0e4a 0x8843378a990cfa 0x1cec24e8113057a) (w 0xe94008856d017a 0x157c39a881b002e 0x3439b8005094e 0x1cda002c0ab04ce)))))) (q (q (q (q (q (w 0x15b403288290712 0x3600287330956 0x210414982951459 0x19e410287710a06) (w 0x16944ec87310e86 0x1c6c343817f0bca 0x11c432d869f0d66 0x278c2c283b30bfa)) (q (w 0x254427383130856 0x7c39b80270e76 0x343a0800b0b12 0x14399871f0e6a) (w 0x166c03d40118156 0x26b415985bd01a6 0x86c4a28845096e 0x1e04065833103a6))) (q (q (w 0x143c03f80110f82 0x1cbc18983b30ad6 0x17f421589e30c0e 0x9c39d84510ade) (w 0x1624255801f0e6e 0x1cd400687410016 0x2ac00287330e3e 0x8c40b284e28023)) (q (w 0x1cc4235846701fa 0x289c0d9817f021a 0x1a443e786190ba6 0xb3400987430d36) (w 0x1cbc2b784510022 0x278c01386070e76 0x1cd42b5801f0e6e 0x1ccc255842b0e3e)))) (q (q (q (w 0x343a085fd0a1e 0x1605580050016 0xa4a006c10708e9 0x41c00688910942) (w 0x4608185e2801b 0xe4433189db1569 0xb1c07286a4802f 0x7e20685190b26)) (q (w 0xc4c1bb83b30661 0x9e2c5887c8043 0xf142ba8073068d 0x7941a1402b8b56) (w 0x162c18f8254805f 0x161c203855c8073 0xd9c415403d800a 0xf64185404b8bf6))) (q (q (w 0x16608b85a6809f 0x16e40f81e50615 0x2452030c95d0d81 0xb3c41c40658a7e) (w 0x1a62c7841d0ba2 0x1be17083f10859 0x27f203cc2450589 0x102c366407b8846)) (q (w 0x24e21088f68117 0x2ae148841706d9 0x2f6415879d0911 0x1d4a065c09d0d15) (w 0x7d432240cf800a 0x182c31180a103e2 0xfa44d140018002 0x14bc15284688143))))) (q (q (q (q (w 0x2b439e40d189a2 0x1494069c73b000a 0x11411f40e38b0e 0x29400187590502) (w 0xbd4146801f081a 0x164c1c28519059e 0x14dc534401f8a22 0x39613e86b0814b)) (q (w 0x41e117831f0c51 0xb0c1b880730525 0xe142a2854f12da 0x10144e28107063e) (w 0x1c03883710526 0x242003c107070a 0xc7c1c2800712de 0x162c3278008800f))) (q (q (w 0xe140038235011a 0x1e47e8107063e 0xf2c1df80390525 0x105c2f54007800e) (w 0x1d02004c58f0b5e 0x7744504015802a 0x10343e540398ac6 0x79c05980d480e3)) (q (w 0x1f9c0d84073828e 0x36c0dd408d8ad6 0x49404d81be8167 0x2ce05981be8137) (w 0x1fcc38a89350669 0x29206dc6550c32 0x41e32f872b0da6 0x45e21687af117d)))) (q (q (q (w 0x41e09381071159 0x61208dc1931541 0x1a402d411d871e 0x4864ef844080d3) (w 0x992092c2ed0bfd 0x162c1c380270076 0x11043df848e804f 0x9a01dc55706d2)) (q (w 0x9d2013c0050522 0x4be1f1801d055a 0x4c62b585a5062d 0x4d61c284b1116d) (w 0xe14206831d0241 0xf4428182928243 0x1c0908593003e 0x11fc4028292803f))) (q (q (w 0x103426b801f060e 0x12dc071401f870a 0x1d0c00f87891396 0x18744928a48803f) (w 0x41c0fc8731119e 0x2c39e849509d2 0x1e24021838b000a 0x7c133842b0e6e)) (q (w 0x135c1f38a48803f 0x45439d40e3870a 0x1c39a8a99026a 0x1e00f80e30212) (w 0x1c00fc0050e79 0x1ca410a8336800f 0x155c4dc40e3879a 0xa3400380e30176))))))))) (q (q (q (q (q (q (q (q (w 0xe341e687290aea 0x6fc47484788177 0x4fc318877d0ffe 0x1cfc452874309d2) (w 0x160c20584e5008a 0x122c002873d024e 0x20f42b6858b0b32 0x38e00383870c92)) (q (w 0x38c39d82210919 0xe1c39e8649107a 0x1e2439a856b000a 0x2ee05d80070e66) (w 0x155c2d581e502bd 0x133c3ec892f0aaa 0x1cdc50187890052 0xa4a014c0bb000e))) (q (q (w 0x26ec22440e38176 0xbe407183d109aa 0xa601483870406 0x6e2071ca990e69) (w 0x4861e6826b071a 0xe3410a83950199 0x2ec003828f0242 0x178413640cd8052)) (q (w 0x10c39f87310e86 0xf410a85e707d2 0x16ac2e7838d0782 0x2ec39b80cd0526) (w 0x3362ba83cd0052 0x3341bf84d702ed 0x12d2066c0bb000e 0x162c2cc821508fa)))) (q (q (q (w 0xe1c1e880050ada 0xa4a090c029000e 0x1c0908135804e 0x99425141218176) (w 0x1f6c019800309b6 0x226426c8449054a 0x166414984b507a2 0x15b42c583870406)) (q (w 0xa405d8007000a 0x4414940038242 0x2ec00183870406 0x28c2001c0cd0f12) (w 0x18341144007848e 0x117c22e800f0976 0x1e6c0ba81ba801f 0x460fb857f0efa))) (q (q (w 0x17d2014c06d0029 0xed439740338b3e 0x2ee09780d480db 0x22ea032c0651219) (w 0x8400a40cd91ea 0x35609381c08043 0x22ba090c4b90159 0x13a424a882b10f2)) (q (w 0x16742fb8038825f 0x2243ff81708073 0x227c33889c30d86 0x269c0158902826f) (w 0x5a2015c25b063e 0x1dd410c413b8346 0x12fc1db8926828b 0x105c20e8292828f))))) (q (q (q (q (w 0x12b42c387b28293 0x53602187368297 0x11ba0adc00510fd 0x163c3a7415f8afe) (w 0x2ae2c780aa82c7 0xca0b2c37702fd 0x144d240338ac6 0x2fe2c180be82cf)) (q (w 0xad208ec11d0c41 0xe0c0474169892a 0x5d62b5897482e3 0x46a049c58f0125) (w 0x13d4218411b892a 0x1d603b807482ef 0x29a03bc56b0ec5 0x3f405740a7892e))) (q (q (w 0x31607d80c4815f 0x49207dc5fd0599 0x15ac239412586fa 0x5f62b183ba82f3) (w 0x17a0bfc4910f59 0x44410f405f8202 0x4e62bd8138830b 0x42a0a0c49f0281)) (q (w 0x153c01d410b8b0a 0x16ac0f583c88077 0x62e17084108313 0xa9c447896b0269) (w 0xe1c0454135870e 0x134411b84688117 0x1a618f8068831b 0x9920c8c93f1295)))) (q (q (q (w 0x656146834902da 0xfa41b78241025d 0xc7c2c589970146 0x67e1208a588147) (w 0x4f40ab80490335 0x5fc51f80ad1386 0x3ba0d0c1270226 0x22b20d3c36b006e)) (q (w 0x12b40c640cd819a 0x31c06488fc831b 0x642033c06700c6 0xd44a540c7863e) (w 0xb6c25740318062 0x1e2c2748aac806b 0x156431440c98926 0x6462b884b10466))) (q (q (w 0x1cca070c58f01c1 0x5d2003c73d000e 0x1ab414941a983ba 0x179c4478292835b) (w 0x6d61bf81030bc6 0xdfc44785ed0359 0x179c2098292835b 0x1cf435f873a8373)) (q (w 0x13ac03c41bb8e5e 0x26ac491836880f3 0x163c2f785f10aae 0x74c03f80ba837b) (w 0x86c00e890b0666 0xfe200ec3b30f82 0xfbc1d640bb85ba 0x81421081bc837f)))))) (q (q (q (q (q (w 0x4ae09586088387 0xcc34484bf09c1 0x58c1d5403394fe 0xa4a0e2c5a9008a) (w 0x230414941c7882e 0x116022857302c6 0x1962004c0090525 0x1e4426641638496)) (q (w 0xfbc09886888393 0x5f40b180bb0397 0xa4a05dc3b3024a 0x2038c2a700e2) (w 0x14409d4025804a 0x75c465413b89a6 0x5240158368839b 0xe0418f858f134e))) (q (q (w 0x73e26d86e28057 0x19ba036c06d0e69 0x4a409e41d18226 0x295c30441d58082) (w 0x64c21341e78a42 0x2b1c0d941f189e2 0x29940e441f58362 0x7fe15482928393)) (q (w 0x80e39e84930e65 0x1d6149845300e9 0x31c4c189a712ae 0xc7c161816d0122) (w 0x155452282b8840f 0x25bc1034209925e 0x1418f838311fa 0x822103c56d0b16)))) (q (q (q (w 0x8262b684ad099e 0x5440b9c173004d 0xb1c01d816682a3 0xee01e840d0882) (w 0xf617d83050525 0xee1c380050075 0x260c4ab822f00e9 0x5b41618091018e)) (q (w 0xe0c47e896f0ae2 0x162c002831f0616 0x1104366815080eb 0xee1c3840d0076) (w 0x12dc06780ad0ea1 0x143c1d289790dca 0x22dc25686d90b6a 0x24403a87468123))) (q (q (w 0x4dc39e4091874a 0x244067c73b000a 0x22dc256850f0016 0x1cd41da87388123) (w 0xe9404880b500ea 0x1cec36d801e8123 0x23f410d807f064a 0x1cd42c583a50616)) (q (w 0x1d041d9873882a3 0x246048815102cf 0x283c0f48209019d 0xe94287834f0016) (w 0x59c50741518122 0x2461a7809102a2 0x1cec45284e90745 0x57400580630e7a))))) (q (q (q (q (w 0x265416482d504ce 0x118c14986e5140a 0x1f8c2d6855f0312 0xe0c103808f0062) (w 0x141d287550616 0xc62b680910b16 0x107c077836505b1 0xa4c0c08183061a)) (q (w 0x80426c82190e1a 0x62434280fd06ba 0x1ff40bf406383d6 0x1472047c569015a) (w 0x9c40cb810f108e 0x13a424a8127020e 0x1cf426c8293056e 0x12dc2b68189000a))) (q (q (w 0x12dc06981eb06ba 0x17ec39781eb06ba 0x1cfc1d383b1076a 0x24401883a50e6a) (w 0x172c33a40318e72 0x49c076873081df 0x1cfc2ce85f70146 0xe0c002873d0e82)) (q (w 0x23f43de875507d2 0x24401883a500ea 0x3b63fd87348123 0x1bc409c85c30391) (w 0x1934329877d0f36 0x3b439c413989d2 0x1b2018c0310122 0x15b43a181df00ea)))) (q (q (q (w 0x27a42f8406d874a 0x122c073873a8123 0x86c03f859903ca 0x23f42b88417083a) (w 0x1d0c3aa830b0706 0xe94036873d01da 0x1ce4018858b000a 0x1d453987348063)) (q (w 0xe94036c0030e82 0x15ec44a40e78062 0x1cf43a1873f114a 0xfa416d89df06aa) (w 0x268c00684491122 0xc3a080e70212 0xe9401d8387000a 0x424036400d8062))) (q (q (w 0x5cc14983030892 0x341c383a50116 0xfec2f0400d8062 0x7d43bb40318bf6) (w 0x1ac400886190f36 0x1f0c216853f0d7a 0x76c32040118ad6 0xf1c0ce403b83ae)) (q (w 0x1760fe805d00ae 0x1b7a036c19b027d 0xccc2de8315043a 0x22e3e08781066a) (w 0x27e2073c41d1351 0x11ec21340ed8a82 0x17ec24f84e9024e 0x106440f802e827f))))))) (q (q (q (q (q (q (w 0xc5a017c31f1306 0x13fc33e87f302c6 0x5d403b808d0caa 0xdf4043856b0bf6) (w 0x17ec072842c80ef 0x57c0a981f081cb 0x282c50c41518bf6 0x11dc122870482a7)) (q (w 0x88c10e8541005a 0x19543f9833310ae 0x2340ba865b0d9e 0xb61be80870b06) (w 0x564054812b0165 0x30c06083330542 0x36c32d86270fe6 0x160c0d4808d0caa))) (q (q (w 0x77407980870ad6 0x1fcc45c851a8153 0xfb432a86ed0272 0x13a400881b1011a) (w 0xfec08b40118ad6 0x1240cc813e8183 0x1e0434080ba8187 0x22b432d865f0f82)) (q (w 0xbb4092843701b2 0x6fc03c87dc8177 0x73408d80dd01be 0x22b433a80b302fa) (w 0x1f043c081550de2 0x1acc35886b70f9e 0x15ac17680bb0d7a 0x1e62fe8583024e)))) (q (q (q (w 0x2ce47387af09fd 0x6ac01d81d50261 0x1e0404586010b82 0x125c32d865f0f82) (w 0x3b433d403b8ad6 0x23e410e801b0172 0x1242bd84970bb6 0xa7c3c2408b85de)) (q (w 0x124177808b106e 0x22e2ce85f9092e 0x87412582450395 0x1ae400d8273085e) (w 0x197c33087c10d02 0xbbc02484970cb6 0x444000401b81ea 0x18ec30c813d0a42))) (q (q (w 0x37c04b842f0d7a 0x6c45686750136 0x125c02482ef01ea 0x27da000c583024e) (w 0x62c08d843307de 0x3d40cc82f3127a 0xfb42e3401b892a 0x88410e86b707ee)) (q (w 0x48c23d406580ca 0xcca04bc11b0326 0x63c10e84270d26 0x74c0ec82190fba) (w 0x7cc0f783f707da 0x41c0a880e500ee 0x3c427482ed0bf6 0xcea03bc0050e7a))))) (q (q (q (q (w 0xbb42fd843700ca 0x19403b872e80cb 0x1cf4274857b0b6a 0x141aa87350ad6) (w 0x194c3788a6480cb 0x5440f981f50286 0x17ec2b58011020e 0x16d415e84e905da)) (q (w 0x19405a80050e7a 0x46002873506aa 0x16940f788dd14f9 0x20d408281630432) (w 0x1ad40c788a50f36 0x17ec21b870b0d62 0x2a642bd84e905da 0x7b402b80ae80cb))) (q (q (w 0xfa439d80630432 0x4dc398872503de 0x304061810701ca 0x13a417685fb06ea) (w 0x7ac03280f103d6 0x15b4002873d06aa 0x1cd41c380111532 0x181a02bc3750706)) (q (w 0x1d7c38540638bf6 0x75c3ee8193012e 0x18fc31582ed0c26 0x2cc0a384e900c6) (w 0x13041f685fb0b3a 0x12c1fd856b124e 0x1432031c73d05da 0x169412581630252)))) (q (q (q (w 0x12c0a388fb00c6 0x15ec02b874100c7 0xd54176873d09d2 0xe0c39a856b000a) (w 0x1ce439f873306ea 0x15e0068743070e 0xb60e9802d0e5d 0x11639e8045038a)) (q (w 0x1cec44f898100d5 0x1cf45078127008a 0x15b42d48005069e 0x142203bc00506aa) (w 0x8144b885f10b46 0x7430b40978842 0x19d43d0865b096e 0x17c42cb809509ce))) (q (q (w 0x3f404b85550b36 0x1cbc2f98421040a 0x1e4303873b0e62 0x15ac2fe86150b06) (w 0x1cfc507874105da 0xe0c1ba834f0e7a 0x1dc0028355070e 0xe1c02b87390e66)) (q (w 0x12d42cc401d801a 0x1a6055806880af 0x2541cd819f0ce9 0x1cc402d802f083e) (w 0x157c0938031023e 0x1cfc274858b0ae2 0xbe002873d0af6 0xd5401780690e85)))))) (q (q (q (q (q (w 0x142c58057000a 0x254077402f8ae2 0x28c32280c711f2 0x544083873103e6) (w 0x17f42c581270062 0x1cf40a3857b09d2 0x13041768565000a 0x1cf41aa8743124e)) (q (w 0x159439f82ed000a 0x65202bc02f0e82 0x794149830b07b2 0xc7c2c5894b131e) (w 0x16e00280ab0ae2 0x1341f2820f00cd 0x56c28b81bd006e 0x143aa839b132e))) (q (q (w 0x8dc02782c2806f 0x1c9401b81490692 0x73439884db0036 0x1e0437886b90386) (w 0x19d432d865f0cc2 0xc7c39e842b0b06 0x159439f85fd0ae2 0x16c04a80050e82)) (q (w 0x1cea00dc02f00ae 0x1d042fe801b14a2 0x1cfc002873d005e 0x43c02081408037) (w 0x187c301821d031e 0x18ac317828b0432 0xfdc1f681ef03e6 0x39408380f101f2)))) (q (q (q (w 0x194061803102a2 0x21c0448a9903d6 0x13a42fd80110106 0xbb4002873d06aa) (w 0x6c39a881b0e7e 0x1cf409380448023 0x443a18513096a 0x6c39a800506aa)) (q (w 0x13a42bd80628023 0xbe2b582ed0e7a 0x1cc401bc0050385 0xbc3a1873d00f2) (w 0x1cd40088741000a 0xd5439f801b1036 0x1ccc00e8005001a 0x6e01e84468023))) (q (q (w 0x229433a89310cbd 0x69c16d803d012a 0x1cc4467840f111a 0x17dc08381ef03f2) (w 0x9c1aa80030e82 0x15ec39f84e90e72 0x743a180050e7a 0x4439c40278022)) (q (w 0x6f410880708023 0x4400280ab081a 0x6a2008c01d004e 0x1d200ec0391026) (w 0x1fd44838171103e 0x9e18f83890b16 0x50a017c1530909 0x12f40178735010e))))) (q (q (q (q (w 0x7dc069856902fe 0x1dcc3e2802703e6 0x13a43d88731020e 0x1d0c3a084950062) (w 0xe242c580050e7a 0x9e00882670016 0x9c3a080030e71 0x294400c873a804f)) (q (w 0x2c00280270e7a 0x1d8200cc01104ce 0x1d6a013c765017e 0x1d04001875d017e) (w 0x1dcc01385fb0bee 0xe242c580050032 0x6600882670016 0x7ac39a80e30229))) (q (q (w 0x12dc3a08a150056 0x1cec05680bf14a2 0x162c002873d0ee6 0x64133800b0712) (w 0x89402c40118022 0x6ec02982928033 0x23c372866b07ae 0x1439d87430e82)) (q (w 0xe0c18f80110b16 0x5dc0d040278b06 0x5fc2ce85f903ae 0x9c2b2873b0e86) (w 0x122c287800b003e 0x1cd2013c011095a 0x7c39d8743026e 0x143c00580270057)))) (q (q (q (w 0x8a013c011095a 0x2c011802d03d6 0x1cd4002873d0a1e 0x1b8404587248047) (w 0x75c322864711c6 0xb62b5850f03a6 0x9431d808b00d9 0x20c04487150dc2)) (q (w 0x184c2e086450c8e 0x22b433a802d03e6 0x24ac05987570076 0x16742fc87310dfe) (w 0x15ac011874110b6 0x1cd424b81270b06 0xd3c22a873d0e86 0x206c287800b000a))) (q (q (w 0x143c005802b0abe 0x4400680270abe 0x10f40e789848047 0x6d40d6810900ea) (w 0x1ce42b88383063e 0x143c00584ad0056 0x1cd427280ce804b 0x942af87430e72)) (q (w 0x44287800b0046 0x1f5c26d898e8047 0x2ac2b8831f11de 0x1772012c0050706) (w 0x1cec50c844d0032 0x122c012807f0e7a 0xe0c2af8325006e 0x2c011858b000a)))))))) (q (q (q (q (q (q (w 0x14ba00cc0110a1e 0x134c2aa85af03fe 0x24c15785f30346 0x71a012c56f095a) (w 0x3840b08a170652 0x512013c47f0b52 0x74c086821b1522 0x1f0404681b30666)) (q (w 0x23b2015c56b0fce 0x784280852d01ae 0x19d40f780df0e92 0x160c32d86b3115a) (w 0x4ec0a2402d834a 0x22017c105034a 0x8340f080e70a02 0x260d280d1005e))) (q (q (w 0x46403987110741 0x6bc0e9814500a2 0xac03f8009021a 0x694082802d0fce) (w 0x2a4000872f0e4a 0x17a425680250e62 0x143c005834f08aa 0x1d04002873d1036)) (q (w 0x639a856b004e 0x74436586cf0109 0x15ac000873b113e 0x206c39e8735092e) (w 0x8c002800d0032 0x6008850f0016 0x103409a82110379 0x439c8005070e)))) (q (q (q (w 0x143c13480230022 0x14f441d40018022 0xffc4194009819a 0x151c1a6400d849a) (w 0x6609380f68023 0x1ac42df807d03cd 0x8e2b287090c9a 0x10b434e86950d65)) (q (w 0x1540f1402585da 0x22013c1a511c6 0x261238497024e 0x91c24b80a712c1) (w 0x8a015c2ef0092 0x29c004892b03e6 0xca004c59d07e6 0x1fcc359871300de))) (q (q (w 0xecc1bb80211216 0x444334867c8047 0x28b4336834b045a 0x127c490402d86a6) (w 0xcc418c8a2e805f 0xde418983d501fe 0x6bc04081b28063 0xde04f87368067)) (q (w 0x1cfc399816f0e85 0x1400087370e7a 0x2adc39840398e72 0xee2d483e907ea) (w 0x174c3ff82c11475 0x10d441f86b1040a 0x9b4249803b0b1a 0x1cdc39f82ed0b52))))) (q (q (q (q (w 0xe40008037029a 0x3ac25b80e88077 0x106c211881f0f2e 0x1cf43c48731156e) (w 0x14000803b01e6 0x1ccc39780390b52 0x439b403b8e72 0x9425f802c807b)) (q (w 0x1a2c3c685fd030e 0x15940ee83b90c7a 0x1cf424982ed0e82 0x1a016c00506f6) (w 0x166c27385c10faa 0x941f48a170be2 0x7741dc85fd040a 0x143a087310aca))) (q (q (w 0x3cc1bd801f0926 0xf42c28039005a 0x1ccc397873f0076 0x230c03040258e72) (w 0x15b4412854f0aa6 0x10c1658766805b 0x14c429988108073 0x1a1c38081850066)) (q (w 0x172c32681f703e6 0x13a4093827d0cba 0x1d0c1f98033892a 0x99c01c801f0016) (w 0xe601e8585004a 0x1b2c300800f0279 0x42c32987010d0e 0x11340358113029e)))) (q (q (q (w 0x122c093873b0ad2 0x1dcc2b685a90a26 0x99c00f800b0e82 0x99c3d18587002a) (w 0xf40128039002a 0xe61f980bc801f 0x1cd40bd86af0e75 0xc4c1bb846c8077)) (q (w 0x17f401c87430076 0x94133801f0016 0x1cbc00781dd007a 0xc3a0400f8e72) (w 0x6a012c00f0007 0x233c1f488a50bce 0x35401982bb0e62 0x6e2c0842b0bee))) (q (q (w 0x1f7c20a82050121 0x17aa019c095107e 0xd7c1d283e90022 0x139c29e8541110e) (w 0x14d400388bb00fe 0x1f9c3c086d3100e 0x19d432d865f0cc2 0x6c3a185870066)) (q (w 0x7742b28581071a 0x1ccc12380050406 0x4600f80010e6e 0x4439a83790f19) (w 0xc00087370e66 0x1dca008c73f001e 0x48439d8391023a 0x246200dc01f0b6a)))))) (q (q (q (q (w 0x1cec3a184b10ade 0x7c1c88121003a 0x99c005801b0e6a 0x1cbc012800f0022) (w 0x5bc4a78742801f 0x7c39c87330e82 0x460008737001e 0xb43a1808f0f89)) (q (w 0x7c3a083db129e 0x441c78267001e 0x439b80150e6a 0x8d40c840118e7e) (w 0xe00180108037 0x17c434589e910dd 0xfd439880fd040a 0x46002873d07d2))) (q (q (w 0xf1c01f80c500bd 0x17403d87f7119a 0xac04a867b0e4a 0x3f4123868b014e) (w 0x760b78743040a 0x9600280cb0e79 0x44012801d0e61 0x1439e816f0e86)) (q (w 0x1cdc0078733006e 0x1cea00ec0010e72 0x1d0c0bd802d8242 0xd201bc01f07e6) (w 0xe94097804b0482 0x1cec0bd801b0e86 0xdc00f838f0242 0x439c8737003a)))) (w 0x1ac00f0006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,215),(1,1966204),(2,231),(3,108207347258568021572911191),(4,21270224108097181273365209339444928572),(5,917576),(6,2596462902913799227181066699292751),(7,1966236),(8,631421961377435358490398482505),(9,1531277205459083284),(10,8322211925),(11,1148541613527793821),(12,3837386686477556563990),(13,8449599696438547783837),(14,1080987070167056497),(15,102),(16,12544308441011423191108),(17,65799382249302675962067665359563423804),(18,48384350691359),(19,345768926515655553145463439377432333918344),(20,572010484829167689),(21,31133418946813750225215505),(22,125352715100263),(23,13208440776058034905161),(24,1416255228240622527776152320790389405616586758),(25,9408920467961377644567),(26,1080987070166343768),(27,64382716048608717131472983),(30,86),(37,2576175538829538359203331123642448),(80,1013430876934217823),(82,13208422760010325221414),(83,15237474528978331689033),(86,7248601189),(88,9224385467181551575197),(91,3800484190580187119624),(100,2576175540341064595613143198580774),(102,468430992672604222),(125,314474553079750605192651513876),(127,188573156884518),(144,68727060881509),(150,463919145969926151),(151,4686036006804967374918),(153,3800484193329906098249),(165,1148550411500396757),(178,1540284404713824287),(180,13208400243661388660783),(181,8302007725051845279901),(183,4685981958111478079561),(188,396363501956308997),(189,140203102216393),(198,1085493418573537444),(205,4132331908230449299472),(219,1022571721747150195846537592895),(220,68010305574074396729147551),(224,4686036006803893174303),(242,1031444175731146949),(253,4648863266889523363870),(277,30225949719762040749342724),(292,396364601467936775),(322,1148541614333091997),(332,463926292795433022),(343,140203907473567),(349,38388006967746292265566256),(369,3579064714901120663583),(421,218258896773124),(426,131956832010345),(513,237713202851774116047855403052),(656,20670554157),(658,135255299989705),(722,218258762539014),(741,770037394747716157782482468902),(745,3383639),(754,14093884498193632993367),(755,8302021240249243664543),(756,140203907653848),(760,140203706269886),(773,222652312633348),(777,38690238328066110912954388),(780,3547445),(796,39713282814691634527534510238354243622),(797,3547433),(802,222105241501740),(811,1085493419445952708),(819,9408947495606255083677),(826,170432221995030),(837,463919145969852438),(846,2596428234849711257023324615229513),(854,8892344072205713907872),(873,3481959),(875,463926291855884348),(884,3800484190580187119638),(887,103366958029716727928602697),(889,462804790228369313125336558615152981753860),(895,576529479968194605),(908,49183545469678077968726842425200394244),(930,1085471974472425533),(939,76775681921134053354365087),(952,1148553159608090783),(960,3416445),(961,2721006734309716665630100867091569701932408852),(962,21270183535851542844599138460688384080),(963,21270183535851542844599138460688384032),(966,562998337772101661),(975,14020097521898996146268),(989,2941271),(992,3416405),(994,15637184584),(999,3547447),(1023,3383655),(1027,3514711),(1049,21270224100669843269094320548461822022),(1055,10603913239),(1071,1837530776884428881),(1081,99139628564472732379062342),(1090,103367511454560235886788630),(1093,8892344075504450134176),(1110,20804591678),(1117,1612345848116297798),(1123,1148550408748392593),(1127,10805313566),(1163,1148557009375371469),(1170,8302007724501753921695),(1173,576530579479912495),(1203,39713282832025515455812407327766315088),(1260,224855832305670),(1263,123709689569481),(1275,37783101318059662709833774),(1296,911162558709727166457323298889),(1302,1783478785128718412),(1309,140204511707326),(1311,69825901404208),(1342,217710886076465),(1343,1783494178157273166),(1358,87046828413307655228211228),(1371,140204511576223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2350030 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x4bc2e583510ce9 0x49c39d817b0e86 0x7c24a85810242 0x17f439b8037006a) (w 0x7400087390006 0x1bac510401d8e7e 0x65c0f9840313ee 0x3241fe83ff0ffe)) (q (w 0x4bc495802f0576 0x16042fb859d09d2 0x1a2a017c247024e 0x2841af4035907e) (w 0x1b4c40388bb0a82 0x27433a865f0cc2 0xbc3a182850e62 0xf3c1c6842b048e))) (q (q (w 0x1cdc399801f0b02 0xc002800106aa 0xb201bc00f003a 0xe34001801f0036) (w 0xdc007801d079e 0x4434e401b8e7e 0x5bc18983b30e86 0x1cd400f85fd06f6)) (q (w 0x439c87370e66 0x4600d8003001e 0x1f043c0879f0de5 0x20cc38d82e9049e) (w 0x179404180890096 0x13a407d83f3001a 0xddc18985fd0b3a 0x2943c1400d8766)))) (q (q (q (w 0x7ec08684ed02d2 0x1ffc45681b302ca 0x76c3e786190ba6 0x4c309869b0d22) (w 0xecc1bb85fd0aca 0x4e09384950b02 0x217c25f859b12cd 0xfac5168ab70be2)) (q (w 0x7610285fd07d2 0x17f43c28a9d0f0d 0x28ec53e8638805b 0xb42cd853d0b42) (w 0x18b400f84950bfa 0x1c62016c731040a 0x1a6c0eb81ab0c76 0x12fc11580210046))) (q (q (w 0x12542fe85650982 0x862d280890106 0x1604398801d0059 0x84171801f092a) (w 0x15bc00989d90b4a 0x484096873b0f8a 0x159400780b5024e 0x1d0c1d983770626)) (q (w 0x6c39a801f001a 0x1ce400180010e6e 0x3639f801104ce 0x1d0a008c01b0e69) (w 0x1401780190066 0xde400f82470856 0x41aa87370e66 0x440068003000a))))) (q (q (q (q (w 0x5ac05889de8023 0x1494492854f0aa6 0x1d0c0e0873b0e62 0x42400b81270242) (w 0x4401e801f0722 0x1cfc0068003001e 0x6e444582928007 0x361c686ad0bce)) (q (w 0x3e14981e50cad 0x55c0f981f70335 0xac0568299147e 0x91c001850f0dae) (w 0x439b83f3003e 0x14bc43980268023 0x12b400284cf0eae 0x1d12009c101034a))) (q (q (w 0x1d042fc80090eae 0x254392867b0026 0x12b4345802b014e 0x143c00280110e76) (w 0x91c24b842b0006 0x1cdc3a183f3003e 0x9439b40098002 0x2600487310002)) (q (w 0x11c00780b70e75 0x28b455b834b0aaa 0x49c000873707d2 0x1dc41498295003e) (w 0xc1578587040a 0x1cec086818c801f 0x231c0e986d7035e 0xac05387250c9a)))) (q (q (q (w 0x245c3a08565001e 0xabc10287710526 0x161c00180350d16 0x439b801f048e) (w 0x143c00580090e6a 0x40c00640098006 0x439b801f006a 0x2c00487390006)) (q (w 0x2639a80030a1e 0xe4c2f481330e75 0xc002873d0e86 0xecc21582670656) (w 0x439b8029002a 0x1eec003400f8012 0x99c1ff84f30dde 0x6da003c4970b02))) (q (q (w 0x148437f864d0bae 0xc40f981f70c8a 0x142ce800714fe 0xd2c09380150ad6) (w 0x91c00c80990c16 0x9240bc801f092e 0x439b80090626 0x161c20a8666800b)) (q (w 0xc39780050e86 0x543c6801f006a 0x400787390e6e 0xc287800b0012) (w 0x1cc4467800c800b 0x33407f8884800f 0x49c2c0840103f2 0x52c39d4009813a)))))) (q (w 0x27400486e90e86 0x1ce439a8127000e 0xdec1bc8247092e 0x1cdc001850f0016) (w 0xf80050002 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h92 h96 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u20 := (R (R (R Z3922 u12 12) u76 76) u84 84)
  have u26 := (R (R (R Z3923 u12 12) u76 76) u90 90)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2350030 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u96 Z1587 96),Z2401,Z3318⟩,⟨(R u26 Z465 26),Z1866,Z2641,Z3656⟩,⟨(R u96 Z811 96),Z2049,Z2841,Z3854⟩,⟨(R u85 Z1158 85),Z2251,(R u57 Z3013 57),(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1726,Z2427,Z3412⟩,⟨(R Z534 u12 12),(R u37 Z1912 37),(R Z2668 u60 60),Z3719⟩,⟨(R u27 (R u20 Z941 20) 27),(R u121 Z2096 121),Z2884,Z3885⟩,⟨(R u96 Z1222 96),(R u101 Z2322 101),(R u57 Z3112 57),(R u96 Z1222 96)⟩⟩,⟨⟨(R u20 Z151 20),Z1765,(R Z2482 u128 128),Z3521⟩,⟨Z694,(R u37 Z1971 37),Z2768,Z3774⟩,⟨(R (R u20 Z1015 20) u28 28),Z2158,(R u57 Z2926 57),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u27 (R Z1367 u25 25) 27),Z2358,Z3181,(R u27 (R Z1367 u25 25) 27)⟩⟩,⟨⟨Z401,Z1811,Z2567,Z3578⟩,⟨Z747,Z2019,(R Z2802 u117 117),Z3817⟩,⟨(R u85 Z1108 85),Z2197,(R u57 Z2951 57),Z4147⟩,⟨(R u96 Z1529 96),Z2377,Z3234,(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1599,Z2412,Z3323⟩,⟨(R u26 Z479 26),Z1870,Z2645,Z3665⟩,⟨(R u96 Z819 96),Z2058,(R Z2855 u117 117),Z3873⟩,⟨(R u85 Z1168 85),(R u124 Z2257 124),(R u124 (R u121 Z3027 121) 124),(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z101 1),(R Z1734 u33 33),Z2432,Z3465⟩,⟨Z621,(R u101 Z1934 101),Z2679,Z3735⟩,⟨(R u20 Z946 20),(R Z2112 u97 97),(R Z2906 u128 128),Z3897⟩,⟨(R (R (R Z1282 u81 81) u90 90) u91 91),Z2332,(R u121 Z3132 121),(R (R (R Z1282 u81 81) u90 90) u91 91)⟩⟩,⟨⟨(R u20 Z160 20),Z1774,(R Z2487 u128 128),Z3540⟩,⟨Z712,(R u101 Z1986 101),(R Z2776 u53 53),Z3780⟩,⟨(R u85 Z1066 85),Z2167,(R u121 Z2932 121),Z3971⟩,⟨(R u85 Z1475 85),Z2365,Z3192,(R u85 Z1475 85)⟩⟩,⟨⟨Z405,Z1820,Z2590,Z3610⟩,⟨Z771,Z2025,Z2811,Z3825⟩,⟨Z1128,Z2217,(R u57 (R u26 Z2955 26) 57),Z4167⟩,⟨(R u96 Z1541 96),Z2382,Z3251,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 (R u92 Z1638 92) 96),Z2416,Z3331⟩,⟨(R (R Z506 u76 76) u90 90),(R u101 Z1895 101),(R u20 Z2651 20),Z3707⟩,⟨(R u26 (R u20 Z897 20) 26),Z2064,Z2861,Z3877⟩,⟨(R u20 Z1188 20),(R u124 Z2266 124),(R u121 Z3039 121),(R u20 Z1188 20)⟩⟩,⟨⟨(R u65 Z116 65),Z1750,Z2458,Z3508⟩,⟨Z648,(R u101 Z1938 101),(R u124 Z2687 124),Z3758⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),Z2138,(R u57 Z2915 57),(R (R Z3919 u12 12) u76 76)⟩,⟨(R (R u26 (R Z1311 u25 25) 26) u28 28),Z2340,(R u121 Z3144 121),(R (R u26 (R Z1311 u25 25) 26) u28 28)⟩⟩,⟨⟨Z287,(R Z1788 u33 33),(R u121 Z2516 121),Z3566⟩,⟨Z721,(R u101 Z1997 101),Z2791,Z3787⟩,⟨(R u21 Z1080 21),Z2179,(R u121 Z2936 121),Z4116⟩,⟨Z1496,Z2369,(R Z3208 u128 128),Z1496⟩⟩,⟨⟨(R u65 Z434 65),Z1842,Z2594,Z3635⟩,⟨Z777,Z2030,Z2815,Z3829⟩,⟨(R u21 Z1133 21),Z2221,(R u124 (R u121 Z2975 121) 124),(R u21 Z1133 21)⟩,⟨(R u27 Z1565 27),Z2387,(R Z3261 u128 128),(R u27 Z1565 27)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R u96 Z1656 96) u128 128),Z2421,Z3339⟩,⟨(R u27 Z528 27),(R u37 Z1907 37),Z2659,Z3713⟩,⟨Z928,(R u57 Z2076 57),Z2874,Z3881⟩,⟨(R u20 Z1201 20),(R u101 Z2311 101),(R (R u124 Z3099 124) u128 128),(R u20 Z1201 20)⟩⟩,⟨⟨(R u65 Z128 65),Z1758,Z2462,Z3514⟩,⟨Z677,(R u37 Z1959 37),Z2764,Z3762⟩,⟨(R (R u20 Z1010 20) u28 28),Z2142,(R u57 Z2920 57),(R (R Z3931 u12 12) u76 76)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z2345,Z3173,(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩⟩,⟨⟨(R Z349 u69 69),Z1799,Z2547,Z3572⟩,⟨Z734,Z2009,Z2796,Z3800⟩,⟨(R u21 Z1086 21),Z2193,(R u121 Z2942 121),Z4132⟩,⟨(R u26 Z1517 26),Z2373,Z3227,(R u26 Z1517 26)⟩⟩,⟨⟨(R u65 Z443 65),Z1849,Z2619,Z3651⟩,⟨(R (R Z798 u12 12) u32 32),Z2045,Z2837,Z3835⟩,⟨(R u21 Z1144 21),Z2225,Z2999,(R u21 Z1144 21)⟩,⟨(R u27 Z1572 27),Z2391,Z3267,(R u27 Z1572 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1588 96),Z2406,Z3319⟩,⟨(R u26 Z469 26),Z1867,Z2642,Z3658⟩,⟨(R u96 Z813 96),Z2051,Z2849,Z3861⟩,⟨(R u85 Z1159 85),(R u124 Z2252 124),(R u57 (R u27 Z3014 27) 57),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1727,Z2428,Z3427⟩,⟨Z556,(R u37 Z1913 37),Z2674,Z3721⟩,⟨(R u20 Z943 20),(R u121 Z2100 121),Z2885,Z3886⟩,⟨(R u96 Z1223 96),Z2325,(R u57 Z3117 57),(R u96 Z1223 96)⟩⟩,⟨⟨(R u20 Z153 20),Z1770,(R Z2484 u128 128),Z3522⟩,⟨Z697,(R u37 Z1974 37),Z2769,Z3775⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2164,(R u57 (R Z2929 u25 25) 57),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u21 Z1449 21),Z2359,Z3182,(R u21 Z1449 21)⟩⟩,⟨⟨Z402,(R Z1813 u97 97),Z2579,Z3579⟩,⟨Z749,Z2020,(R Z2803 u117 117),Z3820⟩,⟨(R u85 Z1109 85),Z2201,(R u57 Z2952 57),Z4150⟩,⟨(R u96 Z1530 96),Z2378,Z3235,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨Z35,(R Z1605 u91 91),Z2413,Z3325⟩,⟨(R Z481 u12 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2647,Z3668⟩,⟨(R u96 Z823 96),Z2059,(R Z2856 u117 117),Z3874⟩,⟨(R u85 Z1170 85),Z2260,(R u124 (R u121 Z3028 121) 124),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1735 u33 33),Z2435,Z3470⟩,⟨(R Z639 u5 5),(R u101 Z1935 101),(R u124 Z2681 124),Z3737⟩,⟨(R u27 Z954 27),Z2117,(R Z2907 u128 128),Z3910⟩,⟨(R u26 Z1305 26),Z2333,(R u121 Z3137 121),(R u26 Z1305 26)⟩⟩,⟨⟨(R Z163 u12 12),Z1775,Z2488,Z3545⟩,⟨Z718,(R u101 Z1987 101),(R Z2777 u53 53),Z3783⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2168,(R u121 Z2933 121),Z3980⟩,⟨(R u85 Z1481 85),Z2366,(R Z3205 u128 128),(R u85 Z1481 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1822,Z2591,Z3613⟩,⟨Z773,Z2026,Z2812,Z3826⟩,⟨Z1129,Z2218,(R u57 (R u26 Z2956 26) 57),Z1129⟩,⟨(R u96 Z1542 96),Z2383,(R Z3258 u128 128),(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 (R u92 Z1643 92) 96),Z2417,Z3333⟩,⟨(R (R Z509 u76 76) u90 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2653,Z3708⟩,⟨(R u26 (R u20 Z898 20) 26),(R u57 Z2067 57),Z2862,Z3878⟩,⟨(R u20 Z1189 20),(R Z2271 u76 76),(R u124 (R u92 Z3088 92) 124),(R u20 Z1189 20)⟩⟩,⟨⟨(R u65 Z117 65),Z1752,Z2459,Z3509⟩,⟨(R Z670 u69 69),(R u101 Z1939 101),(R u124 Z2690 124),Z3759⟩,⟨(R u20 Z992 20),Z2139,(R u57 Z2916 57),(R (R Z3928 u12 12) u76 76)⟩,⟨(R (R u26 (R Z1312 u25 25) 26) u28 28),Z2341,(R Z3155 u117 117),(R (R u26 (R Z1312 u25 25) 26) u28 28)⟩⟩,⟨⟨Z331,(R Z1791 u33 33),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3568⟩,⟨Z722,(R u101 Z1998 101),Z2792,Z3789⟩,⟨(R u21 Z1081 21),Z2188,(R u121 Z2937 121),Z4117⟩,⟨Z1500,Z2370,(R Z3210 u128 128),Z1500⟩⟩,⟨⟨(R u65 Z437 65),Z1843,Z2615,Z3639⟩,⟨Z781,Z2031,Z2823,Z3830⟩,⟨(R u21 Z1141 21),Z2222,(R u121 Z2977 121),(R u21 Z1141 21)⟩,⟨(R u27 Z1566 27),Z2388,(R Z3262 u128 128),(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1712,Z2424,Z3341⟩,⟨(R u27 Z529 27),(R u37 Z1908 37),(R u20 Z2660 20),Z3715⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),(R u57 Z2080 57),Z2880,Z3882⟩,⟨(R Z1206 u32 32),(R u101 Z2316 101),Z3105,(R Z1206 u32 32)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1760 u97 97),Z2463,Z3515⟩,⟨Z683,(R u37 Z1960 37),Z2765,Z3763⟩,⟨(R (R u20 Z1011 20) u28 28),Z2143,(R u57 Z2921 57),(R (R Z3932 u12 12) u76 76)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z2346,Z3178,(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩⟩,⟨⟨(R Z352 u69 69),Z1800,Z2562,Z3574⟩,⟨Z736,Z2011,Z2797,Z3810⟩,⟨(R u85 Z1103 85),Z2194,(R u121 Z2943 121),Z4133⟩,⟨(R u26 Z1518 26),Z2374,Z3231,(R u26 Z1518 26)⟩⟩,⟨⟨(R u65 Z449 65),Z1855,Z2630,Z3652⟩,⟨Z805,Z2046,Z2838,Z3837⟩,⟨(R u21 Z1145 21),Z2228,(R u57 Z3010 57),(R u21 Z1145 21)⟩,⟨(R Z1577 u32 32),Z2392,Z3272,(R Z1577 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1589 96),Z2409,Z3321⟩,⟨(R u26 Z476 26),Z1868,Z2643,Z3661⟩,⟨(R u96 Z817 96),Z2052,Z2850,Z3866⟩,⟨(R u85 Z1166 85),Z2254,(R u57 (R u27 Z3015 27) 57),(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1728,Z2429,Z3447⟩,⟨(R (R Z559 u76 76) u91 91),(R u101 Z1932 101),(R u124 Z2675 124),Z3722⟩,⟨(R u27 (R u20 Z944 20) 27),(R u121 Z2102 121),Z2886,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u96 Z1228 96),Z2329,(R u57 Z3118 57),(R u96 Z1228 96)⟩⟩,⟨⟨Z154,Z1771,(R Z2485 u128 128),Z3524⟩,⟨Z705,Z1983,Z2770,Z3776⟩,⟨(R u85 Z1060 85),Z2165,(R u121 Z2930 121),Z3940⟩,⟨(R u21 Z1455 21),Z2361,Z3183,(R u21 Z1455 21)⟩⟩,⟨⟨Z403,(R Z1814 u97 97),Z2588,Z3598⟩,⟨Z756,Z2022,(R Z2804 u117 117),Z3821⟩,⟨(R u85 Z1111 85),Z2205,(R u57 (R u26 Z2953 26) 57),Z4153⟩,⟨Z1536,Z2379,Z3236,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 (R u92 Z1633 92) 96),Z2414,Z3327⟩,⟨Z492,(R u101 Z1889 101),Z2648,Z3670⟩,⟨Z883,Z2062,(R Z2858 u117 117),Z3875⟩,⟨(R u85 Z1171 85),(R u124 Z2261 124),(R u121 Z3036 121),(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1737 u33 33),Z2456,Z3471⟩,⟨Z645,(R u101 Z1936 101),(R u124 Z2684 124),Z3752⟩,⟨(R u27 Z956 27),Z2128,(R Z2910 u128 128),Z3911⟩,⟨(R (R u26 (R Z1309 u25 25) 26) u28 28),Z2335,(R u121 Z3138 121),(R (R u26 (R Z1309 u25 25) 26) u28 28)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z1782,(R u57 Z2490 57),Z3563⟩,⟨Z719,(R u101 Z1995 101),(R Z2778 u53 53),Z3784⟩,⟨(R u21 Z1077 21),Z2169,(R u121 Z2934 121),Z4107⟩,⟨(R u85 Z1490 85),Z2367,(R Z3206 u128 128),(R u85 Z1490 85)⟩⟩,⟨⟨(R u1 Z411 1),Z1839,Z2592,Z3620⟩,⟨Z774,Z2028,Z2813,Z3827⟩,⟨(R u21 Z1130 21),Z2219,(R u124 (R u121 Z2973 121) 124),(R u21 Z1130 21)⟩,⟨Z1546,Z2385,(R Z3259 u128 128),Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 (R u92 Z1644 92) 96),Z2418,Z3335⟩,⟨Z512,Z1905,(R u20 Z2654 20),Z3710⟩,⟨(R u20 Z899 20),(R u57 Z2070 57),Z2863,Z3879⟩,⟨(R u20 Z1194 20),Z2299,(R u124 (R u92 Z3094 92) 124),(R u20 Z1194 20)⟩⟩,⟨⟨(R u65 Z118 65),Z1753,Z2460,Z3510⟩,⟨Z671,(R u101 Z1941 101),(R Z2696 u84 84),Z3760⟩,⟨(R u20 Z995 20),Z2140,(R u57 Z2917 57),(R (R Z3929 u12 12) u76 76)⟩,⟨(R u26 (R Z1313 u25 25) 26),Z2342,Z3158,(R u26 (R Z1313 u25 25) 26)⟩⟩,⟨⟨Z334,Z1796,Z2541,Z3569⟩,⟨Z723,(R u101 Z1999 101),Z2793,Z3791⟩,⟨(R u21 Z1083 21),Z2191,(R u121 Z2939 121),Z4120⟩,⟨(R u26 Z1506 26),Z2371,Z3211,(R u26 Z1506 26)⟩⟩,⟨⟨(R u65 Z440 65),Z1844,Z2616,Z3641⟩,⟨Z786,Z2042,Z2824,Z3832⟩,⟨(R u21 Z1142 21),Z2223,(R u121 Z2978 121),(R u21 Z1142 21)⟩,⟨(R u27 Z1570 27),Z2389,Z3263,(R u27 Z1570 27)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1723,Z2425,Z3351⟩,⟨(R u27 Z531 27),(R u37 Z1910 37),(R u20 Z2663 20),Z3716⟩,⟨(R (R (R Z933 u81 81) u84 84) u90 90),(R u57 Z2083 57),Z2881,Z3883⟩,⟨(R u96 Z1216 96),(R u101 Z2317 101),(R u57 Z3106 57),(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1761 u97 97),Z2465,Z3517⟩,⟨Z684,(R u37 Z1961 37),Z2766,Z3764⟩,⟨(R (R u20 Z1013 20) u28 28),Z2145,(R u57 Z2923 57),(R (R Z3933 u12 12) u76 76)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z2348,Z3179,(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩⟩,⟨⟨Z382,Z1801,Z2563,Z3575⟩,⟨Z741,Z2016,Z2798,Z3813⟩,⟨(R u85 Z1106 85),Z2195,(R u121 Z2945 121),Z4134⟩,⟨(R u26 Z1519 26),Z2375,Z3232,(R u26 Z1519 26)⟩⟩,⟨⟨(R u65 Z450 65),Z1856,Z2636,Z3653⟩,⟨(R u96 Z806 96),Z2047,Z2839,Z3840⟩,⟨Z1154,Z2234,(R u57 Z3011 57),Z1154⟩,⟨(R u96 Z1582 96),Z2394,Z3278,(R u96 Z1582 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1595,Z2411,Z3322⟩,⟨(R u26 Z478 26),Z1869,Z2644,Z3663⟩,⟨Z818,Z2054,Z2851,Z3868⟩,⟨(R u85 Z1167 85),(R u124 Z2255 124),(R u124 (R u121 Z3026 121) 124),(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1732,Z2430,Z3456⟩,⟨Z619,(R u101 Z1933 101),(R u124 Z2678 124),Z3724⟩,⟨(R u27 (R u20 Z945 20) 27),(R u121 Z2106 121),Z2889,Z3896⟩,⟨(R Z1231 u84 84),Z2330,(R u57 Z3124 57),(R Z1231 u84 84)⟩⟩,⟨⟨(R u20 Z157 20),Z1773,(R Z2486 u128 128),Z3525⟩,⟨Z708,(R u101 Z1985 101),Z2771,Z3778⟩,⟨(R u85 Z1062 85),Z2166,(R u121 Z2931 121),Z3950⟩,⟨(R u21 Z1456 21),Z2362,Z3184,(R u21 Z1456 21)⟩⟩,⟨⟨Z404,Z1818,Z2589,Z3602⟩,⟨Z759,Z2023,Z2806,Z3823⟩,⟨(R u85 Z1112 85),Z2211,(R u57 Z2954 57),Z4163⟩,⟨(R u96 Z1540 96),Z2381,Z3237,(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 (R u92 Z1637 92) 96),Z2415,Z3328⟩,⟨Z503,(R u101 Z1891 101),Z2650,Z3680⟩,⟨(R u26 (R u20 Z894 20) 26),Z2063,Z2859,Z3876⟩,⟨Z1182,(R u124 Z2263 124),(R u121 Z3037 121),Z1182⟩⟩,⟨⟨(R u1 Z104 1),Z1749,Z2457,Z3475⟩,⟨Z647,(R u101 Z1937 101),Z2685,Z3756⟩,⟨Z981,Z2132,(R Z2911 u128 128),(R (R Z3918 u12 12) u76 76)⟩,⟨(R (R u26 (R Z1310 u25 25) 26) u28 28),Z2336,(R u121 Z3143 121),(R (R u26 (R Z1310 u25 25) 26) u28 28)⟩⟩,⟨⟨Z284,Z1785,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3564⟩,⟨Z720,(R u101 Z1996 101),Z2790,Z3786⟩,⟨(R u21 Z1078 21),Z2170,(R u121 Z2935 121),Z4110⟩,⟨(R u85 Z1493 85),Z2368,(R Z3207 u128 128),(R u85 Z1493 85)⟩⟩,⟨⟨(R Z429 u25 25),Z1841,Z2593,Z3632⟩,⟨Z775,Z2029,Z2814,Z3828⟩,⟨(R u21 Z1131 21),Z2220,(R u124 (R u121 Z2974 121) 124),(R u21 Z1131 21)⟩,⟨Z1553,Z2386,(R Z3260 u128 128),Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 (R u92 Z1649 92) 96),Z2420,Z3337⟩,⟨(R u27 Z524 27),(R u37 Z1906 37),(R u20 Z2657 20),Z3712⟩,⟨(R u26 Z903 26),(R u57 Z2074 57),Z2868,Z3880⟩,⟨(R u20 Z1195 20),(R u101 Z2304 101),(R u124 (R u92 Z3098 92) 124),(R u20 Z1195 20)⟩⟩,⟨⟨(R u65 Z127 65),Z1755,Z2461,Z3512⟩,⟨Z672,Z1958,Z2753,Z3761⟩,⟨(R u20 Z1001 20),Z2141,(R u57 Z2919 57),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u27 Z1358 27),Z2343,Z3167,(R u27 Z1358 27)⟩⟩,⟨⟨Z335,Z1797,Z2542,Z3570⟩,⟨Z730,(R u101 Z2000 101),Z2794,Z3792⟩,⟨(R u21 Z1085 21),Z2192,(R u121 Z2940 121),Z4122⟩,⟨(R u26 Z1507 26),Z2372,Z3220,(R u26 Z1507 26)⟩⟩,⟨⟨(R u65 Z441 65),Z1846,Z2618,Z3645⟩,⟨Z792,Z2043,(R Z2829 u53 53),Z3833⟩,⟨(R u21 Z1143 21),Z2224,(R u121 Z2980 121),(R u21 Z1143 21)⟩,⟨(R u27 Z1571 27),Z2390,Z3266,(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1724,Z2426,Z3410⟩,⟨(R u27 Z532 27),(R u37 Z1911 37),(R u20 Z2666 20),Z3718⟩,⟨Z936,(R u121 Z2093 121),Z2882,Z3884⟩,⟨(R u96 Z1217 96),(R u101 Z2320 101),(R u57 Z3111 57),(R u96 Z1217 96)⟩⟩,⟨⟨Z141,(R Z1763 u97 97),Z2472,Z3519⟩,⟨Z690,(R u37 Z1970 37),Z2767,Z3769⟩,⟨(R (R u20 Z1014 20) u28 28),Z2154,(R u57 Z2924 57),(R (R Z3936 u12 12) u76 76)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z2356,Z3180,(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩⟩,⟨⟨Z400,Z1808,Z2565,Z3577⟩,⟨Z743,Z2017,Z2799,Z3816⟩,⟨(R u85 Z1107 85),Z2196,Z2946,Z4144⟩,⟨(R Z1524 u32 32),Z2376,Z3233,(R Z1524 u32 32)⟩⟩,⟨⟨Z459,Z1865,Z2639,Z3654⟩,⟨Z807,Z2048,Z2840,Z3841⟩,⟨(R u85 Z1156 85),Z2250,(R u57 (R u27 Z3012 27) 57),(R u85 Z1156 85)⟩,⟨(R u96 Z1583 96),Z2399,Z3317,(R u96 Z1583 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
