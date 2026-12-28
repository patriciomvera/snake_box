import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2752535 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 56630687883271) (lf 10603724830) (lf 9518817198302440767492)) (node (lf 47832447049751) (lf 53332690001951) (lf 47832447049751) (lf 47832447049751)) (node (lf 100616656707719) (lf 2007219) (lf 100616656707719) (lf 100616656707719)) (node (lf 9076653869361651925158) (lf 3260715) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 4764803079) (lf 1794243) (lf 12080382004) (lf 4764803079)) (node (lf 6789122479188201341064) (lf 9076870068535266394310) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1433773) (lf 16577781943) (lf 1433773) (lf 1433773)) (node (lf 12416639145) (lf 3227975) (lf 12416639145) (lf 12416639145))) (node (node (lf 110512261111941) (lf 132505178595529) (lf 876608) (lf 110512261111941)) (node (lf 53328528777241) (lf 128108608430249) (lf 53328528777241) (lf 53328528777241)) (node (lf 26941055115281) (lf 1148555360443547838) (lf 26941055115281) (lf 26941055115281)) (node (lf 35738356244535) (lf 3539287) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1677893637) (lf 1777753) (lf 15435874390) (lf 1677893637)) (node (lf 55528894275589) (lf 140203907735783) (lf 55528894275589) (lf 55528894275589)) (node (lf 12282388627) (lf 3514795) (lf 12282388627) (lf 12282388627)) (node (lf 565315) (lf 3391859) (lf 565315) (lf 565315)))) (node (node (node (lf 1597573) (lf 1646665) (lf 1335360) (lf 1597573)) (node (lf 100615985488019) (lf 122610177917086) (lf 100615985488019) (lf 100615985488019)) (node (lf 8486322024707295297670) (lf 2056419) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1515577) (lf 3424565) (lf 1515577) (lf 1515577))) (node (node (lf 9597689991) (lf 15906513101) (lf 109963377180726) (lf 9597689991)) (node (lf 6936696433977169445004) (lf 9076870068535266164902) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7315267629) (lf 1108019664322756792) (lf 7315267629) (lf 7315267629)) (node (lf 12416524441) (lf 3195211) (lf 12416524441) (lf 12416524441))) (node (node (lf 96217938927759) (lf 745555) (lf 13422362691) (lf 96217938927759)) (node (lf 88521357631641) (lf 893035) (lf 88521357631641) (lf 88521357631641)) (node (lf 132503030849681) (lf 1040481) (lf 132503030849681) (lf 132503030849681)) (node (lf 34638307647519) (lf 3391845) (lf 34638307647519) (lf 34638307647519))) (node (node (lf 99516071190675) (lf 53332287348809) (lf 1925216) (lf 99516071190675)) (node (lf 810742502000967812) (lf 1085498367919587536) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11363446580124630417428) (lf 3408153) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1630403) (lf 3219847) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1597587) (lf 119311039013063) (lf 11274813480) (lf 1597587)) (node (lf 1253401) (lf 13134568226422340206628) (lf 1253401) (lf 1253401)) (node (lf 89464347826474012186542088) (lf 7986798679) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35737953558569) (lf 3359031) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 22541666164743) (lf 14027448519) (lf 12214689846) (lf 22541666164743)) (node (lf 52231030431767) (lf 57731273498665) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228259887) (lf 1007675) (lf 4228259887) (lf 4228259887)) (node (lf 4094124085) (lf 3391829) (lf 4094124085) (lf 4094124085))) (node (node (lf 7674638256168252833928) (lf 186922882973764) (lf 819267) (lf 7674638256168252833928)) (node (lf 1368227) (lf 2056427) (lf 1368227) (lf 1368227)) (node (lf 3691421747) (lf 925761) (lf 3691421747) (lf 3691421747)) (node (lf 140200551866527) (lf 3359079) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 47830433718291) (lf 5973286937) (lf 15435915366) (lf 47830433718291)) (node (lf 30239321546759) (lf 974899) (lf 30239321546759) (lf 30239321546759)) (node (lf 93694038668630720082395158) (lf 3211559) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 4899512325) (lf 9664225296) (lf 4899512325) (lf 4899512325)))) (node (node (node (lf 4630585349) (lf 1695949) (lf 100067638165556) (lf 4630585349)) (node (lf 84628054252200188107210760) (lf 108203214782563847118798886) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8560118005452542083208) (lf 2023655) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35737953542169) (lf 3522871) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 110510650499207) (lf 1712209) (lf 704576) (lf 110510650499207)) (node (lf 35736342749209) (lf 16175145191) (lf 35736342749209) (lf 35736342749209)) (node (lf 7449600047) (lf 8255283261) (lf 7449600047) (lf 7449600047)) (node (lf 4094074925) (lf 3359063) (lf 4094074925) (lf 4094074925))) (node (node (lf 1677893651) (lf 103366625961301253300994070) (lf 13422559304) (lf 1677893651)) (node (lf 29139809902597) (lf 132507057627309) (lf 29139809902597) (lf 29139809902597)) (node (lf 3691405331) (lf 3227907) (lf 3691405331) (lf 3691405331)) (node (lf 140200551768223) (lf 3285391) (lf 140200551768223) (lf 140200551768223))) (node (node (lf 47832447000599) (lf 1826911) (lf 47832447000599) (lf 47832447000599)) (node (lf 88858040197222780681601030) (lf 13651140118577370775602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 93696104730989123407757334) (lf 3457321) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1630279) (lf 10201096216) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 1106053) (lf 98531217785703672605851654) (lf 10603749406) (lf 1106053)) (node (lf 47832446984199) (lf 52232909938719) (lf 47832446984199) (lf 47832446984199)) (node (lf 127005875314855) (lf 2056439) (lf 127005875314855) (lf 127005875314855)) (node (lf 9076653869361651925142) (lf 3309867) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 2617434119) (lf 1925339) (lf 12080472116) (lf 2617434119)) (node (lf 87421711769747) (lf 9076870068535266394278) (lf 87421711769747) (lf 87421711769747)) (node (lf 1532077) (lf 135256306680024) (lf 1532077) (lf 1532077)) (node (lf 12416639129) (lf 3293511) (lf 12416639129) (lf 12416639129))) (node (node (lf 92919001391241) (lf 132505178579145) (lf 1925184) (lf 92919001391241)) (node (lf 35736342700049) (lf 16175145161) (lf 35736342700049) (lf 35736342700049)) (node (lf 35737416572945) (lf 1148555359906676926) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738356211759) (lf 3318163) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 3556974613) (lf 6510288983) (lf 819296) (lf 3556974613)) (node (lf 99517413531813) (lf 132507192058063) (lf 99517413531813) (lf 99517413531813)) (node (lf 1482805) (lf 3547567) (lf 1482805) (lf 1482805)) (node (lf 581699) (lf 3539315) (lf 581699) (lf 581699)))) (node (node (node (lf 1335431) (lf 99135754527527676485877828) (lf 786467) (lf 1335431)) (node (lf 100615985488007) (lf 1859683) (lf 100615985488007) (lf 100615985488007)) (node (lf 1384489) (lf 2007221) (lf 1384489) (lf 1384489)) (node (lf 35737953558581) (lf 3473717) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 13355901063) (lf 14832738445) (lf 12214517814) (lf 13355901063)) (node (lf 8117414157133615939732) (lf 1908841) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11879686309) (lf 135255501242552) (lf 11879686309) (lf 11879686309)) (node (lf 833265998702641304) (lf 3244363) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 927837190414786694) (lf 679955) (lf 704579) (lf 927837190414786694)) (node (lf 88521357631633) (lf 909419) (lf 88521357631633) (lf 88521357631633)) (node (lf 132503030833321) (lf 1040449) (lf 132503030833321) (lf 132503030833321)) (node (lf 96114251527134608856825886) (lf 3457381) (lf 96114251527134608856825886) (lf 96114251527134608856825886))) (node (node (lf 99516339626131) (lf 53332287348761) (lf 16107044960) (lf 99516339626131)) (node (lf 1368103) (lf 1085498367919587504) (lf 1368103) (lf 1368103)) (node (lf 11363464596172608667668) (lf 3473689) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1859779) (lf 3416479) (lf 1859779) (lf 1859779)))) (node (node (node (lf 873787397950718084) (lf 119310502125705) (lf 11274838056) (lf 873787397950718084)) (node (lf 84628054144109948558278664) (lf 13134550210374361710628) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 89464347826477860678582280) (lf 7986798647) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35737953558553) (lf 3408183) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 22541666164741) (lf 14966972615) (lf 548928) (lf 22541666164741)) (node (lf 7010483411371519295630) (lf 57731273269289) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7449485359) (lf 17114816731) (lf 7449485359) (lf 7449485359)) (node (lf 35738221977645) (lf 3473749) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 1543675923) (lf 186922882973716) (lf 15435874371) (lf 1543675923)) (node (lf 1859747) (lf 7584194661) (lf 1859747) (lf 1859747)) (node (lf 3959857203) (lf 794689) (lf 3959857203) (lf 3959857203)) (node (lf 105015642808479) (lf 3457383) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 17044108140551) (lf 53332287234073) (lf 17044108140551) (lf 17044108140551)) (node (lf 56628540153895) (lf 811091) (lf 56628540153895) (lf 56628540153895)) (node (lf 93696104730989123407855654) (lf 3309863) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6778626117) (lf 9664462864) (lf 6778626117) (lf 6778626117)))) (node (node (node (lf 2483200005) (lf 1679555) (lf 12080119860) (lf 2483200005)) (node (lf 84628054252200188107194376) (lf 108203214755541699262988326) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8560118009301034123400) (lf 2023607) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 31339638497305) (lf 3277119) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 92919001325703) (lf 53331750395977) (lf 786496) (lf 92919001325703)) (node (lf 53328528793625) (lf 132506789404873) (lf 53328528793625) (lf 53328528793625)) (node (lf 11879702695) (lf 2089087) (lf 11879702695) (lf 11879702695)) (node (lf 103916399665309) (lf 3408215) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 3556941843) (lf 103367511432038939215151126) (lf 131954818023496) (lf 3556941843)) (node (lf 55528894308389) (lf 130307833036972) (lf 55528894308389) (lf 55528894308389)) (node (lf 12550840499) (lf 3252619) (lf 12550840499) (lf 12550840499)) (node (lf 860289795624386718) (lf 3309935) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 47830836371475) (lf 53332690034775) (lf 47830836371475) (lf 47830836371475)) (node (lf 88859811084653856798556166) (lf 2023669) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015777091751) (lf 3522857) (lf 105015777091751) (lf 105015777091751)) (node (lf 56630687899719) (lf 10201333784) (lf 56630687899719) (lf 56630687899719))))) (node (node (node (node (lf 1204357) (lf 927851487757353094) (lf 10603986974) (lf 1204357)) (node (lf 100615582834835) (lf 140202699612319) (lf 100615582834835) (lf 100615582834835)) (node (lf 127005875364007) (lf 2023651) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076626847213796245654) (lf 3375413) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 4764917767) (lf 1053962173398220994) (lf 12214337590) (lf 4764917767)) (node (lf 102815008792731) (lf 8781695141208057757862) (lf 102815008792731) (lf 102815008792731)) (node (lf 1053944579064430754) (lf 135256306679992) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 12416622761) (lf 3375433) (lf 12416622761) (lf 12416622761))) (node (node (lf 95118293082253) (lf 132505178546321) (lf 16107044928) (lf 95118293082253)) (node (lf 53328528744465) (lf 16175145129) (lf 53328528744465) (lf 53328528744465)) (node (lf 62126769446953) (lf 1148553160883421374) (lf 62126769446953) (lf 62126769446953)) (node (lf 35738356211743) (lf 3514795) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 3557007381) (lf 5973401673) (lf 15435874400) (lf 3557007381)) (node (lf 95119098552453) (lf 140203907735759) (lf 95119098552453) (lf 95119098552453)) (node (lf 11363464596172608782372) (lf 3383707) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 680003) (lf 3252619) (lf 680003) (lf 680003)))) (node (node (node (lf 1597575) (lf 99135754527523827993837576) (lf 1335392) (lf 1597575)) (node (lf 711652314142883974) (lf 6913040483) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 22542605918217) (lf 8523800663) (lf 22542605918217) (lf 22542605918217)) (node (lf 31339772813353) (lf 3506485) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 13356032135) (lf 6375989319) (lf 12214599734) (lf 13356032135)) (node (lf 1302559) (lf 62129454243941) (lf 1302559) (lf 1302559)) (node (lf 15906250925) (lf 134155989614776) (lf 15906250925) (lf 15906250925)) (node (lf 4228358203) (lf 3293515) (lf 4228358203) (lf 4228358203))) (node (node (lf 7674638256168252850316) (lf 6107619411) (lf 786499) (lf 7674638256168252850316)) (node (lf 319523) (lf 876643) (lf 319523) (lf 319523)) (node (lf 132503030833297) (lf 8523620417) (lf 132503030833297) (lf 132503030833297)) (node (lf 105015911309471) (lf 3506533) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 1237015) (lf 48934106505241) (lf 17046683744) (lf 1237015)) (node (lf 30239724216359) (lf 1085498367650955440) (lf 30239724216359) (lf 30239724216359)) (node (lf 9002839869819446395028) (lf 3490073) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5167980613) (lf 3383707) (lf 5167980613) (lf 5167980613)))) (node (node (node (lf 1089541) (lf 8560226109437932765320) (lf 11275075624) (lf 1089541)) (node (lf 84628054252200188107210772) (lf 1892455) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101716705222823) (lf 7986667575) (lf 101716705222823) (lf 101716705222823)) (node (lf 31339772715033) (lf 3473719) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 22541666230281) (lf 16040714439) (lf 1597504) (lf 22541666230281)) (node (lf 8191210140627843104918) (lf 62129454227529) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243495) (lf 17114816699) (lf 4228243495) (lf 4228243495)) (node (lf 35738221977629) (lf 3490133) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 1220629) (lf 1531272257321074708) (lf 16107044931) (lf 1220629)) (node (lf 1351717) (lf 7315693645) (lf 1351717) (lf 1351717)) (node (lf 3557187603) (lf 7584096321) (lf 3557187603) (lf 3557187603)) (node (lf 140200551833775) (lf 3539303) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 30238650343447) (lf 14564270233) (lf 30238650343447) (lf 30238650343447)) (node (lf 56627600613383) (lf 811059) (lf 56627600613383) (lf 56627600613383)) (node (lf 93696104730989123407855638) (lf 3375401) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6778560517) (lf 86871619387416) (lf 6778560517) (lf 6778560517)))) (node (node (node (lf 4630683653) (lf 1794253) (lf 12080144436) (lf 4630683653)) (node (lf 119307280507017) (lf 128108608413863) (lf 119307280507017) (lf 119307280507017)) (node (lf 8560118009301034107016) (lf 17114783975) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35737953443865) (lf 3440961) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 110510650499205) (lf 62128917192777) (lf 819264) (lf 110510650499205)) (node (lf 53330676293663) (lf 15638257865) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226791) (lf 1148555360443678942) (lf 12819226791) (lf 12819226791)) (node (lf 103915996946589) (lf 3473751) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 1946361877) (lf 103367511405016791359471638) (lf 786518) (lf 1946361877)) (node (lf 55528088969221) (lf 1957999) (lf 55528088969221) (lf 55528088969221)) (node (lf 12148170899) (lf 3293443) (lf 12148170899) (lf 12148170899)) (node (lf 4362592289) (lf 3482023) (lf 4362592289) (lf 4362592289))) (node (node (lf 47832446984211) (lf 53332690001999) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617059377319) (lf 2056437) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015777091735) (lf 3195179) (lf 105015777091735) (lf 105015777091735)) (node (lf 47833655336967) (lf 10469507100) (lf 47833655336967) (lf 47833655336967))))) (node (node (node (node (lf 1335429) (lf 1035941177349128326) (lf 524323) (lf 1335429)) (node (lf 100615985504407) (lf 140202699514015) (lf 100615985504407) (lf 100615985504407)) (node (lf 6715398561535624495238) (lf 2023603) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9076653869361651826838) (lf 3391797) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 4765048839) (lf 7315497029) (lf 12214362166) (lf 4765048839)) (node (lf 1286173) (lf 9076843046387410583718) (lf 1286173) (lf 1286173)) (node (lf 4094042157) (lf 135256306548920) (lf 4094042157) (lf 4094042157)) (node (lf 12416622745) (lf 3457353) (lf 12416622745) (lf 12416622745))) (node (node (lf 112710479126669) (lf 712787) (lf 17046683712) (lf 112710479126669)) (node (lf 53330676293657) (lf 15638012073) (lf 53330676293657) (lf 53330676293657)) (node (lf 132503030849705) (lf 1040497) (lf 132503030849705) (lf 132503030849705)) (node (lf 69823350956087) (lf 3375461) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 3556941829) (lf 5973401625) (lf 876640) (lf 3556941829)) (node (lf 99517145063557) (lf 1974385) (lf 99517145063557) (lf 99517145063557)) (node (lf 11363464596172608782356) (lf 3375385) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 811075) (lf 3449251) (lf 811075) (lf 811075)))) (node (node (node (lf 1335443) (lf 99135754527527676485877768) (lf 100066832859176) (lf 1335443)) (node (lf 819738705199775878) (lf 13134568226422340206660) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 89464347826477860678582308) (lf 8523800631) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 31339772813337) (lf 3522869) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 1122313) (lf 7449731143) (lf 12214632502) (lf 1122313)) (node (lf 52231030448159) (lf 57731273498697) (lf 52231030448159) (lf 52231030448159)) (node (lf 3288719399) (lf 1007707) (lf 3288719399) (lf 3288719399)) (node (lf 9224227824150620029082) (lf 3375445) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 7674638256168252850312) (lf 5839151123) (lf 1597536) (lf 7674638256168252850312)) (node (lf 1351843) (lf 1007723) (lf 1351843) (lf 1351843)) (node (lf 132503030800529) (lf 925793) (lf 132503030800529) (lf 132503030800529)) (node (lf 140200551866551) (lf 3539301) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 17044108140563) (lf 6510288969) (lf 16107044964) (lf 17044108140563)) (node (lf 56628003282983) (lf 974931) (lf 56628003282983) (lf 56628003282983)) (node (lf 1499191) (lf 3522841) (lf 1499191) (lf 1499191)) (node (lf 6778593349) (lf 9664200720) (lf 6778593349) (lf 6778593349)))) (node (node (node (lf 1409359877) (lf 12175328519692063703106) (lf 131952670539816) (lf 1409359877)) (node (lf 84628054252196339615170568) (lf 108203214782563847118798918) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8560118009301034123428) (lf 2089207) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35737953542185) (lf 3506487) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 40134926082057) (lf 14966972559) (lf 13422362688) (lf 40134926082057)) (node (lf 8191210140627843104910) (lf 57731139051561) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7449468967) (lf 1007677) (lf 7449468967) (lf 7449468967)) (node (lf 4362575925) (lf 3539285) (lf 4362575925) (lf 4362575925))) (node (node (lf 29138736029715) (lf 103367511432038939215151174) (lf 17046683715) (lf 29138736029715)) (node (lf 29140078370853) (lf 7315693613) (lf 29140078370853) (lf 29140078370853)) (node (lf 3959873587) (lf 3195139) (lf 3959873587) (lf 3959873587)) (node (lf 140200551833759) (lf 3211631) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 47830836387863) (lf 14564262040) (lf 47830836387863) (lf 47830836387863)) (node (lf 56628540137479) (lf 679987) (lf 56628540137479) (lf 56628540137479)) (node (lf 93696104703966975552176150) (lf 3408169) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 112713432342661) (lf 10201071640) (lf 112713432342661) (lf 112713432342661)))) (node (node (node (lf 2617319431) (lf 1695939) (lf 12080300084) (lf 2617319431)) (node (lf 119307817394313) (lf 131407143297191) (lf 119307817394313) (lf 119307817394313)) (node (lf 10994736881380318609442) (lf 17114783927) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 12416639157) (lf 3211591) (lf 12416639157) (lf 12416639157))) (node (node (lf 92919001325701) (lf 53331750363153) (lf 15435874368) (lf 92919001325701)) (node (lf 35736342732825) (lf 15638257833) (lf 35736342732825) (lf 35736342732825)) (node (lf 26941189333009) (lf 1148555360443678910) (lf 26941189333009) (lf 26941189333009)) (node (lf 1564735) (lf 3490135) (lf 1564735) (lf 1564735))) (node (node (lf 29138736029701) (lf 103367511432038939215052822) (lf 819286) (lf 29138736029701)) (node (lf 55528894341157) (lf 110621361578709332567638062) (lf 55528894341157) (lf 55528894341157)) (node (lf 12550856883) (lf 3416479) (lf 12550856883) (lf 12550856883)) (node (lf 96716463925156082222497824) (lf 3359091) (lf 96716463925156082222497824) (lf 96716463925156082222497824))) (node (node (lf 47830836371463) (lf 69825498701911) (lf 47830836371463) (lf 47830836371463)) (node (lf 127005338443943) (lf 2007267) (lf 127005338443943) (lf 127005338443943)) (node (lf 7010591510958326464662) (lf 3244331) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 56630687948871) (lf 10469769244) (lf 56630687948871) (lf 56630687948871))))))
set_option maxRecDepth 65536 in
private def p2752535 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ce0fd826904ad 0x5fe0bf8307030d 0xf220c3c24704b5 0xbbc12c430787d6) (w 0xd941dc825984be 0xa04135809906ce 0x544031816684bf 0x11de1f683b888eb)) (q (w 0xd9a23cc3ed0721 0xbdc12d447b88ee 0x1ac054447d85e2 0x9d422c447f8146) (w 0xfb41d7448187f6 0xbec19544838772 0xf7c17c42fb865a 0xf9c1c4432d86ca))) (q (q (w 0xf7e0d282fa8713 0xf9e1e983dd0779 0x5fa242c4790709 0xb1c17d448783ae) (w 0xc7c0eb81828913 0x12361f583b08917 0x123e223848b0849 0x5aa059c0c90165)) (q (w 0x77e0ef839d0712 0xeb21c4c39102e5 0x47c10b83830786 0xeb618d8326873b) (w 0xe1a248c31f0305 0xf141c6449387d6 0x9540b48495876a 0xf2c1ee83b2892f)))) (q (q (q (w 0x49224cc29304aa 0xf141da449b839e 0x127e0d28324893b 0xf42064c0c90809) (w 0x128e1e384a187da 0xc8a1c1c383023d 0xd4c21c44a58632 0xfd2254c263094f)) (q (w 0xf941ac40bd817a 0x12ae000837f07eb 0x85c00083f50755 0xc3413f825687eb) (w 0x12be0a88172895b 0xbcc14744b18316 0xd7c1d883c904a2 0xec61e283be86bf))) (q (q (w 0x19412943c9872e 0x36c15b82928967 0x12de1a983f6896b 0x69425cc3530835) (w 0x64c20d44bb864a 0xefc1b0839702f2 0x91c18a807904ae 0x6fc13c81f9083e)) (q (w 0xc6425d830b0832 0x41c254829d01d6 0xefe01680d1027a 0xc5420cc1b70871) (w 0x63c0a8817308ea 0xebc1b28391037e 0x107e1da8361071a 0x107e20f83530849))))) (q (q (q (q (w 0xd941c2841908e9 0x10ac0c781730722 0x94c17782f7048e 0xefc03181bf083e) (w 0x10aa177c4a901d6 0xe46178815104ae 0x10e41dfc31504ad 0xe440b381b7084a)) (q (w 0xd941b083b9071a 0x62412983af076a 0x91c253436180c6 0xd3c222436186c2) (w 0xed612383be8723 0xbb41dcc3530721 0xd8425d81070276 0xc8c19282770422))) (q (q (w 0x9e4177833f05fa 0xb4068831903f2 0x12dc254829f053a 0xd861a9844485df) (w 0xbac11882d90449 0xee4118c1e905da 0xc940838125022a 0xbf41998335027a)) (q (w 0xbbc19e834505a2 0xa7401680d10632 0x91c12942ef853e 0xba220cc063077f) (w 0x8441a7836105b2 0x894191812504ee 0xb4417e8333066a 0x5ec1a2833f0466)))) (q (q (q (w 0xba216cc0d103d2 0xee4096c2ed025a 0xa241088223024a 0x8cc0e781d704ee) (w 0xbec17e833d067e 0xbbc08282d9064a 0xa7c14e80d10632 0xba409682da8447)) (q (w 0x4ec08a810685b3 0xbbe19a812485d3 0x96419ac3c902ed 0x97a1b0c07902a2) (w 0xd8c1b7425f80ee 0xf260f7825086df 0x111a20fc30b093d 0xd64000449f86a6))) (q (q (w 0xd941c4435986b6 0xd961a4849e86b7 0x88e1a48223093d 0xbac176822905b5) (w 0xe2615b820c85b7 0xe2225dc0350131 0xd8c1bd4389806e 0xe661b1839886f7)) (q (w 0x18c0c7815102d1 0xd8e1b1838e897b 0x47a1c7c4ab023d 0xeac10b437f86fe) (w 0x6f40dd81248757 0xe1c1f583688377 0xe1e0318168837b 0xdac1d3c3dd074d)))))) (q (q (q (q (q (w 0x31c06083fc8957 0xda624683688183 0xde225fc4770709 0xdae1b5837987ba) (w 0xe1a19ac33504b9 0xb44177438786c6 0x94c1b4809485df 0x130e1b482528983)) (q (w 0x676212819d081d 0x6740c981950821 0x97e05d825e833b 0x12b2174c0d105d1) (w 0xbc40b8440f848e 0xc541b0417182f2 0xbc6255809882f3 0xcd21b0c3ed0749))) (q (q (w 0x9d41024335862a 0x69c1858328874b 0x8cc19e836487db 0xcac17e8275040a) (w 0x41c0d484ab864a 0xb40f4831901a2 0x1316111829f053a 0x7a418c81a30955)) (q (w 0x88c14f829d005a 0x8cc1d283228957 0x7a419f834505fa 0x131409e8365074b) (w 0xb418c82230956 0x812111c29f053a 0xbf413a833d0466 0x12ae0f483250656)))) (q (q (q (w 0x12ac0d181a9020d 0x34423683a5027a 0xd4421d43a5805a 0xbb4262c46b0957) (w 0x8cc19182050422 0x4f419f834505fa 0xba40f480d1020e 0x8c42624107805a)) (q (w 0x344168833305de 0xb4624281668463 0x1174210826702f1 0xcf413c83fb085a) (w 0x6240fc80eb0462 0x3fc20f802d05d2 0xa7414f8223020e 0xd4423540ff8632))) (q (q (w 0x84409684c4820f 0xbbc1198323040a 0x5ec19f834505fa 0xc6406880ff020a) (w 0xa7c14e802d03d2 0x51423540ff8446 0x6dc05c812d03be 0x1014092819b01b6)) (q (w 0x75c0e784150876 0x4f40df80d10206 0x63c0bc410588d2 0x118c0318105085a) (w 0x844240845d0842 0x9e411982050412 0xc2c130833f067a 0x3fc192832b05fa))))) (q (q (q (q (w 0x7a40fc831901d6 0x88c14f829d005a 0xc2c0cf832481ff 0xe9407f846c820b) (w 0x88c14f829d0632 0x68c043818281ff 0xbb411482ea810f 0x13e024804e827b)) (q (w 0x23600280030119 0x5160c3848304a5 0x1002049c4c30125 0x5e60368077091e) (w 0xb6015802d0309 0xf2a0c1c3dd07a5 0x2940d741cf87ba 0x6be184833e814b))) (q (q (w 0xa620eac1d50935 0xa3414d41df851a 0x832114c31103f6 0x8a40f783d106c2) (w 0x51612381448463 0x8ce1a183030689 0x812103c1e9040d 0x344084420583d2)) (q (w 0x33e06780e881a3 0x3e2074c31b0209 0x33407d40f9819a 0x3ee0f18202819b) (w 0x11d2082c2cb05bd 0x98c2074109831e 0x21e18d80868407 0x11ca114c2af0451)))) (q (q (q (w 0x1e40bc429d8622 0xa7e1ae800082f3 0x47a000c3570001 0xe0408f42df86fa) (w 0x85e1d48216823f 0xbe2174c3e105f1 0xfac17442eb87c6 0xbe61e2836c85d3)) (q (w 0xb7a000c3e90001 0xfa410b42df87d2 0xc0e1f283a0842f 0xe8a08fc3d9023d) (w 0xf0c14f432b8786 0x87e10f8012853f 0x4a0f4c1e90025 0x86c00941eb83d6))) (q (q (w 0x88611080128437 0x4a1a1c4350025 0x441124013889e 0x2600482248023) (w 0x7aa006c00d0449 0x10241a140d381a6 0x4e206801283d7 0x8960818321054d)) (q (w 0x4ae08c812b019d 0xe721a1c1d50921 0xa4c1648129044e 0x9241fa42c98522) (w 0x3d41c742498496 0x3cc0ef40ef81de 0x2960ad80a481eb 0x2520adc15902e9))))))) (q (q (q (q (q (q (w 0xff2037c05900de 0xa6a1a2c3ef0196 0x440f5435781e6 0x2621aec009001a) (w 0xa3a039c03100e6 0x7840f3845105a6 0x72c08f839a86c3 0x784128411f835a)) (q (w 0x7841c441cb83ca 0x4c40b9436d83c6 0xb540f9835e82e7 0x96012829a83e7) (w 0x4be099812f03bd 0xce01980610135 0xa3a012c0230049 0x6c0884133851a))) (q (q (w 0xa3e221835c83bf 0xa6a16ac31301e9 0xa3415880f5045e 0xd6207ac0f30626) (w 0xce039806f0066 0xb8419e83090545 0xc24150406f8572 0x1bc1708223067a)) (q (w 0xe641ea406f8572 0x8be1ad837480e7 0x44e089836b0131 0xbbc09281d1067d) (w 0x9da1adc14d0292 0x124026435d8122 0xd6c176404d8292 0xd7e18b832286b7)))) (q (q (q (w 0xdae1e6849d04a1 0xa8a1bec3d70209 0xc5c19d82a101fe 0x10441a9841481ff) (w 0x14602280508677 0xc921c0c3190649 0xa8a1c4c3190572 0xf22111c2a10446)) (q (w 0x61a14ec29d0906 0x9dc17d42a18622 0xe761f3829a8737 0x12620a2c30d0289) (w 0xc3614682af03de 0x72a1d0c07904b9 0xe841d1c3bb091a 0x114c1ab8412874b))) (q (q (w 0x8f422a82b9058a 0x7840f182ab0416 0xaae0c183a703ce 0x7940f182670741) (w 0xb8419e4357862a 0x1940b3433d863a 0xb9414382328753 0xebc23b82028467)) (q (w 0x78c13082510896 0xf3a101c1e103ca 0xb0c1af425186c6 0xd7e0c7817485cb) (w 0x11421e1c2bd0949 0xac414943c5855e 0x1074228841301b6 0xbec22983ed0352))))) (q (q (q (q (w 0x79c0f0806f0586 0xae419143cb862e 0xaac1d943238632 0x72a1e8c26f0396) (w 0xe8c1da43d384de 0x9521d1c1e304c6 0xed60f081e500c6 0xc540f181e50749)) (q (w 0xad40e78360874b 0xb840e584550766 0xad617f80ff08a2 0x7840f2836b0969) (w 0xfe21b0c45103ce 0x11dc0e783570796 0x98c0e583af0766 0x10ca1abc3a304f2))) (q (q (w 0x9ac1d0436b86aa 0xf2e18a81e503c6 0xfc422a814f05d9 0x8e411f823d05ba) (w 0x7840f1820b052e 0xf4a0a7c3c503ce 0x62c0b341e1891a 0x544174423d82a2)) (q (w 0xbb60e38174847f 0x1132194c2bf0651 0xe941fc43c586d6 0x112c213826104ea) (w 0xd5c1a68456874b 0xf1422a844d074a 0xd3621984270896 0xae4229831307a1)))) (q (q (q (w 0xf1422a844d084e 0x10721abc34d0892 0xe960d3836186c2 0xd5c17d81a90826) (w 0x11341a6844904d2 0xc2c1b042698896 0x9a4130834d0892 0x11241d2832486af)) (q (w 0xd5c1348261069a 0x11441d983c886af 0x11340f283570556 0xc54130834d0892) (w 0xd5e21382690896 0x12841d3814f08a5 0x115c1d783b3056a 0xc941d1827f0396))) (q (q (w 0xd5c20982c50352 0x112c18a834d0892 0x98422683c508aa 0xeea0a7c42704d2) (w 0xc5c22b84ad03c2 0x9a4130844b029e 0x112422681e503c6 0xf7c20e414f869a)) (q (w 0xfe413983b504ee 0xeec246844d0892 0xc541e583bd0556 0x11240a783f904e6) (w 0x786213844d069a 0x784209836d08a1 0x109c1e583bd074e 0x11240a783f904e6)))))) (q (q (q (q (q (w 0x53e225844d069a 0x100a0f0c1030231 0xa0403680eb090e 0xebc0e5426988ae) (w 0x974134829a8397 0x11dc25084ad04ae 0x79c0f281e30396 0x12220e5c311029e)) (q (w 0xac4224841304ea 0x72e13181cb055e 0x78e22982b905f5 0x80c22b82b50649) (w 0xae40f182750892 0xc6c13181cb08a6 0x11440a7836b08aa 0x72e225814f0346))) (q (q (w 0x11320f1c1030309 0x74405241cb8396 0x49417781bb014b 0x6020a6c14d0292) (w 0x43410641818642 0xaa2086c22903f6 0x3e20f2c2e1063a 0x3e614b829b026e)) (q (w 0x5d205ec0c70179 0x11e403c831508fa 0xd4c20541e788ee 0x7bc1494203880e) (w 0x26e01a809a841b 0x8d615182350409 0x3fa12bc2e101fd 0xae4170832505fe)))) (q (q (q (w 0x95e15c825681ff 0x3fa0e5c1cb07f1 0xc7403740ff863a 0x88e18c822280df) (w 0xaa2134c3150741 0xb52139c2a5060a 0x941c742a58562 0x59409881ad00a6)) (q (w 0x12bc0bb810f02d2 0x5441cc837b06c6 0x4c610180f30626 0x4c4087812702c9) (w 0x3cc0a8837b06c6 0x4e4117810e824f 0x3cc18982b1025e 0x14c14f412f854a))) (q (q (w 0xa4c0bb801d004a 0x124c183847902d2 0x53c0a8837706ea 0x36c189828d02de) (w 0x7610180f30562 0xd8c093801702d1 0x14e0b7814f02a2 0xa7c197824b05d5)) (q (w 0xf3c14982c90032 0x444087802100a6 0x5bc0a78383003a 0x3cc158829b01ea) (w 0x544097828d0626 0x80c15282cb01b6 0xcc412482ea8033 0x4a400c8203044e))))) (q (q (q (q (w 0x14c1e782930522 0xb2c07a816f029e 0x444010810f054a 0xc4c07982b10536) (w 0x6841924019851a 0x434149401d8636 0xecc25083a7039e 0x99412383c9075e)) (q (w 0x67c1d64021851a 0x93c038825c80a7 0x5a4128829280e3 0x25423d818681eb) (w 0xa340fd8296821b 0xc440fd825c8223 0x1f40ac8176824f 0x1dc141825a8253))) (q (q (w 0x3be10180ee825f 0xd62000c2030001 0x80c14f41318406 0x56610183828273) (w 0xb7a0cfc20306fd 0x80c01941ad8406 0x47e101811e8067 0x4a0cbc1970675)) (q (w 0x11a40088009001a 0x4606d8168801b 0xea2101c267030d 0xc840f141b5836a) (w 0x63c03c817483c7 0x12ba113c151062a 0x1d40b8422f81e6 0xc7419f407581e6)))) (q (q (q (w 0x8615980208493 0xdca125c35308d1 0x36c0b242518272 0x92e12584428507) (w 0xa4a14bc15302c9 0xdc206ec0dd03ea 0x4c20d6c0cd035a 0x5c0ef429380ce)) (q (w 0xb3c166832c802f 0xa7e15d81e483bf 0x4fe0a0813f033d 0xa920a0c1b1052d) (w 0x3bc14c4105820a 0x56a077c15502a6 0x3cc07d407d80fa 0x496125812482a7))) (q (q (w 0x6ea0aac24b05b5 0x92c16c415b8496 0x75612581d48377 0x2214bc24b0685) (w 0x92c1ad40098496 0x536125814c8533 0x55e19881570659 0x49a0e1c1c302b1)) (q (w 0xa3414841278906 0xa960ec81248497 0xffa012c02501f1 0x73409240c98192) (w 0xa1c14740f983a6 0xa1c00641cd850a 0x37c0b241d3850a 0x4d406641b38366)))))))) (q (q (q (q (q (q (q (w 0x6060818180819b 0x15403280c90141 0xafc11a82a680ab 0x49417780a480cb) (w 0x20414081868143 0x3261ce8268814b 0x49e12381270791 0x8d61e6849d0791)) (q (w 0xa1e132826308b1 0xfea154c3190651 0x46a155c26704c6 0x12e4210412b8256) (w 0xaee1a5846c856b 0x6d214ec2470539 0x5440c584b3092a 0x4ee09d80d0836b))) (q (q (w 0x94a164c135023d 0x130216ac38d093a 0xd4c23242d980f2 0xb7e1a9846285b7) (w 0xaea177c353020d 0xd4c1fd430586a6 0xca607f8106863b 0x46a032c31900c9)) (q (w 0x46e08182250426 0xbb60a8818b05d9 0x620e0c1c10385 0x7f419a41c38942) (w 0xdec0e140f181e2 0x36c14883cf078e 0x12ea0e1c151051a 0x31404d41fd818a)))) (q (q (q (w 0xa460cd833a8137 0xde40c180dd0031 0xa341c98395060e 0x108a183c15101b6) (w 0x84414f423f847e 0x13a14fc12d02f6 0xc1c117404f8292 0x8be158824a8293)) (q (w 0x9ca0e8c1d10549 0x57c043424b82f6 0x80a043c0f9024a 0x35c0b2420388f6) (w 0x3c604180f0854b 0x1f2094c3150251 0xc3c176407d862a 0x4be126812e85db))) (q (q (w 0x1d2088c3110221 0x56c0504075832a 0x49e13281268143 0x46a126c2630539) (w 0x634183411b8582 0x436133810c853b 0x620e1c2b10385 0xabc088401981b6)) (q (w 0x860f780208223 0x6214ec2b10539 0x7bc12a4019831a 0xb0613a82fa84ab) (w 0xde400c4307834e 0x1cc14d40198942 0x32417a833480e7 0x72064c079062a))))) (q (q (q (q (w 0x7a4112401d857e 0x3940f040d381a6 0x224069817d01f2 0x87414440d38116) (w 0x54414140e58432 0x7a60d3841a82fb 0xcea0fec07903f9 0x48c0ed4219831a)) (q (w 0x5c00841238242 0x8bc1e7837b06c6 0x54415880db0386 0xdc12f401781e6) (w 0x76e178820e8387 0xcd40bb82f300e5 0x1ce03c80c905ee 0x7ec03940c981e6))) (q (q (w 0xb44113420f81e6 0xc440ca80c8843b 0x9b418a820e8193 0x444238420f8566) (w 0x4dc1be42258596 0x8940888229042e 0x4de19583728223 0x9210bc07905d9)) (q (w 0x90c004422584a2 0xbdc24c40098482 0x36c15b81ef01ea 0x2bc0588094845f) (w 0x14e1858052815f 0xa9c171802d0409 0xa4025402d8546 0x27405a80b3046e)))) (q (q (q (w 0x99424e83be8053 0x3640f884968097 0x2c624a8254813b 0xc5407b820100e5) (w 0x2ce0dc82a480e7 0x2d60d082bf03c1 0x130206cc1510439 0x3de04882ab048e)) (q (w 0x78611782f304a9 0xa4a0f8c2c30581 0x18c0f0420180b6 0xe1400c838a83c3) (w 0xd4c0f5401982a2 0x1e007800b000e 0x782005c4bf04d1 0x1c20641e184e2))) (q (q (w 0x1640308138800f 0x7ae0a8835e80b3 0xa3a022c0450151 0x884006c00d06a6) (w 0x2a6003821f0436 0x42202bc0570001 0x2e13382470016 0x42606d828d01e9)) (q (w 0x81619182ff04ad 0x51613f82630289 0x4ce16982ad0265 0x6be18b81af0445) (w 0x44202bc05f00ad 0xec095405f852a 0x107c17f80650006 0xafc13a83190702)))))) (q (q (q (q (q (w 0x3ec09b80cc80cb 0x4ae0ca81fc8223 0x3360ba80cd02ed 0x83a00bc18d002d) (w 0x66c0f04137832a 0x4460138110832b 0x362095c26b0255 0xac408440d9831e)) (q (w 0x52618981488213 0x3da04ec0670139 0xc8401640f780ba 0xb3411f8430805b) (w 0x63c0b341e1859e 0x5cc08741fd82a2 0x4de09b8458821f 0xeaa0b9c1a50551))) (q (q (w 0xbe41d88033025e 0xce1c9839703e6 0x602097c1a7064d 0x23404780d30342) (w 0x30c0894005800a 0xbd41c3408d806a 0x36c0ca822f076e 0x1262047c27100c6)) (q (w 0xb2061c49705ea 0x752069c1030236 0x6208dc2e1053e 0x3940dd418183ea) (w 0xb840d741958532 0xccc142834083e7 0x18c03b810c841f 0x876253845c8437)))) (q (q (q (w 0x87e0858291011d 0x43a110c2f30791 0x3b6076839906f6 0x54400881810211) (w 0x43e05d821a8213 0x96c0ef80af0591 0x89c0dc814502ee 0x5440fe8079062a)) (q (w 0xd8c1b78399048e 0xefc1d78477076e 0x3b417540af80c6 0x204141811f0672) (w 0xb5c03381770032 0x5c084829d0292 0x36c079828d0562 0x5e18a8151048e))) (q (q (w 0xfda084c26b0831 0x87c21b411f8346 0x8841064145887a 0x12741c581cf04de) (w 0x92c0d74149871a 0x8bc17980c28303 0x6be1dc84c48187 0x8e403b80b903b5)) (q (w 0x101415b803703f2 0x75c22c81e5025a 0xfec08d817b03aa 0x98418481a30492) (w 0x81412b82e101fe 0x103415c834b08da 0x42c21d819708ba 0x42e231842d035e))))) (q (q (q (q (w 0x6bc0d080ff0575 0x10ec0858415085a 0x5ee07482b48217 0x6bc15c842d0216) (w 0x5160a283f68217 0x95c17083090491 0x76e1a4810a832f 0x10940efc3530215)) (q (w 0x9cc08a813c8437 0x2d400280ce827b 0xac109814b000e 0xa9c069802d03c6) (w 0xbec03282ff0602 0xc640d08103003a 0x6bc15c821b01d2 0xbfc12b8364800b))) (q (q (w 0x30a00ec1af0216 0xae0f782b701b6 0x7ca016c4a70215 0xd4c08f406583ae) (w 0x6bc00e83890216 0x19420040b58436 0x42c0d782b9088e 0x42c0ed83530436)) (q (w 0x7e40e1843680cb 0xb840f981810236 0x1c0ef84470822 0xc8c002810b0572) (w 0x6bc00e83890312 0x19405a802d0436 0x107a002c10b0692 0x127c236401d8632)))) (q (q (q (w 0x2cc076819e805b 0xf240a48141076e 0x1960a882b701b6 0x3b40ab80b302b1) (w 0x8341e783c706c6 0x2ce06d82b702a2 0x3da05ac30b02e5 0xee2060c3fd0182)) (q (w 0x30e25b81a901fe 0x704041801b0271 0x4a40b281670366 0xe641b184b102ee) (w 0x62c0a8816f029e 0x3fc182401b862a 0xfec235843b0352 0x30c01640838956))) (q (q (w 0x10ea041c0830692 0x30e002802d038e 0x41a067c30b025d 0x65c08340d3840a) (w 0x30e061843b037e 0x118a069c0d30875 0x140a884150506 0xa2c059846281d3)) (q (w 0x4e41a8846b04ae 0x3a41c2847900fa 0x53c0a8809d01e2 0x10540c8846702de) (w 0x11741238005062a 0xad40d3832880fb 0x27203ec07d013b 0x984240807d036e))))))) (q (q (q (q (q (q (w 0x10ec06183fb01a6 0xd2c21d407d8106 0x1f4059c02d013b 0x192061c39100fb) (w 0x53c01580f10402 0x91c18a815102de 0x814016402b84c6 0xac21b834904ea)) (q (w 0x1104208807d0872 0x1404182190186 0x7a418583888057 0x10f401580c3056a) (w 0x19618a80a48057 0x1f2015c02b07ed 0x392015c02b06a6 0x1f60dd812d03a2))) (q (q (w 0x12602481d9016d 0x124050815b0089 0xf0a022c06b0146 0x105a024c2b50616) (w 0x262041c415069e 0x11bc06383c906d2 0x674123834f088a 0xdc135807902de)) (q (w 0x10dc1aa845a806f 0x87404184c5006e 0xad405a802b000a 0xad418583230092) (w 0x1261228194806f 0x6fc0e381970059 0x84403e4083800a 0x5c4075827304ee)))) (q (q (q (w 0x9e40c383c10732 0xb840cb8309067a 0xd2c016800704ae 0xae413080910106) (w 0x140158079062a 0xe240c480370876 0x131422e82b50616 0x8241ae802a80fb)) (q (w 0xd4c03e40a5806e 0xae400e82b4816b 0xfba00ec0b5088a 0x79c1b3812b0092) (w 0x7cc03781bf04f2 0x10441a4802d05c2 0xae421c801d033a 0x2d42048445086e))) (q (q (w 0xac002816f0632 0x29403e803704c2 0x105a00ec07d069e 0x10ea01bc46f011e) (w 0x6ba024c34b0692 0x1be024802d040a 0x4409a801f0359 0xdbc1b181eb012e)) (q (w 0x6e40d883c10732 0x99c005825d066a 0xc5403c8063048e 0x54422e846708c6) (w 0xd4c057400b831e 0x1f60c7826b003f 0x12f41c6849d0831 0x9840158005043a))))) (q (q (q (q (w 0x23e00e80db00de 0x15c174833701b1 0xa2c0ba839f0726 0x8b4153811101f6) (w 0xa5412e825b03f2 0x5440b7814f0632 0x1bc13082bd031e 0xc54075801d0412)) (q (w 0x25e002802b00f2 0x7f406f81b10359 0x4d41b8805702d2 0xe641b18227019a) (w 0x53c14a80970782 0x740c7815102de 0xac03c8315011e 0x7c0054057800a))) (q (q (w 0x984015818f052a 0x2e002801d00de 0x25c02b81e10775 0x5bc18a800b004e) (w 0x23c00e8163000a 0x123403182528017 0x1e400581770726 0x63c0a8821d062a)) (q (w 0x9840158005003a 0x91c10e400b80de 0x7c231400b8016 0x9840158005031e) (w 0x117c005801d00de 0x63c00f400b8016 0x7e1368005003a 0x63c04a81bd03f9)))) (q (q (q (w 0x15e1a784aa804f 0x12c1cb82170875 0x14015821d00c6 0x11640168349003a) (w 0xb6016800b0692 0x63c15c82bf006d 0xac02b8005003a 0xac00f821c806f)) (q (w 0x5540e98122803f 0x7c0b78115027a 0x7e40f282e101fe 0x89c1cb83b104b2) (w 0x9e400e8197037e 0x1e412b8309067a 0xac10e826d000a 0x3fc0d5802d006e))) (q (q (w 0x740b1809102de 0x11ac015802d000a 0x36200fc057003e 0x10dc0db808300c6) (w 0x87402b801f08b6 0x14015801d0016 0x2e0d282b4800b 0x760fa80e101e9)) (q (w 0x83a00fc15d0569 0x38c15a402b83ae 0xde0d382b4805b 0xad2025c16d0569) (w 0x1ac15a405788fe 0x1a603482b480d7 0xad2037c30b0569 0x56c15a408381ce)))))) (q (q (q (q (q (w 0x2560a682b4811f 0xad204bc0a10569 0x14c15a40a1860e 0x29606782b480a7) (w 0x5aa022c0450569 0x1423040af81ae 0x9e03c8026816b 0x2de0f6823b0415)) (q (w 0x99c02e80bf05b1 0x47419d405d848e 0x1a400f804a817f 0x2540288096803f) (w 0xec19d404b809e 0x13e08c833a8077 0xfea028c3130169 0x1a605e84050172))) (q (q (w 0x1ae051806b0155 0xaa028c31500a1 0x98c032402b863e 0x2560c6817c80cb) (w 0x17204bc26f016d 0x3c022405d8326 0x76033801c801f 0x5a014c09f0051)) (q (w 0x6a419d4017831a 0xcea04fc2fb008b 0x52c19d40ab858a 0xb6016833a816b) (w 0xcea05bc2c70675 0x51c19d40b98342 0x10e021833a817b 0xcea01fc03f0675)))) (q (q (q (w 0x3f419d40838106 0x106020833a8187 0xcea063c1010675 0x45c19d400b8016) (w 0x8a4251820c819b 0x25c02f40cf851a 0x7600e801880bf 0x10fa04bc3170649)) (q (w 0x6dc11e40d3800a 0x37e155845c81af 0x37c18b82610149 0x54400e8094814b) (w 0x68c022842d0562 0x12ac23581f10312 0x119414680a5036e 0x118c06f843b000a))) (q (q (w 0x131200ec45d050e 0x7415d40a583e2 0x2dc04f401d8876 0x6140758230816f) (w 0xfc009808502c2 0x11400e802f0076 0x1194157831b03f6 0x2ac083402f800a)) (q (w 0x27e21d809f010b 0x37e05f813b009d 0x1b4070c12708c5 0x1b622c800508ca) (w 0x119422c808101c1 0x30c0924081800a 0xa5c0ea815f02fe 0x961b8802481c3))))) (q (q (q (q (w 0xf1c03384a10449 0x354016820d061a 0x2fa016c2af051a 0x41c033c0ab016a) (w 0x1fc03d802d017f 0x384231802f024e 0x204216834b08da 0x74206844d080a)) (q (w 0x7ec02283110876 0x91c002846508b2 0x31c054402d80da 0x1ee245848702c2) (w 0x7bc11484a30265 0xec033846b08c6 0x1423280eb01a2 0x1fe0908459008a))) (q (q (w 0x41c05580b50199 0x10ec03d807f80fe 0x2d6016806d008a 0x1fe022807f0875) (w 0x11ac033802f08c5 0x2d4236807f068e 0x21a017c459008a 0x6c1ea40678186)) (q (w 0x118c0378229036e 0x119423380ab012e 0x27423684c5000a 0x10340758067085a) (w 0xb422c80450876 0x2140274067805e 0x1bc00f80a90076 0x7e03380450876)))) (q (q (q (w 0x15406b80b108c5 0x13e022843b003a 0xd2c01481d108d9 0x11ac05580cd017a) (w 0x10c00980a30956 0x6d41ff804f0076 0x11421d801d081a 0x1b404f824708b2)) (q (w 0x19c017802d015a 0x3e40bf4013803e 0xbc0338013085a 0xb40368045081a) (w 0xabc11a820c8027 0x116400e8463051a 0x354123800508ca 0x128401240138026))) (q (q (w 0xf1c01180010102 0x834067805b00aa 0xa341578127061a 0x113406a808308c6) (w 0x7ec0228311003a 0x91c002846508b2 0x4c01f801500da 0x11b405f80e08003)) (q (w 0x11421d840d0696 0x4009803f00da 0x5404280de802b 0x4c001803f0002) (w 0x6022843b000a 0x4009c275016d 0x641e780dc8003 0x119c0db80950036))))))))) (q (q (q (q (q (q (w 0x1194158828d01e6 0xdc2168463000a 0x421d80a50346 0x540108458802b) (w 0x118c00284650002 0x974116825a8003 0x660558096802b 0x91c06d82d502d5)) (q (w 0xfec000845c8037 0x8e1a9842c803f 0x23a012c1b9015d 0x1c14c4029800e) (w 0x1e003804a805b 0x2a200ec01d004d 0x1ec045807b0112 0xde05c839a805f))) (q (q (w 0xa041a081d70801 0xc040bc82a104f2 0xc6c05c801905fa 0xebc212844708ee) (w 0x10ec129807d0692 0x99c0318247035e 0xee002843f043a 0x3410381f70429)) (q (w 0x2411980030082 0x1401581d7005e 0x72001c0b90156 0x18c21680d903ba) (w 0x87401d81b706a6 0x3640ee80268013 0x360db826700c6 0x130200ec34b0075)))) (q (q (q (w 0x11b4001840500ee 0x6bc0558091006e 0x99c03182470332 0x2401d821d06a6) (w 0xc0344027803a 0x74055803708da 0x2441a98009004e 0x1092001c03b035e)) (q (w 0x2621d821d00fa 0x8c004800d0439 0x8240a240098012 0x43a006c0030122) (w 0x374077401d8502 0x10f4158828d0022 0x74200802d05ba 0x26c01283ef048a))) (q (q (w 0xdbc1b184a1039e 0x4241db83af0766 0x2418d80030336 0xb0c219844100c6) (w 0xc440248447086e 0x140d7800d087e 0x874133843b043a 0x66c00d84628013)) (q (w 0xd4c0db80630006 0x8741338009043a 0x12841d3805e8007 0xebc1d9827b04fa) (w 0x7ec15783c9049a 0x91c0e580d3087a 0xd240d782e706a6 0x1092004c003043a))))) (q (q (q (q (w 0x2400f400d823e 0xd4c00f40098006 0x6e00183f70023 0x6c00083530879) (w 0x4c21b401d843a 0x2009c01b0012 0x9600d821d0692 0x9400b800d03e1)) (q (w 0x10dc22080d30026 0xc10e81af0012 0x41a9801d0036 0x7c254801b043a) (w 0x540a940018006 0x4c4127812900e2 0x1e40b7814f0606 0x406580068007))) (q (q (w 0xe401e80a8800f 0x3600080568013 0xa2009c00100dd 0x40bd40158002) (w 0x6e00080a0802f 0x3a00ec00100a5 0x4005400f8002 0x6000806a8017)) (q (w 0x7e22e805d07fd 0x9613382030131 0x94086803100b1 0x2cc00c846a804b) (w 0xd4c1a8800b0026 0x111c00c83b8804f 0x9c21d80130016 0x24003400b8092)))) (q (q (q (w 0x50c0464007848a 0x8ac00040098016 0x13400a4001801a 0x1c06580470002) (w 0x3600780068003 0x32403a81ff0065 0x5600582670562 0x4c17282750639)) (q (w 0x71400a4019860a 0x9e2338069080a 0xfcc01380cb0019 0xd4c22e80790012) (w 0x14404b818904c2 0x5c0a782df0562 0x4c17282750586 0x2c00c80f3060a))) (q (q (w 0xfcc1218000801b 0x9c006800903a6 0xd4c22e801f00f2 0x98415880f30032) (w 0xb7c02880970312 0x9d41618017029e 0x2c182801305ca 0x5c011800505b6)) (q (w 0xd4c09b40098586 0x2c0048011043a 0x10a2006c00505b6 0x74217842b0042) (w 0x24008809104ee 0x1416d800b001a 0xf6c082400985de 0xef401281c90306)))))) (q (q (q (w 0x19414080bb002a 0x3240ff80790622 0x2c02482b104c6 0x4fc0308002801b) (w 0x24c23c847702ae 0xd406283670226 0x1e412382630256 0x73400740038016)) (q (w 0xd1412280070002 0x34200800307de 0x1cc07980c1014e 0xfdc0c4842500f2) (w 0xb0c00d8325002e 0x1104219801305ce 0xa341588447062e 0x10dc188843b04c6))) (w 0x1421f843d0042 0x12400580090872 0x4843b0772 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2752535 : (runProg 5 (evenMask 217) (s2752535,get4 s2752535 0) p2752535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  intro h42 h46 h62 h64 h96 h107 h112 h114 h124
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752535 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1785,(R Z3966 u96 96),(R (R u1 Z18 1) u5 5)⟩,⟨Z531,Z2389,Z531,Z531⟩,⟨Z970,(R u121 Z2934 121),Z970,Z970⟩,⟨Z1389,Z3522,Z1389,Z1389⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1898 101),(R Z4041 u112 112),(R u1 Z92 1)⟩,⟨Z612,Z2641,Z612,Z612⟩,⟨(R u85 Z1060 85),(R u121 Z3040 121),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u124 Z1429 124),Z3645,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨Z183,Z2043,(R Z4073 u96 96),Z183⟩,⟨Z790,Z2683,Z790,Z790⟩,⟨Z1194,(R Z3260 u128 128),Z1194,Z1194⟩,⟨Z1554,Z3724,Z1554,Z1554⟩⟩,⟨⟨(R u42 Z474 42),Z2223,(R Z4126 u107 107),(R u42 Z474 42)⟩,⟨Z903,Z2837,Z903,Z903⟩,⟨(R u121 Z1277 121),Z3337,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3835,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1818,(R Z3988 u96 96),(R u65 Z23 65)⟩,⟨Z550,(R (R Z2430 u107 107) u112 112),Z550,Z550⟩,⟨Z988,(R u121 Z2939 121),Z988,Z988⟩,⟨Z1394,Z3566,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z115 65),(R u101 Z1934 101),Z4053,(R u65 Z115 65)⟩,⟨Z718,Z2645,Z718,Z718⟩,⟨(R u21 Z1080 21),(R u124 Z3102 124),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u124 Z1440 124),Z3663,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨Z334,(R u57 (R u42 Z2070 42) 57),Z4079,Z334⟩,⟨Z804,(R u37 (R u21 Z2710 21) 37),Z804,Z804⟩,⟨Z1218,(R u64 (R u62 Z3267 62) 64),Z1218,Z1218⟩,⟨Z1570,Z3776,Z1570,Z1570⟩⟩,⟨⟨Z488,Z2228,(R Z4136 u112 112),Z488⟩,⟨(R Z934 u114 114),(R Z2906 u128 128),(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R Z1312 u58 58),Z3433,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3868,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1849,(R Z4019 u96 96),(R u65 Z32 65)⟩,⟨Z565,(R Z2563 u58 58),Z565,Z565⟩,⟨Z1013,(R u57 Z3013 57),Z1013,Z1013⟩,⟨Z1399,Z3572,Z1399,Z1399⟩⟩,⟨⟨Z149,(R u101 Z1985 101),Z4059,Z149⟩,⟨Z743,Z2651,Z743,Z743⟩,⟨(R u21 Z1131 21),(R u62 (R u57 Z3112 57) 62),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u62 Z1507 62),Z3708,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨Z405,(R (R (R u42 Z2138 42) u46 46) u58 58),(R Z4087 u114 114),Z405⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u85 Z2746 85) 101),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u57 Z1239 57),(R u64 (R u62 Z3279 62) 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1595,Z3784,Z1595,Z1595⟩⟩,⟨⟨Z516,(R u42 Z2238 42),Z4148,Z516⟩,⟨Z944,(R u57 Z2922 57),Z944,Z944⟩,⟨Z1362,Z3500,Z1362,Z1362⟩,⟨(R u42 Z1727 42),Z3904,(R u42 Z1727 42),(R u42 Z1727 42)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1889 101),Z4034,(R u1 Z39 1)⟩,⟨Z590,Z2616,Z590,Z590⟩,⟨Z1039,(R u124 (R u121 Z3027 121) 124),Z1039,Z1039⟩,⟨Z1406,Z3579,Z1406,Z1406⟩⟩,⟨⟨Z174,Z2011,(R (R Z4069 u96 96) u107 107),Z174⟩,⟨Z783,(R u124 Z2678 124),Z783,Z783⟩,⟨(R u21 Z1144 21),(R u62 Z3167 62),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u62 Z1518 62),Z3716,(R u62 Z1518 62),(R u62 Z1518 62)⟩⟩,⟨⟨(R u42 Z463 42),Z2192,(R Z4105 u112 112),(R u42 Z463 42)⟩,⟨Z897,Z2795,Z897,Z897⟩,⟨(R u57 Z1251 57),Z3321,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1599,Z3823,Z1599,Z1599⟩⟩,⟨⟨Z522,Z2382,Z522,Z522⟩,⟨Z957,(R (R u57 Z2929 57) u58 58),Z957,Z957⟩,⟨Z1366,Z3512,Z1366,Z1366⟩,⟨Z1765,Z3926,Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1788,Z3967,(R u65 Z19 65)⟩,⟨Z532,Z2395,Z532,Z532⟩,⟨Z971,(R u121 Z2935 121),Z971,Z971⟩,⟨Z1390,Z3524,Z1390,Z1390⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1901 101),Z4044,(R u1 Z102 1)⟩,⟨Z645,Z2642,Z645,Z645⟩,⟨(R u85 Z1062 85),(R (R u124 Z3099 124) u128 128),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u124 Z1430 124),Z3649,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨Z184,Z2049,(R Z4074 u96 96),Z184⟩,⟨Z794,(R u124 Z2690 124),Z794,Z794⟩,⟨Z1199,(R Z3261 u128 128),Z1199,Z1199⟩,⟨Z1558,Z3756,Z1558,Z1558⟩⟩,⟨⟨(R u42 Z475 42),(R u42 Z2224 42),(R (R Z4133 u112 112) u114 114),(R u42 Z475 42)⟩,⟨Z920,Z2838,Z920,Z920⟩,⟨Z1288,Z3339,Z1288,Z1288⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3841,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1839,(R Z3999 u112 112),(R u65 Z26 65)⟩,⟨Z555,Z2488,Z555,Z555⟩,⟨Z989,(R u124 (R u121 Z2976 121) 124),Z989,Z989⟩,⟨Z1395,Z3568,Z1395,Z1395⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1940 101),(R Z4055 u107 107),(R u65 Z129 65)⟩,⟨Z720,Z2647,Z720,Z720⟩,⟨(R u85 Z1103 85),(R (R u124 Z3103 124) u128 128),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z1441 u96 96),Z3665,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R Z349 u69 69),(R u57 (R u42 Z2074 42) 57),(R Z4083 u107 107),(R Z349 u69 69)⟩,⟨Z805,(R u37 (R u21 Z2716 21) 37),Z805,Z805⟩,⟨Z1221,(R u64 (R u62 Z3268 62) 64),Z1221,Z1221⟩,⟨Z1577,Z3780,Z1577,Z1577⟩⟩,⟨⟨Z491,Z2230,(R Z4137 u112 112),Z491⟩,⟨Z936,(R Z2907 u128 128),Z936,Z936⟩,⟨(R Z1314 u58 58),Z3436,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3875,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1853,Z4020,(R (R u65 Z34 65) u69 69)⟩,⟨Z587,(R Z2565 u58 58),Z587,Z587⟩,⟨Z1014,(R u57 Z3014 57),Z1014,Z1014⟩,⟨Z1400,Z3574,Z1400,Z1400⟩⟩,⟨⟨Z155,(R u101 Z1995 101),(R Z4065 u96 96),Z155⟩,⟨Z771,Z2657,Z771,Z771⟩,⟨(R u21 Z1133 21),(R u121 Z3143 121),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1511,Z3712,Z1511,Z1511⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R u42 Z2140 42) u46 46) u58 58),Z4089,(R u1 Z408 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u62 Z2764 62),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u57 Z1242 57),(R u64 (R u62 Z3280 62) 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1596,Z3789,Z1596,Z1596⟩⟩,⟨⟨Z517,Z2241,Z517,Z517⟩,⟨Z945,(R u57 Z2926 57),Z945,Z945⟩,⟨Z1363,Z3505,Z1363,Z1363⟩,⟨(R u42 Z1729 42),(R Z3909 u112 112),(R u42 Z1729 42),(R u42 Z1729 42)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1890 101),(R Z4035 u96 96),(R u1 Z43 1)⟩,⟨Z591,Z2618,Z591,Z591⟩,⟨Z1040,(R u124 (R u121 Z3029 121) 124),Z1040,Z1040⟩,⟨Z1408,Z3610,Z1408,Z1408⟩⟩,⟨⟨Z175,Z2022,(R (R Z4070 u96 96) u112 112),Z175⟩,⟨Z784,Z2679,Z784,Z784⟩,⟨(R u85 Z1156 85),Z3211,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1532,Z3718,Z1532,Z1532⟩⟩,⟨⟨(R u42 Z469 42),Z2193,Z4110,(R u42 Z469 42)⟩,⟨Z898,(R (R Z2804 u114 114) u126 126),Z898,Z898⟩,⟨(R u121 Z1268 121),Z3322,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1600 u96 96),Z3824,(R Z1600 u96 96),(R Z1600 u96 96)⟩⟩,⟨⟨Z525,Z2383,Z525,Z525⟩,⟨Z959,(R u121 Z2930 121),Z959,Z959⟩,⟨Z1372,Z3515,Z1372,Z1372⟩,⟨Z1773,(R Z3931 u112 112),Z1773,Z1773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1813 u107 107),(R Z3972 u112 112),(R u65 Z21 65)⟩,⟨Z541,Z2424,Z541,Z541⟩,⟨Z980,(R u121 Z2936 121),Z980,Z980⟩,⟨Z1391,Z3563,Z1391,Z1391⟩⟩,⟨⟨(R u1 Z103 1),(R u101 (R Z1904 u69 69) 101),(R Z4050 u96 96),(R u1 Z103 1)⟩,⟨Z647,Z2643,Z647,Z647⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u124 Z3100 124) u128 128),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u124 Z1435 124),Z3652,(R u124 Z1435 124),(R u124 Z1435 124)⟩⟩,⟨⟨Z287,Z2056,(R Z4075 u96 96),Z287⟩,⟨Z795,(R u124 Z2691 124),Z795,Z795⟩,⟨Z1200,(R Z3262 u128 128),Z1200,Z1200⟩,⟨Z1559,Z3763,Z1559,Z1559⟩⟩,⟨⟨(R u42 Z478 42),(R u42 Z2225 42),(R Z4134 u112 112),(R u42 Z478 42)⟩,⟨Z921,Z2840,Z921,Z921⟩,⟨(R Z1310 u58 58),Z3341,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3854,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1842,(R Z4000 u112 112),(R u65 Z27 65)⟩,⟨(R Z560 u107 107),(R u57 Z2490 57),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨Z992,(R u57 Z3011 57),Z992,Z992⟩,⟨Z1396,Z3569,Z1396,Z1396⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1969 37),(R Z4056 u112 112),(R u65 Z130 65)⟩,⟨Z724,Z2648,Z724,Z724⟩,⟨(R u85 Z1106 85),(R (R u124 Z3104 124) u128 128),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u21 Z1449 21),Z3668,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z403,(R u57 Z2076 57),(R Z4085 u112 112),Z403⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u21 Z2719 21) 37),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1224,(R u64 Z3274 64),Z1224,Z1224⟩,⟨Z1591,Z3782,Z1591,Z1591⟩⟩,⟨⟨Z512,Z2232,(R Z4140 u112 112),Z512⟩,⟨Z941,(R Z2910 u128 128),Z941,Z941⟩,⟨Z1338,Z3437,Z1338,Z1338⟩,⟨(R u42 Z1723 42),Z3881,(R u42 Z1723 42),(R u42 Z1723 42)⟩⟩⟩,⟨⟨⟨Z35,Z1867,(R Z4025 u112 112),Z35⟩,⟨Z588,Z2594,Z588,Z588⟩,⟨Z1020,(R u57 Z3015 57),Z1020,Z1020⟩,⟨Z1402,Z3577,Z1402,Z1402⟩⟩,⟨⟨Z158,(R u101 Z1996 101),(R Z4066 u96 96),Z158⟩,⟨Z773,Z2659,Z773,Z773⟩,⟨(R u21 Z1140 21),(R u121 Z3144 121),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1512,Z3713,Z1512,Z1512⟩⟩,⟨⟨Z459,(R (R u42 Z2141 42) u58 58),Z4095,Z459⟩,⟨Z883,(R u62 Z2770 62),Z883,Z883⟩,⟨(R u57 Z1245 57),(R u64 Z3284 64),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1597,Z3792,Z1597,Z1597⟩⟩,⟨⟨Z518,(R u124 Z2269 124),Z518,Z518⟩,⟨Z946,(R u57 Z2927 57),Z946,Z946⟩,⟨Z1364,Z3508,Z1364,Z1364⟩,⟨(R u42 Z1732 42),Z3919,(R u42 Z1732 42),(R u42 Z1732 42)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u101 Z1891 101),Z4036,(R u1 Z44 1)⟩,⟨Z600,Z2630,Z600,Z600⟩,⟨Z1041,(R u121 Z3036 121),Z1041,Z1041⟩,⟨Z1411,Z3616,Z1411,Z1411⟩⟩,⟨⟨Z180,Z2028,(R (R Z4071 u96 96) u114 114),Z180⟩,⟨Z787,(R u124 Z2681 124),Z787,Z787⟩,⟨(R u85 Z1166 85),(R Z3258 u128 128),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1543,Z3721,Z1543,Z1543⟩⟩,⟨⟨(R u42 Z472 42),Z2194,(R (R Z4124 u107 107) u112 112),(R u42 Z472 42)⟩,⟨Z899,Z2806,Z899,Z899⟩,⟨(R u121 Z1271 121),Z3325,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u64 Z1616 64),Z3830,(R u64 Z1616 64),(R u64 Z1616 64)⟩⟩,⟨⟨Z528,Z2387,Z528,Z528⟩,⟨Z967,(R u121 Z2931 121),Z967,Z967⟩,⟨Z1373,Z3519,Z1373,Z1373⟩,⟨Z1774,(R Z3946 u96 96),Z1774,Z1774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1817 u107 107),(R Z3987 u96 96),(R u65 Z22 65)⟩,⟨Z544,Z2428,Z544,Z544⟩,⟨Z983,(R u121 Z2938 121),Z983,Z983⟩,⟨Z1392,Z3564,Z1392,Z1392⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1911 37),Z4051,(R u1 Z104 1)⟩,⟨Z671,Z2644,Z671,Z671⟩,⟨(R u21 Z1078 21),(R (R u124 Z3101 124) u128 128),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u124 Z1436 124),Z3656,(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨Z288,(R u57 (R u42 Z2067 42) 57),(R Z4078 u96 96),Z288⟩,⟨Z796,(R u124 Z2693 124),Z796,Z796⟩,⟨Z1215,(R u64 (R u62 Z3266 62) 64),Z1215,Z1215⟩,⟨Z1560,Z3775,Z1560,Z1560⟩⟩,⟨⟨(R u42 Z479 42),(R u42 Z2227 42),(R Z4135 u112 112),(R u42 Z479 42)⟩,⟨Z923,Z2859,Z923,Z923⟩,⟨(R Z1311 u58 58),Z3432,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3861,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1843,Z4018,(R u65 Z31 65)⟩,⟨(R Z562 u107 107),(R Z2562 u58 58),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨Z1011,(R u57 Z3012 57),Z1011,Z1011⟩,⟨Z1397,Z3570,Z1397,Z1397⟩⟩,⟨⟨Z141,(R u37 Z1970 37),(R Z4057 u114 114),Z141⟩,⟨Z734,Z2650,Z734,Z734⟩,⟨(R u21 Z1130 21),(R u62 (R u57 Z3111 57) 62),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1496,Z3707,Z1496,Z1496⟩⟩,⟨⟨Z404,(R u57 Z2080 57),(R Z4086 u112 112),Z404⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u21 Z2720 21) 37),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1227,(R u64 (R u62 Z3278 62) 64),Z1227,Z1227⟩,⟨Z1592,Z3783,Z1592,Z1592⟩⟩,⟨⟨Z513,(R u42 Z2234 42),(R Z4144 u114 114),Z513⟩,⟨Z943,(R u57 Z2921 57),Z943,Z943⟩,⟨Z1341,Z3439,Z1341,Z1341⟩,⟨(R u42 Z1726 42),(R Z3903 u96 96),(R u42 Z1726 42),(R u42 Z1726 42)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 (R Z1888 u5 5) 37),Z4030,(R u1 Z37 1)⟩,⟨Z589,Z2615,Z589,Z589⟩,⟨Z1037,(R u124 (R u121 Z3026 121) 124),Z1037,Z1037⟩,⟨Z1405,Z3578,Z1405,Z1405⟩⟩,⟨⟨Z161,(R u101 Z1999 101),(R Z4067 u96 96),Z161⟩,⟨Z774,Z2663,Z774,Z774⟩,⟨(R u21 Z1142 21),(R u64 (R u62 Z3162 62) 64),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u62 Z1513 62),Z3715,(R u62 Z1513 62),(R u62 Z1513 62)⟩⟩,⟨⟨Z462,Z2191,Z4101,Z462⟩,⟨Z894,(R u62 Z2771 62),Z894,Z894⟩,⟨(R u57 Z1248 57),Z3319,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1598,Z3820,Z1598,Z1598⟩⟩,⟨⟨Z519,(R (R (R Z2271 u106 106) u107 107) u112 112),Z519,Z519⟩,⟨Z956,(R u57 Z2928 57),Z956,Z956⟩,⟨Z1365,Z3509,Z1365,Z1365⟩,⟨Z1751,(R Z3925 u96 96),Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u101 Z1894 101),(R Z4040 u107 107),(R u1 Z91 1)⟩,⟨Z609,Z2639,Z609,Z609⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z3038 121),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u124 Z1424 124),Z3644,(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨Z181,Z2029,(R Z4072 u96 96),Z181⟩,⟨Z789,(R u124 Z2682 124),Z789,Z789⟩,⟨Z1188,(R Z3259 u128 128),Z1188,Z1188⟩,⟨Z1553,Z3722,Z1553,Z1553⟩⟩,⟨⟨Z473,Z2195,(R (R Z4125 u107 107) u114 114),Z473⟩,⟨Z901,Z2830,Z901,Z901⟩,⟨(R u121 Z1274 121),Z3331,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1627,Z3833,Z1627,Z1627⟩⟩,⟨⟨Z530,Z2388,Z530,Z530⟩,⟨Z969,(R u121 Z2932 121),Z969,Z969⟩,⟨Z1388,Z3521,Z1388,Z1388⟩,⟨Z1782,(R Z3952 u112 112),Z1782,Z1782⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2752535 ok2752535)
