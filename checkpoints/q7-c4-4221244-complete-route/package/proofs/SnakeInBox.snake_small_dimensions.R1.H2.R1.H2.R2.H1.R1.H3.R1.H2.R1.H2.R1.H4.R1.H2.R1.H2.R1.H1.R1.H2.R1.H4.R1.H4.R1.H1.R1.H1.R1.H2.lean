import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s1399935 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 9371950412022486253726) (lf 123154966773776)) (node (lf 5570224147) (lf 12819325087) (lf 69826438291503) (lf 1638435)) (node (lf 1302559) (lf 1053962173398220994) (lf 3293443) (lf 15033172035)) (node (lf 127005875364007) (lf 122609976533143) (lf 3490133) (lf 127005875364007))) (node (node (lf 10000343173) (lf 93696104703966975552176150) (lf 59930430972003) (lf 13423018008)) (node (lf 85771907383428) (lf 104466222612656) (lf 974931) (lf 17046683683)) (node (lf 53328528793617) (lf 5436465167) (lf 3277083) (lf 1638507)) (node (lf 10994736881380318609442) (lf 1008925627905540248) (lf 3375461) (lf 10994736881380318609442))) (node (node (lf 22541666164743) (lf 1515703) (lf 130857454854342) (lf 13423050780)) (node (lf 118209782210711) (lf 11953940561512599404548) (lf 15571026104) (lf 548916)) (node (lf 10805780625) (lf 132505178595529) (lf 3309867) (lf 126458199326806)) (node (lf 8707709976289488437388) (lf 68725718556749) (lf 3359091) (lf 8707709976289488437388))) (node (node (lf 86321394720901) (lf 68723570810909) (lf 1925227) (lf 117658348077086)) (node (lf 7969822190145161576596) (lf 128107132035271) (lf 115457138711704186634747966) (lf 12214501430)) (node (lf 55528088969221) (lf 48933972254741) (lf 3211583) (lf 1015908)) (node (lf 26941189333009) (lf 123710025195735) (lf 3383707) (lf 26941189333009)))) (node (node (node (lf 1204359) (lf 33538661834773) (lf 106390194929471084095537184) (lf 16107307024)) (node (lf 46730922074131) (lf 17114325175) (lf 140203907735759) (lf 14362001443)) (node (lf 86441664369572614550798358) (lf 6241755205) (lf 3449251) (lf 15435874371)) (node (lf 1384489) (lf 1777753) (lf 3424599) (lf 1384489))) (node (node (lf 1543577607) (lf 105015777091735) (lf 57731139018789) (lf 10201366552)) (node (lf 30238650343447) (lf 103366442483872) (lf 1007667) (lf 13423149096)) (node (lf 53328528744465) (lf 14027448519) (lf 3490079) (lf 17047289982)) (node (lf 1053944579064430754) (lf 104576584825608357357961242) (lf 3506533) (lf 1053944579064430754))) (node (node (lf 9739988966106397196292) (lf 1515689) (lf 1908841) (lf 10469802012)) (node (lf 18143619768341) (lf 56630687883271) (lf 8523833403) (lf 14362001460)) (node (lf 8264866511433774596240) (lf 132506252353741) (lf 3391797) (lf 14362312790)) (node (lf 7449485359) (lf 123160135155916) (lf 3539315) (lf 7449485359))) (node (node (lf 25840603766799) (lf 12684992669) (lf 1007723) (lf 15771877406)) (node (lf 1269787) (lf 7969930299079227113608) (lf 115457101795695841518534718) (lf 126456051843126)) (node (lf 1368103) (lf 12544200348022960848916) (lf 3227973) (lf 15436054630)) (node (lf 11879702673) (lf 140202833862871) (lf 3539327) (lf 11879702673)))) (node (node (node (lf 1597587) (lf 11363446580124630417428) (lf 123710025179297) (lf 86871619387416)) (node (lf 29138736029701) (lf 140200551866551) (lf 132507192107217) (lf 819235)) (node (lf 8191210140627843104910) (lf 14832771277) (lf 3383707) (lf 1015875)) (node (lf 89464347826477860678582308) (lf 53332287332377) (lf 3440987) (lf 89464347826477860678582308))) (node (node (lf 4764917767) (lf 101167352037526) (lf 1892455) (lf 16107372568)) (node (lf 47832447000599) (lf 680003) (lf 13651140118577370775602) (lf 11275108392)) (node (lf 10805829789) (lf 16040714439) (lf 3375401) (lf 15435874388)) (node (lf 7315365933) (lf 1810525) (lf 3457383) (lf 7315365933))) (node (node (lf 110510650499205) (lf 4094124083) (lf 15638257865) (lf 139648446742556)) (node (lf 31338296188949) (lf 127008023060679) (lf 68727732019261) (lf 876596)) (node (lf 811043) (lf 132506252353681) (lf 3522869) (lf 15033262176)) (node (lf 12819243183) (lf 69825498701915) (lf 3219847) (lf 12819243183))) (node (node (lf 927837191354310790) (lf 69823216705591) (lf 68726792429645) (lf 11274616867)) (node (lf 10404369013426366930962) (lf 8560262142083443753096) (lf 17114579134) (lf 12214829110)) (node (lf 56628540153895) (lf 103366625961301253300994070) (lf 3162443) (lf 1925244)) (node (lf 16174686381) (lf 140202833862815) (lf 92368640737296) (lf 16174686381)))) (node (node (node (lf 4630585349) (lf 34638441930775) (lf 1013431976714698912) (lf 10200973336)) (node (lf 46732801187861) (lf 12819308721) (lf 1085498367919390896) (lf 1966115)) (node (lf 18144022470673) (lf 15906611405) (lf 3424537) (lf 14362935382)) (node (lf 8560118009301034123428) (lf 14564384921) (lf 3440993) (lf 8560118009301034123428))) (node (node (lf 13355901063) (lf 31339772715033) (lf 131407277777095) (lf 92369446043676)) (node (lf 100615582834835) (lf 1613893) (lf 7986798679) (lf 16107503656)) (node (lf 10805813401) (lf 1712209) (lf 3162411) (lf 1015892)) (node (lf 12684992677) (lf 68725987057749) (lf 3244397) (lf 12684992677))) (node (node (lf 110511187435657) (lf 104466222637210) (lf 16175145129) (lf 100066161770526)) (node (lf 84628054252196339615170568) (lf 7896134315035445444742) (lf 14020102025499227422780) (lf 17046683700)) (node (lf 29140078370853) (lf 5704933395) (lf 3473719) (lf 139653010145376)) (node (lf 16040452263) (lf 69825498701855) (lf 3441021) (lf 16040452263))) (node (node (lf 7674638256168252850312) (lf 69823216672799) (lf 132507057627309) (lf 12214255651)) (node (lf 85837127663781805736280084) (lf 1925325) (lf 3187075) (lf 688195)) (node (lf 100617059377319) (lf 103367511432038389123694614) (lf 3375445) (lf 17046683772)) (node (lf 132503030800529) (lf 122609976598687) (lf 13087408144) (lf 132503030800529))))) (node (node (node (node (lf 1106053) (lf 3557187603) (lf 1843297) (lf 9664495632)) (node (lf 10403111059) (lf 17114325179) (lf 13503516619794991923246) (lf 1638563)) (node (lf 52231030448159) (lf 1679437) (lf 3326211) (lf 15033983072)) (node (lf 6715398561535624495238) (lf 122060287959238) (lf 3539285) (lf 6715398561535624495238))) (node (node (lf 11074084997) (lf 93696104730989123407757334) (lf 59930162520133) (lf 10201235480)) (node (lf 1237015) (lf 104466222612640) (lf 974899) (lf 11274715176)) (node (lf 18143888220177) (lf 6375989319) (lf 3440925) (lf 1925320)) (node (lf 1433773) (lf 1794139) (lf 3391845) (lf 1433773))) (node (node (lf 13745036271621) (lf 12416639145) (lf 130857454854310) (lf 10469670940)) (node (lf 6715326495144419672198) (lf 112163408068740) (lf 8523849851) (lf 1597492)) (node (lf 123705863905425) (lf 132506252353743) (lf 3326251) (lf 14362173526)) (node (lf 1433647) (lf 68725718556701) (lf 3391859) (lf 1433647))) (node (node (lf 95118293082253) (lf 68723570745373) (lf 893035) (lf 123155906297886)) (node (lf 7969822186296669536392) (lf 119310502125705) (lf 115457138711704186634616894) (lf 117659958689846)) (node (lf 55528894275589) (lf 12544200349672429731908) (lf 3277119) (lf 17046683748)) (node (lf 26941055115281) (lf 140202833862875) (lf 3408255) (lf 26941055115281)))) (node (node (node (lf 1335431) (lf 33538930286613) (lf 106390194929471084095471648) (lf 9664692240)) (node (lf 46732801122323) (lf 12819226783) (lf 140203907735727) (lf 14362632278)) (node (lf 86441664369572614550765582) (lf 7315497029) (lf 3482023) (lf 1925187)) (node (lf 22542605918217) (lf 53332287348821) (lf 3473751) (lf 22542605918217))) (node (node (lf 4764803079) (lf 855785096552431766) (lf 59930162274341) (lf 126454038577176)) (node (lf 47830836387863) (lf 1597507) (lf 811091) (lf 11274977320)) (node (lf 10625473221738958618640) (lf 14966989007) (lf 3522847) (lf 14362001492)) (node (lf 1417261) (lf 14967087323) (lf 3539301) (lf 1417261))) (node (node (lf 110510650499207) (lf 1515673) (lf 57731273498665) (lf 126454307012636)) (node (lf 31337759301653) (lf 12027736546106338197510) (lf 8255135803) (lf 15033172020)) (node (lf 303139) (lf 132506252353737) (lf 3424565) (lf 139652339056726)) (node (lf 4228243495) (lf 121510666272924) (lf 3252619) (lf 4228243495))) (node (node (lf 43432789811215) (lf 103916332482716) (lf 1941739) (lf 16107421726)) (node (lf 17044376608787) (lf 8560226109437932765320) (lf 140203773386943) (lf 12214689846)) (node (lf 30239724216359) (lf 12544200349672429617172) (lf 3293509) (lf 139653412798566)) (node (lf 16174686383) (lf 123710025162911) (lf 85771570872336) (lf 16174686383)))) (node (node (node (lf 873787397950718084) (lf 11363464594523139899412) (lf 1013431976714764496) (lf 10200834072)) (node (lf 46730922074117) (lf 140200551833775) (lf 132507192074417) (lf 1335396)) (node (lf 8191210140627843072142) (lf 15906513101) (lf 3178761) (lf 1597564)) (node (lf 89464347826474012186542088) (lf 123709622509769) (lf 3318163) (lf 89464347826474012186542088))) (node (node (lf 11208302727) (lf 1515577) (lf 108203214782563847118798918) (lf 10201563160)) (node (lf 47832446984211) (lf 811075) (lf 8523800679) (lf 126455112319016)) (node (lf 10805829785) (lf 13893165199) (lf 3408169) (lf 876628)) (node (lf 11879686309) (lf 53332555817045) (lf 3506535) (lf 11879686309))) (node (node (lf 110511187370117) (lf 12819341499) (lf 15638257833) (lf 10603487262)) (node (lf 84626873552489231146975240) (lf 118210990497927) (lf 70926889492541) (lf 1925172)) (node (lf 1351843) (lf 8265082710607389065360) (lf 3359031) (lf 15772418144)) (node (lf 16040468655) (lf 69825498701911) (lf 3375485) (lf 16040468655))) (node (node (lf 44531361898505) (lf 69823216705567) (lf 68726792429613) (lf 11275624488)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 140203706269886) (lf 139650191573046)) (node (lf 56627600613383) (lf 103367511432038939215151126) (lf 3244363) (lf 17047576702)) (node (lf 132503030833297) (lf 140202699612375) (lf 9664102416) (lf 132503030833297)))) (node (node (node (lf 2483200005) (lf 93694038668630720082395158) (lf 1013431976446263456) (lf 100065759117336)) (node (lf 46732801122309) (lf 12819308705) (lf 1085498367650955440) (lf 1966243)) (node (lf 53328528793629) (lf 15906480269) (lf 3473689) (lf 15034024032)) (node (lf 8560118005452542083208) (lf 15101272265) (lf 3490145) (lf 8560118005452542083208))) (node (node (lf 13356032135) (lf 31339638497305) (lf 131407277777063) (lf 10469408796)) (node (lf 100615985504407) (lf 55531042086981) (lf 7986798647) (lf 11275305000)) (node (lf 123705863938201) (lf 53331750412305) (lf 3195179) (lf 17046683732)) (node (lf 15906218149) (lf 53332555767837) (lf 3285391) (lf 15906218149))) (node (node (lf 110512261177481) (lf 1548349) (lf 132506789159081) (lf 10603749406)) (node (lf 84628054252200188107210760) (lf 8486430125394151096454) (lf 14020088513050138345532) (lf 12214362166)) (node (lf 55528357437477) (lf 6107619411) (lf 3506487) (lf 15435874404)) (node (lf 16040583343) (lf 52232909938719) (lf 3506557) (lf 16040583343))) (node (node (lf 7674638256168252833928) (lf 11732412989545260630046) (lf 130307833036972) (lf 12215148598)) (node (lf 85837127663781805736230924) (lf 1794255) (lf 3195139) (lf 1597524)) (node (lf 127005338443943) (lf 122610110881991) (lf 3391829) (lf 127005338443943)) (node (lf 16174686353) (lf 140202699579551) (lf 13422952464) (lf 16174686353))))) (node (node (node (node (lf 1204357) (lf 3959873587) (lf 106390194929471084095537232) (lf 126453501706256)) (node (lf 1220629) (lf 12819292335) (lf 140203907735783) (lf 688163)) (node (lf 52231030431767) (lf 6241787981) (lf 3350935) (lf 819267)) (node (lf 8486285992611741450374) (lf 122060287959190) (lf 3359063) (lf 8486285992611741450374))) (node (node (lf 13221568645) (lf 93696104730988573316399126) (lf 59930162520101) (lf 117657945423896)) (node (lf 30238247673875) (lf 104466222547104) (lf 1007715) (lf 100066832859176)) (node (lf 53328528777241) (lf 7449731143) (lf 3490077) (lf 1966280)) (node (lf 1532079) (lf 6376104027) (lf 3424613) (lf 1532079))) (node (node (lf 22541666164741) (lf 12416639129) (lf 1071984270166769830) (lf 117658213859356)) (node (lf 7895918115861830975622) (lf 1630279) (lf 8389615707) (lf 1638452)) (node (lf 15100813465) (lf 123709085556937) (lf 3178801) (lf 15772336214)) (node (lf 3288719399) (lf 123709890977949) (lf 3424627) (lf 3288719399))) (node (node (lf 112710479126669) (lf 11658617006051033448476) (lf 909419) (lf 10604019742)) (node (lf 7969822190145161576584) (lf 119311039013001) (lf 115457138711704186097745982) (lf 123157516910646)) (node (lf 95119098552453) (lf 12544200349672429731860) (lf 3547567) (lf 15772467302)) (node (lf 1369121227842879504) (lf 123710025195679) (lf 3441023) (lf 1369121227842879504)))) (node (node (node (lf 1597575) (lf 11363464596172608782372) (lf 106390194929471083827036192) (lf 139647641436176)) (node (lf 29139004497941) (lf 17114325167) (lf 8855513644349823500462) (lf 15033172003)) (node (lf 122606352326807) (lf 7315496973) (lf 3514795) (lf 1966147)) (node (lf 26940786663433) (lf 48934106603545) (lf 3490135) (lf 26940786663433))) (node (node (lf 4764852231) (lf 104465954168998) (lf 13134568226422340206628) (lf 10201423896)) (node (lf 30238247673863) (lf 565315) (lf 811059) (lf 117659019165736)) (node (lf 10625756950164884652048) (lf 16040730831) (lf 3211553) (lf 15033172052)) (node (lf 4094042157) (lf 14967070875) (lf 3359079) (lf 4094042157))) (node (node (lf 110511187370119) (lf 12416524441) (lf 16175145191) (lf 16107405340)) (node (lf 31338296188951) (lf 118211393167559) (lf 70926889607229) (lf 819252)) (node (lf 319523) (lf 123709085524113) (lf 3473717) (lf 15033204832)) (node (lf 7449600047) (lf 1826911) (lf 3449251) (lf 7449600047))) (node (node (lf 87420906365063) (lf 1564735) (lf 1958123) (lf 10604216350)) (node (lf 32437673631771) (lf 8560262138234951729288) (lf 17114710238) (lf 15772074038)) (node (lf 56628003282983) (lf 1761367) (lf 3227975) (lf 1966187)) (node (lf 11879686313) (lf 140202833862863) (lf 86871082516496) (lf 11879686313)))) (node (node (node (lf 1089541) (lf 11363464596172608667668) (lf 8302034753247350751392) (lf 10939990040)) (node (lf 46732801155093) (lf 140200551833759) (lf 1085498367919587536) (lf 15435874339)) (node (lf 1318945) (lf 14832738501) (lf 3375385) (lf 17046683715)) (node (lf 89464347826477860678565896) (lf 15101272279) (lf 3375457) (lf 89464347826477860678565896))) (node (node (lf 13355786375) (lf 31339772813353) (lf 108203214782563847118798886) (lf 139648178307096)) (node (lf 47832447049751) (lf 1614019) (lf 8523800663) (lf 11275165736)) (node (lf 10805829777) (lf 16040845519) (lf 3457321) (lf 1925204)) (node (lf 12685025453) (lf 68725987057755) (lf 3539303) (lf 12685025453))) (node (node (lf 110512261111941) (lf 12685107355) (lf 128108608430249) (lf 92369580261406)) (node (lf 84628054144109948558278664) (lf 127007083520135) (lf 14020102025499227553884) (lf 1966132)) (node (lf 1368227) (lf 5839167571) (lf 3408183) (lf 16107962464)) (node (lf 12819226791) (lf 53332690001951) (lf 3391869) (lf 12819226791))) (node (node (lf 114909770817673) (lf 34638307647519) (lf 13429720636300764741676) (lf 426019)) (node (lf 1286173) (lf 1695949) (lf 70927023841377) (lf 1638467)) (node (lf 56628540203047) (lf 103367511405016791359471638) (lf 3293515) (lf 1966204)) (node (lf 11879653521) (lf 140202699612319) (lf 100065222246416) (lf 11879653521)))) (node (node (node (lf 4630683653) (lf 93696104730989123407855654) (lf 1013430876934635680) (lf 10201096216)) (node (lf 86321931657363) (lf 12685090993) (lf 1085497268139327664) (lf 1015843)) (node (lf 18144022437905) (lf 5436465223) (lf 3490073) (lf 1638500)) (node (lf 8560118009301034123400) (lf 15101272217) (lf 3514795) (lf 8560118009301034123400))) (node (node (lf 1122313) (lf 12416639145) (lf 128108608413863) (lf 100066027552796)) (node (lf 100615582834823) (lf 55531042021381) (lf 7986667575) (lf 139649252048936)) (node (lf 10805813393) (lf 53331750395921) (lf 3244331) (lf 123159664394326)) (node (lf 15906349229) (lf 68725987057741) (lf 3342703) (lf 15906349229))) (node (node (lf 110512261243017) (lf 68723570860085) (lf 15638012073) (lf 13423067166)) (node (lf 84628054252200188107194376) (lf 8486466157489704943750) (lf 2089087) (lf 13087719478)) (node (lf 29139809902597) (lf 5839151123) (lf 3522871) (lf 1925220)) (node (lf 16040452239) (lf 69825364451359) (lf 3539325) (lf 16040452239))) (node (node (lf 1204243) (lf 11732696719070832476190) (lf 1957999) (lf 1335363)) (node (lf 6936696433977169445004) (lf 1925327) (lf 3227907) (lf 14362001475)) (node (lf 100616656707719) (lf 122610110881943) (lf 3424597) (lf 100616656707719)) (node (lf 8855234388183685070992) (lf 9371954918371161194702) (lf 9664364560) (lf 8855234388183685070992))))) (node (node (node (node (lf 1597573) (lf 3691405331) (lf 106389051217826615441096736) (lf 15771762704)) (node (lf 29138736029715) (lf 12819292319) (lf 132507192058063) (lf 1335380)) (node (lf 86441664234464075638292494) (lf 7315529805) (lf 3416479) (lf 1597540)) (node (lf 8486322024707295297670) (lf 118761685827734) (lf 3408215) (lf 8486322024707295297670))) (node (node (lf 13221666949) (lf 105015777091751) (lf 59930430971973) (lf 123155503644696)) (node (lf 47830433718291) (lf 104465954111648) (lf 1007699) (lf 11274838056)) (node (lf 53328528777233) (lf 7449731087) (lf 3440927) (lf 1638524)) (node (lf 1925295) (lf 6376087635) (lf 3457381) (lf 1925295))) (node (node (lf 22541666230281) (lf 12416524441) (lf 127558852591782) (lf 123155772080156)) (node (lf 1253401) (lf 56630687948871) (lf 8389615675) (lf 688180)) (node (lf 15100813457) (lf 132505178579145) (lf 3375413) (lf 16107880534)) (node (lf 4228259887) (lf 123709890863261) (lf 3506547) (lf 4228259887))) (node (node (lf 17043571204103) (lf 12685107357) (lf 876643) (lf 126454441230366)) (node (lf 7969822190145161560200) (lf 8560262142083443769540) (lf 115457138711701987074490430) (lf 12214632502)) (node (lf 94569074278532) (lf 12544182333624451366932) (lf 3178821) (lf 16108011622)) (node (lf 11879702697) (lf 123710025162959) (lf 3506559) (lf 11879702697)))) (node (node (node (lf 1335443) (lf 11363464596172608782356) (lf 106390194929469984315408416) (lf 85772107743256)) (node (lf 46731190542357) (lf 17114325151) (lf 9372022478413690945710) (lf 15033720928)) (node (lf 7010483411371519295630) (lf 14027432133) (lf 3547567) (lf 1966275)) (node (lf 89462576903014139050622984) (lf 53332287348761) (lf 3539287) (lf 89462576903014139050622984))) (node (node (lf 2617434119) (lf 104465954168982) (lf 13134550210374361710628) (lf 15771828248)) (node (lf 47830433718279) (lf 581699) (lf 679987) (lf 123156577386536)) (node (lf 88521357631641) (lf 14966972615) (lf 3244321) (lf 819284)) (node (lf 7315267629) (lf 122060556427418) (lf 3408231) (lf 7315267629))) (node (node (lf 110512261111943) (lf 4228358203) (lf 132506789404873) (lf 10469998620)) (node (lf 18143619751945) (lf 127007486189767) (lf 68727732019293) (lf 15435874356)) (node (lf 417827) (lf 132505178546321) (lf 3506485) (lf 126458870415456)) (node (lf 11879702695) (lf 53332690034775) (lf 3187075) (lf 11879702695))) (node (node (lf 927837190414786694) (lf 34638576148511) (lf 1941613) (lf 139648580960286)) (node (lf 50029859676187) (lf 8560262142083443769480) (lf 17114710206) (lf 16107618358)) (node (lf 30239321546759) (lf 103367511432038939215151174) (lf 3342663) (lf 1966315)) (node (lf 11879686289) (lf 123710025097375) (lf 10939924496) (lf 11879686289)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 1013431976714764448) (lf 92369177608216)) (node (lf 29139004465157) (lf 9371806279240076607646) (lf 1085498367919587504) (lf 1925283)) (node (lf 18144022470681) (lf 15906480325) (lf 3408153) (lf 1638484)) (node (lf 101716705222823) (lf 14564384969) (lf 3408225) (lf 101716705222823))) (node (node (lf 11208417415) (lf 31339772813337) (lf 108203214755541699262988326) (lf 86871887822876)) (node (lf 47832446984199) (lf 1630403) (lf 8523800631) (lf 15771959336)) (node (lf 15100813471) (lf 16040714383) (lf 3522857) (lf 1966164)) (node (lf 15906250925) (lf 68725718605909) (lf 3178861) (lf 15906250925))) (node (node (lf 92919001391241) (lf 12819325083) (lf 16175145161) (lf 10603626526)) (node (lf 84628054252200188107210772) (lf 127008023109831) (lf 14020102025499227553852) (lf 1015860)) (node (lf 1351717) (lf 6107603027) (lf 3424567) (lf 15033401440)) (node (lf 11745419407) (lf 69825498701903) (lf 3416479) (lf 11745419407))) (node (node (lf 7674638256168252850316) (lf 69823216672815) (lf 13429788191944845393964) (lf 1335348)) (node (lf 33537319477269) (lf 1794253) (lf 3162371) (lf 1638595)) (node (lf 56628540137479) (lf 103367511432038939215052822) (lf 3342667) (lf 17047617662)) (node (lf 16174686377) (lf 140202699579599) (lf 9664225296) (lf 16174686377)))) (node (node (node (lf 4630814725) (lf 93696104730989123407855638) (lf 6913040483) (lf 13087473688)) (node (lf 86321931657349) (lf 12416589985) (lf 1007735) (lf 1335420)) (node (lf 53328528793625) (lf 7449747535) (lf 3522841) (lf 15436677222)) (node (lf 8560118009301034107016) (lf 14564270233) (lf 3539297) (lf 8560118009301034107016))) (node (node (lf 13745036271623) (lf 12416639129) (lf 131407143297191) (lf 10469531676)) (node (lf 118209782161559) (lf 11953868503918561476612) (lf 1908921) (lf 12214255668)) (node (lf 15100813469) (lf 123709085573321) (lf 3260715) (lf 14362116182)) (node (lf 15906218125) (lf 68725987057693) (lf 3482023) (lf 15906218125))) (node (node (lf 24740957921293) (lf 68723570810925) (lf 1080992019110232232) (lf 10603888670)) (node (lf 6789122479188201341064) (lf 119311039013063) (lf 115457138711704186634747998) (lf 13423263798)) (node (lf 55528894308389) (lf 6107586579) (lf 3178813) (lf 1966180)) (node (lf 1450033) (lf 69825364418591) (lf 3359103) (lf 1450033))) (node (node (lf 1543675923) (lf 12819325111) (lf 69826438291535) (lf 1597603)) (node (lf 8117414157133615939732) (lf 1925339) (lf 3252619) (lf 14362894422)) (node (lf 127005875314855) (lf 119311441649815) (lf 3473749) (lf 127005875314855)) (node (lf 3691421747) (lf 8265145767599913156766) (lf 117657408552976) (lf 3691421747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146628c85cd0b31 0x9e42ccc4c309c5 0xd541b9477b896e 0x135425383628efb) (w 0xa0c14681a88eff 0x128425384e28f03 0x13402980128f07 0x168e2eb85a28f0b)) (q (w 0xdc61bb84a106e1 0x83a1bbc3d5071e 0xe0a3c3c1ff012a 0x17842c2478987ee) (w 0x1e362f085528f17 0x35c10f878f8a2a 0x1dea3c8c09503fe 0x17523c9c3d909ea))) (q (q (w 0x1e5e2cb87958bae 0x1e6e204879989aa 0x35a3cec471077a 0x14523cfc0b1071a) (w 0x12a410f47a18f16 0x14342f2855b09c6 0x1e8e2c4858d0a12 0x1e961f783e50601)) (q (w 0x1e9e25184af06e5 0x1ea605a81ff043d 0x174c3d5c5e10bbd 0xf7c26c84e30f5b) (w 0x83a3d7c4c3096a 0x2ac1bb47b1811a 0xa0414581a886ef 0x1ed61cf87168f67)))) (q (q (q (w 0xe7438d47b78c46 0xe6c31347b9873e 0x15e23ddc7b90c42 0x13023dec5850bc2) (w 0x17842ca47bf8496 0x10343e1c5df0f83 0x14442e084b08f8b 0x1f262e6854a8f8f)) (q (w 0x162a3e5c28f09e1 0x151a3e6c5b10b7e 0xa5411547cf8f1a 0x1f4622e84c08457) (w 0x15ea3e9c295045d 0x1f562cb857b8bae 0x151a3e0c7c10b09 0x16742cd47d78a22))) (q (q (w 0x141c2a482108b37 0x1f6e16883868fb3 0x1f7612582490c2d 0xe123efc5cd0af9) (w 0x129c26f47e187d6 0x1f9622b84c08fc7 0x1b123f3c1ed0351 0x1e0439d47e9873e)) (q (w 0x8723f5c6870e6a 0x143429247ed8aa6 0x1fbe0fb84968a4b 0xbcc2a085930ae9) (w 0xa3c15345758342 0x14142a147f18266 0x1f0c3bd45438342 0xc3c177440b8816))))) (q (q (q (q (w 0x175c2a4430f85da 0x1fce2ce854e8ef7 0x1fde10887f58b02 0xe6438c47f986ce) (w 0x16742c047fb873e 0x1ffe0fb819e8ffb 0x1684400c5e10b59 0x12bc1b34803886e)) (q (w 0x15062a081a0900b 0xcbc1d583150601 0xa9a403c41b083a 0x1e0c1b9480983ee) (w 0x554118867a9017 0x67c0dd8496901b 0x2e4009480f88b6 0x7dc0ce4811817a))) (q (q (w 0x1f242ec481388b6 0x98426c820f102b 0x176240bc08d077e 0x205426c48198b9a) (w 0x20761df84d89037 0xe4438b82d10e55 0x208602c80e4903f 0x10f416887bf0c49)) (q (w 0x135a411c81f0712 0x27400947ad8f5a 0x92c3104825813e 0x10f440f88230982) (w 0xe243df481f8712 0x175c29948238c46 0x20a60c888278a92 0x1e1404fc09f01cd)))) (q (q (q (w 0x1e12415c0b91022 0x20ac07280e1013a 0xe2c1c788229057 0xff240fc43d103e) (w 0x44c087832f075a 0xde4287858e821f 0x206c10643fd8aba 0x83a40dc261077e)) (q (w 0x17342c44823895e 0x17942e68556905b 0x20be271821d0aaf 0x14f4418c5cb09f9) (w 0x20c42b948338002 0x1012418c2f30002 0x175426c47998f32 0x1e5c26c48358a0e))) (q (q (w 0x83241bc40f0f2f 0x172c2b9483983fe 0x20f61e9836e9077 0x7fc10e483f896a) (w 0x210e0af842e9083 0x140a422c7c309c5 0x1e2c2e945038a0a 0x211e2ce858c8a0b)) (q (w 0x57c0c848498ab6 0xeec04c83649097 0x213e0988610909b 0xd8c10484230961) (w 0x130c26c84d506ca 0x18cc31484f50772 0x161428885d30af2 0xdbc2c385070b86)))))) (q (q (q (q (q (w 0xb141e9881f096a 0x108e30c862306aa 0x12dc1ec8279105d 0xa8a283c4c309ea) (w 0xb44310485184fe 0x108e31a84230c4a 0x89c0c181890fb9 0x13bc1bd81d50982)) (q (w 0x189401d815509da 0x1842429c3550fbb 0x156c11280b5051e 0x12f41b7858d0a1a) (w 0x186c3ee81ff04da 0x207c0b482c502fe 0xf3430c862310a6 0x10fc21184ed09de))) (q (q (w 0xa240c147dd887a 0x55427781d50fba 0x108e211843f0076 0x1b543eec1ed101d) (w 0x8cc26082e30f02 0x1634286855b0446 0xd5425e80b106de 0xb1415b82d90d92)) (q (w 0x1b4c136832f079a 0x214e16886c4901f 0x10f40b486bf101e 0x7540c1881f087e) (w 0x1302407c03b02aa 0x60c21e837b0492 0x215601d815503aa 0x12f4054828f0cc1)))) (q (q (q (w 0x8dc0ff821d0436 0x15e4288855304da 0x2166147865890af 0x161442b86e306ee) (w 0x67a42bc5790a22 0x9240f684c105c6 0x151c10881570f02 0x8dc10e85530a22)) (q (w 0x12bc1aa87450dc6 0xb6442b83650942 0xcbc1dc82c5056e 0x203c42a809504da) (w 0x5a40aa81d50306 0x203e40f843d0076 0xa9242ac4bd06dd 0x215242bc11504b6))) (q (q (w 0x203c277485586aa 0x872407c423087e 0x2540ff83650942 0x15f42e985110aa6) (w 0x60a42dc5d90a12 0x203c276485d8492 0xd541b2480f887e 0x21863cb840890bf)) (q (w 0x6de24d81b70929 0x13ba431c7c10811 0x10fc40788658512 0x754113885c901f) (w 0x13041bd84ec90cf 0xdec43384ee86f7 0x219e01d81550e56 0x11ea3d4c4bd0f51))))) (q (q (q (q (w 0x1cdc434c495036e 0xbfc12484c105be 0xcbc1ff82d905ee 0x7540c182b709da) (w 0x1cda435c03b02aa 0x21aa436c2df0936 0x21ae1b68403051e 0x65e0e781970305)) (q (w 0x6da435c86b09dd 0xe8439b81a905be 0x89c14884c10e6a 0xdb4435818109de) (w 0x10fc21e81550806 0x10f44078867101e 0x55442e4227887e 0x203e42482208523))) (q (q (w 0x217605881ff06e2 0x37428fc50f0a3d 0x125c39b48678bba 0x14242ec84d708de) (w 0xa9412d820d0a96 0x205c32f86430262 0x7540e781ff0a0e 0x55412081830dc2)) (q (w 0x130c27a823302d2 0x1cbc12486ab02be 0x10f401d86c70e76 0x21ae1138423087e) (w 0xaa415382690f65 0x99c151486f8262 0x21c60f681a90f66 0x190c439c13110de)))) (q (q (q (w 0x7fc28388170cbe 0x5540bf817b0dc2 0x130c27a873502d2 0x11c0fd85fc902f) (w 0x77c0af818f0e6e 0x8bc05180da831f 0x17f413f8129008e 0x1cd40f881fb0352)) (q (w 0x14d4285851b0e6e 0x5540e78183031e 0x63e355803b02d2 0x205c0c7886d0e2d) (w 0x1b1c397881f087e 0x1aaa0c7c43d0982 0x8dc11d86e102fe 0x21ac363873b031e))) (q (q (w 0x1b7a0c7c2270846 0xd941aa86e305a2 0x205e3f786ee8a17 0x14242ec84d508de) (w 0x13d4261850b0afa 0xee404a82370de6 0x11bc3f786d490d7 0xd5442986c890eb)) (q (w 0x4c4438487786ca 0x23c439863a90e3 0x15f43c9865710ee 0x176428885090bbe) (w 0x130c43a84d50ba6 0x1afc36986d909ea 0x10f40aa823310d6 0x5fc1dc881f087e))))))) (q (q (q (q (q (q (w 0x21c432b486b82f6 0x174c28885df0f26 0xb7c36248798da6 0x135423786d5092a) (w 0x130c27a83b910f2 0x11bc24b86d490f3 0x1e4c437865690f7 0x13542e985110bbe)) (q (w 0x554260887910f6 0x5ec1dc843f087a 0x13d4369817f0d7e 0x13522efc2490986) (w 0x130c27a85d910ea 0x21e6047863a90eb 0x14242be85df10ee 0x10fc21e86d910ea))) (q (q (w 0x17622efc3b9103e 0x129c1b248758fbe 0x14342ec858109b2 0x21de2a5854f0a12) (w 0x6843a182d10e41 0x427e84ff0a7a 0x216c1108277015a 0x9740a5801f0a16)) (q (w 0xd64107821104be 0xab425084af06aa 0x152c2be836b06ca 0x176428885090aa6) (w 0xa8a00fc0950ba6 0xa4432286610262 0xb443f787248523 0x154c10e826d0522)))) (q (q (q (w 0x10ac10885470a22 0x5fc21f843d0076 0x141c25b846f02f6 0xd541b5816903fe) (w 0xee440f809506ca 0x192412488728523 0x2285c6650eba 0xac427fc4ff09fa)) (q (w 0x58c0d084b10a7a 0x294056814b084a 0x874110821104ee 0x14342a985c10a9e) (w 0xa442bc85810a22 0x7fc25b85070a16 0x96c04a817b02aa 0x1364130825d04be))) (q (q (w 0x5fc00f84d508c6 0xee427a8169103e 0x135423788170986 0x5a427a84c3003e) (w 0xee440f843f087a 0x14443f6401f82fe 0xaa403a819e82f7 0x11ec1a981bd0376)) (q (w 0x125c16f83290626 0x1dcc20187770936 0x1d40fb877680eb 0x7c21f82490982) (w 0x7e435843d0bbe 0x12bc284857d06c9 0x21dc26c820f0bb2 0x1d2c168872880eb))))) (q (q (q (q (w 0x14342c0836506aa 0x1d8c0af82110a9e 0xa4635e823b012a 0x1bc13f81310225) (w 0x6a433780a3079a 0xddc1ba836f03f6 0xb7c3a5849b036e 0x194439482d1059e)) (q (w 0x1d8c0af821504c2 0x143426085850a9e 0x16040c082410a22 0x7fc1b286f30af2) (w 0x1ddc14884a3095e 0xb1435e87730476 0x10fc21e803b02aa 0x89c00f83b9103e))) (q (q (w 0x1be0c78423012a 0x60c089c2410981 0x125c24a81cf05be 0x6063a3803b02aa) (w 0x176426a846f107a 0x15f428885090b0a 0x128c25783650af2 0x130c27a83b9058a)) (q (w 0xb3e0af873e8523 0x12d41b287bd1079 0x11bc0c042df86aa 0x152c28485d909aa) (w 0xb4414882cf0422 0xb1416f843f087a 0x207c1dc84f50986 0xee416f87188303)))) (q (q (q (w 0x8ec0c082c5103e 0x89c00f809500de 0x219a148c18f0846 0x11bc15284d5022a) (w 0xb3e0ea81cf092e 0x1902212c2410305 0x7540c14509827a 0x4f415482a50482)) (q (w 0x11c2fd864103f6 0xb3c212450b82aa 0x73c15042cf82aa 0x14241a9442583aa) (w 0x126c24b82a90626 0xd4c24a45098806 0x6a417c846b06a7 0x9fc28481f103f6))) (q (q (w 0xdfc2128183045e 0x100c28582cf0982 0x10fc21e803b02aa 0x130c03a826104b6) (w 0x60440f83b909ea 0x7c04a806f0476 0xb5c0c78423044e 0x8ec0c087250522)) (q (w 0x89c00f809500de 0x1aa20c0c18f0846 0xb7c0c086ad05a2 0x207c162809500de) (w 0x89c0c7801f0772 0xc4c23d406f8846 0x64a0c0c4970936 0x34406784270856)))))) (q (q (q (q (q (w 0x174c1b1840909aa 0x144429885790b2a 0xf4c16f883d0b0a 0x130c3648355096a) (w 0x1b6436682d109ea 0x5a416286c50d46 0x7c03783b9103e 0x7e2118227031e)) (q (w 0x16f2037c04701b5 0xc2c26a40cf8a86 0x89e2878536831f 0x842148c50f0ab9) (w 0xb3e04a823703fe 0x1c7216bc50f0aa1 0x20cc0d04509857a 0x143643b820e8a17))) (q (q (w 0xd92287c53d0341 0x14f626a853790ea 0x174c1b284a709a9 0x15cc179454b8af2) (w 0x15242eb85168abb 0x15f604786408a93 0x1e422c0c0950421 0x177e25b80a904f2)) (q (w 0x88a3f6c09510f1 0x145a3f7c4b70152 0x13dc00048178af6 0x5fc35d44f789f2) (w 0x13e611b823b0de2 0x1d823f7c2790fdd 0x1c9a419c6d702be 0x151a41ec2d1003e)))) (q (q (q (w 0xb3c1ba885b8f16 0x219e1aa84bd0162 0x146c29ac5bf0a69 0x219c12086f090d7) (w 0xdd2433c81f058a 0x2c40ff8873901e 0xa1c1514879897a 0x21ee08a811f0cda)) (q (w 0x2ac11782870cd9 0x96c43d80d70146 0x144428a8547042a 0x1de243dc0950b0a) (w 0x219c43d883f10ca 0x1bc40bf86bb1066 0xd5436b84f910f2 0x10fc0b482c50e92))) (q (q (w 0x108e41e8423103e 0x13e61b2881701ad 0x20f60a5814f0b01 0x20fa211c01f0845) (w 0x65a431c3d310c6 0xd5441f419782aa 0x21ee3a3877710cf 0x86e11184a30435)) (q (w 0x1962111c2410dc5 0xca416c44a38156 0x21b615b849b10da 0x1ce242ec4bd10b9) (w 0x88200fc423003e 0x108e05485110aa6 0x144628e87f3041d 0x154e35683d30d79))))) (q (q (q (q (w 0x9143f9c39f0981 0x21f6393843d003e 0x21ca43fc5e10a61 0x43c3364873897a) (w 0x13bc43980a3016a 0x1aec0eb81d5046a 0xb140aa81690306 0x1d2437881ff0076)) (q (w 0x13041cf8726821f 0x10fc21e810f049a 0x1b5c00f881f0806 0x1ce43a4835510fa) (w 0x213409c864e821f 0x219c2c285e10af2 0x93426041d786aa 0x75416c8183073e))) (q (q (w 0x1de427684ef065e 0x5543a4810f03ae 0x10f401d82b7058a 0x1b5c00f881f087e) (w 0x1efa087c73910fa 0x10f408781d78732 0x264286410f803e 0x46c430487d84c2)) (q (w 0x544067488184c2 0xc7c0e684b10906 0x118c0d8825d0412 0x136420284df0b32) (w 0x16542f285c709aa 0x17842e6859d0ba6 0xb7c2c285890b1a 0x130c25a835510ce)))) (q (q (q (w 0x13d4067c3d30772 0x454088865e8413 0x13d41df88611102 0x1cec32183d30986) (w 0x21ea088c6c70e56 0x13642ea85d70b0e 0xee416284c309ea 0x95408885d58e52)) (q (w 0xccc197826704a6 0x49c430411184b6 0xf4c26184f5077e 0x1cac39d86430bfa) (w 0x6d40cf80570baa 0x4440d482690372 0xa5a02bc2fd04b6 0xaa4151825710e2))) (q (q (w 0x446412813901fe 0xb7c27a80f710c5 0x98436486d906aa 0x82432240f78772) (w 0x175407b863b0ca2 0x21a402b81110e2e 0xcbc19483c909da 0xb6417e82f505f6)) (q (w 0x9342608399073e 0xb1421881550306 0x10fc21e803b056e 0x43c00f881f0806) (w 0x13d406787e880af 0x1ca416284310ff6 0x13b438b80f7873e 0xe641cf82d9065e)))))))) (q (q (q (q (q (q (q (w 0xec15b82450982 0x7c40f843f087a 0x21b439b4111821e 0xec1b6824b0982) (w 0x8240eb872a8413 0x75c07b87be83af 0x15c0e781d509de 0x10fc40f801f0222)) (q (w 0x1efa00fc10f087a 0x3de3ac8057873a 0xe7c276832f05b1 0x43e15b84c106f6) (w 0x43c122824d0305 0x55407b84ef03aa 0x75427740f78076 0x43e01d81550306))) (q (q (w 0x1864363838d0d91 0x75e3e7820e8223 0x90421f8249021d 0x82611b885c821f) (w 0x1cf436582890dca 0xcbc16c839b0f76 0xe2427784ed079a 0x5a408784c106f6)) (q (w 0x10f401d82b7058a 0x1b62087c01f087e 0x8cc1aa838d10f2 0xe6c3a584c10e76) (w 0x1bcc39482c505a2 0x43c0b486350eb2 0x10f421f801f01ee 0x13041cd872881ef)))) (q (q (q (w 0x43c3ac80f70482 0x21f207bc01f087a 0xfec1c2410f8786 0x70623781c084ab) (w 0x95e12280bb045d 0x169410884ad0859 0x17642b285cd0aa2 0xc4c24b42978bba)) (q (w 0x115c36a42df8936 0x129427442fb8982 0x2c06243138866 0x7bc3c0400b801e) (w 0xd92194c2a30552 0x3bc2ba43338786 0xc062437b81da 0x6d40fe4005800a))) (q (q (w 0x7f615382a303a6 0x16921e4c39b0dbd 0xf841c144339032 0x12961f484f0887f) (w 0x15463be87bd06c9 0x19b22d2c0470bf5 0xe6c36245d58156 0x17842bc83648ca3)) (q (w 0x1df43f685850786 0x31c363811106aa 0x6a23dfc63b06da 0x13c240cc26704d2) (w 0x14dc26c481f87e2 0x209609f82a88a6f 0x217601c803b0461 0x11fe23f84810ae9))))) (q (q (q (q (w 0x392433c1d50309 0x2174433486d8066 0x2fc1c38231045e 0x38c09d80a090cf) (w 0x24001803301ca 0x8c411781d5030a 0x100c3dd84c090e3 0x115c31848798466)) (q (w 0xa1440c487b8c42 0x214243ec2a70552 0x7c40f581a91032 0x21ec43c485190fa) (w 0xea607783a890f3 0xda443dc87509b5 0x10b2441c2bb08e2 0x11cc0ad84db0866))) (q (q (w 0x1c8c22b876e82b7 0x1b4c3d286568867 0x7c43d947a58d86 0x16c2442c2a30552) (w 0xfac20d45b18b7e 0x56e131815a910f 0x203643380bf1019 0x22261a183e70835)) (q (w 0x222e1f083c5082d 0xa242778493054d 0x6a413f822c911b 0x223e0f581f1030a) (w 0x11fa2d6c87f0b59 0xc4c25884710402 0x16cc2e384db0752 0x16742e985910bca)))) (q (q (q (w 0x16242c685e10b9a 0x12e420f83790b0a 0x123a189c3df0986 0xea620d8499066a) (w 0x126638b84570e6d 0x12c410987d70b81 0x172c27e80010406 0xc041d182f30ae6)) (q (w 0xb241a1834909fb 0x220c18983a9058e 0xf0c04c81ab037a 0xa1412d86410352) (w 0xaa443e826d04fe 0x5444784c3054e 0x1ca425c83550cba 0x28c05d8811017a))) (q (q (w 0x219c438888d0e32 0x8d420f815f0dbe 0x1bdc34087210e3a 0x1b1434187270dea) (w 0x514224818908ae 0x8cc1ce84990866 0xcfc1a284fc8753 0xb1416382c905d2)) (q (w 0x130c0d588830626 0x9fc14287770352 0x1c3c34d826d0512 0x107c38686990eda) (w 0xf0c13083550972 0x73c0c243138132 0x9c18982a7045a 0x19ac3c2801501ce)))))) (q (q (q (q (q (w 0x2e440880bd0c9a 0x20ac3a380a30176 0x57c377886710e2 0x1dd43af845f046a) (w 0xea434d870f0daa 0x11240c484330932 0x56119839d028a 0x5540e780bd0309)) (q (w 0x27a189c22d045e 0x115c38f409f80a6 0x8cc1ce84c10ece 0x13bc21d822c8753) (w 0x7bc43e443b8512 0x1fd41b4445f8352 0xe1c21e823086d3 0x5a40518230887b))) (q (q (w 0x15ce2df85a689fb 0x86072802101c1 0xa9a2c2c44d0981 0x7bc3d941cf839e) (w 0x6a22c4c2a30552 0xaa413f828503e2 0xb1421b458d8546 0x169e13f81a88b23)) (q (w 0x8b22d9c0f304b1 0xd543a045bf8512 0xd422345c18e62 0x140e28180008bc3) (w 0x3e407d805f06f5 0x1a41bd82630232 0x149c085810900d6 0xa8a02fc1190a46)))) (q (q (q (w 0x8b2034c25b04da 0x1e2035c285039e 0x12140c2406d80da 0x1e6277822d0916) (w 0x8b20e7c47d09dd 0x107c21a426383b2 0x10d61f4838486f7 0x9aa291c0990665)) (q (w 0x15420d2c1a3034a 0x115c362426b86aa 0x161400a83a88a4f 0x1d9a1d4c39d0466) (w 0xe742608451002a 0x13041d487250466 0x14aa00ac233073a 0x1eb42cc43a98aca))) (q (q (w 0x154629384c08a57 0x1f922b2c43909d9 0x1b5436287858736 0x21e23ebc2330f5b) (w 0x5600a87d70476 0xb04179883b0ad1 0x19b405a86f08faf 0x20ae1ef85989023)) (q (w 0xb72247c46d091d 0x11b424642dd856e 0xb6e15b82da891b 0xb0a16cc2b705b1) (w 0x5540c142c3856a 0x61e0aa81868307 0x11ea0c2c1550309 0x54c0b3447b88d6))))) (q (q (q (q (w 0x11de231847682cf 0xb0223ac46308e9 0xabc16542c1855a 0xafe15682be8597) (w 0x1e1a241c4650905 0x12d44154787846e 0x1e8e25b87a29057 0x177a15ac2b5100d)) (q (w 0x4d42c445df846e 0x201e1e088828b13 0x20ba3c8c2370f21 0xe2c067482f896e) (w 0x20ee1df8880819f 0x117a23fc46508fd 0x85c406445f827a 0x14062808000901b))) (q (q (w 0x682000c4fb0001 0x14ec0d044fb8a72 0x68629f81a08a73 0xbca29dc57105e5) (w 0x170c25842f38aee 0x15c62e284b08a7f 0x12c22bbc5c90961 0x175c29f44b18b8e)) (q (w 0x15c62e685708a7f 0x14a228ec59d0a39 0x173c27d45298b3a 0x14ee2e7853a89f7) (w 0x14e2000c5d10001 0x172c2b445398ba2 0x15b62e5856c8ad3 0x15aa0d0c5bb0341)))) (q (q (q (w 0x164c280456b8b26 0xaae15580128a03 0x4a15bc2b70025 0x1bdc00945938e0e) (w 0x16ee37d80128b3b 0x4a2e1c7130025 0x1bfc00945c58e1e 0x172636e80128b8f)) (q (w 0x4a2e5c61f0025 0x1b0c00945cd8e06 0x4e2fc80128b9f 0xc02008c0110601) (w 0x1c18045d18cfe 0x360068300800f 0xaaa180c6970ba1 0x1a4c2c942ab8cfa))) (q (q (w 0x1676341859c8b27 0x170a2ddc6870b75 0x1a6c2e245c38d3e 0x171e34585c68b8b) (w 0x172a2e4c67b0b91 0x1a3c2e645cb8c2a 0x173e33b85ce8b9b 0x33a009c5ef0025)) (q (w 0x1efc36b40cf89ea 0x175e0bf84468ba3 0x17a42f7c291043d 0x6bc18585748bf3) (w 0x187e216842f08c6 0x1f2a33ec7a30ef9 0xa34153467f87f6 0x7a40f785a68d2f))))))) (q (q (q (q (q (q (w 0xe1a2d3c2a90546 0x159c15f46c38146 0xd641ab88308dbb 0x1bee40b836a8def) (w 0x201410746ff81ba 0x1432381c77b0af6 0x142a03ac0750952 0x6a20b6c16d02e6)) (q (w 0x13fa0f7c1ef03d2 0x5c41bd40a5814a 0x1c1e3e184088a1b 0x1022387c287045d) (w 0x1bca1d9c3b307a2 0xa24337471390b2 0xd92389c713050e 0x16542bd87ab0f06))) (q (q (w 0x87a3c1c4090b2e 0x1e341b284af0942 0x35c28b85150af6 0xb343c447bf8152) (w 0x20160b782208f13 0x146030805100f5 0xa92025c04b00d9 0x9cc2714061851e)) (q (w 0x544216869080db 0x2b405242738296 0x2b6054821e814b 0x99240bc3b9081d) (w 0x6842b142658abe 0xd8a13ec24f04fa 0x11da2afc2b1055a 0x14ee231853b0b6e)))) (q (q (q (w 0x7960f284fb0a89 0x11da2a2c2710439 0x8142a24477835e 0x158e0e3821c8a8b) (w 0x182418c13500c1 0xc421b48598262 0x7240e2837a90cf 0xdac15d86f68393)) (q (w 0x219a438c55f06ca 0x121424d402f805e 0x21e614482a090cf 0x137a43fc34f05d5) (w 0xc7e1eb840d063e 0xd9200dc01b0325 0x164a040c0890102 0x164e0038011001a))) (q (q (w 0x374435c86b0329 0x1bbc0fd85f49103 0x18340fd87769107 0x223605482208c1b) (w 0x120a15bc011056d 0x342e344838b7a 0x16f63a28011000e 0x127e273849f09c9)) (q (w 0x13c2272c4bb0a19 0x1e0427744e78f02 0x4d415245c783e2 0xc9421b474583f6) (w 0x12ec20f844b0a1a 0x9b4150450d82e2 0x155c3c9488f84b6 0x1642448c7ef0f27))))) (q (q (q (q (w 0x1c1c2cc45919002 0x224e26188608e0f 0x13b244ac3d909ea 0xa442da4897890a) (w 0x36c3c7821a9133 0x5ee0bd85309137 0x34a361c2c50d85 0x227e2ad889d8a3a)) (q (w 0x6a2450c3b90811 0x1452451c1f103d6 0x7ec15444238846 0xb3416982b6914b) (w 0x4400685c4856f 0xfe41c148a78ede 0xb0c17643f9859a 0x7640c1430f861e))) (q (q (w 0xdaa0c1c4470882 0x9417348a98faa 0xb0c173402585de 0x10243ea83649157) (w 0x22be0ed848c915b 0xdea458c59b0811 0x1f0c26f48b388fa 0x137a45ac4090f87)) (q (w 0xb1417748b78986 0x11c415d877e9173 0x8823bfc7950af6 0x143c28080a502ee) (w 0x110a052c4bb0a82 0x3de26e844101ee 0x10e621c833105b5 0xfbc45dc33f0835)))) (q (q (q (w 0x22fe19782dc917b 0x230611987850d71 0x1782461c4850b8d 0x230435445e18066) (w 0x1aa422b86b8918b 0x8c401980e2918f 0x10243e083728067 0x8cc46384c081c7)) (q (w 0xf64261883a8f83 0x130c41a85e29077 0x178e1df82610b32 0x1eac1b9821909c5) (w 0xd9210cc4bd0f16 0x174c2bc84d90416 0xee427a84c30432 0xb0210cc38b06aa))) (q (q (w 0x1f02160c4f70ace 0x2d41354567873e 0x110400f84428f83 0x231e25a8598906b) (w 0x22822b3c5670d51 0x76c13148a18722 0x232625c877c84c7 0x8ba465c3350919)) (q (w 0x1ae403c85bf006e 0x1e614482330ce6 0x1e435282370d45 0x61203cc5670c2e) (w 0x8bc13188cd806e 0xa24131c8650b7e 0x99c0f7886e919f 0x2116422840883df)))))) (q (q (q (q (q (w 0x19542f3811f1161 0x22c613682870b32 0xc9c08380a3045d 0xd5c18580f10aea) (w 0x1a9c1b2836b06b2 0x165c2bd859f0752 0x6c40d085210812 0x1ad426188610f36)) (q (w 0x158413d86ab0ce2 0x166445881cd0a72 0x8cc35a8671116a 0x6c420485950f56) (w 0x82c12e82610f36 0x1e435e84c310c2 0x185c35182370d4a 0xd9435540f18ace))) (q (q (w 0x1a8c10580f10942 0x10242cb857b10c2 0x1aec03c86bd0986 0x41e1d084c081e3) (w 0x3c435d83b90d55 0x6863e6843681e3 0x1af407884f50d75 0xe44355407980f2)) (q (w 0x9aa078c5670c2e 0x7bc2c4420b896a 0x4a42f881250c72 0x3c403c811f0caa) (w 0x19cc11985670c2e 0x74c40c40798d6e 0x4c414782a309e6 0x3a407c40f190de)))) (q (q (q (w 0x1af41ec865483df 0x8ba13dc289050e 0x154c1ec86550182 0x1a9413d84f10d7a) (w 0x185c11986a3046e 0x1e603c83cd0ace 0x1aa403c88c10d5d 0x9ee1a5849c80f3)) (q (w 0xed41e7835b01c5 0xed61a5841a864f 0xe961d283a706c9 0x35a1d3c0b106e9) (w 0xee42af43cf8df6 0x148604680d689e7 0x14e604783bb06d5 0x154e37c84f30e21))) (q (q (w 0xe9a2afc39f0de9 0x12f415882af071a 0x159e3fa820e8ac3 0xaae00880070555) (w 0x163a2c4c0251155 0xab442145ef8bde 0xb5c2d545f18566 0x83a3e6c2110df7)) (q (w 0x1f82455c7c70a8e 0x8dc10f47e1872a 0x83a458c1ff0152 0xab4158809906d2) (w 0x14e61c8853886d3 0x1a9c0af844b085d 0x1c2412686c10e0a 0xab444b84570982))))) (q (q (q (q (w 0x1e1438648c18566 0x1bd2468c24b0dea 0x7fc29f48d38f0a 0x235e1cd86f491ab) (w 0xac415780b106f1 0x22c613c88b086f3 0xde437e83eb0cb6 0x12c42bb88470522)) (q (w 0x12dc15982b103fe 0x1f32258c3cd0986 0x1c322f8c5f102be 0xe41c247cd88b2) (w 0x14a42ad48d98706 0x25422585f08a53 0xe1a2f8c6f90e0a 0x13ca46dc037072e))) (q (q (w 0x1c441c588550f7a 0xc3a46ec2af0df2 0xc22882d50bc2 0xac404a836685ab) (w 0x22bc278430f855a 0x230430e48af89da 0x15fc3c585730ac2 0xf341c584f30af2)) (q (w 0xe9a2b0c8dd0df2 0x12f415882af071e 0x230612487d08aff 0x4260848529043d) (w 0x1b0220ac3450829 0xaaa187c6f9061e 0xf9c155c70b001a 0x14fc2aa452987c2)))) (q (q (q (w 0xda613083688a7f 0xf1c38888df8c7e 0x1f3426048e18762 0xda41198015118a) (w 0x18fc360871103fe 0xda61d883c70df2 0xda61b481450839 0x15ec37c838d061d)) (q (w 0x1bf425e83790b0e 0xf34258871507d2 0x1be2187c7110db6 0xc3c209437991c2) (w 0x18740ff823706f2 0xc3e36086db06d2 0xda61d883c511bd 0xf9427482790cb5))) (q (q (w 0x17941b48413079a 0x1c5425b84c30ae2 0x11f424384850556 0x1be4388886903fe) (w 0x161422682330d82 0xda615982b10e16 0x9e405a83fd0f51 0xf941bcc7150cb6)) (q (w 0xf3415882af07c6 0xfbc1f6837887cb 0xac415783e50556 0x1b0429486fd079a) (w 0x227a155c2330976 0x234023888d0152 0x4dc31f85f70cb6 0x1a9c09f8171028e))))))))) (q (q (q (q (q (q (q (q (w 0x7fc08a82330976 0x92430e86db0d82 0x1c24155841b0496 0x1b6c187870d06d2) (w 0x1c32155c70d11a6 0x235c15586f50696 0x13cc3de857e8557 0x111a187c6f90c3a)) (q (w 0x1144168818311b6 0xde63e2849e86d3 0x1a9c1b485f10e11 0x8cc12582490c3a) (w 0xe5c38684570982 0xf9636d86c103fe 0x1b6c1c4839f061d 0xf9437e82ab0e02))) (q (q (w 0x1c0436d87110ac2 0xf9437e870d0556 0x1c541e988dc861f 0xaac38086db061e) (w 0xaae37a83e50dfa 0xbc2187c3410935 0x8fc15543e58696 0x2f402680e487df)) (q (w 0xce05e8032809b 0x28c0b4822b0cb5 0x154a115c71507aa 0x8ac21b43fd8af2) (w 0x200441f836f06ea 0xac415783fd0f16 0x8ae25c82ab0566 0x1f42159c38b0df1)))) (q (q (q (w 0x1bd435383fd873e 0x8ae159822b0896 0x8ac2af85850e11 0xaac11f87050e1a) (w 0x1f6c3e8880c8457 0x2fc1f783990dea 0x8ae155822b0dfa 0x8ae11588d10e01)) (q (w 0xb0a02ec05d01c9 0x961738025062e 0x882159c0950f3d 0x442dd43ef8f4e) (w 0x104e39a800d000e 0xb0a24fc1e70fcd 0x9dc2ba4027804e 0x130c3cd44b184e2))) (q (q (w 0x2282279c4f50772 0xf406a452989ea 0xee426188b48aa7 0x22c04d85028abf) (w 0x3400885ca8ac3 0x322b8c62f000e 0x87a2bac33f068a 0x1e3405884bd0f4e)) (q (w 0x1c453457f8f16 0x45c29045cb8ede 0x130c130881c8be3 0x18be12f84d88bef) (w 0x1a0231fc31d0595 0x115c340465b88ba 0x1a0236dc6990d4f 0x10ec0c246fd873e))))) (q (q (q (q (w 0x1c0601e819e8877 0xdca382c34f05e1 0x11c06e47098fc6 0x1c5605882208e23) (w 0xa8a37ec6fd0981 0x155c270479b8266 0x1e7e1cb86808aaf 0x137e26183d309bd)) (q (w 0x20223d4c3b910bd 0xcc416c47bd8512 0x122418747c58886 0x5960b2819e861f) (w 0xa1c350882b0ca5 0x1c52329c26d0512 0x19d40a7814d046e 0x3de24280f68e2b))) (q (q (w 0x1b6e36d824b0df9 0x52c16787cf0e29 0x1b6c30986850cea 0x112c07b86948dfb) (w 0x133c13986990892 0x1ff426183650d42 0x15342a787c70ae6 0x53c11d883d0a8e)) (q (w 0x1a4433a809502a2 0xf34464869484e7 0x8bc278817f0146 0x133435086530b7e) (w 0x1e2c3d587c70986 0x19c41218151029e 0x1b6c309838d04e6 0x1bf433c868506aa)))) (q (q (q (w 0x133e1cd84c0899b 0x15e416b84cd0425 0x1a341dc83650b06 0x196c1218681099e) (w 0x52c0a782730ce2 0xe3433a809506aa 0x19e434286db0c26 0x4e4151414f8dfa)) (q (w 0x53e0a7869c84e7 0x1072266c2470f35 0x129c41f432b8656 0x219218fc31f063a) (w 0x19e434c84cf890a 0x1a8425c8695097a 0x3da0a7c14f096a 0x1e7c26040f7889a))) (q (q (w 0x1a2422c82490ca7 0x194c344465b829e 0x1e7c3444653829e 0xb14176468d829e) (w 0x64c21b82b9007a 0x1a5422584bb085e 0x1a34348868106d2 0x153440085350ae6)) (q (w 0x19e430982cf0a8e 0x194c11982410496 0x1a240a8814b029a 0x19d432d8671029e) (w 0x52e34c86850d4e 0x123a0a6c3b900e9 0x53e24b849d065a 0x9a0a8c22b0c39)))))) (q (q (q (q (q (w 0x7ec4184027862a 0xcb61e0877e8457 0xe9a309c4f51075 0x8dc15943a7897a) (w 0x137e27a84de8567 0x178a10cc3d30431 0x12f41f745e389ea 0x187625a870887df)) (q (w 0x17da272c44b09c9 0x12d426f45f789ea 0x194e20f884289bf 0x142a2d2c5a50c41) (w 0x71c127807f005e 0x8840c88211041a 0xa4411382d71082 0x52c0b884bb03fe))) (q (q (w 0x6440d6820c838f 0x7fc11382d7038e 0x5ec0c841ad82e2 0x12ec22581c9039a) (w 0x14020bdc4e502e2 0x88400e802f00fe 0x168c3c68211085e 0x7fc29985310ef6)) (q (w 0x12ec20f82170556 0x52c0b8844b02be 0x6b400b8210803b 0x85c15581ff05ae) (w 0x13141ac8576805f 0xc2c23b8501057e 0x10bc216861f0032 0x644015802f0b56)))) (q (q (q (w 0x15ac2db801d0326 0x85c155854109f6 0x5c422584370a1a 0x7fc0bd841f0976) (w 0x52c272846502be 0x132c1af857680ff 0xafc37b8576835b 0x157429d8569098e)) (q (w 0x1b720e3c14b0616 0x6b42bb84f706ae 0x6bc03f81c70996 0x16ac217842d0616) (w 0x143410b82ab005e 0xac0c884e508ca 0x5c422584370326 0xae0a5841f0976))) (q (q (w 0x64a017c1630421 0xb020b1c1730082 0x1fd410a41738296 0x1e343c583ee835b) (w 0x84437d842e838f 0x35c3d0877c8393 0x136443a8332857f 0x872160c4a9095e)) (q (w 0x164a10ec24f04a2 0x29c1b9424f8eba 0x2400180a084a3 0xbcc1db83628013) (w 0x2860a5850302e6 0xc2e05982070441 0x15ec1e0818f06c5 0xf543a5418f8f2a))))) (q (q (q (q (w 0xf4c337435f87b2 0x18da1afc35f0cc2 0x17aa093c5ed024e 0x46e093811b0242) (w 0x3400380110025 0xcac20b40138c0e 0xd241e384188243 0xcae147881e824f)) (q (w 0xfbe11e817f0b7d 0x106613c80b50435 0xf6e05583db06e5 0xc1620683050811) (w 0x11fa02fc14b00bd 0x52c0b644098296 0x11de0a584f682db 0x1bda000c14b0001))) (q (q (w 0x52c281447f8296 0x131e0a584fe898b 0x1502265c14b0a01 0x52c2a144f78296) (w 0x14060a5850e89ff 0x21c227dc14b09f5 0x52c0f245038296 0x9f60a5827c83cb)) (q (w 0x12c2052c14b0149 0x52c2b044b18296 0x132e26584f68297 0x142e39f815f0d59) (w 0xafa23bc4770a25 0xbca287c4bd0162 0x20644124513898a 0x9dc2ab88408a77)))) (q (q (q (w 0x8420bac1750902 0x8c0cc448182be 0xe343be4023833a 0x150e121822e8a83) (w 0x87a2abc44d0edd 0x7fc25e82370162 0x15a61cd87228ac3 0x15ae23685571069)) (q (w 0x15a62b585690ea5 0xa642b485570981 0x1dbc0fb86b68aaf 0x1bb414487728ad3) (w 0x15742b682ca8ad7 0x17ae21984c08b27 0x17aa2f6c1f70edd 0x20a410845eb8532))) (q (q (w 0x181e0ff823502e2 0xd4a30fc1711081 0xbf417c846d03f6 0xe7c1ce876f08d6) (w 0x86a1a9c4330bd6 0x15aa2f5c1710152 0x10222b5c4bb0966 0xaec270859907ba)) (q (w 0x12a410081b109a6 0x194c21687730cd2 0xa241438581042a 0x1bb43bd85a30f56) (w 0x65430385330a62 0x1cd411d815f012a 0x4c35b80470da6 0x77c3b781fb03ee))))))) (q (q (q (q (q (q (w 0xd4c2b8826d0e16 0x15ac17c82fd05fe 0x1dc42ab8765083e 0x4c22585688027) (w 0x4e3ae85570eca 0x13ba17cc11d01b5 0x13da17ec01308da 0x740bd81b104ba)) (q (w 0x168c400820d085a 0x64429985310ef6 0x5c40ff877102be 0x8cc12086ed0da6) (w 0x112c20f846103be 0x1fa00ec6b70eba 0x187c10682710362 0x1e343bd84b303fe))) (q (q (w 0x168c21685311002 0x112c20f815f0a66 0x8b4466822e80ff 0xbfe28e85f082f7) (w 0x10c400981a702f5 0x69e03f81908027 0x4c3768171046a 0x112c0ef86d302be)) (q (w 0xbf43b986b70eba 0x65a009c5ed003a 0x114422184c10482 0x4c3b2846d05aa) (w 0x654413820c803b 0x720cac15f03fe 0x114441a87530736 0x4c3b2846d0e46)))) (q (q (q (w 0x7605881c68027 0xdca17ec0b106e1 0x5403c43538166 0xf7601b886c86e3) (w 0x69a01cc03905b9 0x69e225817102be 0x1186100820302d9 0x207a024c4770091)) (q (w 0x16b41bd4295852a 0x125c3b744779096 0x10cc009846b08da 0x10ce1e984048027) (w 0x1e8c235c7a70bf1 0x134e0af820c88db 0x83217ec3d305f9 0x13ec2db42018402))) (q (q (w 0x58415e842e89ef 0x14040b784c682c3 0x29c05784c4885f 0x63e1aa818e8a63) (w 0x131a299c0b7098d 0x2bc06c45578136 0x2dc26240418082 0x4c409f8662815f)) (q (w 0x15ae0ef82a48ad3 0x36419180190fad 0xc242a083a506ea 0xdd61aa836506ce) (w 0xe9632b87d30db1 0x8ba2d6c3450b95 0x6a22dbc23f0512 0x8c413f828502aa))))) (q (q (q (q (w 0x6a2f6c013045e 0x119c3e3401b802e 0x78428045f188d2 0x1b6264806c83c3) (w 0x1572070c23f01c1 0x782264c3c1076e 0x1240c941e183c6 0x131c28081e1038a)) (q (w 0x97410041c582a2 0x5b40e281908403 0x55411641c582a2 0x17e614484f08a03) (w 0x6a2303c0130f01 0x4c15a41a98026 0x196e00987b2856b 0x602334c01310dd))) (q (q (w 0x4c40c41818026 0x19d600988688ce3 0x117a33cc01310f9 0x4c442445f8026) (w 0x1636009858c8d03 0x169a003c013000d 0x4c19445a78026 0x36009800c8653)) (q (w 0x171a008c0130021 0x4c27345c78026 0x1a1600988a289cf 0x2142344c0131185) (w 0x4c15b468d8026 0x3c600980f0856f 0x15d224fc013093d 0x4c29d45758026)))) (q (q (q (w 0x6342a281e08027 0x1260a884c70092 0x9920c6c0070b9d 0x442e441e189f6) (w 0x442e14265800e 0xd1419f8575000e 0xd16098864c867f 0x18da27dc1310c91)) (q (w 0x14ee2b48647026e 0x440c6c00d0319 0xaa40f686068a8b 0x127c15345698546) (w 0x9fc24f45758c0e 0x10b224fc2a90546 0x25436a45c3883e 0x26430c45c98c62))) (q (q (w 0x6722e7c7ed0c1e 0x8c20fcc1f908b6 0x15d2005c1550016 0x116e2b4826704d2) (w 0x126a2b4c1370cb1 0x19416145758916 0x28c389822e80cb 0x3413246378156)) (q (w 0x1a4613f81a884cb 0xc14298831d05e5 0x324049840d0766 0x1b92182c2af07a6) (w 0x7b432d43b38ad2 0x1a420f6c4cd0552 0x24c26244cd850a 0x59c0cc44c58112)))))) (q (q (q (q (q (w 0xd0424745318046 0x79e0f386708ad3 0x21ea24fc49f0cf2 0x1a4629183c304c2) (w 0x1a5622987c5088d 0xdba34cc39b0fa1 0x211c2cd877d060a 0x1b12182c4b506aa)) (q (w 0x211c464469d8d32 0x1761cf805c8d43 0x7e2353c3bb04d5 0x6841d341f980b6) (w 0x2d41ef867c8343 0x147442383748d6f 0xdd62aa855b0af6 0xbca369c4590981))) (q (q (w 0x1e2c1d342f3898a 0x1b6e1dc84f8898b 0x59a36ec11f01c5 0x6740d986950006) (w 0xf1c008419b8336 0x1f2c32b46ed878a 0x1b761ea86dc8def 0x1b7a37dc39d0da5)) (q (w 0x21fa37ec6e50d32 0x92434e470980b6 0x9a424581808d3b 0xf5437b470b8ce2) (w 0x1bb40c646f7879a 0x11f4222418d878a 0x1a560bf8694888b 0x9f22a4c54901ad)))) (q (q (q (w 0x13dc23a41cb8396 0xd943ea840489ef 0x153c3fe85228ddb 0x1c8e1a3849c8e2b) (w 0xed237dc24d0df5 0x114c26043b58736 0x12e425e86e88e6b 0x1a542f0819a8ea7)) (q (w 0x66e229824302fe 0x19a21fec24d07f9 0x4fc22d41e783ce 0x4e433882a888a7) (w 0x21940bc88ca88b7 0x6622f0c5bf0bf2 0x123a0a9c15302aa 0xb8c0ce41558686))) (q (q (w 0x17820cec17f0bae 0x19b2171c24907de 0xf341ea84f1051e 0xb24163851287df) (w 0x11161628444858f 0x21ca289c5ef0ef9 0x1f020bbc1770592 0x16c0cf42c987aa)) (q (w 0x17861ce841a833f 0xaf42f7c8010055 0x1fc10881c90a8e 0x8d40ff815f083e) (w 0x1d7640783728d2b 0x64c01588990091 0x7fc0af81a700fe 0x5da024c23502e2))))) (q (q (q (q (w 0x1fdc1b24177816e 0x89c2f7476582be 0x57c21685ab0b42 0x171a216c1ff083e) (w 0x9e435b44938926 0x4a403745a1896a 0x1c422f7c5f300df 0x8ec03c46b78252)) (q (w 0x1dbe43580d88e23 0x2ac1ef8117057d 0x9e42894771896a 0x10940bd451387be) (w 0xf243724425845a 0x1dce12086be8793 0x1dfe30b839f0d51 0x1a123c0c7ad0d95))) (q (q (w 0x144a2d9c2a50b66 0x5bc3ae4513816a 0x7fc289416f816e 0x1e7e2cb84048f37) (w 0x14d42d881610055 0x107c2aa85590b46 0x12322d1c1ff02be 0x147c35b41d383a6)) (q (w 0xeb412c47a18b06 0x1c006859c875b 0x2ac1d9459d8022 0x235436843b38162) (w 0x1f0614385008f67 0x14c611e81790a61 0xb5c38184290429 0x187a214c58f0b0e)))) (q (q (q (w 0x112c2e147038b46 0x156a3e2c5730b87 0x5a422246a18d42 0x1a562258694888b) (w 0xdca3e3c2c50305 0x56410647cd9092 0x194e225865282b3 0x172185c4bd0615)) (q (w 0xac423f405d849a 0xd6e1ad83da88ff 0x17aa0b9c2ad02e5 0x12ec30f42ad8472) (w 0x69e11a81a687b7 0x1a3217ec38f05f9 0x8f424f45eb827e 0xb061e182c0893f))) (q (q (w 0x1fa287c38d0a1d 0x12dc0ba407f846a 0x164e157859282eb 0x6720f6c13303d9) (w 0xabc163419d88aa 0x11561c68770858f 0x1e6a289c4bd0a25 0x8d42d1461f896a)) (q (w 0x157e27a855e8b47 0x11da15fc38d057d 0x85c31b44778896 0x10b6225842c8c6f) (w 0x1d7236dc3910db5 0xe3c36e475d897a 0x5be25e816e8dbb 0x19f2015c15f0055)))))))) (q (q (q (q (q (q (q (w 0x11fc050467d896a 0xf6e11a83da8143 0x7b23b8c23d0f79 0x23c22a41ed848e) (w 0x115622585a2848f 0x1b722d1c4dd0c6d 0x8d401546378156 0x1b7616282e68057)) (q (w 0xaa3cdc7c50a99 0x22e23dec8010a6a 0x226421b47c5807a 0x5760ae82108fa7) (w 0x9e073802705d1 0x12f40d084ad10e5 0xe2c31341a18162 0x15f431042e9871a))) (q (q (w 0x2d43e68418895b 0x1b1220cc4bd07be 0x222bec6410132 0xf8c2e540098276) (w 0x29c2a482108277 0x90437740a78406 0x152609e86788407 0x66401181bb02cd)) (q (w 0x7460e881a88f9b 0x2a3eac1b90351 0x111430e400b8f82 0x1e2c3d582fd038e) (w 0x202a17ec3d30162 0x2c42514445896a 0xbd417b83fe8947 0xd4e1ae835285ef)))) (q (q (q (w 0x187613b816b1081 0x120a05bc0b71009 0x25c015448389fe 0x1dec29a85b10902) (w 0x8d40ff85550ab2 0x23428880d6812f 0x7fc0588237024a 0x1e2c3d3820e89ff)) (q (w 0x35c28b85150ef6 0x8dc17f855a8a23 0x1ba17fc0b50ac2 0x8d403c47c18162) (w 0xb5c00d84808faf 0x10b42e185ab044e 0x5c40ff844b02be 0x88425587d28037))) (q (q (w 0x6860d084af10e6 0x1442216c89909c9 0x2c40d044ab8156 0x75c2b041a182e2) (w 0x1f4e11e887883af 0x111234cc2490d31 0x9e405a87a308d6 0xabc158836e888b)) (q (w 0xabc1a980ae855f 0x2ce0598532815f 0x1a157c0b10a41 0x942158c341068e) (w 0xfb409d425186ba 0x8e43eb86188277 0xf7c222434180f2 0x111633882a086a7))))) (q (q (q (q (w 0xfa4260822909e1 0x1e142464229872a 0x236414983310872 0x130427884ed0706) (w 0x35a149c39507d2 0x1c3a081c103020a 0x25406b41058482 0x24426343318722)) (q (w 0xb4039855d01aa 0xddc128840d0642 0x20b42cd802d8216 0x179c2fe851f0752) (w 0xc9c22f85e90bca 0x130c3ce864309c6 0x47c30984b509ea 0x197c1af873b0156))) (q (q (w 0x9b4144828504fe 0x1be4399822f020a 0x1ce39582410d0e 0x1e74193802d0bf9) (w 0x147c1d4882d0b36 0x17942f3811f08be 0x138c32f86430bd2 0xa14143827f0bc6)) (q (w 0x1a1c37c873304da 0x130c27a84b507a6 0xfc38880da805b 0xb1c39885930bae) (w 0xddc20682c5063a 0x179c28f882d0b36 0xfe39985e90bca 0x11cc1bb850509ad)))) (q (q (q (w 0x1cc420482c704be 0x137c036847d106a 0xc9c32f85fd007e 0x454098813d0f3a) (w 0x23404386430d1a 0x1a1c37c87330122 0x1b1c08987b70712 0x12d41e982410e5e)) (q (w 0x218201fc4c309ea 0x4941df806d84c2 0x5e40fb844484a3 0xa8412c868482f3) (w 0x5e4388851104b6 0x45409880c50106 0xfc12886430d1a 0x130c016822d006e))) (q (q (w 0x1cac34383d309ea 0x90439780730146 0x44c1c487b70d8e 0x5241618708805b) (w 0x1dc4086800505ee 0xdc16e817b02f2 0x13bc2df84890916 0x1cec07b82890bf2)) (q (w 0x1b1c3978073005a 0xe5c1cf87b70e5a 0x44c3c287390712 0x1622b86870482) (w 0xb62016c16b085d 0x8c4243837f10ba 0x136a01bc443088e 0x2641e1820f102a)))))) (q (q (q (q (q (w 0x12dc458403f84c2 0x2642b3852280e7 0x3c61f880f0818b 0x12aa128c8d905b5) (w 0xf9c45d42c3811a 0x11c17c42d98726 0xb76230819285b7 0x7ce1a781f300f5)) (q (w 0x1a320acc25f02b1 0x1c5a17bc2450272 0x241ee4005800a 0x8c40ea81850066) (w 0x9141ce86fb045e 0x1600287368013 0x75a019c3950da5 0xd5427c41d783fe))) (q (q (w 0x31c17483c3048b 0xc7622c87fe85f3 0x15121bfc8970ef1 0x1fca1eec3f707e6) (w 0x7dc0a943e788ae 0xfc61e3841482a7 0xf9a1fbc08b0aad 0x22a420244158496)) (q (w 0x151c3de854c885f 0x216c1d3443983fe 0x117e09b8886888b 0x60a188c311082d) (w 0x2a4037446188a2 0x10741f185ac88d7 0x4861cd84170242 0x12ae1c680950955)))) (q (q (q (w 0x84c25484af0a6d 0x98406244c790ee 0x1416226849a818b 0x68c0d981bb029d) (w 0x6ce0f48670829f 0x8520f4c41f0391 0x164a288c08d04c2 0x5ac13e45218646)) (q (w 0x57c0f4453387aa 0x14de1f0838483d3 0xe4431a84150e51 0x5c440145578e76) (w 0x1576225841f0ca6 0x12a625484af0d21 0xe0a2b3c6990e4d 0xfa41ca82930aca))) (q (q (w 0x8a421a42938482 0x1c8a114c3950526 0xf4c449429388f2 0xe4440b443589ea) (w 0xadc166800688f3 0x10741a487a4800f 0xd2c36242b7882e 0x100c12587808acb)) (q (w 0x1c60ee80708b27 0x14fa0eec1fd09dd 0x7f6103830b06ba 0x1b4a103c1db0351) (w 0x4f4452435d8492 0xd0c1a485448a7f 0xd261e385448687 0x2224093818d082d))))) (q (q (q (q (w 0x10741f08342824f 0xf841a4418d882e 0x4fc4448127031a 0x6361f484ec824f) (w 0xe0c16682d1115d 0x1cd2166c39307d2 0x10b415643438492 0xda413686570d9e)) (q (w 0x164c30c84f10656 0x11f411486bf07d2 0x1a6435186cd031a 0xab432b418d8d8a) (w 0x1eb2114c26d051e 0x1f14069432b897e 0x156c2d8851d086e 0x45c3f780a90ab2))) (q (q (w 0x1b141a5845f0cae 0x1b54093863b0b9e 0x1dcc35181710896 0xcac26082330492) (w 0xe54366841f0d8e 0x164c30c86cf0966 0x4dc18a82b6824f 0xb1432b82e70b12)) (q (w 0x1dcc0b881a10832 0x12cc1cd87850696 0x1b1c1aa85930c32 0x1b34351844b06e2) (w 0x1a7436a85270d8a 0x1b242c986cf0222 0x6f41034127824e 0x686129849d0936)))) (q (q (q (w 0x81e24a81eb091d 0x5ea195c69906e1 0x15241508393834a 0x106614480f703f6) (w 0x82a216c287054d 0x1b5224ac3d30716 0x38a276c6c5082a 0xee41aa849501a2)) (q (w 0x12d436b84f50d8e 0x1b2c2768619071e 0x22b2068c6c50656 0x1b1c2a4c3b906aa) (w 0xe3c06880cd0196 0x13b430c86d709ea 0x32e362832b0d96 0x1b24066c39705f5))) (q (q (w 0x8cc36280cb01a3 0x32c1e980d08197 0x1b1419586cb0466 0x13bc0e982a08197) (w 0x173c092854881a3 0x74e30c838b0c76 0x4c434283ad07fd 0x13c415182a10912)) (q (w 0xaec17942fb89de 0xd8c203832100ce 0xea42bd85950216 0xe8c2c785870f16) (w 0xc3c2a2826b0a82 0x1a1432b82930946 0xa0c14786070512 0x17cc09482fb04da))))))) (q (q (q (q (q (q (w 0x19dc36886c10a7e 0x19e36483550d96 0x42e05885a30d7d 0x19c33881eb0e15) (w 0x1bdc25c810b0ba2 0xe241cb83b90d92 0x186436386cd0d9e 0xf9c22b80f70fca)) (q (w 0x1b2c06586d90daa 0x19dc11986c50656 0x122c36a40cb8dae 0x19a146c28d09de) (w 0x9ac2e486c508ae 0x1b3436b86cb0772 0x44433b828d0ce2 0x1b2430c810b0d8e))) (q (q (w 0x195c16d85f280cf 0x4fc07886a30652 0x163c28f806708a6 0x19c436380cb0a82) (w 0x42c0888677051a 0x1b52033c6c90c32 0x3c625c86cf01ee 0x4c085c6850da9)) (q (w 0x1bdc27886cb0506 0xa340788067079a 0x42a009c6770d92 0x4e422d82a30506) (w 0x19dc14686710026 0xee43cb84048027 0x3c633882a480cf 0x1072016c2050059)))) (q (q (q (w 0xd2c1f683e30692 0x4fc362839b076a 0x122c078410b8daa 0x8a42f984ef03f6) (w 0x163c28a829100de 0x19dc37b88c9038e 0x5c436581110162 0x42c07b86cf0d8e)) (q (w 0x18643b986c90daa 0x4c12486a30496 0x14542f740f18196 0x1bdc07881c7027a) (w 0x1b2c07b86cf02e2 0x2c436a81110216 0x92c3b986a30c32 0x32c36480130492))) (q (q (w 0x3c61cb86c48027 0x121436784e50d99 0x9b440084ef08fa 0x11c037889b0a2a) (w 0x4f432b85f30152 0x1b2c06581150262 0x1392085c013031a 0x1e344008229039e)) (q (w 0x1ec03282f0839f 0xf40fd834f00a2 0x145403780db0be6 0x3dc36786cd039e) (w 0x42c3628457072e 0x634365811f0196 0x4c33f86570152 0x113416f83dc80cb))))) (q (q (q (q (w 0x19dc24288970d12 0x42e1c886c681b7 0x36c367817100c9 0x4c0c686cb0216) (w 0x13bc245817a80cb 0x19435f87730512 0x19600980db0312 0x1a8c12480f10da5)) (q (w 0x116a032c01300ca 0x130424982058d2e 0x186412583990272 0x4e009867700ca) (w 0x702032c1390409 0xe5c3e841c182ae 0x4e00986d4840b 0x1b12066c0cd0d89))) (q (q (w 0xf42f982b90e0a 0x15e406e86b70a72 0x12fc36681cf0a2a 0x1dcc06586c70b9e) (w 0x18ec09282490d46 0x92c30c810b0026 0x1b3c0c686cb019a 0x33607886d501b6)) (q (w 0x2ac35f87730749 0x49417c80a30162 0xe7c36586190b9e 0x1b5c36386c50736) (w 0x4c31d84dd0196 0x174206dc0cd0d92 0x1dcc30c80b10dee 0x12e400985510496)))) (q (q (q (w 0x1b2406d80f70d9e 0x73c2bc40dd819a 0x173c35186cd06ca 0x9243b983c306aa) (w 0x186408884c10d8e 0x37436585930a4e 0x18ec36b80f70d9e 0x36c06686c90026)) (q (w 0x11cc0f040138daa 0x9dc2ed84d509b2 0x9ac33e830504e2 0x1b3436380f50772) (w 0xf4c058838f0ba2 0x13d426180cb0da2 0x12dc12586190dae 0x33600986d90ee6))) (q (q (w 0x36e138827703c1 0xa4410d802d043d 0x11cc06d85990bd2 0x1b4436084d509b2) (w 0x602016c4b70986 0xce436a81fb036e 0x22dc20285f308fa 0x147c3d5859b00de)) (q (w 0xb42ee85d30bb6 0x1a8c36b84f50196 0x12dc12586190492 0x1b3400986d90ee6) (w 0x1eac06d84e2805b 0x13cc430859508e6 0x24c01680c90a52 0x1b34363808f0112)))))) (q (q (q (q (w 0x13d426186d1097e 0x12dc12586190dae 0xb600986d90ee6 0x58c1b2850d08fd) (w 0xaf4113857b1002 0x165c2ca84710856 0x10143cc842f0b3e 0x81c24e40898896)) (q (w 0x942c8854a8193 0x22419c80c908de 0x107c448865707f2 0xda436781710896) (w 0x1b4436284570d8e 0x1b5c27a84c30196 0x186412486a30482 0x1b643b984b70496))) (q (q (w 0xb406686c90026 0x186408586cd0daa 0xee4363402d8496 0xda436240898dae) (w 0xf34429838281b7 0x3343648089005a 0x135423984b081bb 0xa443ca832d0436)) (q (w 0xe4421b85b50b5e 0xb14051844b083e 0xe0c1c286cd0d8e 0x13d426186d10d82) (w 0x5c404484b70dae 0xf441eb80dd0d9e 0x1b24044802d079a 0x1a8c1258619019a)))) (q (q (w 0x4c36c87730492 0x154436a402d8196 0x304082402d805a 0x18dc33486568113) (w 0xf4c25a835503a6 0xe5c1dc86190d92 0x19dc36286c70fd2 0x1b5c00986d909ea)) (q (w 0x11b42cc40cd805a 0x7ac33840dd896a 0x19dc06680f18d02 0xd5431b86570262) (w 0x74c1dc8619096a 0xf4c3f486c709ea 0xb436283970d92 0x33636b80130db2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(2,1499220),(3,8043748802220925706402),(4,8892366595149639393430),(5,963871487609299096),(6,119860593524871),(8,119860593524883),(9,2089012),(10,15099961385),(13,32644797613768524266119209),(14,1022566885453503851782761398297),(15,127006949040225),(16,7969822190145161576581),(17,8560118009301034123397),(18,8744801644813093511366),(19,4482947375375549550863339308130440),(21,7261835529744121302002566739337220),(22,14496309300),(23,93091014604860055328292869),(25,1085491219684327593),(27,596757225156464094129975386278),(28,1035945575865442455),(31,309521886043722871594081992733),(32,693273021577830168731614085127),(36,11601985134577760847768481070625425480542123507716),(37,62871559003799854343397511),(38,65289410679070554162667655),(40,62871559003799854209179781),(43,15571099801),(46,905316444572688534),(47,38365811920806453636391324482660539411576364630033),(48,1148521270884958367),(50,9408668236691203661977),(51,2596457951153051749317211616575548),(52,101165807689789),(53,101167352111264),(54,21270183535845799930424613608951644189),(55,693275741697817789794676293649),(56,1076473571243581574),(57,11437553313092724842521),(58,2596457942085776020266374278848532),(60,11274756136),(63,89767428043307229095829545),(64,102762089264516540538216467),(68,14429905055),(75,93997782959210404992327709),(79,65289410679057909577621637),(80,3791296842547965806306443742599900221635870724),(82,28317776302989068642133190450579977017154502541316),(83,1785067463615099645098992668409875),(86,767558489956262898957153460249),(87,8296352314547184466384474482073604),(89,14647106643980540108804),(91,767558490878600102642631122951),(98,309511609325692409056575504413),(100,76775681939149551442723022),(101,466996),(102,132503499972660),(103,314474552673922235021151223861),(104,77077876473529167217393848),(109,1040449723637760052),(110,21270224108091740553729571004866813974),(112,7969817686545534206100),(113,21270041497080665636292930020198055958),(120,72844569830826738116190365),(123,17114734823),(129,693275137234939515924220420116),(130,12282224790),(131,8560298174178930393240),(132,19608019637851744244579809760379093014),(135,316950432235930101266975703069),(136,117657945448500),(137,15571026103),(141,711654512695975969),(144,9408920465212263964832),(147,126458937729076),(157,1148549861476131020),(165,15089819494550180372486),(166,2596457943596933294784660747231252),(167,9372031484513433788581),(168,548888),(169,1085495065894527139),(170,76775681952659250477670574),(172,93091900048575593386975273),(173,2535603289261842429467073706270749),(174,93089354384380972715114501),(176,107598235323386772274356229),(178,70124486732196270763475077),(179,11544076420),(182,2150190453584585897409895756611588),(183,1906764406487333341657515841363975),(185,3689691126247949647876),(186,316951037953299570387239477295),(187,255042247670922653255986462727),(188,596744529701211058164041269405),(189,8486358059002946240680),(193,8560329690579020873862),(194,1035923583082487942),(195,1035927981531652230),(199,1032480683002470323365738094669),(202,2109620680803662948188856632287240),(203,833265998501306502),(205,1040449175090028713),(206,69823472874997517238272169),(207,70125113957525223174865041),(208,72846340857885347546529954),(210,12685009052),(211,38387195256937462955900969),(212,102266259734690),(214,12580949705037439074324),(217,851277647225004177),(224,6936768500366360551461),(226,27038962371691805735869221986840817531787568791556),(227,1022566885453503851782761398294),(228,2109620692288900960889202582781972),(229,38085074311364760010285086),(232,860289795288826018),(235,215420307399721715249061240852),(238,77077876293373086018044048),(242,3910970979345934680080),(243,6973698015113252167837),(244,2109625644955752467121274060349460),(246,846769649551138969),(247,85839452097665674579779604),(249,72845197002109745213046920),(252,8892235968219517862033),(254,302093036513265101040710369299),(256,11363757331797856657444),(257,16107642934),(258,118210990375081),(260,232759326963731764562383650841),(261,314465183129844807774209490964),(268,314474552489409757186391203893),(270,93696104726487173115076646),(273,117660160016438),(275,3547433),(277,1148550408748392593),(290,1866199587280140681261417534504980),(291,38386604889070058491584537),(295,119860593524836),(296,69521425955105635424600263),(298,1148536666664984726),(299,104465886863513),(305,9408875409972120707240),(306,981897982156128310),(309,292182262422707962826025254932),(313,855787295642722457),(317,8892393620598513279152),(318,38085074311364760144543774),(328,3547447),(330,140202833535135),(331,943342954769967026144683524116),(341,1491011),(342,93695551328666361425813529),(343,5679292592765584805315171336822809),(344,1085487370991116421),(345,84628017489329076144701465),(346,8302007725051375820960),(347,72846082657525253089427486),(351,2393557092255555536847344857432084),(352,316950432235930103465864568852),(353,15620214017937585642841472216462499865),(355,262474421489161483201370275844),(356,2393564521407059343752450497830932),(357,1468229558850871302),(358,1148549861476065481),(359,11363577185613537116185),(362,127008090169479),(363,3547445),(364,1013428127551529120),(365,693273020434064476669653205009),(366,27038962371691805898128501536506245975899488976900),(369,140203840168105),(372,1008889885388103765),(379,1085468126383153305),(380,37220919398605359475612037184812662804),(382,562185022450821673682375824643594111082521),(383,217903743338447538825424248857),(384,119860593524899),(386,583945811860391454229127441630674815229973),(389,11437373169657520111635),(391,9408924972659309617328),(392,8302034751047857709216),(393,69520245219352135804977305),(398,1085468676608786568),(399,4259921507319066984096736471205054338518605856),(403,2596457949944125916191783693582358),(405,15101141049),(408,693275741587137331949958537238),(409,102763306749625409193877524),(415,1013429776953188476),(416,92369177747511),(417,15503917225),(418,131952201162780),(425,316951037805658080845649862687),(429,103367511418528140332621849),(430,16175005865),(431,1144031963700273247),(436,1040449724912943272),(440,15100870713),(442,3467926509262997984477803574276673743448358932),(443,12618009843414641926169),(444,2596462899286431431994423353262112),(445,108203214782563847118823462),(447,1085494518688497788),(457,69520245241870684100296860),(467,103366404595866019574505497),(473,6715339975152680247319),(474,1085491220154228896),(484,119309226213430),(487,1866199586675050582155596822396948),(493,11437445230550093045801),(498,72846340934460285912645768),(499,132504641536153),(503,1148486081210736727),(504,68010268680581851062206621),(507,14647097636781151133702),(508,972895730905194655),(510,13490266265),(516,314470321470415540720478142508),(517,21270224108092647469477738754936668191),(521,119860593524820),(522,16174882969),(524,77077913159839085917126801),(529,695757967456345407779277889561),(530,8486358061202036678824),(532,6957126491989396840336952983461908),(534,828762948562583711),(537,871548477969045276132096270416),(538,314474552489432276835808804896),(540,93393320049403090404974596),(541,631419846753762565873691058310),(542,70428452361209932601024662),(543,1013430327178879174),(546,93392766584045328883179545),(553,9408852888674442166429),(554,93997782959226897801060393),(559,1013428677844271263),(560,8523301094442780655750),(565,5679314875988523397057179677827089),(570,1639370194458083372),(571,2393596711173106243296563449634854),(572,871548477895258295988430045209),(573,15906472108),(576,93091014604860055328464916),(577,33551602663459632861003820),(582,1080995317645164718),(583,1144045712428351662),(585,1148550411768438946),(586,38386973855493776128262164),(588,1908820),(591,824251651414294685),(593,819741999438700567),(594,140202833797310),(596,37782916756040582982688797),(597,1906761930001980204349307515822105),(598,900805697582309397),(600,2576128490155799620174094440783916),(610,124824837894025687425540121),(611,2596457942085776020266374077382676),(612,119688268305299409180672066),(613,262463237744553761983627837444),(614,105015642783906),(615,140203907670199),(617,93091014622876103306788905),(623,14093884498193632993367),(627,140202632118434),(633,314474552895283167754157989920),(635,32947139744644019507281964),(636,1866199586675567090989660689842196),(637,88521357164572),(638,101167350997015),(639,240186967199399010215504617497),(640,104465954168995),(641,56494340006368608151984496294695583748),(642,1085498367583846576),(643,314474552489270129104798400543),(644,109956867596293),(645,963862685005815845),(647,232759024658426834214059188244),(648,93091900048575592447320089),(649,314463369556634417250026536991),(652,2892057),(654,3514649),(655,3547417),(656,32040297783470157602545670),(657,102763306749625409194074141),(658,3514653),(660,871548175663803397279274237977),(661,2596462903820825700850355348684860),(664,8560113505701809455273),(665,171519927166726102178994172085562847338535),(666,3481897),(667,1013430327178879126),(669,88517128732700),(670,2596457951153457568679633971986452),(671,1085470876638617745),(672,103367511432038389324652566),(673,104465886945430),(674,119860593524788),(676,2596457943597154669239189496922132),(677,1020101282609553472421054029844),(681,84629862177234599719125012),(683,1144046804959764569),(686,292184982837762413827774128169),(687,2576175540340953888138649257287712),(688,11437373172956055117849),(689,767558489734897463724165423142),(690,132506252353588),(691,15100878972),(692,76775681952659249403863214),(693,104466222415921),(694,3252551),(696,981897982155882520),(697,3481957),(698,9408924972659376521391),(699,15938536383717355175986),(701,3416405),(702,109961632456725),(703,1022566885453503855081363529753),(704,93090424309049696622772249),(706,132506655064248),(708,8560262142083645120710),(710,8892177421425301536928),(713,15100747828),(718,119860593524936),(720,316951036698848931723937767455),(721,9408668240534460112919),(722,900803498021822473),(723,6936804534662414467217),(726,8855450585157538005193),(728,3481959),(729,72844791241295218531885213),(731,140200014717078),(733,80273342496852),(734,981902380337037398),(735,140200082071718),(736,126458199326803),(737,13134568225872583925796),(738,131951194325124),(739,1148550412103983266),(741,131956026753228),(742,1008886589873487968),(743,85772108210197),(744,47152460819958130486222870),(746,711636916684136471),(751,314463369482712331315556114457),(752,1013431975908999321),(753,314474553264218049226603929629),(757,8892344054611514245277),(758,101167352086678),(760,1860051524471373874),(763,14020097521897922011165),(764,17114579127),(771,140200551743650),(774,139649856028688),(777,38388006895680449608409117),(782,767561212105392368128467787817),(783,314463369556634417250026561567),(791,114852675792889671047356461),(795,316948316947818711234459721753),(799,1468229559052197894),(808,15101272116),(813,105014904504479),(820,828759099332354205),(824,103915527094429),(826,1085498367650955468),(828,6789226074624819986589),(830,21270224031337644692404076670685208598),(831,17114521759),(832,8892177421423892234399),(834,132503634845858),(836,1148550411634221218),(838,8892159406475626938525),(840,309521886043736398337828888605),(842,314467903544966805623409025044),(844,15101141161),(848,93997782927703351824654358),(851,2393564522011522253559763340279828),(859,693275741697817789794676277265),(865,118761684787223),(877,2535541386516779351824868166516756),(878,8560262142083443753031),(886,2596388618048186536255428714168340),(894,828762398336483382),(895,1866199586675050582155596822380552),(896,8560118009301034106889),(897,19608222563472465505014597166687494185),(899,21270224108098994440720193798900531232),(903,101167351980182),(904,92362802372633),(905,105011816611870),(906,93394131647612033090101277),(913,8892393620597171101872),(930,1085471976418697361),(937,126456051982423),(942,1906764406487333341657515841339414),(946,16783369646371238462501565343279161364),(951,17281748935912820717339922856696512520),(952,1148550408412930208),(953,12415582260),(957,3416373),(958,103367511432038939215175702),(959,119308286230552),(961,21270224038767098501326744444605825044),(962,132506252288184),(963,11363577188362450542617),(964,1148536666665377993),(965,3383639),(966,3383607),(967,2547993),(968,2393542236369772647757286555721750),(969,11474446839726003904543),(972,2596457951153457591200931113533520),(973,11400574282943886073892),(974,2596457951153199336783898911285280),(975,125733008043305150890836048),(976,844304426490634183332369432593),(978,1013432525395492894),(979,12617996333166656643094),(980,102763306790159455443656724),(981,3383679),(983,316951038063930512276495761439),(984,93089501971846011145134105),(985,126035018231862663072858167),(986,14563876948),(988,14563876960),(989,14563409944),(991,15287907014040200980392813865637978132),(992,5679314875989667099701046549880849),(993,106692426519498125118128222),(995,8560329681781988048967),(996,3449141),(997,17114579103),(998,8744801627218759721126),(999,2548021),(1000,118760746188969),(1001,1148521271354851497),(1002,851282595832701090),(1003,92362802389045),(1004,15384836788193312669716),(1005,1040450275608436886),(1006,72846562187285185305059464),(1007,3449173),(1008,123709487833238),(1010,132505648308408),(1012,14563876916),(1013,105014904209492),(1016,1148519071861694617),(1020,1785062519713513823478733091405844),(1021,14563876950),(1022,3514709),(1024,3383655),(1027,309521885785468468857410125844),(1030,69521204589656107308613785),(1032,819742001922236439),(1033,8892235968219517862024),(1034,3121461),(1037,2596457951153051578161181973839901),(1040,65289410679057909309161617),(1041,11363568181163262910484),(1045,115457138711705833821421599),(1046,3449175),(1047,2596462902913098066241086680350758),(1049,8321835045),(1050,130857454854241),(1051,2596457951153051740310012026126368),(1052,11363464596172743024676),(1056,93696104730989123407880230),(1058,21270224100671354205007912149505785888),(1059,3514711),(1062,102762273731957281459183645),(1063,725165861870223384),(1066,103366625961301253502320695),(1067,104465416298529),(1068,1148521270884950173),(1069,2810165),(1070,109413756493959),(1073,2596462895357238023783994054197280),(1074,17114710199),(1075,9408924972660920287408),(1088,17281748935912820717339926705188536328),(1089,100067436838928),(1091,8302007728900270194847),(1092,8892344072205848141984),(1093,8302021240249377882269),(1094,767558489734897463723427094553),(1095,101166881431613),(1096,314474552489270129103993036825),(1098,314474552489432276833996636191),(1101,1785005566613209172068741805162504),(1102,129659360333134167904780296),(1103,93996048654502607250948104),(1109,2474746155116483258299711521964052),(1113,108207678930658481849278502),(1115,115457138711705835902189662),(1117,8302034751047723458720),(1118,8302007724501753921695),(1119,1035950524204638342),(1120,14497161385),(1123,115457138711705834291388478),(1124,103366958029716727928627222),(1127,1148544361166201000),(1132,122060287959175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1399935,get4 s1399935 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1399935 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17cc26c825b0e89 0xc1413681290bb6 0x2c4135867d01c6 0x18dc32b80cd0ee6) (w 0x1b241e984b506aa 0x1fa41cb83b90c32 0x32c36886c50d8e 0x4c36c84f50986)) (q (w 0x1b5401683890dae 0x19e40d985a6805b 0x110c01d8196819b 0xed4362403b8882) (w 0x17441e387a50217 0x19442c98619056e 0x4c36c86d5096a 0x58e080802d0d96))) (q (q (w 0x2c435f87730859 0x1b2c2c9861902c6 0x1dcc2f54163805a 0xb436586770d7e) (w 0x11f42b285048303 0x179c0c0827909d2 0x2ac31d877d108e 0x32c0b18657048e)) (q (w 0x44425a86190986 0x1b54363859306da 0x4c36c81270dae 0x15120b1c02d0d96) (w 0xec1e383c5090e 0x3cc33880ff0d02 0x36432b80850b9e 0x1df42c7851f05b6)))) (q (q (q (w 0x12d406582170162 0x1134363836d0222 0x19dc34281eb024e 0x18640fd85f3008e) (w 0x1a8c01686cb0b26 0x1b6436a816303ee 0x28c2e8403b8026 0x1dcc0c0827f045e)) (q (w 0x58c342803b0d7e 0x12d42c986190cee 0x1b6401686cb0daa 0x91c32b403b8026) (w 0xec09f81370c76 0x164c30c80cb0d8e 0x4c36c802d0d96 0x113408980da8077))) (q (q (w 0x1b2c09383950686 0x1b5400986d9005a 0xe6c22884c08197 0x4dc08586d481b7) (w 0xec1e683df0cae 0xb436580cb0d92 0x1c2009c0130db2 0xf64205402d866e)) (q (w 0xefc27a806c8077 0x208c426406d8986 0x15ec2cf82d70132 0x93431940718b2e) (w 0x12d418f40cb8d76 0xf4c20687ab0f16 0x94c0da81d081e7 0x1894046864481ff))))) (q (q (q (q (w 0xc240b9410b8d92 0xb02088c36706ca 0x1912093c10f0132 0x1cac3648749021e) (w 0x1c9c087864082c7 0x43c31c41738e2e 0x312087c6ab0d76 0x1dd4326874706aa)) (q (w 0x8e43e041818e6e 0x231c0e688b6831b 0x54e0a9869a832f 0xc7200dc2350035) (w 0x30438741b38492 0x6d61cb87da8183 0x2da0dbc2350c39 0x12d41a940b7897a))) (q (q (w 0x74625d855c839f 0x49a07fc0ff0341 0xe3c0c6412784c2 0x6862328482831b) (w 0x14c2015c1ff0055 0x8d40ca41d38346 0x78611b82ae832b 0x75a057c4bd015d)) (q (w 0x8e423541d7846e 0x86e1c58548840f 0x7a20fec4bd03f9 0x13d401d41e98896) (w 0x8a625d87028077 0x5e2043c087014d 0x1e408740a7847a 0x43e1c782fc80f3)))) (q (q (q (w 0xdd2047c08f05f1 0x12ec0244179871a 0x119c3d986ea8093 0x25436b423588d2) (w 0x8f40cc424d8c66 0x12a4062419983ee 0x9de17a83ca847b 0xa3631a830f0ae1)) (q (w 0x1eba149c68910cd 0x83a157c4f5077e 0x64215bc1ff046e 0x9843d841918ac6) (w 0x6400b81c88583 0x1fc41c81930872 0x57c20f81ff02e2 0xd541c684f8802f))) (q (q (w 0x188407a83c3095a 0xb6e120868c8393 0xf041db81710a41 0x2dc11083a706e6) (w 0x15ec3c6878b06ca 0xe341aa85170a2a 0x2540ff80b1097a 0x1ff42648502816f)) (q (w 0xb2c2a7856d0e3a 0x5c40c58323059e 0x1e2c11083a706e6 0x12f41aa86f50f1a) (w 0x364022804103fe 0x2c43908727016e 0xc2a16fc38d012a 0x1204088818b02f2)))))) (q (q (q (q (q (w 0xb7c2a38579059e 0x2dc02080d9008a 0x1bd439081ff012a 0x2c425e838d06aa) (w 0x31436241798e4e 0xd5434184530c82 0x24c06c42df8e4e 0x4dc32e4045808a)) (q (w 0x5e60bc86c48127 0x1c5a11cc6a90472 0x4640e442f182f2 0x17ac20c86410bf6) (w 0x31c05582f10dbe 0x19741b886a90d06 0x1b7a08cc7270e2e 0x5e61b886a902f2))) (q (q (w 0x5e414a82410231 0x45c0e441198e52 0x5e606387270156 0x7261f58311110d) (w 0x1d7c35c82290ecd 0x215c3c342958dde 0x25428a854701ae 0x67e0fa819e85e3)) (q (w 0x7fc10f8069041d 0x7d644e854e80d3 0x2174118843d0309 0xb742c0420f8702) (w 0x145c28d877b0a6a 0x41433642dd81a6 0xbe622e872685e7 0x1aea128c2510705)))) (q (q (q (w 0xcbc01c42fb8ace 0x107407280270702 0x50c1a680590bc2 0x1002013c0db073a) (w 0x178420e83ab04ee 0x1e143ba4039873a 0x162202cc24b0e4e 0xaa072c2e7062a)) (q (w 0x15543bd84810122 0x50e2ac85b10a6a 0x1d8436b81ff0442 0x12ec02c8633002a) (w 0x117a13bc2fb02e2 0x1d243368537067e 0x9dc05180b10152 0x16431987270736))) (q (q (w 0xd541c684c484ef 0xb3c16287490a8e 0x20cc39c846106d2 0x6241cd82d50dae) (w 0x85c02c863305f6 0x16639382770ed2 0x1bc43ba84570225 0x166393839b00b2)) (q (w 0x9de05180ab05e5 0xe1c2f681a3041d 0x5c425d84768347 0x15602a8164841f) (w 0x232439382050e91 0x5fc0ce803682cb 0x18cc2ea8748806f 0x28c20a8205020a))))) (q (q (q (q (w 0xdc3b481650e4e 0x112408981f70e72 0x53c0b341658486 0x7dc2df81990046) (w 0x3540a787008047 0x1a340538115099a 0x163c1dd851f0c9e 0x1de41e9816504d6)) (q (w 0xe2402c87570d3e 0x9dc25c8739049a 0x105431983970e92 0xdc01187690e4e) (w 0x90c3ba81f70226 0x1a9c32741658892 0xa2427880a7079a 0x12e413b802302ca))) (q (q (w 0xe5c319824d0e92 0x1ce43b48727082a 0x44c0fb8389006e 0x1d5c224869f0eea) (w 0x3ca0b2c24300b2 0x3ce28a851f0b3e 0x20d20bfc06303e5 0x3dc3ba4199890a)) (q (w 0x1da4225876083e7 0x1dd20f9c6bb03e6 0x96c2c64243882a 0x1df415f8429022a) (w 0x8ec3ba876104ee 0x90c31986d7049a 0x1a7c37882410e4e 0xf4c25a86bb0716)))) (q (q (q (w 0x1643ab81f30ef2 0x1df442d848085cf 0x9341a080b103fe 0xe2c20a86330dae) (w 0x7cc3bc83d3096a 0x1c9c17380590eae 0x7ce3ba87610d76 0xaf43c580af0ef9)) (q (w 0x52c24087f90a8e 0x7fc1aa816f097a 0x62c16740af82be 0x163c28f82d701b2) (w 0x2c404a877d0eba 0x52e0ff84bd06aa 0x4420c5c2bd0871 0x1ff418581930032))) (q (q (w 0x15342a7878d0a6a 0x5c43fc82110a8e 0x4461aa81ff02ee 0x37a0bbc8330d75) (w 0x11543b040df8496 0x1a02173c6d70d76 0x1a7c179c25b0496 0x64c01e80de85f7)) (q (w 0xbec41c854d0a6a 0x21404c864f025e 0x44400c802a81bf 0x153440085350326) (w 0x37c3fc82110a8e 0x28c05888110c66 0x85c0f982e70442 0x1aec0b88775097a))))))) (q (q (q (q (q (q (w 0xe2c36b81ff0fae 0x5dc1aa80590eae 0xf341e9837e8033 0x111a015c0590eae) (w 0x4463c58855058a 0x1d5c1c582110a8e 0xac22681ff00b2 0xe2c08841778ed2)) (q (w 0xac22680590eae 0x151c179820c8223 0x1a7c408812f0222 0x4460b481ff042e) (w 0x9b412d824b04e5 0xa4416b821f041a 0x193c088877d0b1e 0x5a40bb824d0132))) (q (q (w 0x12f402c87570716 0x1b5c3b4802b03fe 0x1c9c1cf82ec8223 0x7c29a8193007a) (w 0x8440bb82b90a9a 0x28c40880df0ff2 0x85c0f981110eba 0x18cc0ff8355089a)) (q (w 0x643b4802b0296 0x1aec36b87d70eea 0x20cc02c87570716 0x90c39340198d76) (w 0xae11d84f8803f 0x6b206fc28704ad 0xeec1b2823b02be 0x193c2e786d704b6)))) (q (q (q (w 0x1d8434f82db0b1a 0x1e9a088c6330482 0x4c4240866d07aa 0x1454327877b0f16) (w 0xac06b83bb0a2e 0x1d8411d809504ee 0x7c08881150c66 0x1aec00c86f10eea)) (q (w 0xd5402c87570716 0xfd427840198dae 0x25405582be803f 0x18cc1f387268223) (w 0x1dd400c81890196 0x4be0f381ec8197 0x1d5a0bbc2f90031 0x1f720c4c05907de))) (q (q (w 0x133423e80d5007a 0xb6c053837b022a 0x162c327851f0b62 0x9ac2a083bb0b1e) (w 0x5943ab838b0d3e 0x8c0b482770ec2 0x7dc0ce87690972 0x5dc3ba84c10742)) (q (w 0x16400c8249012a 0x59606580c706da 0x6261e981890ef1 0x59602c875702ca) (w 0x62602c81890ead 0x4a40b481f90c15 0x8dc0c4850f0eba 0x59437881ff0162))))) (q (q (q (q (w 0x1dd412484c10742 0x32c063809502ee 0x1d5c1c5835506da 0x6636b801900b2) (w 0x2640ff87d703d1 0x6fc18d847a8133 0x5961e981968197 0x21120a0c1411041)) (q (w 0xc1c26a417787b2 0x12a0c4c3bd080a 0x1a025c1fb069e 0xd7c38340078602) (w 0x130c40d41978e96 0xa441138190835b 0x11bc00d416b82d6 0xa3c05686608323))) (q (q (w 0x1982056c2a504da 0x79e136828f055a 0x7b611f8313054d 0x7ce1a5844f0525) (w 0x1b8c023889f03cd 0x70416741e78512 0x15543c6877b0a96 0x213425388368383)) (q (w 0x103c2cb857b04c2 0xf9c39441f98772 0x1972106c24b0eee 0x846125866b07ce) (w 0x2f443281d90875 0x92c2db822d0982 0xf3427840bd8512 0xbdc2be87b4843f)))) (q (q (q (w 0x16da113c39f0d06 0xa2410f877d0146 0x176c00985f7041a 0xd942bc87fd0f16) (w 0xe2417b8641044e 0xe7c39283550d06 0x1ee43fd80190772 0x11f4107421f8f6a)) (q (w 0x19438f81df0b8e 0x92c38e868301ee 0x3c60788668844f 0x89c10685130cba) (w 0x1f5c06286410272 0xe2412580c70efe 0x1fec1aa80190d06 0x7fc1cf87250f6a))) (q (q (w 0x1684097865c844f 0x1a0c27a821902e6 0x842097c1ff0032 0x1943f8857d0592) (w 0x89c0fb812f041a 0x1a0c1c4824b0026 0x641dc839f0e4a 0x1fec25e87b50f72)) (q (w 0x83407b871e825f 0x1b7c10f84b50972 0xe7c3fd8725025e 0x5ce1c58612825f) (w 0x9b41a8805f0bf5 0x7b401c80a30f92 0x540a28009042a 0xf7c40381730e36)))))) (q (q (q (q (q (w 0x1c640af821106aa 0x130c1e1826101be 0x15f4393880d0d8a 0x2f417b820d0c82) (w 0x1a0c0638151000a 0x116435485850e42 0x92c09784c10e3a 0x25c32040058e4a)) (q (w 0xaa413681391082 0x77c00b825b0542 0x5c425d81a70fae 0x161438f80130d52) (w 0x130438e84590892 0x142421c40098496 0x15f413080990426 0x1c5c0ff815f0c82))) (q (q (w 0x124c36280650e4e 0x1436f8009041a 0x1c7c22c86a90e3a 0x1c9434185850982) (w 0x692002c12f0496 0x774068848d0272 0x13bc2788141066a 0xa54110826d0146)) (q (w 0x1f5c25d817108aa 0x4c3b386ef03fe 0x112422886b9017a 0x13041fe84990ebe) (w 0x1420a812f0496 0x193404b88408013 0xaa4150813904da 0x5c0d3825b03be)))) (q (q (q (w 0x1ae43eb876702e2 0xff422484510ebe 0x12dc20a824b0982 0x1420a86ef025e) (w 0x560098009041a 0x2fc3a381730e6d 0xe632687750eaa 0x1d9a032c26d045d)) (q (w 0xabc2598747036a 0x98401c80650bc6 0x84432683d90026 0x51409981390eaa) (w 0x1dd4004820d0496 0xe60028415002a 0x15c3a382af0ea9 0x9840c28451036a))) (q (q (w 0x1934108826d050a 0x27406f822f0462 0x38402e80210b8a 0x10543ba8009041a) (w 0x540028039009a 0x17a010c12f0496 0x1ac3e4817b04da 0x36c304815f042a)) (q (w 0xcac34c80270d72 0xd541e18755100e 0x984042873702e6 0x27c029864d01ce) (w 0x8443a385c507be 0x28c05d80bf0172 0x1db406381510042 0x10543ba84c30ebe))))) (q (q (q (q (w 0xe40268009041a 0x4bc1258015000a 0x41433540058026 0x1ce2004c0a30156) (w 0x60200ac7490032 0x18c40ff8737071a 0xa1c335402186da 0x1264035824702f6)) (q (w 0x1bbc12080db0982 0x18c4009864d0042 0x1a641cd832b000a 0xe343b740278e4a) (w 0x24023815f012a 0x1d7c224849903be 0x33426086790c12 0x18c434d80130482))) (q (q (w 0x1ae41cd832b000a 0x172a01cc7250d32 0x105c1f8804d878a 0x52c33583cd117a) (w 0x1cdc0ff838d0a26 0x4c01380390dde 0xe6c19580050c62 0x9e39286990d72)) (q (w 0xf1409d88bb0b95 0x36c1314039878e 0x8437782410512 0x9c3bb81210072) (w 0xe6c1958013000a 0x1302013c7250d32 0x1cdc17086950406 0xe6c21f83e10836)))) (q (q (q (w 0x1ddc3af86990d72 0x5b41bd4039859a 0x3b407580ef0812 0x15cc292816101f2) (w 0x151c2a6854f1002 0x984288811702b6 0x1dd433587370986 0xe42e583030392)) (q (w 0x1db4259841f0896 0xb641cd832b0e1a 0x1a6435c875f02be 0xec404682cd0eee) (w 0x14e12081828073 0x114416a80db05a2 0x16b202bc39b0d32 0xb6420b841d07c2))) (q (q (w 0x19341e3804c80bb 0x15c3b3805d0072 0xe6c013874705b2 0x1431887250026) (w 0x12040c581e8804f 0x924102403983fe 0x223433f866a809b 0x7fc25d81710286)) (q (w 0x904467405d846e 0x10c435c805d0dde 0x9b408f817680bf 0xee41c8817b0cd6) (w 0x1ac06084c309ea 0x19612087750e6e 0x6dc04bc04703c9 0x50c10e81b10326)))))))) (q (q (q (q (q (q (q (w 0x6c00b807f034e 0x19437781ff02e2 0x112c02f87770966 0x1ae40af876d0862) (w 0x14c260405f8e22 0x1d9c22882d505a2 0x14e3af804d00be 0xa1c144835f04d5)) (q (w 0x1d9c0bd80950972 0x1ac00487370772 0x904260877508a2 0x17e0298747071e) (w 0x2541aa83b90ec9 0x7fc39b875f0eea 0x1ae4388805f0dde 0x18c40298747071e))) (q (q (w 0x2c403440539182 0x1dda02fc237097a 0x127c171864d0bee 0x1a6c124805f0dde) (w 0x494004808e80cb 0x17c37780cd0c9a 0x160c16b82910d36 0x1d5400c83b906ca)) (q (w 0x1cdc04a874706aa 0x125429982208013 0x52c2b0878702b2 0x1bbc0ff84bd0162) (w 0x1adc30480090482 0x176c03286b90e22 0x1ff4148851f05ae 0xd541dc83650b06)))) (q (q (q (w 0x1d1c39b80950032 0x1db40298389072e 0xd92004c7550c62 0xe4439b40538772) (w 0x1c94013800880cb 0x1f52004c013000a 0xb9440981b303aa 0xa9c154825301fe)) (q (w 0x9240fb81530fa2 0x4a42ef402788ae 0x198439586e30e96 0x13d429540698bfe) (w 0x47c25540998986 0x5204ec66f0fd6 0x1a404e84b50132 0x76c1af849708de))) (q (q (w 0x133430381a90cb6 0x26612d825304da 0x13741af811b06f1 0x19c09485fc813b) (w 0x19e27a84c306f2 0xf4c0b181ff0dc5 0x13d404e828700ce 0x75a033c01504da)) (q (w 0x1c4c3a5873b012a 0x2761368101051e 0xf5438987910cbd 0x27e13684a30ea6) (w 0x1d0408580a903cd 0x17fc35686610dc6 0xd7c07b8289013e 0x101a05cc11b0e22))))) (q (q (q (q (w 0x1cac32283b900e2 0x12ac0eb871280e3 0x190a05dc26d012a 0x1c405d865f0586) (w 0x19c04e811b0172 0x6f400a849708fa 0xce41a7809904d2 0xa9c154825b01fe)) (q (w 0xe5c013871108ae 0xee412240678fca 0x1fac09480950032 0x47c08840718c1a) (w 0x1aaa04cc6590dc2 0x150432f85fd040e 0x158428a855b108e 0x1c425a80990afe))) (q (q (w 0xa0403484a306be 0x1c44136827f0506 0x1c604a814c80d3 0x190c1e9812900d9) (w 0x13d4038872b0bfa 0x11f410786e080db 0x13bc397817b0e62 0x27639d86ab01ee)) (q (w 0x170435680390e7d 0x153c3fe83650f52 0xee404a8711056e 0x2ee3d087a88173) (w 0x2e437188830d4a 0x7ac38880f702f6 0x2ec35e40b9812a 0x25405c874b0c1a)))) (q (q (q (w 0x99c00a806d013a 0x7c403482a304b6 0x77c0f5868503f6 0xe5c013871100ce) (w 0x2c33d40678fca 0x160c14882d700be 0x1a2c04a80190f52 0x1f941cb80670d0e)) (q (w 0x7fc24086928017 0x25438886730cf6 0x17c408181ca80bf 0x97c24a822106e6) (w 0xadc05884bd0ac2 0xa441aa83b903fe 0x1e2c2c182d70a3e 0x19e04a87a90af2))) (q (q (w 0x18438983d50131 0x122c3a98671054a 0x137c31e86f310ce 0x126c237847d047a) (w 0x17d4441834f093a 0x17c03386a50d6e 0x15e428f82d70f56 0x1c441aa87a90b06)) (q (w 0x142c167405f812a 0x2b43a54061804e 0x135426d84f504b6 0x7ec1a7849d08de) (w 0xd942ff84a1094e 0x14743fe85dd0d6e 0x151c2a782d70f1a 0x1ab411181ff00c2)))))) (q (q (q (q (q (w 0x1c4422b83b900be 0x5404a8241004e 0x43c0b8873080bf 0x1861e980b1038e) (w 0x6240ac84d309ed 0x174c2a3859509ae 0x13d406e827100c2 0x19c400a81c30986)) (q (w 0x1ccc12d84ff0c86 0xf4c05881ff0d0e 0x1bc2fe40698e56 0x9b432f85150e8a) (w 0x13d406e81cf00c2 0x1a400a83d30162 0x1e3c0c640618e56 0x7ec0b885fd0442))) (q (q (w 0x2c40cc82a50e62 0x18c2fe4069897a 0x3a4037808501fa 0x42428e80d70c86) (w 0x156c08f83d505fe 0x181c14785610cbe 0x1c4422b806904da 0x7fc01386ab0d0e)) (q (w 0x15d2031c4bd0162 0x190c2fe8671069e 0x1dec28e82c100de 0x5c411085550ab6) (w 0x18c14e81990e62 0x12f4030873b002a 0x1aac37081ff0162 0x115c02f86870e56)))) (q (q (q (w 0x2c12080270e22 0x17e00280130012 0x6bc0db821d012d 0x50c00b819308c6) (w 0x112c00d81a700fe 0x5c40ff84b302be 0x123c0df8496802f 0x196c14588410382)) (q (w 0xfe42d9826d0532 0x1d4324866504b6 0xee427a81271122 0x1cbc3498761012a) (w 0x12cc26e8171002e 0x1a614b84d480c7 0x125c24e81db0ad1 0x11c440406d8532))) (q (q (w 0x77c44180858252 0x1a4237806d054a 0x130c27a807504b6 0x2540af844b0772) (w 0x18c37086e70de2 0x25401c406389ba 0x1cec379876300d3 0x220c04a8084812f)) (q (w 0x57c225820f0dc2 0x108c103408583be 0x19940ff81710976 0x7ec04286e70c06) (w 0x93c0348264810b 0x21424e83470826 0x13bc1f983fb08fa 0xe5c22b878909e2))))) (q (q (q (q (w 0x7fc0a183da810b 0x1bfc15e82dc8133 0x17d404a8129008e 0x57c22580990dc2) (w 0x4a43c8409d8556 0x1b9c39786030976 0x264375809c815b 0xebc0d583b1015a)) (q (w 0x3c008808309ce 0x23641c280a30186 0x1274275834f068e 0x9b414c828f092e) (w 0x115c3c48241010a 0x12bc029400f872e 0x1ff404a85810023 0x16a437086f105ae))) (q (q (w 0x57c2e1801b0b56 0x28c12a86648107 0xb204cc221111a 0x126c012807b006a) (w 0x7ec1a7822b00ee 0x1e1c35b825b0c06 0x15542ad877b0a3a 0x5c425d80950132)) (q (w 0x20c373872f03fe 0x25c007846f0196 0xe5c1b4871100c6 0x9c005824108ae) (w 0xb442c876a801f 0x1dc27a864b04b6 0xb4c26a803f09b6 0x1274012846f0196)))) (q (q (q (w 0x129c0fd834f0936 0x177435b80530c0a 0x153c16b851d0ffa 0x2540ff83b90902) (w 0x1cc4374875b0ed2 0xe5c1b48711001e 0x9c005824108ae 0x1e1c12f80a4801f)) (q (w 0x145c28a877b0f1a 0x9d41378359057a 0x1efc27c83cf0662 0x2540ff811f0152) (w 0xbc05240258772 0x17741ac878d05ae 0x7fc26a853d0a96 0x16cc036846f012a))) (q (q (w 0x1e412d825f04ba 0x130c27a817500e2 0x9432a867f0d7a 0x1acc35d81ff0772) (w 0x1ad435286ab0d62 0x17c1b4800f0ce6 0x1c4400582410556 0x4c0028457004e)) (q (w 0x19fc394400b8012 0x1d432e84f5001f 0x1c8437a8237004a 0x1ca2016c3b9012a) (w 0x1dc4320865d0c26 0x1c9c34182db0112 0x17e07b8728805f 0xb403a871f09ea))))))) (q (q (q (q (q (q (w 0x96c01786df046e 0x7dc22c82a9020e 0x25438e84030492 0xb638b87270772) (w 0xaec31783d70961 0x13d427088b706ae 0x14c1b584b70986 0x1ff42ee872908fa)) (q (w 0x3dc22688350f56 0x1c7c2a3854f05ae 0x1c8437a8039059e 0xbe0af83b9012a) (w 0x1ca407b828902f5 0x1ac320812709ea 0xbc36f824105b6 0x1c7401686a90e22))) (q (q (w 0x2c34187170e4e 0x2e0048013000a 0x5c40a1888d0cbd 0x1cc4395867f0976) (w 0x7fc38880f70d56 0x1cc41b4872a805b 0xb400b8556805f 0xe24089802f0e22)) (q (w 0xe441c784570d56 0x44c39786e1005b 0xe4438b8457004e 0x24009800b0712) (w 0x88436181d08017 0x12ec0b8845506c2 0x18941b4862b0072 0x9c30b86230716)))) (q (q (q (w 0x186c0ff87e50466 0x18a422b83890226 0x56440a862e80a7 0x2cc16b815c80c7) (w 0xfdc3d4826b0b06 0xd540b783b9097a 0xc1c23a406b83fe 0x1b61dc86ed0a7a)) (q (w 0x11d40c783070f3d 0x1f7c05040758772 0x4ac2ec833b067a 0x1d427984d50f32) (w 0x16e4036808b0136 0x18c0b7806b0a5e 0x130c27a83d30c3e 0x7fc1aa80c502a2))) (q (q (w 0x2c314406b8772 0x9c40e2406d800a 0x1fc41781fd0136 0x5c420f844b0072) (w 0x1f1a03ac1ff02be 0x1d431580cf05aa 0x18b41aa83d302de 0xee427a80630c42)) (q (w 0x186c0ff86330986 0xa402440778c2e 0x22c04d82210326 0x112c01c845500fe) (w 0x18941b4862b02e2 0x188431684b700ee 0x186c0ff861702be 0x96c2b5820e8053))))) (q (q (q (q (w 0x10e427784d308fa 0xe4114809b04da 0x18d407b862b0896 0x8cc30d81ff0052) (w 0x185c22b87e50226 0x188c3108053004e 0x13440b585768053 0x10e405a84d304fa)) (q (w 0x8a4239809b0442 0x112c00d803908aa 0xd540af8171083e 0x18aa024c4bd03fe) (w 0x185c316804901ee 0xe4a03bc635004e 0x163403dc4cf0512 0x1da03fc24105b6))) (q (q (w 0x18d403f861b0fae 0x10ca03bc0270c2a 0xb2c31f83250f86 0x5bc2b78075019e) (w 0x7fc3eb80af00c6 0x130c1dc835502a2 0x18e1e984b509ea 0x16342e7825b098d)) (q (w 0x18c30d824105b6 0x541dc807709ea 0x188c01483970c4a 0x185c029806d02be) (w 0x18543168621004e 0x2400980050016 0x22ac21081948017 0x1274130803f03be)))) (q (q (q (w 0xc6401e860f0b9e 0xad42b883e5078e 0x10741d580e5065e 0x18a431181ff0696) (w 0x188c1aa80590986 0x12dc1da861708ae 0xc6406440298c4a 0xb6402b857100a7)) (q (w 0x186c19584dd0052 0x10741d584570226 0xa634c83b50696 0x18ac02c80490c51) (w 0x18d41f482930c4a 0x185c30d86230052 0xd2c1da84570226 0x18843dd832b0d32))) (q (q (w 0xa630a86270c5a 0xad445f803507c9 0xe340a540358696 0x3dc39d86bd0e96) (w 0xed41e68237006a 0x115c1a5841d01ca 0x1af404b876a80db 0x39403682d107d2)) (q (w 0x85c1a583b5083a 0x1d32036c457046e 0x3dc04a874f0072 0x1b43ac872d0d5e) (w 0x1802036c027046e 0x198c08e803d02fe 0x1f2c27382b301b2 0x3141e680b70c8e)))))) (q (q (q (q (q (w 0x2c41aa814b0eae 0x1cb4357873d012a 0xe5c34787510eb2 0x9c03683890736) (w 0xb7a036c1ff046e 0xe5438c81190492 0x1aa203ac7290712 0x1c7c38e803906ba)) (q (w 0x1ca404a807501ee 0x8dc03687170e36 0x2400581ff0052 0x1ea036c0050026) (w 0x90416d858d0ee2 0x1d634187290dbe 0x904144850100fd 0xd40724077804e))) (q (q (w 0xed40f9841d07d2 0x1b9433d83c90696 0x1e1201ac45700ee 0xd43ac86f30482) (w 0x2c004806d00ea 0x191c38a8510806b 0x57c39e82db06aa 0xe5c347872d0d5e)) (q (w 0x1e143ab874d0712 0x1c4422b82410226 0xc5436e406d804e 0x22f43c5826506de) (w 0x9ac1b284a30af2 0xec425a8355071a 0x14c1324075883a 0xd2c22b82d900ae)))) (q (q (q (w 0x1d2029c3b50756 0x10741e386e10b9e 0x47408886e080eb 0xcd432c849b1106) (w 0x12d403a8265117a 0xf341d580530446 0xd2c1da8785083a 0xd426e86e50792)) (q (w 0x1b4013871108ae 0x2400580050052 0xe3410540538026 0xcd433a4075812a) (w 0xf3422b80750826 0xd2c20e83ab0762 0x1de05883b50736 0x23409181f50581))) (q (q (w 0x7ec03a85fd0c86 0x1641f2849d007a 0x1dc1e383150632 0x9c38884570162) (w 0xec41da83cd03fe 0x1de1cd834b083a 0x149409181ef04b1 0xa74342854f0bfe)) (q (w 0x984160829903f6 0x164322810b093a 0x1c4422b83c70632 0x10741d88785004e) (w 0x166345839b0696 0x17fc28e811d01a5 0x1cc0fd803d0ab6 0x126c17780950152))))) (q (q (q (q (w 0xcd4197872b0cc2 0x1dc02c85bd117a 0x7fc013871108ae 0xe6c1a5841d0756) (w 0xc640034059876a 0xb6402b80e50192 0xed420e83ab00b2 0x115c26e839b0696)) (q (w 0x5c1b4874e800f 0x15e35787110e9a 0x5c411081430e99 0x2c435781ff0e22) (w 0xb14222848080b3 0x60c04a8355071a 0x1d3c16a872d0e9a 0x115c02b873d00b2))) (q (q (w 0x1abc25b81ff0e22 0x173403e800080af 0xd3c02580510a5a 0x11c300812d03f6) (w 0x114159804101b2 0x1d5c06280b70c8e 0x187c04a83550cc6 0xe5c39e872d0162)) (q (w 0x1d4435780570712 0xaac02981ff000e 0xa4013871100da 0x1400980090016) (w 0x3c43204001806a 0x1c9c06282490cba 0x1c641aa82390c3e 0x1a0c1c483950e2e)))) (q (q (q (w 0x1c5a003c1ff046e 0x1c6c003835d0472 0x2c0148001006a 0x9e0098009000a) (w 0x222c06981230c81 0x167405185fb0b4a 0x117c0e487e106a2 0x1e3428e80730cba)) (q (w 0x1c7424085470a9e 0x1c5c38c80951112 0x1c1ae86a9004e 0x24014823703fe) (w 0x1c6c01a80050026 0x13a2003c00b0002 0x3bc1288409079a 0x3e4444830d01da))) (q (q (w 0x149438c80fb0b86 0x5e408b87ab0ae6 0x19742a3854d0a9e 0xa1c25985110356) (w 0x1c7c0af826d099a 0x1614354871102f6 0x96c38e86f506ba 0x234261858d034a)) (q (w 0x1a0c16d86410786 0x9e12087170e4e 0x1aa4388815f0a21 0x12740aa84968083) (w 0x1040fb84590336 0x1a442c1846f05ae 0xe5438c83550a46 0x1c5c26180270712))))))))) (q (q (q (q (q (q (q (w 0x1c9c38e8641034a 0x1b7c12082db0b1a 0x4341871b000e 0x2c014803509ba) (w 0x600280130012 0x1ca41ef80ab00e9 0xcc2fc865d0e32 0x11642608411026e)) (q (w 0x8ba003c7170492 0x1ca414485f906fa 0x41c044865d112a 0x1c5c1e180070e36) (w 0x45413082b70dbe 0x92422c84c10712 0x3a003c727011a 0xcc32e871b0bee))) (q (q (w 0x78406b87190152 0xb5c2ee808d046e 0xe242a7851d0e4e 0x2612484590982) (w 0x11bc21388b3092d 0x5a425084a709b6 0x8c1e1836b0666 0x1b7c01b87170e3e)) (q (w 0x177439382610012 0x153c16b88010ffa 0x7dc08a80070a8e 0x92422c84c10712) (w 0x1c7a003c71d011a 0x8dc01285df00be 0x1e0a004c7210dea 0x1ca413684f507b2)))) (q (q (q (w 0x74c33887d30542 0xee438e80090dbe 0x7dc3418717012a 0x1c9c38d84c10712) (w 0x4c432e824908b2 0x4540038641027e 0xe840bc8092800f 0x17ea004c7170e32)) (q (w 0x1adc01c86df0832 0x153c07b851d0e3e 0x1c7427a80410e52 0x49c00483950e36) (w 0x1c38886a90d06 0x2638b80950712 0x1dec2bd80110901 0x17ec35b85170e3a))) (q (q (w 0x190409f813d0e36 0xe2438b80950012 0x2600387110d52 0x8040c9808102d9) (w 0x1dec2bd853505ba 0x142428b851b03c6 0xee437f86b71102 0x1694005c0950722)) (q (w 0x96c320853f0bf6 0xe4427a8071024e 0x1c740af87210dea 0x64c27e80d2801f) (w 0x15342a785350a3a 0x19042d280410023 0x1c4408a813f028e 0x1ca2013c6a902be))))) (q (q (q (q (w 0x9c38d800f119e 0x1c5c04a80390dbe 0x130438f84490e3a 0x1aa408a80090b0a) (w 0x1400080070e22 0x169400587168013 0x4dc09a871b0bf6 0x12ec0a1888d0cba)) (q (w 0x1bd408a844b02e2 0x1c740af81ff0e42 0x19743c980728017 0x13d40d686410262) (w 0x1f3c039400f83fe 0x4dc320865d0082 0x1ca4007871b027e 0x57c005871f01ee))) (q (q (w 0x1c38886a90e3a 0x400482410dbe 0x1aaa003c727000a 0x1abc35686a500ce) (w 0x4d42fa40098e22 0xac28f84a30d6e 0xee43d483550b06 0x2e08a809500ce)) (q (w 0x1bca007c46f007d 0x8d429d80b707be 0x35c01585170786 0x2541aa838d057e) (w 0x75a013c3b3022a 0x197c046826104f2 0x1cec09f81370c86 0x9e013872d0dc2)))) (q (q (q (w 0x2c37080610e75 0x1c22b8001004e 0x19142fb873c8053 0x1cc3308131026e) (w 0xcc07b874a8067 0xe43c685dd0e82 0x160404a854705ae 0x142c39f872b03fe)) (q (w 0x2da019c7110dc6 0x7fc1aa82b30be2 0x6643964035897a 0x1a1c398873b03e6) (w 0xd428a403988ae 0x6342fe40358566 0x190c09f813d0e5a 0x7fc28a85470582))) (q (q (w 0x9c01680288083 0x8840b8803909ba 0xd439780410f1a 0x4540ff80b1097a) (w 0x1c00a80330e22 0xf0c31e40278002 0xecc372802b027e 0x2541aa838d0016)) (q (w 0x5401980270dc2 0x2e0008711022a 0x18f4237879b0a21 0x9e0af813f04f6) (w 0x13d435b851908f1 0xce41a780970bea 0x20c237849d010a 0x25401386e50722)))))) (q (q (q (q (q (w 0x1b9c37086f10dd2 0xa6c14f8457022a 0x25a013c3970fca 0x6c00b846f010a) (w 0x13ea014c711005a 0xec27a866503f2 0x127404283390ec6 0xa6c14f8457022a)) (q (w 0xe441dc83970fca 0xfc27d86648067 0x7fc08a84c30bbe 0x1e3405482f0806b) (w 0x25c33f80990cca 0xe44019846f006a 0x5c425d80290e5e 0x1f9414d829f0e22))) (q (q (w 0x199a014c1ff072e 0x1adc0548605026a 0x12042a7851d0662 0xbc3ad80950722) (w 0xdb438881150052 0x2272014c1ff06d2 0x18142a780a9008e 0x4dc0a384810cce)) (q (w 0xbc3ad874f012a 0xbe0ff8711022a 0x223413d867f0cc5 0x5c0a1846f012e) (w 0x5c40ff84570036 0x1f3c44640338976 0x4dc32486650582 0x12ec019874d027e)))) (q (q (q (w 0x1c44014802f02e2 0xda43f2829f06da 0x1da2014c1ff072e 0xa439c876100d2) (w 0x1c440058369004e 0x1af2005c001000e 0x4c433f807909ea 0x1c4401680250caa)) (q (w 0x7fc35d86ab0d6a 0x130c25286bc804f 0x9ec31c846f007e 0xa6c01386af027e) (w 0x115c1cb87e5053e 0x7fc35d86ab0e22 0x31409f8638804f 0x1ab41aa838d0012))) (q (q (w 0x1a940ff86ab0e22 0x9c1b486b28013 0x1a9435886bb0012 0x400382ab0016) (w 0x2ac08286548013 0x2541aa86db0146 0x1c4435586af0d5a 0x19bc1af85288017)) (q (w 0x2ac2d18597020a 0x1ea436d857b0146 0x23a013c3550482 0x198c29d81050146) (w 0x17e43ac4029822a 0x12043d383cd07be 0x145c28a877b0f16 0x1d3401480ab01ae))))) (q (q (q (q (w 0x9e04a8115004e 0x1b6c28b84af0fb1 0xd7a014c0950662 0x1d2c27a8783020a) (w 0x28c117826d0512 0x142c39e83b90052 0x1c4408a8095004e 0x41432f40278482)) (q (w 0x19ba016c0a30156 0xf4c1ea81310bf2 0x14443d38643079a 0x14543bd878b0902) (w 0x57c08a80d70a2e 0xa242678424805f 0x59420481a08067 0x137c1ad879d01e6))) (q (q (w 0x1cec26184b509ea 0x134c0ac825b0066 0x1e2c3d582010f4e 0x1bc28b85150ef6) (w 0x4f432f85fd07aa 0xbc04686430262 0x1cac396815f005a 0x2c01386f90e5e)) (q (w 0x1e141c48397002a 0x45400482410226 0x4003871108ae 0x1cb411b808e8013) (w 0x45437e873d0766 0xadc371400b8492 0xefc2ee843505ae 0x234130800b0bee)))) (q (q (q (w 0x4c4330400b822a 0x1b8c39586450bbe 0x177c29d4027822a 0xbe11b811500ce) (w 0x13d409881cf0cbd 0x8dc017872d0c86 0xf4c04a821a805f 0xbc37e86e109ea)) (q (w 0x92408a800b004e 0x13d41e9821a8017 0x147c2a981b2804f 0x2324266858f029e) (w 0x191c05583df014e 0x254013874f0a76 0x8c26e8153022a 0x244163402f8492))) (q (q (w 0x1f401e837701aa 0x16ec0d9851f105a 0x1540a785e90bca 0x197c13684cd1056) (w 0x4c405383270f3a 0x190c01684f507a6 0x1cbc399872d0e62 0x1a6408a84b5005e)) (q (w 0x1f441c4815303ee 0x8c0be84c309ba 0x65a016c24908ae 0x12cc09880a704da) (w 0x1d0432284f50772 0x454016872b0e7a 0xe2402681530d32 0x115c01184dd0fa2))))))) (q (q (q (q (q (q (w 0x15a424b40238492 0x1f7423d402d893a 0xbe1a382e50922 0xa840cf82870291) (w 0xbd423d81bd029e 0xb4017849b091e 0x1f4434c802301ea 0x7dc0e984dd0492)) (q (w 0x1a64005819d08ae 0x1f441c4804d03ee 0x59c0d9400b8492 0x52001c003009e) (w 0x13400080050016 0x352005c0070012 0x6cc389803d0156 0x11ec0de814f0542))) (q (q (w 0xbc24d848f05ea 0x1bcc0e98037005a 0x1ea42c1851f0566 0x1d2c39d8759012a) (w 0x1f441c481f70d32 0x1341248457002a 0x150c08681488047 0x1f4c14485f90ce2)) (q (w 0x1a6402d804f030e 0x22fc18b82ea805b 0x6ec273847b0006 0x126c0ec802d0366) (w 0x54c0fb802f0f9a 0x3dc3e8804d08ae 0x7c0a440038492 0x59c15082b10ce2)))) (q (q (q (w 0x9aa00fc34f0c0e 0x1e4437e83b9013e 0x1d4c1368249012a 0xef4203402d8946) (w 0x21c2ca8043058e 0x8dc00e889b0412 0x1cc437085fd07aa 0xb432f87330e5a)) (q (w 0x9200ec26d0946 0x1cac39e8741046e 0x198437187430e7e 0xa3c00683a3003a) (w 0x1f4c15082ab030e 0x5a40ab801f0372 0xb9424588130366 0x125c19c834f068e))) (q (q (w 0x3dc1878003093a 0xe2400580150046 0x7dc0a9804d0fa2 0x115c00486990492) (w 0x408a8005000e 0xf543508224800f 0xa3c0ff8611016a 0x1f4c150861b04da)) (q (w 0x6cc0b4801f0372 0x12e4172848b1026 0xc315849d092e 0x7dc22b861501ee) (w 0x189431186990c4e 0x9243e88389009a 0x10d444788448007 0x13d41e984b50986))))) (q (q (q (q (w 0x641dc80030c6a 0x1f4431186250712 0x9240fb804d0c4e 0x132a001c1150d32) (w 0x97c12e81cd0062 0x38c045809b108a 0x218c26184350abe 0x13d41e98027096a)) (q (w 0x122004c3b906aa 0x233c30d400b8fae 0x3dc314862b0016 0x189400c80090c6a) (w 0x188c1c483970f76 0x188431681510fca 0x5c43ae40098c2e 0x66405a83d50c56))) (q (q (w 0x4fc09886270c22 0xd540ff80c50c1e 0x18a40c8862a8017 0x2c17480f704f6) (w 0x115c31180030c2e 0x11bc391828c8017 0x18ac278801b07e6 0x115c31a80f70c52)) (q (w 0x18940058018801b 0x185c31a8623001a 0xba4035400b8006 0x183a006c62d0c4e) (w 0x3e09f827b001e 0x189c17480630019 0x185c22b862d001e 0x186c00584c303fe)))) (q (q (q (w 0x8cc14f829b0482 0x188408a80030012 0x188c0028001000e 0x1c3198005000e) (w 0x141c427400d800a 0x13d40d681710c1e 0x57c1b486270c56 0x188c31484c3001e)) (q (w 0x2c00686250c66 0xa7c14d861b03fe 0x185c00482330482 0x1c31084570006) (w 0x4c0008115000a 0x182409a866a8007 0x1c4401586b70156 0x160c28f82e30d72))) (q (q (w 0xee401387a90eee 0x45404a83550eea 0x18c40008737071e 0x1e00980050006) (w 0xf0c1aa838d0055 0x1dd439b808d0156 0x4dc35c864d0cd6 0x1c3aa8699027e)) (q (w 0x18c43928001022a 0x1e00980050006 0x23428880470021 0x130432686090892) (w 0x90408a813f028e 0x68c1c240098eea 0x2e1cb82410982 0x2c05180290e6d)))))) (q (q (q (w 0x1c440af80090eaa 0xe5c3ba81150d72 0x1c3a3804d0ebe 0xc31887250002) (w 0x1dd2003c013000a 0x1343a3873700ce 0x8dc34c875500ca 0x8dc09f80208013)) (q (w 0xb043ba400b8c62 0x8dc0f085170ef6 0x36318801303fe 0x19ac1ea81110e6d) (w 0x1d541c7800d068a 0x8dc08a84bd0016 0x18c400980070dde 0x60018001000a))) (q (w 0x1d9c02e80170eed 0x43a3875f06d2 0x1bbc11b80090d72 0x1c943188013000e) (w 0x50006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h56 h96 h122 h124 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1399935 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),Z2434,Z3909⟩,⟨(R u1 Z421 1),(R u96 Z1582 96),Z2824,(R Z3993 u36 36)⟩,⟨Z724,(R u101 (R Z1904 u69 69) 101),Z3325,Z4085⟩,⟨Z980,Z2214,Z3713,Z980⟩⟩,⟨⟨(R u65 Z63 65),Z1365,Z2542,(R Z3928 u36 36)⟩,⟨(R (R Z510 u90 90) u106 106),(R (R u96 Z1654 96) u128 128),(R u57 Z2921 57),Z4015⟩,⟨Z786,(R u37 Z1962 37),Z3446,(R Z4108 u36 36)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2271 u106 106),Z3775,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z149,(R u124 (R u96 Z1427 96) 124),(R (R Z2641 u113 113) u123 123),(R Z3949 u36 36)⟩,⟨Z557,(R Z1735 u36 36),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z4036 u90 90)⟩,⟨(R u96 Z820 96),Z2043,Z3524,Z4126⟩,⟨Z1128,Z2346,Z3833,Z1128⟩⟩,⟨⟨Z284,Z1519,Z2700,Z3971⟩,⟨Z614,Z1850,Z3233,(R Z4054 u106 106)⟩,⟨Z899,Z2132,Z3608,(R (R Z4146 u114 114) u126 126)⟩,⟨Z1188,Z2409,Z3881,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1294,Z2458,(R Z3914 u56 56)⟩,⟨Z463,(R u96 Z1586 96),Z2840,Z3997⟩,⟨Z747,(R u37 Z1910 37),Z3333,Z4089⟩,⟨Z989,Z2223,Z3719,Z989⟩⟩,⟨⟨(R u1 Z90 1),Z1373,Z2557,(R Z3932 u114 114)⟩,⟨Z518,(R (R u96 Z1658 96) u128 128),(R u57 Z2925 57),(R Z4022 u36 36)⟩,⟨Z795,(R u101 Z1985 101),Z3465,(R Z4113 u36 36)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2299,Z3782,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z163 u36 36),(R u124 (R u96 Z1438 96) 124),Z2647,(R Z3953 u114 114)⟩,⟨Z566,Z1785,(R u57 Z3118 57),(R Z4040 u90 90)⟩,⟨Z825,Z2051,Z3564,(R Z4131 u126 126)⟩,⟨(R u21 Z1133 21),(R (R Z2376 u106 106) u126 126),Z3841,(R u21 Z1133 21)⟩⟩,⟨⟨Z308,(R u96 Z1540 96),(R u37 (R u21 Z2720 21) 37),Z3976⟩,⟨Z618,Z1866,Z3237,Z4058⟩,⟨Z936,(R Z2142 u58 58),Z3635,(R Z4152 u126 126)⟩,⟨(R u96 Z1216 96),Z2414,Z3886,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1312 u58 58),Z2468,Z3919⟩,⟨Z473,Z1592,Z2888,(R Z4001 u114 114)⟩,⟨Z774,(R u101 Z1933 101),Z3341,(R Z4099 u126 126)⟩,⟨Z1011,Z2236,Z3737,Z1011⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1391 u89 89) u123 123),Z2594,(R Z3936 u56 56)⟩,⟨Z522,(R u37 (R u1 Z1677 1) 37),(R (R u57 Z2929 57) u58 58),(R Z4026 u114 114)⟩,⟨(R u96 Z806 96),(R u101 Z1996 101),Z3508,(R Z4117 u106 106)⟩,⟨(R u21 Z1085 21),Z2329,Z3789,(R u21 Z1085 21)⟩⟩,⟨⟨Z180,(R u21 Z1452 21),(R u124 Z2681 124),Z3960⟩,⟨Z577,Z1799,Z3167,(R Z4044 u90 90)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2057,Z3570,Z4135⟩,⟨(R u85 Z1157 85),Z2385,Z3868,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1566,Z2770,Z3981⟩,⟨(R Z643 u5 5),Z1870,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4063 u126 126)⟩,⟨Z945,Z2192,Z3661,(R Z4159 u126 126)⟩,⟨(R u96 Z1223 96),Z2418,Z3900,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1347,(R Z2485 u128 128),(R Z3923 u90 90)⟩,⟨Z478,(R u96 Z1637 96),(R Z2909 u128 128),(R Z4009 u56 56)⟩,⟨Z779,(R u101 Z1939 101),Z3434,(R Z4104 u36 36)⟩,⟨Z1037,(R u124 Z2259 124),Z3760,Z1037⟩⟩,⟨⟨(R u65 Z129 65),Z1402,Z2626,Z3943⟩,⟨Z541,Z1712,(R u57 Z3013 57),(R Z4030 u56 56)⟩,⟨(R u96 Z815 96),Z2011,Z3517,(R (R Z4122 u106 106) u126 126)⟩,⟨(R u85 Z1107 85),Z2341,Z3813,(R u85 Z1107 85)⟩⟩,⟨⟨Z185,(R (R Z1496 u89 89) u125 125),(R u124 Z2691 124),Z3965⟩,⟨Z589,Z1813,(R Z3181 u58 58),(R Z4049 u90 90)⟩,⟨Z894,(R u57 Z2074 57),Z3577,Z4140⟩,⟨(R u85 Z1168 85),Z2392,Z3876,(R u85 Z1168 85)⟩⟩,⟨⟨Z404,Z1572,Z2795,Z3985⟩,⟨Z694,(R u101 Z1892 101),Z3318,(R Z4081 u106 106)⟩,⟨Z967,Z2196,Z3707,(R Z4167 u126 126)⟩,⟨Z1227,Z2426,Z3905,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),Z2435,(R Z3910 u114 114)⟩,⟨(R u65 Z443 65),(R u96 Z1583 96),(R Z2829 u56 56),(R Z3994 u36 36)⟩,⟨Z734,Z1905,Z3327,Z4086⟩,⟨Z983,(R (R Z2217 u105 105) u123 123),Z3715,Z983⟩⟩,⟨⟨(R u65 Z64 65),Z1366,Z2547,(R Z3929 u106 106)⟩,⟨Z512,(R (R u96 Z1655 96) u128 128),(R u57 Z2922 57),(R Z4017 u90 90)⟩,⟨Z788,(R u37 Z1969 37),Z3454,(R Z4109 u36 36)⟩,⟨(R u85 Z1060 85),Z2276,Z3776,(R u85 Z1060 85)⟩⟩,⟨⟨Z152,(R u124 Z1429 124),(R (R Z2642 u113 113) u123 123),(R Z3950 u106 106)⟩,⟨Z559,(R (R Z1763 u106 106) u114 114),(R u57 Z3106 57),(R Z4037 u90 90)⟩,⟨Z821,Z2045,Z3525,Z4127⟩,⟨Z1129,Z2348,Z3835,Z1129⟩⟩,⟨⟨Z287,Z1520,(R u37 (R u21 Z2710 21) 37),Z3972⟩,⟨Z615,Z1853,Z3234,Z4055⟩,⟨Z903,(R Z2138 u58 58),Z3610,(R Z4147 u114 114)⟩,⟨Z1194,Z2411,Z3882,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1300,Z2459,(R Z3916 u126 126)⟩,⟨Z469,(R u96 Z1587 96),Z2841,Z3998⟩,⟨Z749,(R u37 Z1911 37),Z3335,Z4092⟩,⟨Z992,Z2224,Z3721,Z992⟩⟩,⟨⟨(R u1 Z92 1),(R Z1388 u89 89),Z2560,Z3933⟩,⟨Z519,Z1659,(R u57 Z2926 57),(R Z4023 u106 106)⟩,⟨(R Z798 u32 32),(R u101 Z1986 101),Z3467,(R Z4114 u106 106)⟩,⟨Z1076,(R u101 Z2304 101),Z3783,Z1076⟩⟩,⟨⟨Z174,(R u124 (R u96 Z1439 96) 124),Z2651,Z3954⟩,⟨Z568,(R Z1788 u36 36),(R u57 Z3124 57),(R Z4041 u90 90)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2054,Z3566,Z4132⟩,⟨(R u21 Z1140 21),(R (R Z2380 u106 106) u126 126),Z3854,(R u21 Z1140 21)⟩⟩,⟨⟨Z309,(R (R Z1551 u90 90) u126 126),(R u101 (R u85 Z2736 85) 101),(R Z3977 u56 56)⟩,⟨Z619,Z1867,Z3257,Z4059⟩,⟨Z941,(R Z2143 u58 58),Z3639,Z4153⟩,⟨(R u96 Z1217 96),Z2415,Z3896,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1313 u58 58),(R Z2482 u128 128),Z3920⟩,⟨Z474,Z1597,Z2892,(R Z4002 u114 114)⟩,⟨Z775,(R u101 Z1934 101),Z3351,(R Z4100 u126 126)⟩,⟨Z1013,Z2254,Z3756,Z1013⟩⟩,⟨⟨(R u65 Z117 65),Z1394,Z2615,(R Z3938 u126 126)⟩,⟨Z528,(R u37 (R u1 Z1678 1) 37),(R u57 Z3010 57),Z4027⟩,⟨(R u96 Z809 96),(R u101 Z1997 101),Z3509,(R Z4118 u106 106)⟩,⟨(R u85 Z1103 85),Z2330,Z3791,(R u85 Z1103 85)⟩⟩,⟨⟨Z182,(R u85 Z1475 85),(R u124 Z2682 124),Z3961⟩,⟨Z586,Z1800,Z3173,(R Z4045 u90 90)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2059,Z3572,Z4136⟩,⟨(R u85 Z1159 85),Z2388,Z3873,(R u85 Z1159 85)⟩⟩,⟨⟨Z360,Z1569,Z2771,Z3982⟩,⟨Z647,(R u37 (R Z1888 u5 5) 37),(R (R Z3261 u125 125) u128 128),Z4064⟩,⟨Z946,Z2193,Z3665,Z4161⟩,⟨Z1224,Z2420,(R Z3901 u90 90),Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1362,(R Z2486 u128 128),Z3924⟩,⟨Z479,(R u96 Z1638 96),(R Z2910 u128 128),(R Z4010 u56 56)⟩,⟨Z781,(R u101 Z1941 101),Z3436,(R Z4105 u36 36)⟩,⟨Z1039,(R u124 Z2266 124),Z3762,Z1039⟩⟩,⟨⟨(R u65 Z130 65),Z1408,Z2627,(R Z3944 u90 90)⟩,⟨Z544,Z1729,(R u57 Z3014 57),(R Z4032 u126 126)⟩,⟨Z816,Z2020,Z3519,(R Z4123 u106 106)⟩,⟨(R u85 Z1109 85),Z2342,Z3823,(R u85 Z1109 85)⟩⟩,⟨⟨Z186,Z1500,Z2692,Z3967⟩,⟨Z590,Z1814,(R Z3183 u58 58),Z4051⟩,⟨Z896,(R u57 Z2076 57),Z3578,(R Z4141 u114 114)⟩,⟨(R u85 Z1170 85),Z2395,Z3878,(R u85 Z1170 85)⟩⟩,⟨⟨Z405,(R Z1574 u32 32),(R (R Z2804 u114 114) u126 126),Z3986⟩,⟨Z697,(R u101 Z1895 101),Z3319,(R Z4082 u106 106)⟩,⟨Z969,Z2201,Z3708,Z969⟩,⟨(R u96 Z1228 96),Z2427,(R Z3906 u36 36),(R u96 Z1228 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1248 57),Z2456,Z3911⟩,⟨Z459,(R u96 Z1584 96),Z2837,(R Z3995 u106 106)⟩,⟨Z743,(R u37 Z1907 37),Z3328,(R Z4087 u114 114)⟩,⟨Z985,(R (R Z2219 u105 105) u123 123),Z3716,Z985⟩⟩,⟨⟨(R u65 Z65 65),Z1367,Z2548,Z3930⟩,⟨Z515,(R (R u96 Z1656 96) u128 128),(R u57 Z2923 57),Z4018⟩,⟨Z790,(R u37 Z1970 37),Z3456,(R (R Z4110 u36 36) u56 56)⟩,⟨(R u85 Z1066 85),(R u37 Z2278 37),Z3778,(R u85 Z1066 85)⟩⟩,⟨⟨Z155,(R u124 Z1430 124),(R Z2643 u113 113),Z3951⟩,⟨Z560,Z1765,(R u57 Z3111 57),(R (R Z4038 u36 36) u90 90)⟩,⟨(R u96 Z822 96),Z2048,Z3545,Z4128⟩,⟨(R u21 Z1130 21),Z2359,Z3837,(R u21 Z1130 21)⟩⟩,⟨⟨Z288,(R Z1521 u32 32),(R u37 (R u21 Z2716 21) 37),(R Z3973 u114 114)⟩,⟨Z616,Z1862,Z3235,Z4056⟩,⟨Z921,(R Z2140 u58 58),Z3620,Z4149⟩,⟨(R (R Z1206 u32 32) u56 56),Z2412,Z3883,(R (R Z1206 u32 32) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1310 u58 58),Z2460,Z3917⟩,⟨Z471,(R u96 Z1588 96),Z2855,Z3999⟩,⟨Z757,(R u37 Z1915 37),Z3337,(R Z4095 u56 56)⟩,⟨Z995,Z2227,Z3722,Z995⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1389 u89 89) u123 123),(R Z2563 u58 58),Z3934⟩,⟨Z520,(R u37 (R u1 Z1666 1) 37),(R u57 Z2927 57),Z4024⟩,⟨(R Z801 u32 32),(R u101 Z1987 101),Z3470,(R Z4115 u106 106)⟩,⟨(R u21 Z1078 21),(R u101 Z2317 101),Z3784,(R u21 Z1078 21)⟩⟩,⟨⟨Z176,(R u124 Z1440 124),(R u124 Z2678 124),(R Z3957 u56 56)⟩,⟨Z571,Z1796,Z3162,(R (R Z4042 u90 90) u114 114)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2055,Z3568,(R Z4133 u114 114)⟩,⟨(R u21 Z1144 21),Z2382,Z3861,(R u21 Z1144 21)⟩⟩,⟨⟨Z331,Z1553,(R u101 (R u85 Z2742 85) 101),(R Z3979 u126 126)⟩,⟨Z621,Z1868,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4060⟩,⟨Z943,Z2170,Z3645,(R Z4154 u56 56)⟩,⟨(R u96 Z1219 96),Z2416,Z3897,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨Z35,(R Z1314 u58 58),Z2483,Z3921⟩,⟨Z475,Z1598,(R Z2906 u128 128),Z4003⟩,⟨Z777,(R u101 Z1936 101),Z3432,Z4101⟩,⟨Z1015,(R u124 Z2255 124),Z3758,Z1015⟩⟩,⟨⟨(R u65 Z118 65),Z1396,Z2616,Z3939⟩,⟨Z531,(R u101 (R u65 Z1692 65) 101),(R u57 Z3011 57),Z4028⟩,⟨(R u96 Z811 96),(R u101 Z1998 101),Z3512,(R Z4119 u106 106)⟩,⟨(R u85 Z1104 85),Z2332,Z3792,(R u85 Z1104 85)⟩⟩,⟨⟨Z183,(R u85 Z1481 85),Z2683,Z3963⟩,⟨Z587,Z1801,(R Z3179 u58 58),(R (R Z4046 u56 56) u90 90)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2067 57),Z3574,(R Z4137 u56 56)⟩,⟨(R u85 Z1166 85),Z2389,Z3874,(R u85 Z1166 85)⟩⟩,⟨⟨Z397,Z1570,(R Z2776 u56 56),(R Z3983 u90 90)⟩,⟨Z671,(R u101 Z1889 101),Z3267,(R Z4079 u36 36)⟩,⟨Z954,Z2194,Z3668,(R (R Z4163 u56 56) u126 126)⟩,⟨(R u96 Z1225 96),Z2424,Z3902,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1363,(R Z2487 u128 128),Z3926⟩,⟨Z486,(R u96 Z1643 96),(R Z2911 u128 128),(R Z4013 u126 126)⟩,⟨Z782,(R u37 Z1959 37),Z3437,(R (R Z4106 u36 36) u114 114)⟩,⟨Z1040,(R u124 Z2268 124),Z3763,Z1040⟩⟩,⟨⟨Z141,(R u96 Z1425 96),Z2630,Z3945⟩,⟨Z546,Z1732,(R u57 Z3015 57),Z4033⟩,⟨(R u96 Z817 96),Z2026,Z3521,Z4124⟩,⟨(R u85 Z1111 85),Z2343,Z3825,(R u85 Z1111 85)⟩⟩,⟨⟨Z187,Z1507,(R u124 Z2693 124),(R Z3969 u36 36)⟩,⟨Z591,Z1817,Z3211,Z4052⟩,⟨Z897,(R u57 Z2080 57),Z3579,(R Z4143 u114 114)⟩,⟨(R u85 Z1171 85),Z2398,Z3879,(R u85 Z1171 85)⟩⟩,⟨⟨Z406,(R Z1577 u32 32),Z2806,Z3991⟩,⟨Z718,(R u101 Z1896 101),Z3321,Z4083⟩,⟨Z970,Z2203,Z3710,Z970⟩,⟨Z1231,Z2429,(R Z3907 u106 106),Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z1251 57),Z2457,Z3913⟩,⟨Z462,(R u96 Z1585 96),Z2838,(R Z3996 u106 106)⟩,⟨Z746,(R u37 Z1908 37),Z3331,(R Z4088 u114 114)⟩,⟨Z988,(R (R Z2220 u105 105) u123 123),Z3718,Z988⟩⟩,⟨⟨(R u65 Z70 65),Z1372,Z2553,Z3931⟩,⟨Z516,(R (R u96 Z1657 96) u128 128),(R u57 Z2924 57),Z4020⟩,⟨Z792,(R u37 Z1974 37),Z3463,(R (R Z4112 u36 36) u126 126)⟩,⟨(R u85 Z1068 85),(R u37 Z2287 37),Z3780,(R u85 Z1068 85)⟩⟩,⟨⟨Z158,(R u96 Z1437 96),(R (R Z2644 u113 113) u123 123),Z3952⟩,⟨Z565,Z1782,(R u57 Z3112 57),(R (R Z4039 u90 90) u106 106)⟩,⟨(R u96 Z823 96),Z2049,Z3563,(R Z4129 u56 56)⟩,⟨(R u21 Z1131 21),Z2370,Z3840,(R u21 Z1131 21)⟩⟩,⟨⟨Z305,(R u96 Z1529 96),(R u37 (R u21 Z2719 21) 37),Z3974⟩,⟨Z617,Z1865,Z3236,(R Z4057 u114 114)⟩,⟨(R (R Z934 u90 90) u114 114),(R Z2141 u58 58),Z3632,(R Z4150 u56 56)⟩,⟨(R u96 Z1213 96),Z2413,Z3885,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1311 u58 58),Z2461,Z3918⟩,⟨Z472,(R u96 Z1589 96),Z2858,Z4000⟩,⟨Z771,(R u101 Z1932 101),Z3339,(R Z4096 u56 56)⟩,⟨Z1010,Z2230,Z3724,Z1010⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1390 u89 89) u123 123),(R Z2565 u58 58),Z3935⟩,⟨Z521,(R u37 (R u1 Z1672 1) 37),(R u57 Z2928 57),Z4025⟩,⟨Z804,(R u101 Z1995 101),Z3471,(R (R Z4116 u106 106) u114 114)⟩,⟨(R u21 Z1080 21),(R (R Z2325 u105 105) u125 125),Z3786,(R u21 Z1080 21)⟩⟩,⟨⟨Z177,(R u21 Z1449 21),Z2679,(R Z3959 u126 126)⟩,⟨Z576,Z1797,Z3166,(R Z4043 u90 90)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2056,Z3569,Z4134⟩,⟨(R u85 Z1156 85),Z2383,Z3866,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1565,Z2753,Z3980⟩,⟨Z622,Z1869,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4061 u56 56)⟩,⟨Z944,Z2191,Z3651,(R Z4155 u56 56)⟩,⟨(R u96 Z1222 96),Z2417,Z3899,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,(R Z2484 u128 128),Z3922⟩,⟨Z476,Z1605,(R Z2907 u128 128),Z4008⟩,⟨Z778,(R u101 Z1937 101),Z3433,(R (R Z4103 u36 36) u106 106)⟩,⟨Z1020,(R u124 Z2257 124),Z3759,Z1020⟩⟩,⟨⟨(R u65 Z128 65),Z1397,Z2618,Z3940⟩,⟨Z532,(R u101 (R u65 Z1698 65) 101),(R u57 Z3012 57),Z4029⟩,⟨(R u96 Z813 96),(R u101 Z2000 101),Z3515,(R (R Z4120 u56 56) u106 106)⟩,⟨(R u85 Z1106 85),Z2335,Z3810,(R u85 Z1106 85)⟩⟩,⟨⟨Z184,(R u85 Z1487 85),(R u124 Z2690 124),(R Z3964 u90 90)⟩,⟨Z588,Z1808,(R Z3180 u58 58),(R (R Z4048 u90 90) u126 126)⟩,⟨Z883,(R u57 Z2070 57),Z3575,(R Z4139 u126 126)⟩,⟨(R u85 Z1167 85),Z2390,Z3875,(R u85 Z1167 85)⟩⟩,⟨⟨Z403,Z1571,(R Z2777 u56 56),(R Z3984 u90 90)⟩,⟨Z683,(R u101 Z1891 101),Z3317,(R Z4080 u36 36)⟩,⟨Z956,Z2195,Z3670,(R Z4164 u56 56)⟩,⟨(R u96 Z1226 96),Z2425,Z3904,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1364,(R u57 Z2490 57),Z3927⟩,⟨Z496,(R u96 Z1649 96),(R u57 Z2919 57),(R Z4014 u126 126)⟩,⟨Z784,(R u37 Z1961 37),Z3439,(R Z4107 u36 36)⟩,⟨Z1041,(R u124 Z2269 124),Z3764,Z1041⟩⟩,⟨⟨Z146,(R u96 Z1426 96),Z2639,Z3947⟩,⟨Z548,(R Z1734 u36 36),(R u124 (R u122 Z3093 122) 124),(R Z4034 u90 90)⟩,⟨(R u96 Z819 96),Z2042,Z3522,(R Z4125 u114 114)⟩,⟨(R u85 Z1112 85),Z2345,Z3830,(R u85 Z1112 85)⟩⟩,⟨⟨Z261,Z1518,(R Z2696 u114 114),(R Z3970 u106 106)⟩,⟨Z612,Z1849,Z3232,(R Z4053 u36 36)⟩,⟨Z898,(R u57 Z2083 57),Z3598,(R (R Z4144 u56 56) u114 114)⟩,⟨Z1182,Z2401,Z3880,Z1182⟩⟩,⟨⟨(R u1 Z408 1),(R u96 Z1580 96),Z2823,Z3992⟩,⟨Z720,(R u101 Z1901 101),Z3322,Z4084⟩,⟨Z971,Z2205,Z3712,Z971⟩,⟨(R u57 Z1239 57),Z2430,Z3908,(R u57 Z1239 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
